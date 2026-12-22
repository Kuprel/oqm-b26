"""Independent determinant checks for HOLES.md and EIGHT.md.

The real test matrices use exact rational arithmetic. For the complex
Hodge check each coefficient is a pair of signed integers.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from random import Random

from check import flatten, sites
from eight import gram, dot, wedge_sq


def mul(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c)


def conj(x):
    return (x[0], -x[1])


def add_to(out, key, value, sign):
    x, y = out.get(key, (0, 0))
    out[key] = (x+sign*value[0], y+sign*value[1])


def sign(a, b):
    return (-1)**sum(i > j for i in a for j in b)


def wedge(x, y):
    out = {}
    for a, u in x.items():
        for b, v in y.items():
            if set(a).isdisjoint(b):
                add_to(out, tuple(sorted(a+b)), mul(u, v), sign(a, b))
    return {t: u for t, u in out.items() if u != (0, 0)}


def star(d, g):
    out = {}
    for s, z in g.items():
        t = tuple(i for i in range(d) if i not in s)
        add_to(out, t, conj(z), sign(s, t))
    return {t: u for t, u in out.items() if u != (0, 0)}


def hodge(rng):
    count = 0
    for d in range(1, 11):
        forms = [{s: (rng.randrange(-4, 5), rng.randrange(-4, 5))
                  for s in combinations(range(d), p)} for p in range(d+1)]
        for p, x in enumerate(forms):
            for g in forms[:d+1-p]:
                # Build the residual directly by splitting occupied rows
                # of star(g). This uses a different sign routine from wedge.
                residual = {}
                for det, z in star(d, g).items():
                    for a, b, eps in flatten({det: 1}, p):
                        add_to(residual, b, mul(conj(x[a]), z), eps)
                assert {k: v for k, v in residual.items() if v != (0, 0)} == star(d, wedge(g, x))
                count += 1
    print(f"{count} complex Hodge and residual identities passed exactly.")


def axis_check(rng):
    # Real orthogonal forms of the same squared norm. The imaginary
    # difference matrix is i times the antisymmetric part of the transition.
    terms = rng.sample(list(combinations(range(11), 3)), 40)
    x = dict(zip(terms[:20], range(1, 21)))
    y = dict(zip(terms[20:], range(1, 21)))
    a, b = gram(x, 1), gram(y, 1)
    norm = sum(t*t for t in x.values())
    ta = {(i, c): v for (i,), c, v in flatten(x, 1)}
    tb = {(i, c): v for (i,), c, v in flatten(y, 1)}
    transition = {(i, j): Q(sum(ta.get((i, c), 0)*tb.get((j, c), 0)
                               for c in combinations(range(11), 2)), norm)
                  for i in range(11) for j in range(11)}
    s, purity = Q(0), Q(0)
    for (i, j), u in transition.items():
        v = transition[j, i]
        ai = a.get(((i,), (j,)), 0)
        bi = b.get(((i,), (j,)), 0)
        s += (ai-bi)**2+(u+v)**2+(u-v)**2
        purity += (ai+bi)**2
    assert s == purity+4*(wedge_sq(x, y)-1)


def cut(w, i):
    return {s: v for (j,), s, v in flatten(w, 1) if i == j}


def exterior(x, y):
    ans = defaultdict(int)
    for s, a in x.items():
        for t, b in y.items():
            if set(s).isdisjoint(t):
                ans[tuple(sorted(s+t))] += a*b*sign(s, t)
    return {k: v for k, v in ans.items() if v}


def four_check(x, z):
    a, c = gram(x, 1), gram(z, 1)
    p, d = gram(x, 2), gram(z, 2)
    f, g = wedge_sq(x, z), wedge_sq(z, z)
    assert g == 2-2*dot(c, c)+dot(d, d)
    assert f == 1-dot(a, c)+dot(p, d)-dot(gram(x, 3), gram(z, 3))
    lhs = Q(17, 5)*(f-1)
    rhs = (g-2+Q(11, 10)*dot(c, c)+Q(867, 500)*dot(a, a)
           -Q(34, 25)*dot(a, c)+Q(81, 5500))
    assert lhs <= rhs
    square = exterior(z, z)
    for i in range(12):
        vacant = {s: t for s, t in z.items() if i not in s}
        cross = exterior(cut(z, i), vacant)
        assert cut(square, i) == {s: 2*t for s, t in cross.items()}
    return f


if __name__ == "__main__":
    rng = Random(26)
    hodge(rng)
    for _ in range(12):
        axis_check(rng)
    print("12 three-axis purity identities passed exactly.")
    for _ in range(10):
        x, z = [{s: rng.randrange(1, 10) for s in
                 rng.sample(list(combinations(range(12), k)), 30)} for k in [3, 4]]
        four_check(x, z)
    x = {(0,)+sites([p]): 1 for p in range(1, 6)}
    z = {sites(pair): 1 for pair in combinations(range(1, 6), 2)}
    assert four_check(x, z) == Q(9, 5)
    print("11 four-form contractions and 132 orbital identities passed exactly.")
