"""Exact certificates for every remaining triple in 22 orbitals. See proofs/TWENTYTWO.md.

This checker takes no optimization results on trust. It reconstructs the
functional on every monomial from the positive tests, two comparisons and
the matching relations between the two orbital polynomials.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb, lcm
from pathlib import Path
import json
from verify_color import (add, canonical, check_data, encode, fact, mul, power, require,
                          substitute, tables, tensor_squares, tensor_terms)

D = 22
MARGINS = ((5, 5, 13), (5, 5, 4))
G = Q(56, 15)


def positive_tests(entries):
    """Fischer functional of each sum of squares, before the crossings."""
    groups = defaultdict(list)
    den = 1
    for a, j, h, sizes, vec in entries:
        w = Q(a)
        require(w > 0 and j in (0, 1) and h in (-1, 0, 2), "square")
        dims = tuple(D - p if i == h else p for i, p in enumerate(MARGINS[j]))
        terms = tensor_terms(sizes, vec, dims)
        groups[j, h, tuple(sizes)].append((w, terms))
        den = lcm(den, w.denominator)
    tests = defaultdict(dict)
    for (j, h, (_, _, k)), group in groups.items():
        z, div = tensor_squares(group)
        add(tests[j, h], mul(z, power(2, 0, k)), den // div)
    for (j, h), poly in tests.items():
        dims = tuple(D - p if i == h else p for i, p in enumerate(MARGINS[j]))
        weights = {encode(t): fact(t) for t in tables(dims, dims)}
        require(poly.keys() <= weights.keys(), "coefficient outside the margins")
        tests[j, h] = {m: a * weights[m] for m, a in poly.items() if a}
    return tests, den


def mode(moments, other, complement, level):
    """Q_level in the simultaneous contraction basis of proofs/TWENTYTWO.md."""
    if complement:
        other = D - other
        moments = [sum((-1)**i * comb(5-i, k-i) * moments[i]
                       for i in range(k+1)) for k in range(6)]
    holes = D - 5 - other
    limit = min(5, other)
    require(holes >= 0 and 0 <= level <= limit, "mode degrees")
    weights = {}
    for k in range(limit, level-1, -1):
        rem = sum(comb(j, k) * comb(j+holes+k, k) * w for j, w in weights.items())
        weights[k] = Q(moments[k] - rem, comb(2*k+holes, k))
    return weights[level]


def functional(j, t, inequalities, equations):
    """Contribution of t to G-F, less the comparisons and zero identities."""
    # j=0 has rows y,y,x and j=1 has rows y,y,z.
    def scalar(block):
        return int(j == block and t[0] == t[4] == 5)

    def value(block):
        return int(j == block and t[0] == 5)

    def mixed(block, i, k, merge):
        if j != block or t[3*i] != k:
            return 0
        untouched = 3-i
        if merge:
            ok = t[3*untouched] == 0
        else:
            ok = t[4*untouched] == MARGINS[j][untouched]
        return (-1)**k * int(ok)

    def corner(block, k):
        return int(j == block) * comb(t[0], 5-k)

    def moment(name, k, multiplied):
        if name == "H":
            return mixed(0, 1, k, multiplied)
        if name == "A":
            return mixed(0, 2, k, multiplied)
        require(name == "B", "moment name")
        if multiplied:
            return corner(0, k)
        return mixed(1, 2, k, False)

    def slope(name):
        return sum((-1)**k * (5-k) * moment(name, k, False) for k in range(5))

    def positive(key):
        if key == ["self", 0]:
            return Q(5, G) * slope("H") - moment("A", 4, False)
        if key == ["cent", 0]:
            return Q(5, G) * (slope("B") - Q(11, 4) * value(0)) - Q(1, 4) * moment("A", 4, False)
        kind, name, complement, level = key
        require(kind == "mode" and complement in (0, 1), "mode test")
        data = [moment(name, k, True) - G * moment(name, k, False) for k in range(6)]
        return mode(data, {"H": 5, "A": 13, "B": 4}[name], complement, level)

    def zero(key):
        if key == ["norm", 1]:
            return scalar(1) - scalar(0)
        if key == ["F", 1]:
            return value(1) - value(0)
        if key[:2] == ["m", 1]:
            k, = key[2:]
            require(0 <= k <= 5, "corner degree")
            return corner(1, k) - moment("A", k, True)
        kind, block, name, multiplied, k = key
        require(kind == "same" and block == 1 and 0 <= k <= 5, "matching equation")
        require(name in ("H", "B") and multiplied in (0, 1), "matching moment")
        return mixed(1, 1 if name == "H" else 2, k, multiplied) - moment(name, k, multiplied)

    target = G * scalar(0) - value(0)
    return (target - sum(w * positive(key) for key, w in inequalities)
            - sum(w * zero(key) for key, w in equations))


def check_coupled(path):
    data = json.loads(path.read_text())
    require(set(data) == {"squares", "constraints", "equations"}, "certificate fields")
    positives = [(k, Q(w)) for k, w in data["constraints"]]
    equations = [(k, Q(w)) for k, w in data["equations"]]
    require(all(w > 0 for _, w in positives), "nonpositive inequality weight")
    tests, den = positive_tests(data["squares"])
    for j, dims in enumerate(MARGINS):
        residuals = defaultdict(Q)
        for t in tables(dims, dims):
            rep, sign = canonical(t, 5)
            if not sign:
                continue
            rhs = tests[j, -1].get(encode(t), 0)
            for h in (0, 2):
                rhs += sum(c * tests[j, h].get(m, 0) for m, c in substitute(t, h).items())
            residuals[rep] += sign * (den * functional(j, t, positives, equations) - rhs)
        bad = {t: c for t, c in residuals.items() if c}
        require(not bad, f"block {j} has {len(bad)} nonzero residuals")
        print(f"block {dims}  independent coefficients {len(residuals)}  residuals 0", flush=True)
    print(f"target {G}  squares {len(data['squares'])}  comparisons {len(positives)}"
          f"  identities {len(equations)}", flush=True)


def check_dimension():
    """Enumerate the cases left by all_of_five, including both extreme splits."""
    root = Path(__file__).resolve().parents[1] / "results"
    cases = [(2*b + 1, 2*a + 1, 2*c) for a in range(2, 11)
             for b in range(a, 11) for c in [10-a-b] if c >= 2]
    require(len(cases) == 9 and (13, 5, 4) in cases, "case enumeration")
    for p, q, r in cases:
        name = f"{p}-{q}-{r}.json"
        if (p, q, r) == (13, 5, 4):
            check_coupled(root / "linked" / name)
        else:
            data = json.loads((root / "average" / name).read_text())
            require(isinstance(data, dict) and set(data) == {"average"}, "averaged inequality")
            check_data(p, q, r, data)
    print(f"Verified all {len(cases)} cases for {D} orbitals.", flush=True)


if __name__ == "__main__":
    check_dimension()
