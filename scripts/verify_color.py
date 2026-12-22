"""Check rational three-color identities. Requires Python 3.9+, standard library only.

Run without arguments for all supplied instances, or give one or more paths
to results/color/P-Q-R.json or results/average/P-Q-R.json. No optimization or Schur decomposition is used.
See COLOR.md for the meaning of each test and its sign.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, lcm, prod
from pathlib import Path
import json
import sys

# The hypotheses of B26.Color.SevenAverages in B26/OrbitalDegree.lean.
THROUGH_EIGHTEEN = {'5-5-4', '5-5-6', '7-5-4', '5-5-8', '7-5-6', '7-7-4', '9-5-4'}
THROUGH_TWENTY = THROUGH_EIGHTEEN | {'5-5-10', '7-5-8', '7-7-6', '9-5-6', '9-7-4', '11-5-4'}

I = range(3)
OFF = tuple(k for k in range(9) if k % 4)
BASE = 256
X = tuple(BASE**k if k in OFF else 0 for k in range(9))
ONE = {0: 1}


def require(cond, message):
    if not cond:
        raise ValueError(message)


def tables(rows, cols):
    """All nonnegative 3-by-3 integer tables with specified margins."""
    for a in range(max(0, rows[0] - cols[1] - cols[2]), min(rows[0], cols[0]) + 1):
        for b in range(min(rows[0] - a, cols[1]) + 1):
            c = rows[0] - a - b
            if c > cols[2]:
                continue
            for d in range(min(rows[1], cols[0] - a) + 1):
                for e in range(min(rows[1] - d, cols[1] - b) + 1):
                    f = rows[1] - d - e
                    if c + f <= cols[2]:
                        yield (a, b, c, d, e, f, cols[0]-a-d, cols[1]-b-e, cols[2]-c-f)


def encode(table):
    # We evaluate on diagonal entries one. The margins recover the diagonal.
    return sum(i*j for i, j in zip(X, table))


@lru_cache(4000)
def fact(t):
    return prod(map(factorial, t))


def add(result, source, scale=1):
    if scale:
        for m, a in source.items():
            result[m] = result.get(m, 0) + scale*a
    return result


def mul(a, b):
    if len(a) == 1:
        m, v = next(iter(a.items()))
        return {m+n: v*w for n, w in b.items()}
    if len(b) == 1:
        return mul(b, a)
    r = {}
    for m, v in a.items():
        for n, w in b.items():
            r[m+n] = r.get(m+n, 0) + v*w
    return {m: v for m, v in r.items() if v}


def cofactor(i, j):
    a, b = [k for k in I if k != i]
    c, d = [k for k in I if k != j]
    e = (-1)**(i+j)
    return {X[3*a+c]+X[3*b+d]: e, X[3*a+d]+X[3*b+c]: -e}


M = [{t: 1} for t in X]
COF = [cofactor(i, j) for i, j in product(I, repeat=2)]
DET = {}
for j0 in I:
    add(DET, mul(M[j0], COF[j0]))


@lru_cache(None)
def power(which, cell, n):
    if n == 0:
        return ONE
    return mul(power(which, cell, n-1), (M, COF, [DET])[which][cell])


@lru_cache(600)
def symmetric(rows, cols):
    """A table with the given margins is determined by its off-diagonal entries."""
    num = fact(rows)*fact(cols)
    return {encode(tab): num//fact(tab) for tab in tables(rows, cols)}


@lru_cache(1400)
def cofactor_symmetric(rows, cols):
    """Matrix coefficients on symmetric tensors of the cofactor matrix."""
    result = {}
    num = fact(rows)*fact(cols)
    for tab in tables(rows, cols):
        z = ONE
        for k, n in enumerate(tab):
            if n:
                z = mul(z, power(1, k, n))
        add(result, z, num//fact(tab))
    return {k: v for k, v in result.items() if v}


def tensor_terms(size, vector, limits):
    u, v, h = size
    require(all(isinstance(t, int) and t >= 0 for t in size), 'tensor degree')
    terms = []
    for row in vector:
        a, b, w = tuple(row[:3]), tuple(row[3:6]), row[6]
        require(len(row) == 7 and all(type(t) is int for t in row), 'tensor vector')
        require(min(a+b) >= 0 and sum(a) == u and sum(b) == v, 'tensor exponents')
        require(tuple(a[i]+v-b[i]+h for i in I) == limits, 'wrong color weights')
        terms.append((a, b, w))
    return terms


def tensor_squares(terms):
    """Combine equal pairs of words before expanding their polynomials."""
    den = lcm(*(v.denominator for v, _ in terms))
    weights = defaultdict(int)
    for scale, vector in terms:
        integer = scale.numerator * (den // scale.denominator)
        for a, b, w in vector:
            for c, d, t in vector:
                weights[a, b, c, d] += integer*(w*t)
    result = {}
    for (a, b, c, d), scale in weights.items():
        if scale:
            add(result, mul(symmetric(a, c), cofactor_symmetric(b, d)), scale)
    return result, den


@lru_cache(2500)
def substitute(tab, h):
    """Off-diagonal polynomial obtained by complementing color h."""
    out = ONE
    for cell, n in enumerate(tab):
        if not n:
            continue
        i, j = divmod(cell, 3)
        if i == h or j == h:
            out = mul(out, {n*X[cell]: (-1)**n if i == h and j != h else 1})
        else:
            cross = X[3*i+h]+X[3*h+j]
            out = mul(out, {(n-k)*X[cell]+k*cross: (-1)**k*comb(n, k)
                            for k in range(n+1)})
    return out


def spin(p, j):
    # det(M_12)^(p-j) times the middle diagonal entry on Sym^(2j).
    # The Fischer weights give a positive test of the normalization.
    def coeff(k):
        return sum((-1)**(k-i)*comb(p-j, k-i)*comb(j, i)**2
                   for i in range(max(0, k-(p-j)), min(j, k)+1))
    a = [coeff(k)*fact((k, p-k))**2 for k in range(p+1)]
    den = sum(coeff(k)*w for k, w in enumerate(a))
    require(den > 0, 'spin normalization')
    return [Fraction(w, den) for w in a]


@lru_cache(1600)
def canonical(tab, parity):
    # P is Hermitian. We test a real linear combination of its coefficients.
    # Swapping either the first two rows or the first two columns has sign (-1)^p.
    variants = {}
    for r, c, tr in product(range(2), repeat=3):
        ix = (1, 0, 2) if r else (0, 1, 2)
        iy = (1, 0, 2) if c else (0, 1, 2)
        key = tuple(tab[3*ix[j]+iy[i] if tr else 3*ix[i]+iy[j]] for i,j in product(I, repeat=2))
        sign = (-1)**(parity*(r+c))
        if variants.setdefault(key, sign) != sign:
            return (), 0
    rep = min(variants)
    return rep, variants[rep]


def check(path):
    p, q, r = map(int, path.stem.split('-'))
    data = json.loads(path.read_text())
    require(isinstance(data, dict) or path.parent.name != 'average', 'expected an averaged certificate')
    check_data(p, q, r, data)


def check_data(p, q, r, data_file, *, verbose=True):
    """Check a single evaluated identity on all the independent monomials."""
    d = p+q+r
    require(p >= q > 0 and p % 2 == q % 2 == 1 and r >= 0 and r % 2 == 0, 'problem parameters')
    # No exponent can wrap to a different cell. Substitution can at most double the degree.
    require(max(2*(2*p+q), 2*p+d-q, d+q) < BASE, 'increase BASE for this input')
    a, b, c = p//2, q//2, r//2
    Y = Fraction(fact((a+b, a+c, b+c)), fact((a,b,c,a+b+c)))
    orig = p, p, q
    weights = {-1: orig, 2: (p,p,d-q), 0: (d-p,p,q)}
    positive = {h: {} for h in weights}
    groups = defaultdict(list)
    angles = []
    square = Fraction(0)
    degree_terms = []
    averaged = isinstance(data_file, dict)
    if averaged:
        require(data_file.keys() == {'average'}, 'unknown identity')
        entries = data_file['average']
        alpha0 = [Fraction((-1)**k, comb(p, k)) for k in range(p+1)]
    else:
        entries = data_file
    require(isinstance(entries, list) and entries, 'missing tests')
    for coeff, kind, *data in entries:
        w = Fraction(coeff)
        if kind == 'degree':
            # For an orbital product P, [t^k] P(M + t J) vanishes when k>d.
            # J has every entry one. Each minor has degree at most one.
            # The monomial M^u in this coefficient has k = 2*p+q-sum(u).
            require(averaged, 'degree terms require the averaged certificate format')
            u, = data
            require(len(u) == 9 and all(type(i) is int and i >= 0 for i in u),
                    'invalid exponent table for orbital degree')
            require(2*p+q-sum(u) > d, 'coefficient is within the orbital degree limit')
            degree_terms.append((w, u))
            continue
        require(w > 0, 'nonpositive certificate weight')
        if kind == 'max':
            require(not averaged, 'averaged bound cannot use a maximizing equation')
            j, = data
            if j == p//2+1:
                square += w
            else:
                require(0 <= j <= p//2, 'spin index')
                angles.append([w*t for t in spin(p, 2*j)])
        else:
            require(kind in weights, 'color scheme')
            size, vector = data
            terms = tensor_terms(size, vector, weights[kind])
            groups[kind, tuple(size)].append((w, terms))
    dd = lcm(*(w.denominator for group in groups.values() for w, _ in group))
    for (kind, (_, _, h)), group in groups.items():
        z, den = tensor_squares(group)
        add(positive[kind], mul(z, power(2, 0, h)), dd // den)
    # Convert polynomial coefficients into coefficients of Fischer linear functionals.
    fisher = {}
    for h, limits in weights.items():
        fm = {encode(t): fact(t) for t in tables(limits, limits)}
        require(positive[h].keys() <= fm.keys(), 'unexpected monomial')
        fisher[h] = {m: w*fm[m] for m,w in positive[h].items() if w}
    residuals = defaultdict(Fraction)
    for t in tables(orig, orig):
        key, sign = canonical(t, p)
        if not sign:
            continue
        mass = int(not any(t[k] for k in OFF))
        # J23 merges the last two entries. J13 J23 is all ones except entry 10.
        value = int(t[1] == t[2] == t[3] == t[6] == 0)
        value2 = int(t[3] == 0)
        diff = Y*mass - value - square*(value2 - 2*Y*value + Y*Y*mass)
        if averaged:
            # probe has entries 01 = 1, 10 = -z. After a merge the only
            # zero entry is 20. The z exponent is always the entry 10.
            g = alpha0[t[3]] if t[2] == t[5] == t[6] == t[7] == 0 else 0
            h = alpha0[t[3]] if t[6] == 0 else 0
            diff = Y*g - h
            for w, u in degree_terms:
                diff -= w * prod(comb(i, j) for i, j in zip(t, u))
        for alpha in angles:
            g = alpha[t[1]] if t[2] == t[5] == t[6] == t[7] == 0 else 0
            h = alpha[t[1]+t[2]] if t[6] == 0 else 0
            diff -= h - Y*g
        # The same positive denominator dd works for every monomial.
        value = fisher[-1].get(encode(t), 0)
        for h in (0, 2):
            value += sum(w*fisher[h].get(k, 0) for k,w in substitute(t, h).items())
        residuals[key] += sign*(dd*diff - value)
    bad = {k:v for k,v in residuals.items() if v}
    require(not bad, f'{len(bad)} nonzero coefficients, first {next(iter(bad.items()), None)}')
    claim = 'average' if averaged else 'max'
    detail = f'  degree zeros {len(degree_terms)}' if degree_terms else ''
    if verbose:
        print(f'{claim} {p},{q},{r}  target {Y}  terms {len(entries)}{detail}  residuals 0', flush=True)
    symmetric.cache_clear()


if __name__ == '__main__':
    root = Path(__file__).resolve().parents[1] / 'results'
    paths = list(map(Path, sys.argv[1:]))
    if not paths:
        for folder in ('color', 'average'):
            files = sorted((root / folder).glob('*.json'))
            require(files, f'missing {folder} certificates')
            if folder == 'average':
                missing = THROUGH_TWENTY - {f.stem for f in files}
                require(not missing, f'missing averaged certificates {sorted(missing)}')
            paths.extend(files)
    for filename in paths:
        check(filename)
