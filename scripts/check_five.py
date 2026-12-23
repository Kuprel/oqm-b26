"""Verify the odd-degree polynomial certificates with exact arithmetic.

Standard library only. See proofs/FIVE.md for the polynomial degree argument. The
input file stores coefficients in ascending order in t = c - first.
"""
from fractions import Fraction
from math import comb, factorial, lcm, prod
from pathlib import Path
import json
import sys

from verify_color import check, check_data, require, tensor_terms

ROOT = Path(__file__).resolve().parents[1] / 'results'


def polynomial(p, *, positive=False, nonnegative=False):
    require(isinstance(p, list) and p and p[-1] != 0, 'empty or untrimmed polynomial')
    require(all(type(x) is int for x in p), 'non-integral coefficient')
    if positive or nonnegative:
        require(min(p) >= 0, 'negative coefficient in a weight')
    if positive:
        require(p[0] > 0, 'zero constant term in a denominator')
    return len(p) - 1


def evaluate(p, t):
    z = 0
    for a in reversed(p):
        z = t * z + a
    return z


def divides(a, b):
    """Verify a divides b over the integers by polynomial long division."""
    r = list(b)
    require(len(r) >= len(a), 'degree of divisor')
    for i in range(len(r) - len(a), -1, -1):
        q, rem = divmod(r[i + len(a) - 1], a[-1])
        require(not rem, 'nonintegral polynomial quotient')
        for j, x in enumerate(a):
            r[i + j] -= q * x
    require(not any(r), 'polynomial remainder')


def degree_bound(data, p, q=5):
    fields = {'p', 'first', 'target', 'lcm', 'terms'}
    require(data.keys() in (fields, fields | {'q'}), 'fields')
    require(p >= q >= 5 and p % 2 == q % 2 == 1, 'odd degrees')
    require(data['p'] == p and data.get('q', 5) == q and data['first'] == (p+1)//2, 'degrees')
    common = polynomial(data['lcm'], positive=True)
    # Multiply the averaged difference by L times the denominator of Y,
    # then by the
    # target polynomial and the common denominator of the test weights.
    bound = q // 2 + common + polynomial(data['target'], positive=True)
    for h, size, vec, wt, divisor in data['terms']:
        require(type(h) is int and h in (-1, 0, 2), 'complemented color')
        require(len(size) == 3 and all(type(u) is int and u >= 0 for u in size), 'slots')
        orig = (p, p, q)
        rest = sum(orig) - orig[h] if h >= 0 else 0
        limits = tuple(rest+1 if i == h else a for i, a in enumerate(orig))
        degree = common + polynomial(wt, nonnegative=True) - polynomial(divisor, positive=True)
        divides(divisor, data['lcm'])
        require(vec and all(len(row) == 7 for row in vec), 'vector length')
        # Validate all exponents, even for entries that vanish at a sample.
        tensor_terms(size, [row[:6] + [1] for row in vec], limits)
        degree += 2 * max(polynomial(row[6]) for row in vec)
        if h >= 0:
            # The large diagonal exponent grows by 2t. After removal of
            # (2t+1)! the symmetric tensor and Fischer factorials have degrees
            # at most size[0]-1 and rest, respectively.
            require(size[0] >= 1 and all(row[h] >= 1 for row in vec), 'large slot')
            degree += size[0] - 1 + rest
        bound = max(bound, degree)
    return bound


def specialize(data, t):
    c = t + data['first']
    p = data['p']
    a, b = data.get('q', 5) // 2, p // 2
    multiplier = lcm(*(comb(p, k) for k in range(p+1)))
    normalization = multiplier * prod(c+b+i for i in range(1, a+1)) * evaluate(data['target'], t)
    tests = []
    for h, size, vec, wt, divisor in data['terms']:
        w = Fraction(evaluate(wt, t), normalization * evaluate(divisor, t))
        if not w:
            continue
        sz = list(size)
        if h >= 0:
            sz[0] += 2*t
            w /= factorial(2*t + 1)**2
        vector = []
        for row in vec:
            coeff = evaluate(row[6], t)
            if coeff:
                v = row[:6] + [coeff]
                if h >= 0:
                    v[h] += 2*t
                vector.append(v)
        tests.append([w, h, sz, vector])
    return {'average': tests}


def verify_family(p, filename, q=5):
    if hasattr(sys, 'set_int_max_str_digits'):
        # The integer lists in these local certificates can be large.
        sys.set_int_max_str_digits(max(50000, sys.get_int_max_str_digits()))
    for c in range(2, (p+1)//2):
        check(ROOT / 'average' / f'{p}-{q}-{2*c}.json')
    family = json.loads((ROOT / filename).read_text())
    degree = degree_bound(family, p, q)
    print(f'Polynomial tests {len(family["terms"])}, degree at most {degree}.', flush=True)
    for t in range(degree + 1):
        check_data(p, q, p + 1 + 2*t, specialize(family, t), verbose=False)
        if (t + 1) % 10 == 0:
            print(f'Checked {t+1} distinct integer arguments.', flush=True)
    print(f'All residuals vanish at {degree + 1} arguments.')
    print(f'Averaged inequality verified for ({p},{q},2c), all integers c >= 2.', flush=True)


if __name__ == '__main__':
    verify_family(5, 'five-family.json')
    verify_family(7, 'seven-five-family.json')
