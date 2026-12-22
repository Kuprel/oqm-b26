"""Check contraction weights in the paired example by exact arithmetic.

This tests identities on the proposed optimizers. It does not optimize over
states or prove the inequalities in the unrestricted problem.
"""

from fractions import Fraction
from math import comb, factorial, prod
from itertools import product


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def contraction(a, b, s, k):
    """Trace of the product of the k-body marginals.

    A row and column share a set of single occupations. Besides these
    singles they have i fully occupied pairs each, of which j coincide.
    """
    total = 0
    for i in range(k // 2 + 1):
        singles = k - 2 * i
        for j in range(i + 1):
            left = s - singles - 2 * i + j
            count = (choose(s, singles) * 2**singles * choose(s - singles, i)
                     * choose(i, j) * choose(s - singles - i, i - j))
            total += (count * choose(left, a - singles - i)
                      * choose(left, b - singles - i))
    return Fraction(total, comb(s, a) * comb(s, b))


def check(a, b, c):
    p = 2 * a + 1
    s = a + b + c
    expected = Fraction(comb(a + b, a) * comb(a + c, a), comb(s, a))
    moments = [contraction(a, b, s, k) for k in range(p + 1)]
    assert sum((-1)**i * x for i, x in enumerate(moments)) == expected
    weights = moments.copy()
    for k in range(p, -1, -1):
        weights[k] -= sum(comb(j, k) * comb(2*c + j + k, k) * weights[j]
                          for j in range(k + 1, p + 1))
        weights[k] /= comb(2*c + 2*k, k)
    assert sum(weights) == 1 and min(weights) == 0
    assert not any(weights[1::2])
    assert sum((-1)**j * comb(2*c + j, j) * w
               for j, w in enumerate(weights)) == expected
    for k in range(1, a + 1):
        num = ((a-k+1)*(b-k+1)*(2*k-1)*(2*c+2*k-1)*(2*c+4*k+1))
        den = (k*(c+k)*(2*a+2*c+2*k+1)*(2*b+2*c+2*k+1)*(2*c+4*k-3))
        assert weights[2*k] * den == weights[2*k-2] * num, (a, b, c, k)

    # Interpolate on the even nodes, then check the same polynomial at
    # the odd nodes. Values on odd nodes enter F with the opposite sign.
    def newton(j, k):
        return prod((j - 2*i)*(j + 2*c + 2*i + 1) for i in range(k))

    for j in range(p + 1):
        val = sum(Fraction(comb(c, k) * newton(j, k), factorial(2*k))
                  for k in range(c+1 if j % 2 else min(c, j//2) + 1))
        assert val == comb(2*c + j, j), (a, b, c, j)
    for k in range(a+2):
        value = sum(newton(j, k) * w for j, w in enumerate(weights))
        ref = (Fraction(factorial(2*k) * comb(a, k) * comb(b, k), comb(s, k))
               if k <= a else 0)
        assert value == ref, (a, b, c, k, value, ref)

    # Alternating contractions and orthogonal projections.
    # The terms in each column are calculated from the weights, then
    # compared to a separate closed formula for the paired states.
    carry = [Fraction(1)] * (p+1)
    partial = [Fraction()] * (p+1)
    bound = Fraction()
    for k in range(a+1):
        mult = comb(c+k, k)**2 - choose(c+k-1, k-1)**2
        size = sum(w * r for w, r in zip(weights, carry))
        ref = Fraction(comb(a, k) * comb(b, k),
                       comb(a+c+k, k) * comb(b+c+k, k))
        assert size == ref, (a, b, c, k, size, ref)
        projected = sum(w * factor * (j-2*k) * (j+2*c+2*k+1)
                        for j, (w, factor) in enumerate(zip(weights, carry))
                        if j >= 2*k+2)
        assert s * projected == 2 * (a-k) * (b-k) * size
        bound += mult * size
        for j in range(2*k, p+1):
            partial[j] += mult * carry[j]
            if j == 2*k:
                assert partial[j] == comb(2*c+j, j)
            if j < 2*k+2:
                carry[j] = Fraction()
            else:
                carry[j] *= Fraction((j-2*k)*(j+2*c+2*k+1),
                                     (j-2*k-1)*(j+2*c+2*k+2))
    assert bound == expected


if __name__ == "__main__":
    tests = [(a, b, c) for a, b, c in product(range(9), range(14), range(11)) if a <= b]
    tests.extend([(9, 20, 43), (10, 600, 2), (11, 11, 123), (16, 24, 32), (24, 24, 24)])
    for triple in tests:
        check(*triple)
    print(f"Paired-state moment, ratio, interpolation and projection identities passed for {len(tests)} triples.")
