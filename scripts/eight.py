"""Exact tests of the equality example and the obstruction in EIGHT.md."""
from collections import defaultdict
from itertools import combinations
from fractions import Fraction as Q
from check import flatten, sites, yang


def gram(v, k):
    cols = defaultdict(dict)
    for a, b, z in flatten(v, k):
        cols[b][a] = z
    result = defaultdict(int)
    den = sum(z*z for z in v.values())
    for c in cols.values():
        for a, left in c.items():
            for b, right in c.items():
                result[a, b] += Q(left*right, den)
    return result


def dot(a, b):
    return sum(z*b.get(key, 0) for key, z in a.items())


def wedge_sq(x, y):
    w = defaultdict(int)
    for a, u in x.items():
        for b, v in y.items():
            if not set(a).isdisjoint(b):
                continue
            parity = sum(i > j for i in a for j in b)
            w[tuple(sorted(a+b))] += u*v*(-1)**parity
    return Q(sum(z*z for z in w.values()), sum(z*z for z in x.values())*sum(z*z for z in y.values()))


def check(x, y, paired):
    a, b = gram(x, 1), gram(y, 1)
    p, q = gram(x, 2), gram(y, 2)
    f = wedge_sq(x, y)
    assert dot(gram(x, 3), gram(y, 3)) == 0
    assert f == 1-dot(a, b)+dot(p, q)
    assert dot(a, a) == dot(p, p)
    basis = list(combinations(range(12), 2))
    d = {(i, j): q.get((i, j), 0)-Q(3, 2)*p.get((i, j), 0)
         for i in basis for j in basis}
    r = {ij: 4*b.get(ij, 0)-3*a.get(ij, 0) for ij in a.keys() | b.keys()}
    t = sum(d[i, i] for i in basis)
    assert t == Q(11, 2)
    residual = dot(d, d)-(dot(r, r)-2*t*t/11)/10
    assert residual >= 0
    score = dot(q, q)-Q(8, 5)*dot(b, b)+Q(27, 20)*dot(a, a)-Q(3, 5)*dot(a, b)
    assert score-residual == 3*(f-1)-Q(11, 20)
    if paired:
        for (i, j), v in d.items():
            assert v == (Q(1, 10)-Q(2, 5)*(0 in i)+Q(3, 10)*(1 in i) if i == j else 0)
        assert f == yang(6, 4, 3) == Q(9, 5)
        assert residual == 0 and score == Q(37, 20)
    else:
        assert f == 1 and score == Q(121, 20)
    print(f"{'Yang' if paired else 'Disjoint'}: F={f}, score={score}, residual={residual}")


def weighted_check():
    # Coefficients in ascending powers of z, computed independently for
    # the expanded and factored sides of the tangent inequality.
    u, b, v = Q(61, 9), Q(64, 63), Q(4, 7)
    m, n = Q(70, 9), Q(28, 9)
    assert [b, -b, 1-u, 1+u] == [n*v*v, m*v*v-2*n*v, n-2*m*v, m]
    assert Q(14, 9)/Q(3, 2)-1 == Q(1, 27)
    assert 1-u*Q(1, 27) > 0
    c = u-3*b
    assert c == Q(235, 63)
    # (3/2)(1+a)-1 <= (5/9)(1-ca).
    a = (Q(5, 9)-Q(1, 2))/(Q(3, 2)+Q(5, 9)*c)
    h = Q(3, 2)*(1+a)
    factor = Q((12-3)*(12-5), 12*(12-8))
    assert a == Q(63, 4051) and h == Q(6171, 4051)
    assert factor*h == Q(129591, 64816) < 2
    print(f"Weighted bound in d=11: {h}. After projection in d=12: {factor*h} < 2.")


def hole_check():
    trial, previous = Q(19, 10), Q(6171, 4051)
    t, M, L, u = Q(247, 1000), Q(63, 100), Q(385, 1000), Q(1, 6)
    assert 0 < t < trial/previous-1
    assert trial/Q(9, 5)-1 == Q(1, 18)
    assert 0 < M < 1 and (1-M)**2 < 4*M/18
    assert 0 < L < 1 and (1-L)**2 < 4*t*L
    ac = 3*L-M*(12*L-4)
    assert ac == Q(7644, 10000)
    h = u*(1-u)/(u+t)
    dh = t*(1+t)/(u+t)**2-1
    aa = 6*u-12*u*u+(M+t)*(u+t)**2/(t*(1+t))*(12*h+(3-12*u)*dh-4)
    assert aa < Q(1071, 1000)
    rhs = 60+33*4*L+72*Q(1071, 1000)-48*ac
    assert rhs < 80*trial
    print(f"Assuming F >= {trial} gives Tr(A^2) <= {aa} and F <= {rhs/80} < {trial}.")


def second_moment_check():
    # Coefficients of the quartic, from constant through degree four.
    a, s, lam = Q(1, 750), Q(17, 40), Q(64, 25)
    x, y = (1-s)**2, 3-lam
    poly = [(x-y)*a*a, 2*a*(x+y)+(6-lam-2*(1-s))*a*a,
            x-y-2*a*(2*(1-s)+6-lam)-2*a*a, -2*(1-s)+6-lam+8*a, -2]
    k, v = Q(7, 48000), Q(3, 20)
    A, B, C = Q(860957, 450000000), -Q(1094567, 9000000), Q(3001, 1500)
    assert poly == [-k*a, k+A, B, C+2*v, -2]
    assert 4*A*C > B*B and A > 0 and 1-lam/3 <= v
    cap = Q(751, 500)
    assert cap/Q(3, 2)-1 == a
    assert 6*lam-2*s*18+33*s**2 == Q(9633, 1600) < 12*(cap-1)
    print(f"Second-moment estimate in d=11: H < {cap}.")


def square_check():
    trial = Q(37, 20)
    t, u, M, L = Q(23, 100), Q(1, 6), Q(18, 25), Q(2, 5)
    assert 0 < t < trial/Q(751, 500)-1
    assert trial/Q(9, 5)-1 == Q(1, 36)
    assert 0 < M < 1 and (1-M)**2 < 4*M/36
    assert 0 < L < 1 and (1-L)**2 < 4*t*L
    a = Q(17, 10)
    A, B = Q(3, 5)*a*a, Q(4, 5)*a
    assert (A, B) == (Q(867, 500), Q(34, 25))
    d0, d1, d2 = Q(1547, 5750), Q(6211477, 6365250), -Q(67318453, 50922000)
    assert d2+B*M < 0
    assert [d0*t, d0+t*d1+d2, d1-A*t+B-d2, -A-B] == [
        (A+B)*x for x in [M*u*u, -2*M*u-u*u, M+2*u, -1]]
    total = 12*d0+3*d1+4*d2
    assert total == Q(2210221, 2546100)
    rhs = (Q(11, 10)-trial/2)*4*L+total+(6-3*a)**2/55
    margin = (2*a-2)*(trial-1)-rhs
    assert margin == Q(3807809, 140035500) > 0
    print(f"Four-form estimate: F >= {trial} gives a contradiction of {margin}.")


if __name__ == "__main__":
    check({(0,)+sites(c): 1 for c in combinations(range(1, 6), 1)},
          {(1,)+sites(c): 1 for c in combinations(range(1, 6), 2)}, True)
    check({(0, 1, 2): 1}, {(3, 4, 5, 6, 7): 1}, False)
    weighted_check()
    hole_check()
    second_moment_check()
    square_check()
