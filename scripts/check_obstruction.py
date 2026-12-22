"""Exact obstructions to using the three polynomials alone at two triples.

The input has three positive decompositions. This checks their changes of
variables, symmetries, moments and all stationarity identities coefficient
by coefficient. The polynomials need not be realizable by exterior states.
"""
from collections import defaultdict
from fractions import Fraction as Q
from math import factorial
import json
from pathlib import Path
from verify_color import (add, mul, encode, tables, power, tensor_terms,
                          tensor_squares, require, substitute, BASE)


def nonzero(P):
    return {m: v for m, v in P.items() if v}


def yang(a, b, c):
    return Q(factorial(a+b)*factorial(b+c)*factorial(c+a),
             factorial(a)*factorial(b)*factorial(c)*factorial(a+b+c))


def check(path, triple, F, purity, overlaps):
    p, q, r = triple
    print('degrees', p, q, r, flush=True)
    W = {-1: (p,p,q), 2: (p,p,p+r), 0: (q+r,p,q)}
    require(BASE > 2*max(map(sum, W.values())), 'encoding base')
    groups = defaultdict(list)
    for weight, pivot, size, vector in json.loads(path.read_text())['tests']:
        require(Q(weight) > 0, 'positive weights')
        # Each defining, cofactor or determinant factor is affine in the
        # variable added to every matrix entry.
        require(sum(size) <= p+q+r, 'orbital degree')
        terms = tensor_terms(size, vector, W[pivot])
        groups[pivot, tuple(size)].append((Q(weight), terms))
    polys = {i: {} for i in W}
    for (i, (_, _, h)), group in groups.items():
        z, den = tensor_squares(group)
        add(polys[i], mul(z, power(2, 0, h)), Q(1, den))
    for i, w in W.items():
        require(nonzero(polys[i]).keys() <= {encode(t) for t in tables(w, w)}, 'margins')
        require(polys[i].get(0) == 1, 'normalization')
        if i >= 0:
            crossed = {}
            for t in tables(W[-1], W[-1]):
                a = polys[-1].get(encode(t), 0)
                if a:
                    add(crossed, substitute(t, i), a)
            require(nonzero(crossed) == nonzero(polys[i]), f'crossing {i}')
        for t in tables(w, w):
            a = polys[i].get(encode(t), 0)
            transpose = tuple(t[3*j+k] for k in range(3) for j in range(3))
            require(polys[i].get(encode(transpose), 0) == a, 'Hermitian')
            if i != 0:
                swap = tuple(t[3*k+j] for k in range(3) for j in (1,0,2))
                require(polys[i].get(encode(swap), 0) == -a, 'exchange')
    # For either ordering, multiplication on the right by the merge
    # replaces columns 1 and 2 by their sum. The 2-by-2 coefficients
    # are then indexed by just one entry, determined by the margins.
    P = {t: polys[-1].get(encode(t), 0) for t in tables(W[-1], W[-1])}
    require(sum(a for t, a in P.items() if t[3] == 0) == F**2, 'square')
    for j, ell in ((1, 2), (2, 1)):
        left = [Q(0)]*(p+1)
        right = left.copy()
        for t, a in P.items():
            k = t[3*j]
            if t[3*ell] == 0:
                left[k] += (-1)**k*a
                if t[4*ell] == W[-1][ell]:
                    right[k] += (-1)**k*a
        require(left == [F*a for a in right], f'mixing {j}')
        require(left[0] == F and min(right) >= 0, 'value and moments')
        if j == 1:
            require(right[1] == purity, 'purity')
        else:
            require(right == overlaps+[0]*(p-q), 'overlap')
        print('moments', j, *map(str, right))
    target = yang(p//2, q//2, r//2)
    require(F > target, 'strict gap')
    print('all three positive polynomials verified, F =', F, 'exceeds', target, 'by', F-target, flush=True)


def check_five():
    # The derivative identity and comparison of cuts are explained in
    # OBSTRUCTION.md. Check their numerical constants exactly.
    moments = [1, Q(52,21), Q(2834,399), Q(2860,399), Q(715,133), 0]
    purity, F = Q(169,21), Q(510,133)
    check(Path(__file__).resolve().parents[1] / 'results' / 'obstruction-13-5-4.json',
          (13,5,4), F, purity, moments)
    slope = sum((-1)**i*(5-i)*a for i,a in enumerate(moments))
    require(slope == Q(990,133), 'slope')
    t = Q(4,17)
    # V is the purity of the degree-five input. The squared distance
    # gives a lower bound on V and the derivative gives an upper bound.
    v_min = 2*5 + 2*17 - 22 - Q(17,13)**2*purity - 2*Q(17,13)*moments[1]
    v_max = (slope/F - 2*t*5 + t*t*18 - t*t*purity +
             2*t*(1-t)*moments[1]) / (1-t)**2
    require(v_min == v_max == Q(37,21), 'purity forced')
    sel = moments[4]*yang(6,2,2)/yang(4,2,4)
    upper = yang(2,2,7)
    require(sel == Q(1144,285) and upper == Q(216,55) and sel > upper,
            'incompatible self-energy bounds')
    print('purity forced to', v_min, 'and self-energy would need to be at least', sel,
          'and at most', upper)


if __name__ == '__main__':
    check(Path(__file__).resolve().parents[1] / 'results' / 'obstruction.json',
          (9,3,4), Q(11,5), Q(27,5), [1,Q(6,5),Q(12,5),0])
    check_five()
