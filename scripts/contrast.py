"""Exact certificate checker for the occupation bounds in SIX.md.

Running without arguments needs only the Python standard library. The optional
--generate step uses SciPy to search for weights. The verifier constructs all
tangents and checks every bin pair again using exact rational arithmetic.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json
import sys
from six import target, odd_step

SCALE = 10**8
PATH = Path(__file__).resolve().parents[1] / "results" / "contrast.json"
CASES = [(10, 1525, 48), (11, 1582, 48), (12, 1643, 48)]


def root_floor(z):
    assert z >= 0
    return Q(isqrt((z.numerator*SCALE**2)//z.denominator), SCALE)


def round_up(z):
    return -((-z*SCALE)//1)


def setup(d, U, V, n):
    a, t = U/target(d)-1, U/V-1
    assert 0 < a < 1 and t > 0
    lo, hi = 2*(root_floor(t*t+t)-t), 1-a
    assert 0 < lo < Q(6, d) < hi < 1
    grid = [lo+(hi-lo)*i/n for i in range(n+1)]
    guards = []
    for x in [lo+Q(v, 1000) for v in (5, 25, 50, 100, 220)] + [hi]:
        y = root_floor(x*x-4*t*(1-x))
        assert lo < x <= hi and y > 0
        # The numerator is nonnegative throughout the enlarged interval.
        assert (x+2*t)*lo+2*t*(x-2) >= 0
        guards.append(((x+2*t)/y, 2*t*(x-2)/y))
    for x in [hi-Q(v, 100) for v in (0, 1, 2, 5, 10, 16)] + [
            1+a-root_floor(2*a*(1+a))]:
        assert lo <= x <= hi
        b = 2*a/(1-x+a)**2
        guards.append((1-b*(1+a), b*x*x))
    # Add 1/SCALE for strict positivity, then store upward-rounded integers.
    bounds = []
    for left, right in zip(grid, grid[1:]):
        row = []
        for slope, intercept in guards:
            ends = [slope*z+intercept for z in (left, right)]
            assert min(ends) >= 0
            row.append(round_up(max(ends))+1)
        bounds.append(row)
    return grid, bounds, Q(2*(d+6), d-6)*(U-1), Q(2*(d-2), d-6)*(U-1)


def generate(d, grid, bounds, pmin):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    n, k = len(bounds), len(bounds[0])
    shape = (n*(n+1)//2+2*n, n*k+3)
    mat, rhs = lil_matrix(shape), np.zeros(shape[0])
    values = np.array(bounds, dtype=float)/SCALE
    row = 0
    for i in range(n):
        for j in range(i, n):
            v = -1/(values[i]*values[j])
            mat[row, k*i:k*(i+1)] = v if i != j else 2*v
            if i != j:
                mat[row, k*j:k*(j+1)] = v
            rhs[row] = -2
            row += 1
        for z in grid[i:i+2]:
            mat[row, k*i:k*(i+1)] = 1
            mat[row, -3:] = [-1, -float(z), -float(z*z)]
            row += 1
    obj = np.zeros(shape[1])
    obj[-3:] = [d, 6, float(pmin)]
    sol = linprog(obj, A_ub=mat.tocsr(), b_ub=rhs,
                  bounds=[(0, None)]*(n*k)+[(None, None)]*2+[(None, 0)],
                  method="highs", options={"threads": 1})
    if not sol.success:
        raise RuntimeError(sol.message)
    weights = np.maximum(0, np.ceil(SCALE*sol.x[:-3])).astype(int).reshape(n, k)+5
    return dict(weights=weights.tolist(), c1=round(SCALE*sol.x[-2]),
                c2=min(0, round(SCALE*sol.x[-1])))


def verify(d, grid, bounds, pmin, xmin, cert):
    w = cert["weights"]
    n, k = len(bounds), len(bounds[0])
    assert len(w) == n and all(len(row) == k for row in w)
    assert all(type(v) is int and v >= 0 for row in w for v in row)
    assert type(cert["c1"]) is int and type(cert["c2"]) is int
    c1, c2 = Q(cert["c1"], SCALE), Q(cert["c2"], SCALE)
    assert c2 <= 0
    for i in range(n):
        for j in range(i, n):
            lhs = sum(Q((w[i][s]+w[j][s])*SCALE, bounds[i][s]*bounds[j][s])
                      for s in range(k))
            assert lhs >= 2, (d, i, j, lhs)
    c0 = max(Q(sum(row), SCALE)-c1*z-c2*z*z
             for i, row in enumerate(w) for z in grid[i:i+2])
    xmax = d*c0+6*c1+pmin*c2
    rounded = Q(round_up(xmax), SCALE)
    assert xmax <= rounded < xmin, (d, float(rounded), float(xmin))
    print(f"d={d}, {n*(n+1)//2} bin pairs checked. "
          f"X <= {rounded} < {xmin} <= X would be required.")


def check(search):
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    certs = {} if search else json.loads(PATH.read_text())
    V = Q(1406, 1000)
    assert odd_step(9, V, Q(486, 1000)) < V
    for d, trial, n in CASES:
        U = Q(trial, 1000)
        grid, bounds, pmin, xmin = setup(d, U, V, n)
        if search:
            certs[str(d)] = generate(d, grid, bounds, pmin)
        verify(d, grid, bounds, pmin, xmin, certs[str(d)])
        print(f"F_{d} < {U}")
        V = U
    print(f"For d=12 the probability interval is [{target(12)/20}, {V/20}).")
    if search:
        PATH.write_text(json.dumps(certs, separators=(",", ":"))+"\n")


if __name__ == "__main__":
    check("--generate" in sys.argv)
