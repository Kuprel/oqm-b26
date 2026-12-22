"""Explore a sufficient inequality for the odd-dimensional auxiliary problem.

A positive value would rule out this route. It would not by itself refute B26.
"""
from math import sqrt
import numpy as np
from search import basis, mul


def trial(d, seed, steps=500):
    triples = {v: i for i, v in enumerate(basis(d, 3))}
    pairs = basis(d, 2)
    idx = np.array([[triples.get(tuple(sorted((i,)+t)), 0) for t in pairs]
                    for i in range(d)])
    signs = np.array([[(-1)**sum(j < i for j in t) if i not in t else 0
                       for t in pairs] for i in range(d)])

    def adj(v):
        w = (v*signs).ravel()
        return (np.bincount(idx.ravel(), w.real)
                + 1j*np.bincount(idx.ravel(), w.imag))

    def star(x):
        return x.conj().T

    def hs(x):
        return np.vdot(x, x).real

    def score(z):
        x, y = [signs*v[idx] for v in z.T]
        a, b, t = x@star(x), y@star(y), x@star(y)
        k = (d-3)/4
        grad = np.stack((adj(t@y-k*b@x), adj(star(t)@x-k*a@y)), axis=1)
        f = 1+hs(t)-np.vdot(a, b).real
        value = hs(t)-k*np.vdot(a, b).real
        return value, f, grad

    rng = np.random.default_rng(seed)
    wedge = mul(d, 3, 3)[0]
    locked = np.zeros((len(triples), 2), dtype=complex)
    for i in range(2, d-1, 2):
        for j in (0, 1):
            locked[triples[j, i, i+1], j] = 1/sqrt((d-3)//2)
    value, f, _ = score(locked)
    assert abs(value) < 1e-12 and abs(f-(2-4/(d-3))) < 1e-12

    best = -np.inf
    for r in range(24):
        z = rng.normal(size=locked.shape)+(r%2)*1j*rng.normal(size=locked.shape)
        if r >= 16:
            z = locked+z*(.01 if r < 20 else .0001)
        z = np.linalg.qr(z)[0]
        for it in range(steps):
            value, f, g = score(z)
            if it in (0, steps-1):
                assert abs(hs(wedge(*z.T))-f) < 1e-10
            best = max(best, value)
            if value > 1e-7:
                raise RuntimeError((d, r, it, value, f))
            g -= z@(star(z)@g)
            z = np.linalg.qr(z+.09*g)[0]
    print(f"d={d}, 24 starts, largest sampled excess {best:.4g}, locked F={2-4/(d-3):.10g}")


if __name__ == "__main__":
    for dimension in (9, 11, 13):
        trial(dimension, 1200+dimension)
