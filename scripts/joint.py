"""Check the three-slot construction against explicit Slater arrays.

These numerical regression tests verify sign and normalization conventions.
They play no role in the universal bound in SIX.md.
"""
from itertools import permutations
import numpy as np
from search import basis, mul


def norm2(a):
    return np.vdot(a, a).real


def tensor(x, d):
    t = np.zeros((d, d, d), complex)
    for triple, val in zip(basis(d, 3), x):
        for i, j, k in permutations(triple):
            t[i, j, k] = val*(-1)**((i > j)+(i > k)+(j > k))
    return t / np.sqrt(6)


def density(x):
    t = x.reshape(len(x), -1)
    return 3*t@t.conj().T


def check(d, u, v, prod, locked=False):
    def agree(a, b):
        assert np.max(np.abs(a-b)) < 1e-10, (a, b)
    agree(np.vdot(u, v), 0)
    agree(norm2(u), 1)
    agree(norm2(v), 1)
    F = norm2(prod(u, v))
    r = np.sqrt(2)
    U, V = tensor(u, d), tensor(v, d)
    M = density(U)+density(V)
    # For random pairs the occupation constraint is tested separately.
    bases = [(U, V), ((U+V)/r, (U-V)/r), ((U-1j*V)/r, (U+1j*V)/r)]
    ev, rot = [], []
    for a, b in bases:
        A, B = density(a), density(b)
        agree(A+B, M)
        P = 3*a.reshape(d, -1).T@a.reshape(d, -1).conj()
        Q = 3*b.reshape(d, -1).T@b.reshape(d, -1).conj()
        X, E = norm2(A-B), norm2(P-Q)
        agree(F, 1+(X-E)/2)
        assert (d-2)*E >= 4*X-1e-10
        val, vec = np.linalg.eigh(A-B)
        ev.append(val)
        rot.append(vec.conj().T)
    # The three distinct bases are applied to different tensor slots.
    def change(x):
        return np.einsum("ip,jq,kr,pqr->ijk", *rot, x, optimize=True)*np.sqrt(3)
    a, b = change(U), change(V)
    m = abs(a)**2+abs(b)**2
    z, x, y = abs(a)**2-abs(b)**2, 2*(a.conj()*b).real, 2*(a.conj()*b).imag
    agree(m.sum(), 6)
    agree(z*z+x*x+y*y, m*m)
    for axis, component in enumerate((z, x, y)):
        others = tuple(k for k in range(3) if k != axis)
        R = rot[axis]
        agree(component.sum(axis=others), ev[axis])
        agree(m.sum(axis=others), np.diag(R@M@R.conj().T))
    score = sum(norm2(x) for x in ev)
    agree(score, norm2(M)+4*(F-1))
    if np.linalg.eigvalsh(M)[-1] <= 1+1e-10:
        assert score <= 6+1e-10
    if locked:
        agree(score, 6)
        agree(F, 2-4/(d-2))
        agree(np.linalg.eigvalsh(M), np.array([4/(d-2)]*(d-2)+[1, 1]))
        agree(np.linalg.eigvalsh(M)[-1], 1)
        print(f"d={d}: locked pair, F={F:.12f}, score={score:.12f}")


def run():
    rng = np.random.default_rng(6026)
    for d in (6, 7, 8, 9, 10, 11, 12, 14, 16):
        n, product = len(basis(d, 3)), mul(d, 3, 3)[0]
        for _ in range(6):
            Z = rng.normal(size=(n, 2))+1j*rng.normal(size=(n, 2))
            u, v = np.linalg.qr(Z)[0].T
            check(d, u, v, product)
        if d % 2 == 0:
            # Rotate both the orbital basis and the two-dimensional plane.
            H = np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]
            p = mul(d, 1, 1)[0]
            q = mul(d, 1, 2)[0]
            g = sum(p(H[:, j], H[:, j+1]) for j in range(2, d, 2))/np.sqrt(d//2-1)
            W = np.column_stack([q(H[:, j], g) for j in (0, 1)])
            C = np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))[0]
            check(d, *(W@C).T, product, locked=True)
    print("54 random complex planes and 6 rotated equality cases passed.")


if __name__ == "__main__":
    run()
