"""Search the unit spheres of two complex exterior powers using alternating contractions."""
from itertools import combinations
from math import comb
from fractions import Fraction
import sys
import numpy as np

def basis(d, p):
    return list(combinations(range(d), p))

def mul(d,p,q):
    a,b,c = [{v:i for i,v in enumerate(basis(d,k))} for k in (p,q,p+q)]
    I,J,K,S = [],[],[],[]
    shuffles=[]
    for sel in combinations(range(p+q),p):
        rest = [r for r in range(p+q) if r not in sel]
        shuffles.append((list(sel),rest,(-1)**(sum(sel)-p*(p-1)//2)))
    for v in c:
        for i,j,s in shuffles:
            I.append(a[tuple(v[x] for x in i)])
            J.append(b[tuple(v[x] for x in j)])
            K.append(c[v])
            S.append(s)
    I,J,K,S = map(np.array,(I,J,K,S))
    def apply(i,z):
        return np.bincount(i,z.real)+1j*np.bincount(i,z.imag)
    return (lambda x,y:apply(K,S*x[I]*y[J]),
            lambda y,z:apply(I,S*y[J].conj()*z[K]),
            lambda x,z:apply(J,S*x[I].conj()*z[K]))

def bound(d,p,q):
    i,j,k = p//2,q//2,(d-p-q)//2
    return Fraction(comb(i+j,i)*comb(i+k,i),comb(i+j+k,i))

def search(d,p,q,starts=6,steps=250,seed=26):
    t = bound(d,p,q)
    print(f'{d=} {p=} {q=} target={t} ({float(t):.12g})',flush=True)
    f,g,h = mul(d,p,q)
    rng = np.random.default_rng(seed)
    def unit(v): return v / np.linalg.norm(v)
    for it in range(starts):
        def rand(k):
            n = comb(d,k)
            return unit(rng.normal(size=n) + (it%2)*1j*rng.normal(size=n))
        x,y = rand(p),rand(q)
        old = 0
        for step in range(steps):
            z = f(x,y)
            val = float(np.vdot(z,z).real)
            if val > float(t)+1e-9:
                np.savez(f'witness_{d}_{p}_{q}.npz',x=x,y=y,z=z)
                raise RuntimeError(val)
            if abs(old-val)<1e-13: break
            old=val
            x = unit(g(y,z))
            y = unit(h(x,z))
        print(f'  {it:2d} {step:3d} {val:.13f}  delta={val-float(t):+.2g}',flush=True)

if __name__=='__main__':
    if sys.argv[1:]:
        search(*map(int,sys.argv[1:]))
    else:
        for d,p,q in ((10,3,3),(12,3,3),(12,3,4),(12,4,4),(14,3,3),(14,3,4),(14,3,5),(14,4,4)):
            search(d,p,q)
