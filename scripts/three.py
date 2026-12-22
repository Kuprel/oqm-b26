"""Test a sufficient inequality for the 3 vs 3 cut, using orthonormal 3-forms.

This is numerical exploration. A score above 6 would reject this particular
route but would not, by itself, be a counterexample to Yang's conjecture.
"""
import numpy as np
from search import basis, mul

def trial(d,seed,steps=240):
    triples={v:i for i,v in enumerate(basis(d,3))}
    pairs=basis(d,2)
    inds=np.array([[triples.get(tuple(sorted((i,)+t)),0) for t in pairs] for i in range(d)])
    signs=np.array([[(-1)**sum(j<i for j in t) if i not in t else 0 for t in pairs] for i in range(d)])
    def mat(x): return signs*x[inds]
    def adj(x):
        v=(x*signs).ravel()
        return np.bincount(inds.ravel(),v.real)+1j*np.bincount(inds.ravel(),v.imag)
    def hs(x): return np.vdot(x,x).real
    def star(x): return x.conj().T
    def score(z):
        x,y=map(mat,z.T)
        a,b,t=x@star(x),y@star(y),x@star(y)
        g=np.stack((adj((a-b)@x+2*t@y),adj((b-a)@y+2*star(t)@x)),axis=1)
        f=1+hs(t)-np.vdot(a,b).real
        value=hs(a-b)+4*hs(t)
        assert abs(value-hs(a+b)-4*(f-1))<1e-10
        return value,f,g
    wedge=mul(d,3,3)[0]
    rng=np.random.default_rng(seed)
    best=-1.
    for r in range(8):
        z=np.linalg.qr(rng.normal(size=(len(triples),2))+(r%2)*1j*rng.normal(size=(len(triples),2)))[0]
        for it in range(steps):
            value,f,g=score(z)
            if it in (0,steps-1):
                assert abs(hs(wedge(*z.T))-f)<1e-10
            if value>best:
                best=value
                if best>6+1e-9:
                    np.savez(f"moment_{d}.npz",z=z)
                    raise RuntimeError((best,f))
            g-=z@(star(z)@g)
            z=np.linalg.qr(z+.13*g)[0]
    print(f"d={d}  largest sampled score={best:.12f}")

if __name__=="__main__":
    for d in (6,8,10,12,14,16):
        trial(d,2600+d)
