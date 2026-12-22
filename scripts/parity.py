"""Check the parity reduction with integer coefficients and exact fractions."""
from itertools import combinations
from random import Random
from fractions import Fraction
from collections import defaultdict
from check import yang

def act(x,i,create):
    out={}
    for s,c in x.items():
        if create==(i in s):
            continue
        t=tuple(sorted((*s,i))) if create else tuple(j for j in s if i!=j)
        out[t]=(-1)**sum(j<i for j in s)*c
    return out

def product(x,y):
    out=defaultdict(int)
    for s,c in x.items():
        for t,e in y.items():
            if set(s).isdisjoint(t):
                sign=(-1)**sum(i>j for i in s for j in t)
                out[tuple(sorted((*s,*t)))]+=c*e*sign
    return out

def norm2(x):
    return sum(v*v for v in x.values())

def run():
    trials=0
    for m in range(1,81):
        for n in range(1,m+1):
            for k in range(1,n+1):
                ratio=Fraction(n*(m-n+k),m*k)
                assert yang(m,n,2*k)==ratio*yang(m,n,2*k-1)
                trials+=1
    print(f"{trials} exact odd-to-even coefficient checks passed.")
    rng=Random(2607)
    cuts=0
    for M in range(2,10):
        for N in range(1,M+1):
            for p in range(1,N+1):
                q=N-p
                def coeff(k):
                    return {s:rng.randrange(-9,10) for s in combinations(range(M),k)}
                x,y=coeff(p),coeff(q)
                z=product(x,y)
                rhs=defaultdict(int)
                sx=sy=sw=0
                for i in range(M):
                    a,b=act(x,i,False),act(y,i,True)
                    w=product(a,b)
                    sx+=norm2(a)
                    sy+=norm2(b)
                    sw+=norm2(w)
                    for s,v in w.items():
                        assert i in s
                        rhs[s]+=(-1)**(p-1)*v
                assert sx==p*norm2(x) and sy==(M-q)*norm2(y)
                assert all(p*z[s]==rhs[s] for s in set(z)|set(rhs))
                assert p**2*norm2(z)<=N*sw
                cuts+=1
    print(f"All {cuts} signed contraction identities and support bounds passed.")

if __name__=="__main__":
    run()
