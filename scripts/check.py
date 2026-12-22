"""Independent, exact checks in the sorted Slater basis. Uses only Python stdlib."""
from collections import defaultdict
from itertools import combinations
from fractions import Fraction
from math import comb
from random import Random

def yang(m,n,k):
    t,odd=divmod(k,2)
    return Fraction(comb(n-odd,t)*comb(m-n+t,t),comb(m-odd,t))

def sites(pairs):
    return tuple(i for p in pairs for i in (2*p,2*p+1))

def flatten(configurations,k):
    # Split an ordered determinant into an ordered row and column. Moving
    # each selected orbital left counts the inversions directly.
    for occupied,z in configurations.items():
        for pick in combinations(range(len(occupied)),k):
            row=tuple(occupied[i] for i in pick)
            col=tuple(v for v in occupied if v not in row)
            sign=(-1)**sum(j-i for i,j in enumerate(pick))
            yield row,col,sign*z

def test_yang(m,n,k):
    locked=k%2
    z={sites(tuple(range(locked))+p):1 for p in combinations(range(locked,m),n-locked)}
    xs={tuple(range(locked))+sites(p) for p in combinations(range(locked,m),k//2)}
    ys={((1,) if locked else ())+sites(p) for p in combinations(range(locked,m),(2*n-k)//2)}
    X,Y=defaultdict(int),defaultdict(int)
    trace=0
    for row,col,value in flatten(z,k):
        trace+=value**2
        if col in ys: X[row]+=value
        if row in xs: Y[col]+=value
    assert Fraction(trace,len(z))==comb(2*n,k)
    assert set(X)==xs and set(Y)==ys
    assert len(set(X.values()))==len(set(Y.values()))==1
    assert Fraction(next(iter(X.values()))*next(iter(Y.values())),len(z))==yang(m,n,k)

def label(row,flip=False):
    occupied=set(row)
    single=frozenset(i//2 for i in row if i^1 not in occupied)
    orient=frozenset(i//2 for i in row if i%2==int(flip) and i//2 in single)
    pair=frozenset(i//2 for i in row if i%2==0 and i+1 in occupied)
    return single,orient,pair

def check_blocks(m,n,k,rng):
    from_orbitals={}
    from_sectors={}
    U=frozenset(range(m))
    z={frozenset(p):rng.randrange(-100,101) for p in combinations(range(m),m-n)}
    configs={sites(sorted(U-p)):val for p,val in z.items()}
    for row,col,val in flatten(configs,k):
        d,e,s=label(row)
        d2,e2,t=label(col,True)
        assert (d,e)==(d2,e2)
        key=(d,e,s,t)
        assert key not in from_orbitals
        from_orbitals[key]=val
    for r in range(k%2,min(k,2*n-k)+1,2):
        for singles in combinations(range(m),r):
            d=frozenset(singles)
            for mask in range(2**r):
                e=frozenset(i for j,i in enumerate(singles) if (mask>>j)&1)
                sign=(-1)**(comb(r,2)+r-len(e))
                for part in combinations(U-d,(k-r)//2):
                    s=frozenset(part)
                    for rest in combinations(U-d-s,(2*n-k-r)//2):
                        t=frozenset(rest)
                        from_sectors[d,e,s,t]=sign*z[U-d-s-t]
    assert from_orbitals==from_sectors
    return len(from_sectors)

if __name__=="__main__":
    rng=Random(2606)
    count=entries=0
    for m in range(1,7):
        for n in range(1,m+1):
            for k in range(0,2*n+1):
                test_yang(m,n,k)
                entries+=check_blocks(m,n,k,rng)
                count+=1
    print(f"{count} cuts passed the exact trace, eigenvector and eigenvalue checks.")
    print(f"{entries} signed matrix entries agreed with the sector formula.")
