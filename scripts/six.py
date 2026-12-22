"""Rational arithmetic for the four dimension estimates in SIX.md.

The derivations of the inequalities are in the accompanying note. These
calculations check only the constants. They do not assume floating-point
approximations to the roots of the relevant quadratics.
"""
from fractions import Fraction as Q

def target(d):
    return Q(2)-Q(4, d-2-d%2)

def odd_step(d, trial, h):
    # If F >= trial, all eigenvalues of the traceless contrast have
    # modulus <= (sqrt(1+a)-sqrt(2a))^2 <= h.
    assert d%2 and d>=9
    a=trial/target(d)-1
    assert 0<a<1 and h>0
    assert 0<1+3*a-h and (1+3*a-h)**2 <= 8*a*(1+a)
    return 1+Q(d-6,2*(d-2))*(d-1)*h*h

def even_step(d, trial, previous, lo):
    # For F >= trial, projection implies r_i >= lo, and the contraction
    # bound gives r_i <= hi. Extremize the sum of squares with sum r_i=6.
    assert not d%2 and 0<lo<1
    assert previous*(1-lo/2)**2 <= trial*(1-lo)
    hi=2-trial/target(d)
    assert lo<Q(6,d)<hi<1
    k=(6-d*lo)//(hi-lo)
    assert 0<=k<d
    mid=6-k*hi-(d-1-k)*lo
    assert lo<=mid<=hi
    P=k*hi**2+mid**2+(d-1-k)*lo**2
    return 1+Q(d-6,2*(d+6))*P

def check():
    old=None
    for d,x,t in ((9,1406,486),(10,1527,439),(11,1593,461),(12,1653,320)):
        trial=Q(x,1000)
        r=Q(t,1000)
        upper=odd_step(d,trial,r) if d%2 else even_step(d,trial,old,r)
        assert upper<trial, (d,upper,trial)
        print(f"d={d}: F >= {trial} would imply F <= {upper} < {trial}")
        old=trial
    print(f"For d=12 the probability interval is [{target(12)/20}, {old/20}).")

if __name__ == "__main__":
    check()
