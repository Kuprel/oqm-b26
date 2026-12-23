"""Universal scalar inequalities in proofs/THREE_SHARP.md using integer coefficients."""
from collections import defaultdict
from fractions import Fraction as F


class Poly(dict):
    """Integer polynomials in the two nonnegative increments B,C."""

    @staticmethod
    def lift(x):
        return x if isinstance(x, Poly) else Poly({(0, 0): x})

    def __add__(self, other):
        answer = defaultdict(int, self)
        for i, v in self.lift(other).items():
            answer[i] += v
        return Poly(answer)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self

    def __mul__(self, other):
        answer = defaultdict(int)
        for (i, j), v in self.items():
            for (k, l), w in self.lift(other).items():
                answer[i + k, j + l] += v * w
        return Poly(answer)

    __rmul__ = __mul__


def nonnegative(name, p):
    if not p or min(p.values()) < 0 or p.get((0, 0), 0) <= 0:
        raise ValueError((name, p))
    coeff = [v for v in p.values() if v]
    print(f"{name}    {len(coeff)} positive coefficients, minimum {min(coeff)}")


def verify(b, c, tag, *, two=False, large=False):
    s = b + c + 1
    kn, kd = (b + 1)*c*c, b*(c + 1)*(c + 2)
    if not large:
        # K = kn/kd, T0 = t/s, J = j/(s*z), h = hn/hd.
        t, j, z = b*(c + 2), 2*c*kd, (2*b + 1)*kn
        if two:
            g, hn, hd = 4, 3*(kd - kn), 5*kd
        else:
            g, hn, hd = 3, (5*c - 3)*kd - 3*(c + 1)*kn, (4*c + 6)*kd
        nonnegative(tag + "  h", hn)
        nonnegative(tag + "  (8)", 5*(t*z + j)*s*hd - 16*j*(g*s*hd + hn*t))
        nonnegative(tag + "  (13)", 9*kn*s*(2*b + 1) - 200*c*(kd - kn))

    # The part with (Z0-1)_+ = 0 can be checked on the entire range.
    extra = 2*c - s if large else 0
    nonnegative(tag + "  (14)", 9*16*b*s*kn -
                10*(kd - kn)*(16*b*(2*c + extra) + (b + 1)*(c + 1)))


def endpoints():
    for e in (F(6, 25), F(5, 16)):
        if e*(F(13, 7) - (F(13, 7) + F(7, 16))*e) <= F(5, 16):
            raise ValueError("occupation endpoint")
    for e in (F(1, 8), F(6, 25)):
        p = F(12, 7) - F(41, 7)*e + F(41, 28)*e*e
        if e*p <= F(9, 100) or (e == F(1, 8) and p <= F(9, 10)):
            raise ValueError("purity endpoint")
    print("Both occupation endpoints and both purity endpoints passed.")


if __name__ == "__main__":
    B, C = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    verify(3 + B, 3 + C, "b >= 3, c >= 3")
    verify(4 + B, 2, "b >= 4, c = 2", two=True)
    verify(3 + B, 5 + B + C, "b >= 3, c >= b+2", large=True)
    endpoints()
