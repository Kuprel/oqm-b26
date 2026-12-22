# Two holes and the first remaining dimension

For an even number of orbitals $d=2m$ and an even number of fermions $N=2n$, put $p=K$, $q=N-K$ and $r=d-N$. The three numbers are the cut size, the remaining particle count and the number of holes. Write

```math
Y(a,b,c)=\frac{(a+b)!(a+c)!(b+c)!}{a!b!c!(a+b+c)!}.
```

The conjectured bound on the squared product of a unit $p$-form and a unit $q$-form is $Y(\lfloor p/2\rfloor,\lfloor q/2\rfloor,\lfloor r/2\rfloor)$. The [equivalence in Lean](B26/Dimensions.lean) uses the reduced matrix with trace $\binom{N}{K}$.

**Results.** For $r=2$ the bound holds and is attained at every cut. For $d\le 10$ the same holds for every allowed $N$ and $K$. At $d=12$ it is enough to establish the upper bound $9/5$ at $N=8$, $K=3$. A [separate construction](B26/SlaterWitness.lean) attains the conjectured value for every admissible $d,N,K$ in the full determinant coordinates.

## Permuting the three degrees

With the determinant basis orthonormal, the conjugate-linear Hodge star sends each basis determinant to its complement with the shuffle sign. Thus the norm of $x\wedge y$ is the maximum absolute volume coefficient of $x\wedge y\wedge z$ over unit $r$-forms $z$. The shuffle sign from permuting factors disappears on taking absolute values. Consequently the optimal bound has the full symmetry of the three degrees. [Dual.lean](B26/Dual.lean) proves this via associativity, the volume pairing and Cauchy–Schwarz.

This converts the problem with two holes to exterior multiplication by a two-form $g$. For even second degree the [two-particle theorem](B26/Pauli.lean) already gives the desired bound. For odd second degree $2k+1$ write the third degree as $2c+1$. We need the constant $Y(1,k,c)$ in $2(k+c+2)$ orbitals.

## Why one pair can be removed

Maximize $F=\lVert g\wedge y\rVert^2$ over unit forms of degrees $2,2k+1$. We can choose coordinates in which $g$ is supported on disjoint pairs. The Lean proof implements the basis changes on **both** inputs. A reflection for a nonzero orbital $v$ acts on forms by

```math
R_v=I-\frac{2}{\lVert v\rVert^2}\,c_v a_v,
```

where $c_v$ is creation and $a_v$ annihilation. The [reflection identities](B26/Reflection.lean) preserve norms and exterior multiplication. Maximize the modulus of the coefficient of a chosen pair $i,j$ while retaining the extremal product value. If $i$ has another partner $l$, a reflection in the $j,l$ plane increases that modulus. The same argument holds for $j$. Continue on the remaining orbitals with the two rows fixed. [Canonical.lean](B26/Canonical.lean) uses compactness at each step. Zero coefficients are allowed.

Every determinant occurring in $y$ splits at least one pair. Choose such a pair $i,j$ and let $P$ keep the terms containing $i$ and excluding $j$, with $Py\ne0$. Every term of $g$ contains both or neither. It follows that $g\wedge Py=P(g\wedge y)$. The [first variation](B26/Maximum.lean) in the direction $Py$ gives

```math
\lVert g\wedge Py\rVert^2
=\mathrm{Re}\langle g\wedge Py,g\wedge y\rangle
=F\lVert Py\rVert^2 .
```

On deleting $i,j$, the vector $Py$ becomes a $2k$-form $u$ with the same norm. The product becomes $g'\wedge u$, where $g'$ omits the chosen pair. [Restriction.lean](B26/Restriction.lean) and [Blocked.lean](B26/Blocked.lean) verify the signs and norm identities. In $2(k+c+1)$ orbitals the even-degree estimate gives

```math
F\lVert Py\rVert^2\le Y(1,k,c)\lVert g'\rVert^2\lVert u\rVert^2
\le Y(1,k,c)\lVert Py\rVert^2.
```

Cancel the positive squared norm and permute the three degrees back. This proves [two_holes](B26/TwoHoles.lean).

## Exact attainment

On $s$ pair sites let $f_a$ sum the determinants of all ways to fill $a$ complete pairs. Add sites in a fixed order. Adding one site replaces the old layer by the sum of that layer and the preceding layer with the new pair created. Pascal's identity proves

```math
\lVert f_a\rVert^2=\binom{s}{a},
\qquad f_c\wedge f_a=\binom{c+a}{c} f_{c+a}.
```

Set $a=\lfloor p/2\rfloor$, $b=\lfloor q/2\rfloor$, $c=r/2$ and $s=a+b+c$. Use $z=\star f_c$ as input. For an even cut use $x=f_a$. For an odd cut the $s=m-1$ sites leave two orbitals unused. Choose one of them, $i$, and use $x=c_i f_a$. The Hodge star fills the reserved pair in $z$. In either case the reduced quadratic form equals $\lVert f_c\wedge x\rVert^2$. After dividing by the two squared norms it gives

```math
\binom{c+a}{c}^2\frac{\binom{s}{c+a}}{\binom{s}{a}\binom{s}{c}}=Y(a,b,c).
```

[slater_attained](B26/SlaterWitness.lean) verifies this identity with strictly positive norms, including endpoint cuts. A construction supplies a lower bound. The corresponding upper bound is still needed in general.

## Counting the remaining cases

A degree of zero or one is elementary. A degree of two is covered above. Two degrees of three are covered by the [six-particle theorem](SIX.md). In even dimension the first remaining unordered triples are $(3,4,5)$ and $(4,4,4)$, both in dimension twelve. The [odd-to-even implication](PARITY.md) gives the latter from the former. This is exactly the content of [twelve_iff](B26/Dimensions.lean). The outstanding inequality is discussed in [EIGHT.md](EIGHT.md).
