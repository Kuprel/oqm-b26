# Sharp bounds for fermionic reduced density matrices

For even particle and orbital counts we prove the sharp fermionic reduced density matrix bound at every cut through 22 orbitals. In arbitrary even ambient dimension the bound also holds through twelve particles, for two holes, and whenever one side of the cut has at most four particles. We use the convention in which the K-particle reduction has trace equal to the binomial coefficient counting K-subsets of the particles. The final fourteen-orbital case is a five-form inequality with sharp constant 12/5. Its finite integer certificate is verified in Lean, and so are separate certificates for the new cases in eighteen, twenty and 22 orbitals. A weaker bound with an explicit constant holds at every size.

## Normalize before comparing eigenvalues

Use $2m$ orbitals, $2n$ particles and a cut of size $0\leq K\leq2n$, with $n\leq m$. The determinant basis of the complex exterior algebra is orthonormal. Put $k=\lfloor K/2\rfloor$ and $e=K\bmod 2$. Define
```math
C(m,n,K)=
\frac{\binom{n-e}{k}\binom{m-n+k}{k}}{\binom{m-e}{k}}.
```
The reduction used here has trace $\binom{2n}{K}$ for a normalized pure state. For a trace-one reduction divide all bounds by that binomial coefficient.

For a $K$-form $x$ let $`R_x`$ be the adjoint of the map $y\mapsto x\wedge y$. In determinant coordinates the quadratic form of the reduction of a $2n$-form $z$ on the vector $x$ is $`\|R_x z\|^2`$. The upper-bound statement used in Lean is the homogeneous inequality
```math
\|R_x z\|^2\leq C(m,n,K)\|x\|^2\|z\|^2.
```
Sharpness means that some nonzero $x,z$ attain equality. The optimizing pair can depend on the cut.

The inequality bounds every eigenvalue, for mixed states too. Let $\rho$ be a positive matrix of trace one on the $2n$-particle determinants, and let its reduction have the entries $\mathrm{tr}(a_B^\dagger a_A\rho)$, where $a_A$ removes the orbitals in $A$. Write $\rho$ as a sum of terms $`|z_j\rangle\langle z_j|`$ with $`\sum_j\|z_j\|^2=1`$. If $x$ is an eigenvector with eigenvalue $\lambda$, then
```math
\lambda\|x\|^2=\sum_j\|R_x z_j\|^2\leq C(m,n,K)\|x\|^2.
```
Conversely, let $x,z$ attain equality with $\|z\|=1$. Then $x$ is a zero of the nonnegative quadratic form of $C(m,n,K)$ minus the reduction, so it is an eigenvector with eigenvalue $C(m,n,K)$. Lean proves both directions (`FermionBounds.eigenvalue_le`, `B26.Fock.mem_spectrum`) and the trace (`FermionBounds.trace_reduced`). So $C(m,n,K)$ is the largest eigenvalue over all states of $2n$ particles if $m\leq11$ (`FermionBounds.largest_twenty_two`), if $n\leq6$ (`largest_twelve`), if $m=n+1$ (`largest_two_holes`), and if $K\leq4$ or $2n-K\leq4$ (`largest_four`).

## Ranges proved

**Theorem 1 (fourteen orbitals, `FermionBounds.sharp_through_fourteen`).** If $m\leq7$, the inequality holds with equality attainable for every admissible $n,K$.

**Theorem 2 (up to eight particles, `FermionBounds.all_eight`).** For $n\leq4$ the upper bound holds for every $m\geq n$ and every cut.

**Theorem 3 (eight-particle sharpness, `FermionBounds.sharp_eight`).** For $n=4$ the bound is attained at each cut in every even dimension at least eight.

**Theorem 4 (two holes, `FermionBounds.sharp_two_holes`).** If $m=n+1$, the bound is sharp for every cut.

**Theorem 5 (three particles, `FermionBounds.three_sharp`).** For every $2\le n\le m$ the upper bound holds at $K=3$, where $C(m,n,3)=(n-1)(m-n+1)/(m-1)$.

**Theorem 6 (cuts with a side of at most four, `FermionBounds.sharp_through_four`).** For every $n\le m$ the bound is sharp at each cut with $K\le4$ or $2n-K\le4$.

**Theorem 7 (up to twelve particles, `FermionBounds.all_twelve`, `FermionBounds.sharp_ten`, `FermionBounds.sharp_twelve`).** For $n\le6$ the upper bound holds for every $m\ge n$ and every cut. For $n=5$ and $n=6$ it is attained at each cut.

**Theorem 8 (sixteen orbitals, `FermionBounds.sharp_through_sixteen`).** If $m\leq8$, the inequality holds with equality attainable for every admissible $n,K$.

Theorem 8 follows from Theorem 1 and the bounds behind Theorem 7. By the [largest-ratio reduction](#the-last-case-in-fourteen-orbitals) the only possible failures in sixteen orbitals have degrees $(5,5,6)$ and $(7,5,4)$, which are the size-five cuts of ten and twelve particles. Theorem 7 contains Theorems 2 and 3, which are used in its proof. It has two separate certificates, described in [TWELVE.md](proofs/TWELVE.md). Theorem 5 uses Theorems 1, 2 and 4 as base cases. Its proof is in [THREE_SHARP.md](proofs/THREE_SHARP.md). The sections below describe the others.

**Theorem 9 (eighteen orbitals, `FermionBounds.sharp_through_eighteen`).** If $m\leq9$, the inequality holds with equality attainable for every admissible $n,K$.

**Theorem 10 (twenty orbitals, `FermionBounds.sharp_through_twenty`).** If $m\leq10$, the inequality holds with equality attainable for every admissible $n,K$.

**Theorem 11 (22 orbitals, `FermionBounds.sharp_through_twenty_two`).** If $m\leq11$, the inequality holds with equality attainable for every admissible $n,K$.

Theorems 9 and 10 are proved [below](#eighteen-and-twenty-orbitals), and Theorem 11 [after them](#22-orbitals).

**Theorem 12 (every size, `FermionBounds.even_density`, `FermionBounds.odd_density`).** For every particle number $N$ and every number of orbitals, even or odd, the largest eigenvalue $`\lambda_K`$ of the $K$-particle reduction satisfies
```math
\lambda_K\leq\Big(\frac{eN}{K}\Big)^{K/2}\ (K\text{ even}),\qquad
\lambda_K\leq\sum_{j=0}^{(K-1)/2}\binom K{2j}\Big(\frac{e(N-K)}{2j}\Big)^j\ (K\text{ odd}),
```
where the term $j=0$ is $1$.

**Theorem 13 (even cuts within a constant factor, `FermionBounds.even_yang`, `FermionBounds.even_yang_sqrt`).** For $1\le k\le n\le m$ the $2k$-particle bound holds with $C(m,n,2k)$ replaced by $`\dfrac{k!\,e^k}{k^k}\,C(m,n,2k)\leq e\sqrt k\;C(m,n,2k)`$.

Theorems 12 and 13 are not sharp. They cover the sizes that Theorems 1 to 11 leave open. Their proof is in [UNIFORM.md](proofs/UNIFORM.md) and is outlined [at the end](#a-bound-at-every-size).

For example at eight particles and fourteen orbitals the three-particle bound is $2$ in this normalization and $1/28$ after division by $\binom83$. At ten particles and fourteen orbitals the five-particle bound is $12/5$. At twelve particles and sixteen orbitals it is $20/7$.

## Rotating the degrees

Adjoint duality converts the upper bound to one on $`\|x\wedge y\|^2`$ for unit forms of degrees $p=K$ and $q=2n-K$. Write $r=2m-2n$ for the number of holes. Pairing with a unit $r$-form identifies the maximum with the largest squared absolute volume coefficient of $x\wedge y\wedge z'$. This quantity is invariant under permutations of $p,q,r$. The same symmetry is visible in the predicted value
```math
Y(a,b,c)=\frac{(a+b)!(a+c)!(b+c)!}{a!b!c!(a+b+c)!}
```
at $a=\lfloor p/2\rfloor$, $b=\lfloor q/2\rfloor$, $c=\lfloor r/2\rfloor$. In particular two holes rotate to a degree-two input, where the two-particle inequality applies. Attaining examples come from the paired determinant construction with the appropriate unpaired labels for odd cuts. The project checks these examples in the full determinant coordinates.

## The eight-particle step

The main odd cut has degrees $(3,5,2c)$ with $c=m-4$. Take a maximizing pair of unit forms $y,x$ of degrees three and five and put $`F=\|y\wedge x\|^2`$. The proposed upper bound is $3(c+1)/(c+3)$. With $`a_i`$ denoting annihilation at orbital $i$, set
```math
T=\sum_i\|R_{a_i y}x\|^2,\qquad S=\sum_i\|y\wedge a_i y\|^2.
```
Suppose $F$ exceeds the proposed bound. At a maximizing pair $`R_yx=0`$, since removing the component of $x$ in the image of multiplication by $y$ leaves the wedge unchanged by $y\wedge y=0$. The contraction identities and two comparison estimates in the proof then give
```math
(c+2)(F-1)\leq cT,\qquad 2(2+c)T\leq2(c+2)S,
```
```math
3(c+1)c^2 T\leq
2(c+2)\big((c+1)^2(3-S+T)-(4c+3)F\big).
```
The first comparison uses the rotated degrees $(3,2c,5)$, so it can use the very same maximum $F$. The second uses $(3,3,2c+2)$, controlled by the six-particle result. The third inequality above is the centered estimate after subtracting the component with coefficient $F/(c+1)$. These estimates are proved in the contraction modules and `lean/Eight.lean`.

Multiply the three inequalities by $3c(c+1)$, $(c+1)^2$ and $1$, respectively, and add. Both auxiliary sums cancel. The result is
```math
(3c+2)(c+2)\big((c+3)F-3(c+1)\big)\leq0,
```
a contradiction. Swapping the inputs gives cut five, and the odd-to-even step gives cut four. The smaller sides are covered by the low-degree bounds.

## The last case in fourteen orbitals

The largest-ratio reduction in the project leaves a possible failure at degrees $(2b+1,2a+1,2c)$ with $2\leq a\leq b$ and $c\geq2$. If their sum is at most fourteen the only possibility is $(5,5,4)$. We describe the finite proof of the remaining estimate for unit five-forms $x,y$.

Use three labelled copies of the one-particle space. For a three-by-three matrix $M$ define
```math
P(M)=\langle v,\Lambda(M\otimes I)v\rangle,\qquad
v=x_0\wedge x_1\wedge y_2.
```
Here $\Lambda$ applies the linear map to each occupied mode. Two additional polynomials use the triples $(x,x,\star y)$ and $(x,y,\star x)$ with the conjugate-linear Hodge star. Scaling the rows and columns fixes the margins of the exponent tables in each polynomial. Put
```math
A(z)=\begin{pmatrix}1&1&0\\-z&1&0\\0&0&1\end{pmatrix},
\qquad L=\begin{pmatrix}1&0&0\\0&1&1\\0&1&1\end{pmatrix}.
```
For a maximizing pair, $G(z)=P(A(z))$ and $H(z)=P(A(z)L)$ obey $H=FG$ with $`F=\|x\wedge y\|^2`$. The coefficients of $G$ are nonnegative and its constant coefficient is one. Thus it suffices to prove
```math
12\mathcal A(G)-5\mathcal A(H)\geq0,\qquad
\mathcal A(G)=\sum_{j=0}^5\frac{[z^j]G}{\binom5j}.
```

## What the certificate checks

The integer certificate expresses a positive multiple of this linear functional as 46 nonnegative terms plus 184 vanishing relations. The positive terms are Gram tests on the three polynomials. For margins $u,v$ of size $j$, their building block is the symmetric tensor kernel
```math
K_j(u,v)=\sum_{T\mathbf1=u,\,T^{\mathsf T}\mathbf1=v}\frac{M^T}{T!},
\qquad T!=\prod_{a,b}T_{ab}!.
```
Removing one entry and summing over positions gives the recurrence for $`jK_j`$ from $`K_{j-1}`$. The tensor construction proves positivity of the resulting quadratic tests in the Fischer pairing. Particle-hole substitutions express all three coefficient arrays through the first one. The zero relations use transposition and the change of sign on exchanging the two equal odd-degree input copies.

To check coefficient lists exactly, the code packs integer coefficients in powers of $2^{1024}$ with a strict bound on the combined absolute contributions. A least differing index in two equal encodings would give a nonzero difference divisible by $2^{1024}$ and strictly smaller in absolute value. The certificate vectors, identities and bounds are included in Lean. The arithmetic is checked with `decide +kernel`.

The entry file states all thirteen theorems. For the fourteen-orbital certificate see `lean/FiveTests.lean`, `lean/FiveArrays.lean` and `lean/Fourteen.lean`.

## Eighteen and twenty orbitals

By the largest-ratio reduction a failure in eighteen orbitals would have degrees $(5,5,8)$, $(7,5,6)$, $(9,5,4)$ or $(7,7,4)$. In twenty orbitals the candidates are $(5,5,10)$, $(7,5,8)$, $(7,7,6)$, $(9,5,6)$, $(9,7,4)$ and $(11,5,4)$. The triples that begin with $(5,5)$ or $(7,5)$ are cases of the bounds for ten and twelve particles behind Theorem 7. Each of the other six has its own integer certificate of the kind described above, at its one size.

The tests now pair tables of three rows for an input of any odd degree. Lean recomputes each test from its packed integer rows and checks that the tests, their particle-hole substitutions and some vanishing relations add up to a positive multiple of the sharp gap. With few holes, some corners of the substituted arrays cannot be filled by any table. Their values vanish, and the certificates may add multiples of them. These are the orbital degree identities of [COLOR.md](proofs/COLOR.md). The largest coefficients have about 700 bits, which is why digits of 1024 bits are used. Lean computes each large power of two as a power of $2^{1024}$, because its kernel evaluates $2^k$ quickly only for $`k<2^{24}`$.

The certificates are in the files `lean/NineFive*`, `lean/SevenSeven*`, `lean/NineSeven*` and `lean/ElevenFive*`. The theorems that use them are in `lean/FourteenBounds.lean`, `lean/NineSevenBounds.lean`, `lean/ElevenFiveBounds.lean`, `lean/Eighteen.lean` and `lean/Twenty.lean`.

## 22 orbitals

The largest-ratio reduction leaves nine candidates in 22 orbitals.

| Degrees | Sharp value | Proof |
|---|---:|---|
| $(5,5,12)$ | $56/15$ | the bound for ten particles behind Theorem 7 |
| $(7,5,10)$ | $14/3$ | the bound for twelve particles behind Theorem 7 |
| $(9,5,8)$ | $5$ | own certificate, `sharp_nine_five_eight` |
| $(7,7,8)$ | $35/6$ | own certificate, `sharp_seven_seven_eight` |
| $(9,7,6)$ | $35/6$ | own certificate, `sharp_nine_seven_six` |
| $(11,7,4)$ | $14/3$ | own certificate, `sharp_eleven_seven_four` |
| $(9,9,4)$ | $5$ | own certificate, `sharp_nine_nine_four` |
| $(11,5,6)$ | $14/3$ | coupled certificate, `ElevenFiveSix.estimate` |
| $(13,5,4)$ | $56/15$ | coupled certificate, `Coupled.estimate` |

The five certificates in the middle are of the kind used in eighteen and twenty orbitals. They bound the maximum at their own degrees. The certificate for $(11,7,4)$ has 9 tests and 37 values at corners that cannot be filled. The one for $(9,9,4)$ has 8 tests and 13 such values.

The last two cases use more. Let $y$ be the five-form and $x$ the other input of a maximizing pair, and let $z$ be the normalized Hodge dual of $y\wedge x$. The certificate tests the polynomials of the triples $(y,y,x)$ and $(y,y,z)$ together. The two polynomials share the self moments of $y$, and the mixing identities at a maximum link their other moments. The certificate also uses inequalities that hold at a largest violating ratio, because the bounds at other cuts are then violated by no larger factor. There are two such comparisons for $(13,5,4)$ and three for $(11,5,6)$. They are proved in `lean/Coupled.lean` and `lean/CoupledThird.lean`. So these two cases exclude a largest violating ratio and do not bound a single cut on their own. That is all the reduction needs, and Theorem 11 then gives the bound at every cut.

`lean/TwentyTwoAll.lean` joins the nine cases. The two certificates with four holes are in the files `lean/ElevenSevenFour*` and `lean/NineNineFour*`, the coupled ones in `lean/Coupled*` and `lean/ElevenFiveSix*`. The general conjecture in arbitrary dimensions and particle counts is outside the result.

## A bound at every size

Split the orbitals into two halves, up and down. A form becomes a matrix whose rows are the up sets and whose columns are the down sets, and the volume coefficient of $x\wedge y\wedge z$ becomes, up to a phase, an expectation of the tensor product of the three matrices in a real vector. The Cauchy–Schwarz inequality then compares each matrix $X$ with $|X|$ and $`|X^*|`$. So some maximizing triple of even forms has positive matrices. The same holds after a rotation by a quarter turn in any one pair of orbitals, and the two conditions together make every unpaired coefficient vanish. For paired forms the bound follows by induction from an inequality for a single pair. Weights on the degrees turn it into a bound at fixed degrees. For odd $K$ the anticommutator of the $K$-particle annihilator with its adjoint reduces the cut to smaller even ones.

The files are `lean/Factor.lean`, `lean/UpDown.lean`, `lean/Volume.lean`, `lean/QuarterTurn.lean`, `lean/PairedMax.lean`, `lean/Site.lean`, `lean/Entropy.lean`, `lean/Extend.lean` and `lean/Uniform.lean`.

## Related work

Several people proved cases of the conjecture in December 2026. We have not checked their proofs and do not use them.

- [D. Gallardo Loya](https://github.com/jpbruneton/open_quantum_problems/issues/196) proves $K=3$ and $K=4$ for all even particle and orbital counts in Lean. This was the first proof for $K=3$ at every size, and the first in Lean. Theorems 5 and 6 are a separate proof. That work also treats odd particle or orbital counts for $K\leq3$.
- [X. Zhang and Z. Cui](https://github.com/OpenRSI-Foundation/physics-commons/issues/2431) were the first to prove $K=4$ for all even particle and orbital counts ([note](https://github.com/DelicateNorman/pc-90157/blob/bc4d9fa602a7c002111dcf5a1102b37c52a7b442/fourall.pdf) of 18 December 2026). They also prove every even cut for up to 32 particles in every even dimension, and find the maximizers. This includes the even cuts in Theorems 7 to 11.
- [Z. Nie](https://github.com/GhoulRabbit/yang-pairing-fixed-order/tree/v1.0) proves the value for each fixed $K$ once $2n-K$ and $2m-2n$ exceed a constant that is not explicit.
- [D. Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/4248) proves $K=3$ when the bound is at least $3+\sqrt2$.

For large particle numbers there is earlier work on the bound at every $K$. The order $`N^{\lfloor K/2\rfloor}`$ is due to Yang, with an argument of Bell for odd $K$. [R. Reuvers](https://arxiv.org/abs/2612.22877) (Theorem 8) proves the sharp leading term for every $K$, with an error whose constant is not explicit. [UNIFORM.md](proofs/UNIFORM.md) compares the constants with Theorem 12.

An [earlier version](https://isitsolved.com/journal/3ac6808bdc6e) of this note, from 19 December 2026, has Theorems 1 to 4. We know of no other explicit result for odd $K\geq5$ with $2n-K\geq5$ and at least four holes.

## Source material

- [Open Quantum Problems, Yang’s largest-eigenvalue conjecture for fermionic reductions](https://openquantumproblems.com/p/B26)
- [R. Reuvers, A quantitative de Finetti theorem for fermion pairs, Appendix D](https://arxiv.org/abs/2612.22877)
- [E. A. Carlen, E. H. Lieb and R. Reuvers, Entropy and entanglement bounds for reduced density matrices of fermionic states](https://arxiv.org/abs/1403.3816)
- [Lean entry module](lean/FermionBounds.lean)
