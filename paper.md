# Sharp bounds for fermionic reduced density matrices

For even particle and orbital counts we prove the sharp fermionic reduced density matrix bound at every cut through sixteen orbitals. In arbitrary even ambient dimension the bound also holds through twelve particles, for two holes, and whenever one side of the cut has at most four particles. We use the convention in which the K-particle reduction has trace equal to the binomial coefficient counting K-subsets of the particles. The final fourteen-orbital case is a five-form inequality with sharp constant 12/5. Its finite integer certificate is verified in Lean.

## Normalize before comparing eigenvalues

Use $2m$ orbitals, $2n$ particles and a cut of size $0\leq K\leq2n$, with $n\leq m$. The determinant basis of the complex exterior algebra is orthonormal. Put $k=\lfloor K/2\rfloor$ and $e=K\bmod 2$. Define
$$
C(m,n,K)=
\frac{\binom{n-e}{k}\binom{m-n+k}{k}}{\binom{m-e}{k}}.
$$
The reduction used here has trace $\binom{2n}{K}$ for a normalized pure state. For a trace-one reduction divide all bounds by that binomial coefficient.

For a $K$-form $x$ let $R_x$ be the adjoint of the map $y\mapsto x\wedge y$. In determinant coordinates the quadratic form of the reduction of a $2n$-form $z$ on the vector $x$ is $\|R_x z\|^2$. The upper-bound statement used in Lean is the homogeneous inequality
$$
\|R_x z\|^2\leq C(m,n,K)\|x\|^2\|z\|^2.
$$
Sharpness means that some nonzero $x,z$ attain equality. The optimizing pair can depend on the cut.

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

For example at eight particles and fourteen orbitals the three-particle bound is $2$ in this normalization and $1/28$ after division by $\binom83$. At ten particles and fourteen orbitals the five-particle bound is $12/5$. At twelve particles and sixteen orbitals it is $20/7$.

## Rotating the degrees

Adjoint duality converts the upper bound to one on $\|x\wedge y\|^2$ for unit forms of degrees $p=K$ and $q=2n-K$. Write $r=2m-2n$ for the number of holes. Pairing with a unit $r$-form identifies the maximum with the largest squared absolute volume coefficient of $x\wedge y\wedge z'$. This quantity is invariant under permutations of $p,q,r$. The same symmetry is visible in the predicted value
$$
Y(a,b,c)=\frac{(a+b)!(a+c)!(b+c)!}{a!b!c!(a+b+c)!}
$$
at $a=\lfloor p/2\rfloor$, $b=\lfloor q/2\rfloor$, $c=\lfloor r/2\rfloor$. In particular two holes rotate to a degree-two input, where the two-particle inequality applies. Attaining examples come from the paired determinant construction with the appropriate unpaired labels for odd cuts. The project checks these examples in the full determinant coordinates.

## The eight-particle step

The main odd cut has degrees $(3,5,2c)$ with $c=m-4$. Take a maximizing pair of unit forms $y,x$ of degrees three and five and put $F=\|y\wedge x\|^2$. The proposed upper bound is $3(c+1)/(c+3)$. With $a_i$ denoting annihilation at orbital $i$, set
$$
T=\sum_i\|R_{a_i y}x\|^2,\qquad S=\sum_i\|y\wedge a_i y\|^2.
$$
Suppose $F$ exceeds the proposed bound. At a maximizing pair $R_yx=0$, since removing the component of $x$ in the image of multiplication by $y$ leaves the wedge unchanged by $y\wedge y=0$. The contraction identities and two comparison estimates in the proof then give
$$
(c+2)(F-1)\leq cT,\qquad 2(2+c)T\leq2(c+2)S,
$$
$$
3(c+1)c^2 T\leq
2(c+2)\big((c+1)^2(3-S+T)-(4c+3)F\big).
$$
The first comparison uses the rotated degrees $(3,2c,5)$, so it can use the very same maximum $F$. The second uses $(3,3,2c+2)$, controlled by the six-particle result. The third inequality above is the centered estimate after subtracting the component with coefficient $F/(c+1)$. These estimates are proved in the contraction modules and `lean/Eight.lean`.

Multiply the three inequalities by $3c(c+1)$, $(c+1)^2$ and $1$, respectively, and add. Both auxiliary sums cancel. The result is
$$
(3c+2)(c+2)\big((c+3)F-3(c+1)\big)\leq0,
$$
a contradiction. Swapping the inputs gives cut five, and the odd-to-even step gives cut four. The smaller sides are covered by the low-degree bounds.

## The last case in fourteen orbitals

The largest-ratio reduction in the project leaves a possible failure at degrees $(2b+1,2a+1,2c)$ with $2\leq a\leq b$ and $c\geq2$. If their sum is at most fourteen the only possibility is $(5,5,4)$. We describe the finite proof of the remaining estimate for unit five-forms $x,y$.

Use three labelled copies of the one-particle space. For a three-by-three matrix $M$ define
$$
P(M)=\langle v,\Lambda(M\otimes I)v\rangle,\qquad
v=x_0\wedge x_1\wedge y_2.
$$
Here $\Lambda$ applies the linear map to each occupied mode. Two additional polynomials use the triples $(x,x,\star y)$ and $(x,y,\star x)$ with the conjugate-linear Hodge star. Scaling the rows and columns fixes the margins of the exponent tables in each polynomial. Put
$$
A(z)=\begin{pmatrix}1&1&0\\-z&1&0\\0&0&1\end{pmatrix},
\qquad L=\begin{pmatrix}1&0&0\\0&1&1\\0&1&1\end{pmatrix}.
$$
For a maximizing pair, $G(z)=P(A(z))$ and $H(z)=P(A(z)L)$ obey $H=FG$ with $F=\|x\wedge y\|^2$. The coefficients of $G$ are nonnegative and its constant coefficient is one. Thus it suffices to prove
$$
12\mathcal A(G)-5\mathcal A(H)\geq0,\qquad
\mathcal A(G)=\sum_{j=0}^5\frac{[z^j]G}{\binom5j}.
$$

## What the certificate checks

The integer certificate expresses a positive multiple of this linear functional as 46 nonnegative terms plus 184 vanishing relations. The positive terms are Gram tests on the three polynomials. For margins $u,v$ of size $j$, their building block is the symmetric tensor kernel
$$
K_j(u,v)=\sum_{T\mathbf1=u,\,T^{\mathsf T}\mathbf1=v}\frac{M^T}{T!},
\qquad T!=\prod_{a,b}T_{ab}!.
$$
Removing one entry and summing over positions gives the recurrence for $jK_j$ from $K_{j-1}$. The tensor construction proves positivity of the resulting quadratic tests in the Fischer pairing. Particle-hole substitutions express all three coefficient arrays through the first one. The zero relations use transposition and the change of sign on exchanging the two equal odd-degree input copies.

To check coefficient lists exactly, the code packs integer coefficients in powers of $2^{512}$ with a strict bound on the combined absolute contributions. A least differing index in two equal encodings would give a nonzero difference divisible by $2^{512}$ and strictly smaller in absolute value. The certificate vectors, identities and bounds are included in Lean. The arithmetic is checked with `decide +kernel`.

The entry file states the eight theorems. For the fourteen-orbital certificate see `lean/FiveTests.lean`, `lean/FiveArrays.lean` and `lean/Fourteen.lean`. The general conjecture in arbitrary dimensions and particle counts is outside the result.

## Source material

- [Open Quantum Problems, Yang’s largest-eigenvalue conjecture for fermionic reductions](https://openquantumproblems.com/p/B26)
- [R. Reuvers, A quantitative de Finetti theorem for fermion pairs, Appendix D](https://arxiv.org/abs/2612.22877)
- [E. A. Carlen, E. H. Lieb and R. Reuvers, Entropy and entanglement bounds for reduced density matrices of fermionic states](https://arxiv.org/abs/1403.3816)
- [Lean entry module](lean/FermionBounds.lean)
