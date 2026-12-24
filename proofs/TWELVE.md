# Ten and twelve particles in any even dimension, checked in Lean

For up to twelve particles in any even number $2m$ of orbitals Yang's value is the exact maximum at every cut. These are `FermionBounds.all_twelve`, `FermionBounds.sharp_ten` and `FermionBounds.sharp_twelve`. Their proof uses no program outside Lean. The only hard cut is $K=5$. With trace $\binom NK$ the maximum there is
```math
\frac{6(m-4)(m-3)}{(m-2)(m-1)}\quad(N=10),\qquad
\frac{10(m-5)(m-4)}{(m-2)(m-1)}\quad(N=12).
```

## Reduction

Let there be $2c$ holes, so $c=m-5$ or $c=m-6$. It suffices to bound $`F=\|x\wedge y\|^2`$ for a maximizing pair of unit forms of degrees $5$ and $q$, with $q=5$ for ten particles and $q=7$ for twelve ([ParticleRange.lean](../lean/ParticleRange.lean)). For $c\le1$ complementation reduces the claim to the two-particle bound. Each of the two proofs then treats all larger $c$ at once, starting from $`c_0`$ and writing $`c=c_0+t`$ with an integer $t\ge0$.

| Particles | $q$ | $`c_0`$ | Target $Y=U/V$ |
|---:|---:|---:|---|
| 10 | 5 | 3 | $`6(t+4)(t+5)\,/\,(t+6)(t+7)`$ |
| 12 | 7 | 2 | $`10(t+3)(t+4)\,/\,(t+6)(t+7)`$ |

For ten particles $c=2$ is the case of fourteen orbitals, which has its own proof.

The three copies $(x,x,y)$ give a polynomial $P$ in a $3\times3$ matrix, and complementing one input gives two more, $`P_2`$ and $`P_0`$ ([COLOR.md](COLOR.md)). Their coefficients are indexed by tables of nonnegative integers with fixed margins. With the matrices $`A_z`$ and $J$ of [FIVE.md](FIVE.md), let $`g_k`$ and $`h_k`$ be the coefficients of $z^k$ in $`P(A_z)`$ and $`P(A_zJ)`$. At a maximum $`h_k=Fg_k`$ for each $k$, all $`g_k\ge0`$ and $`g_0=1`$.

## The certificates

For products $`T_1,T_2,\dots`$ of three symmetric tensors, the pairings $`V_{ij}`$ of $P$ (or of $`P_2`$, $`P_0`$) with $`T_i\otimes T_j`$ form a positive matrix. A certificate is an identity
```math
\sum_{\text{families}}\ \sum_{i,j}M_{ij}(t)\,V_{ij}
=\sum_{k=0}^2\alpha_k(t)\big(U(t)\,g_k-V(t)\,h_k\big)
```
of linear forms in the coefficients of $P$. Each $M(t)$ is a sum $`M_0(t)+t\,M_1(t)`$ in which both parts have the shape $`W(t)^{\mathsf T}\,N\,W(t)`$, with $W$ an integer matrix polynomial in $t$ and $N$ a constant positive integer matrix. The polynomials $`\alpha_k`$ have nonnegative coefficients and $`\alpha_0(0)>0`$. So the left side is nonnegative for every $t\ge0$, and the right side is $(Y-F)$ times a positive number. Hence $F\le Y$.

The families are listed by the degrees of their three slots at $t=0$, with the number of tables in parentheses.

| Polynomial | Ten particles | Twelve particles |
|---|---|---|
| $P$ | $(10,4,1)$ (21), $(8,7,0)$ (12) | $(11,6,0)$ (10) |
| $`P_2`$ | $(15,5,1)$ (13), $(12,8,1)$ (6) | $(16,2,1)$ (3), $(14,4,1)$ (9), $(13,6,0)$ (5), $(12,6,1)$ (10), $(10,9,0)$ (2) |
| $`P_0`$ | $(15,6,0)$ (11), $(13,8,0)$ (7), $(16,4,1)$ (10), $(14,6,1)$ (23) | $(15,6,2)$ (34), $(14,8,1)$ (22), $(13,10,0)$ (7) |

For $`P_2`$ and $`P_0`$ the first degree grows by $2t$. The $`\alpha_k`$ have degree one for ten particles and two for twelve.

## Why one computation covers every size

Only the last entry of a table grows with the number of holes. The second and third slots of each test contain at most one particle of that color between them. Hence the multinomial factor of the last entry is either $1$ or the entry itself, which is $2t$ plus a constant plus the sum of the four entries in the opposite corner. The constant is $1$ for ten particles and $-1$ for twelve. Every $`V_{ij}`$ is therefore linear in $t$ ([GrowingTables.lean](../lean/GrowingTables.lean)). The substitution that expresses the coefficients of $`P_2`$ and $`P_0`$ through those of $P$ does not depend on $t$ ([Corner.lean](../lean/Corner.lean)).

Both sides are now polynomials in $t$ whose coefficients are integer linear forms. The code gives the coefficient of $t^d$ in position $n$ the place $n+756d$ and substitutes $2^{1024}$ for the place variable. A bound on the sizes of all coefficients excludes carries, so equality of two integers proves the identity ([SizeCode.lean](../lean/SizeCode.lean)).

## Where each step is in Lean

| Step | File |
|---|---|
| Positive pairings, and matrices that are a square plus a diagonally dominant remainder | [GramMatrix.lean](../lean/GramMatrix.lean) |
| Polynomials in $t$ and their encoding | [SizeCode.lean](../lean/SizeCode.lean) |
| Tables with a growing last entry | [GrowingTables.lean](../lean/GrowingTables.lean) |
| From the integer identity to $F\le Y$ | [SizeGap.lean](../lean/SizeGap.lean) |
| Ten particles, data and checks | `SizeTests*.lean`, `SizeCheck*.lean`, `SizeMove*.lean`, [SizeRelations.lean](../lean/SizeRelations.lean) |
| Twelve particles, data and checks | `TwelveTests*.lean`, [TwelvePartsS1.lean](../lean/TwelvePartsS1.lean), `TwelveCheck*.lean`, `TwelveMove*.lean`, [TwelveRelations.lean](../lean/TwelveRelations.lean) |
| The theorems | [TenParticles.lean](../lean/TenParticles.lean), [TwelveParticles.lean](../lean/TwelveParticles.lean) |

A numerical solver suggested the matrices, which were then replaced by exact integers. The proof does not depend on how they were found.
