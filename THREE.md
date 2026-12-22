# Earlier reductions for six particles

[The joint measurement argument](SIX.md) proves the sufficient score bound at a maximizer. The stronger question for arbitrary orthonormal pairs remains separate.

Here $d$ is the number of orbitals, $N=6$ and $K=3$. In this case the target for the squared norm is

```math
L=2-\frac{4}{d-2}.
```

The question can be posed for two unit three-forms $u,v$. For a six-form state, a matrix element of the cut is its overlap with $u\wedge v$. Maximizing over the normalized state gives $\lVert u\wedge v\rVert$. Since $u\wedge u=0$, subtracting the component of $`v`$ along $u$ leaves the product unchanged. Thus the largest squared norm occurs for orthonormal $u,v$.

## The part that is proved

Write $A,B$ for their one-particle matrices of trace three and $P,Q$ for their two-particle matrices, also of trace three. The alternating expansion of the exterior product gives

```math
F=\lVert u\wedge v\rVert^2
=1-\mathrm{Tr}(AB)+\mathrm{Tr}(PQ)
=1+\frac{\lVert A-B\rVert_F^2-\lVert P-Q\rVert_F^2}{2}.
```

The third-order term drops out by orthogonality. For the last identity the complementary cuts of each pure state have the same nonzero eigenvalues. See [Goel, equation (4.16)](https://hexagonmath.org/pdf/2612.01753v1#page=13) for the alternating identity.

Choose an orbital basis diagonalizing $A-B$. Denote its entries by $x_i$ and the diagonal of $P-Q$ by $w_{ij}$ for $`i\lt j`$. Extend this array symmetrically with zero diagonal. The row sums are $2x_i$ because each occupied orbital in a determinant has two partners. Also $\sum_i x_i=0$. Write $D=d-2$ and $X=\sum_i x_i^2$. Expansion of squares gives

```math
\sum_{i\ne j}\big(Dw_{ij}-2(x_i+x_j)\big)^2
=D^2\sum_{i,j}w_{ij}^2-8DX.
```

Consequently $\lVert P-Q\rVert_F^2\ge 4X/D$. This proves $F\le L$ whenever $X\le 2$. The array inequality and this scalar implication are [verified in Lean](B26/Three.lean). The translation from the three-forms to those arrays is the mathematical argument above.

## The stronger unconditional inequality

Changing the orthonormal basis of the plane spanned by $u,v$ preserves $F$. Let $U,V$ be the matrices with rows indexed by an orbital and columns by a pair, obtained by contracting $u,v$ with each orbital. Set $`A=UU^*`$, $`B=VV^*`$, $T=UV^*$. Consider the three bases obtained from the original one by the identity, the real sum and difference, and the sum and difference with $iv$. Normalize the last two bases by dividing each vector by $\sqrt2$.

The corresponding three values of $X$ sum to

```math
S=\lVert A-B\rVert_F^2+\lVert T+T^*\rVert_F^2+\lVert i(T-T^*)\rVert_F^2
=\lVert A-B\rVert_F^2+4\lVert T\rVert_F^2.
```

If $S\le6$ universally, at least one basis satisfies $X\le2$, and the six-particle case follows. **The bound on S for arbitrary pairs is unproved here.** Exceeding six would defeat this sufficient condition alone.

A second useful test comes from $S=\lVert A+B\rVert_F^2+4(F-1)$. Indeed $\mathrm{Tr}(PQ)=\lVert T\rVert_F^2$. Each basis satisfies $F-1\le(1-4/D)X/2$. Summing those inequalities and substituting for $S$ gives

```math
F-1\le\frac{d-6}{2(d+6)}\lVert A+B\rVert_F^2.
```

In particular, a violation would require $`\lVert A+B\rVert_F^2\gt 2+16/(d-2)`$ for $`d\gt 6`$. The threshold is attained by the paired extremizers with a locked site. At $d=6$ the first bound already gives $F\le1$.

The script [three.py](scripts/three.py) optimizes $S$ on orthonormal pairs, with real and complex initial conditions. It checks both formulas for $F$ against the explicit signed exterior product at the first and last iterations. In the fixed runs for even dimensions 6 through 16 the score reached 6 to floating-point accuracy. The search provides no universal certificate.

## Reduction to the preceding odd dimension

Here is a further mathematical implication, outside the Lean formalization. Let $d\ge8$ be even. Suppose the maximum squared wedge norm on pairs of unit three-forms in dimension $d-1$ is at most $L_{d-2}$, where $L_j=2-4/(j-2)$. Then the maximum in dimension $d$ is at most $L_d$.

To see this, take maximizing unit forms $u,v$ in dimension $d$, which exist by compactness. Assume for contradiction that $`F\gt L_d`$. They are orthogonal, since removing the component of $`v`$ along $u$ and renormalizing would otherwise improve the product.

For any orbital, let $p,q,r$ be the occupations in $u,v$ and the normalized product $u\wedge v/\sqrt F$. Scale this orbital by $\sqrt t$ in both factors. The squared product norm after normalization is

```math
F\frac{1+(t-1)r}{(1+(t-1)p)(1+(t-1)q)}.
```

It is maximal at $t=1$, so $r=p+q$. In particular $A+B$ is the one-body matrix of the normalized six-form. Projecting away this orbital and applying the hypothesis in dimension $d-1$ yields

```math
F(1-r)\le L_{d-2}(1-p)(1-q)\le L_{d-2}(1-r/2)^2.
```

The ratio $(1-r/2)^2/(1-r)$ increases from $1$ to infinity on $[0,1)$ and equals $L_d/L_{d-2}$ at $r_0=4/(d-2)$. Thus every occupation is greater than $r_0$, including the case $r=1$. In an eigenbasis, $r_i^2\le(1+r_0)r_i-r_0$ and the occupations sum to six. Hence

```math
\lVert A+B\rVert_F^2\le 6-(d-6)r_0=2+16/(d-2).
```

This contradicts the necessary condition for a violation derived above. The odd-dimensional hypothesis used here is stronger than the bound obtained by merely embedding the smaller space in the even-dimensional one. Its proof for all odd dimensions remains missing.

## A sufficient inequality for an odd number of orbitals

The eleven-orbital estimate in [EIGHT.md](EIGHT.md) is within $1/500$ of the proposed value $3/2$. Here is an alternative route to the exact auxiliary result. The new inequality is unproved.

In odd dimension $d\ge9$, let $k=(d-3)/4$. For orthonormal three-forms use the matrices $A,B,P,Q,T$ above. Consider the inequality

```math
\lVert T\rVert_F^2=\mathrm{Tr}(PQ)\le k\,\mathrm{Tr}(AB). \tag{*}
```

It would suffice to have this at a maximizing plane in each of the three Pauli bases. To see this, write $F=\lVert u\wedge v\rVert^2$, $M=A+B$ and $P_0=\mathrm{Tr}(M^2)$. In orientation $j$ put $D_j=\mathrm{Tr}(A_jB_j)$. Then $(*)$ gives $D_j\ge (F-1)/(k-1)$. The sum $S$ of the three squared difference norms satisfies both

```math
S=3P_0-4\sum_jD_j,\qquad S=P_0+4(F-1).
```

Eliminating $P_0$ gives $S=6(F-1)+2\sum_jD_j$. The [proved joint measurement bound](SIX.md) at a maximum therefore implies

```math
6\ge S\ge\frac{6k}{k-1}(F-1),
\qquad F\le 2-\frac4{d-3}.
```

Equality is possible by leaving one orbital vacant in the even-dimensional construction.

### A special case of the proposed inequality

Suppose $u=e\wedge g$ with $e$ a unit orbital, and $g,v$ both supported on $e^\perp$. The only nonzero row of $T$ can be its $e$ row. Choose a unit vector $f\perp e$ so that this row has all its norm on $f$. Put $h=\iota_f v$. Then $\lVert T\rVert_F^2=|\langle g,h\rangle|^2$. The two-form $h$ lives on the odd-dimensional space $`\{e,f\}^\perp`$. Its skew matrix has even rank, at most $d-3$.

Let $G,H$ be the skew coefficient matrices of $g,h$ with both orders included. The trace of $H^*G$ is twice the overlap up to conjugation. Cauchy–Schwarz against the projection onto its range gives

```math
4|\langle g,h\rangle|^2\le (d-3)\lVert H^*G\rVert_F^2
=(d-3)\mathrm{Tr}(GG^* HH^*).
```

The one-body matrix of $u$ dominates $`GG^*`$ and that of $`v`$ dominates $`HH^*`$. For the latter, annihilation by any orbital anticommutes with $`\iota_f`$, which is a contraction. This proves $(*)$ in this special case. For general forms, controlling the sum of the different rows of $T$ with the same trace budget is the remaining difficulty.

[The numerical search](scripts/transition.py) uses orthonormal pairs with both real and complex coefficients, including small perturbations of the equality examples. Across 24 runs per dimension in 9, 11 and 13 orbitals, the largest excess was below $2\times10^{-15}$ in [the recorded run](results/transition.txt). Such a search gives no upper-bound certificate. A failure of this sufficient inequality would leave the original conjecture undecided.
