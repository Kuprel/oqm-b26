# The sharp bound through fourteen orbitals

The [largest-ratio theorem](B26/NoThree.lean) reduces a possible failure
to degrees $2b+1,2a+1,2c$ with $2\le a\le b$ and $2\le c$.
With at most fourteen orbitals their sum forces $a=b=c=2$.
Thus the entire question in this range comes down to

```math
\|x\wedge y\|^2\le \frac{12}{5}\|x\|^2\|y\|^2,
\qquad x,y\in\Lambda^5\mathbb C^{14}.
```

The proof uses the [three-color construction](COLOR.md) with $P,Q,S$
formed from $(x,x,y)$, $(x,x,\star y)$ and $(x,y,\star x)$.
Write $g_T$ for the real part of the coefficient of table $T$ in $P$.
The two other polynomials have coordinates $q_T,s_T$.
The scaling identity fixes both margins at $(5,5,5)$ for $P$ and
$(5,5,9)$ for $Q,S$. The [formal expansion](B26/TableExpansion.lean)
uses polynomial extensionality over $\mathbb C$ to prove this from the
scaling identity. There are 231 possible tables for $P$ and 300 for
each of $Q,S$.

## The linear inequality

Let

```math
A(z)=\begin{pmatrix}1&1&0\\-z&1&0\\0&0&1\end{pmatrix},
\qquad
L=\begin{pmatrix}1&0&0\\0&1&1\\0&1&1\end{pmatrix}.
```

For $G(z)=P(A(z))$ and $H(z)=P(A(z)L)$ define
$\mathcal A(G)=\sum_{k=0}^5 [z^k]G/\binom5k$.
At a normalized maximizing pair, the [mixing identity](B26/ColorMix.lean)
gives $H=FG$, where $`F=\|x\wedge y\|^2`$. The polynomial $G$ has
nonnegative coefficients and constant term one. It suffices to prove
$12\mathcal A(G)\ge 5\mathcal A(H)$.

Define the integer

```math
D(T)=\frac{10(-1)^{T_{10}}}{\binom{5}{T_{10}}}
\left(12\,\mathbf1_{T_{02}=T_{12}=T_{20}=T_{21}=0}
      -5\,\mathbf1_{T_{20}=0}\right).
```

By [coefficient extraction](B26/FiveGap.lean) the functional
$\sum_T D(T)g_T$ is $50((12/5)\mathcal A(G)-\mathcal A(H))$.
The [certificate](B26/Fourteen.lean) writes a positive integer multiple
of this functional as a sum of 46 nonnegative terms and 184 zero
relations. This proves the stronger averaged inequality under the
polynomial hypotheses alone.

## The nonnegative terms

For a pair of rows $u,v$ of size $n$ use the matrix coefficient

```math
K_n(u,v)=\sum_{T:\,T\mathbf 1=u,\ T^t\mathbf 1=v}\frac{M^T}{T!},
\qquad T!=\prod_{i,j} T_{ij}!.
```

A value is zero if either size is wrong. The recurrence

```math
n K_n(u,v)=\sum_{i,j:\,u_i v_j>0} M_{ij}\,
K_{n-1}(u-e_i,v-e_j)
```

counts each $M^T/T!$ with multiplicity $\sum T_{ij}=n$.
Starting with the empty tensor, this constructs a positive tensor kernel.
See [ColorSymmetric.lean](B26/ColorSymmetric.lean).

A test vector has integer components $w_B$ indexed by tables $B$
with common row sums $\nu$ and the required column sums.
Take the tensor product of three kernels, with the rows of $B,C$
as their arguments. Pair its quadratic form at $w$ with $P,Q$ or $S$
in the Fischer product. For $P$ this gives

```math
\sum_{B,C}w_B w_C\!
\sum_{T_0,T_1,T_2}
 \frac{(T_0+T_1+T_2)!}{T_0!T_1!T_2!}\,g_{T_0+T_1+T_2}\ge 0.
```

Here the margins of $T_j$ are the $`j`$th rows of $B,C$.
[ColorGram.lean](B26/ColorGram.lean) proves divisibility and nonnegativity.
[FiveTests.lean](B26/FiveTests.lean) supplies every vector and its
positive integer multiplier. The code checks all ordered pairs of
components, including both orders of each off-diagonal pair.

## Returning to one polynomial

For a table $V$, let $V'$ denote its upper-left two-by-two corner.
The margins recover the five omitted entries. In the particle–hole
identity set the last row and column to ones and the upper-left
corner to $-X$. In $P$ the corner becomes $-(X+\mathbf1\mathbf1^t)$
and the first two entries of the last row become $-1$. Their
combined sign is positive because the first two column sums total ten.
Taking coefficients in the four variables gives

```math
q_V=(-1)^{|V'|}\sum_T
       \Big(\prod_{i,j<2}\binom{T_{ij}}{V_{ij}}\Big)g_T.
```

For $s_V$ first interchange rows 1 and 2 and columns 1 and 2
of $T$. [Corner.lean](B26/Corner.lean) proves these formulas by
successive univariate coefficient extraction. [FiveArrays.lean](B26/FiveArrays.lean)
checks the integer arrays before and after both substitutions.
The last 184 terms vanish because $g_{T^t}=g_T$ and exchanging
columns 0 and 1 negates $g_T$. Both relations follow from the
[Hermitian and exchange laws](B26/TableRelations.lean).

## How Lean checks the arithmetic

A pair $(a,b)$ with $a+b\le 5$ has the unique number
$i=a+b(13-b)/2$ between zero and twenty. Encode the two rows of
a corner by $j=i_0+21i_1$. Summing $z_j 2^{512j}$ collects a
coefficient list with signed integers $z_j$ into one integer.
An accompanying bound tracks the sum of absolute contributions.
When comparing two lists, the combined bound must be strictly
less than $2^{512}$. A nonzero difference at the least index where
they differ would then be a nonzero integer of absolute value
less than $2^{512}$ divisible by $2^{512}$. This proves exact
equality of the linear forms. See [IntegerEncoding.lean](B26/IntegerEncoding.lean).

The integer literals are intermediate values that Lean recomputes.
The checks use `decide +kernel`. The final theorem has no certificate
hypothesis and no dependency on a search program, external arithmetic
checker or custom axiom.
