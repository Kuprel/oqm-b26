# Eight particles and the three-particle cut

The [sharp proof for every even dimension](EIGHTPROOF.md) supersedes the intermediate estimates in this note. For eight particles in twelve orbitals, the final estimate below gives $`9/5\le F_{\max}\lt 37/20`$. Lean verifies the lower bound, the orbital reductions, the exterior-square inequality and the final arithmetic. The upper bound still uses intermediate results from the written argument.

For $d=2s+2$ orbitals and eight particles, the target at the three-particle cut is $L=3(s-2)/s$. This follows from the [odd formula in Reuvers, Appendix D.6](https://arxiv.org/pdf/2612.22877v1#page=40). At twelve orbitals the target is $9/5$, or $9/280$ as a probability. The sharp upper bound at this cut also proves the four-particle bound by [the parity reduction](PARITY.md). Complementary cuts have the same nonzero spectra on pure inputs.

## A reduction at an extremum

Let $x,y$ be unit three- and five-forms, with $F=\lVert x\wedge y\rVert^2$. Write $A,B$ for their one-particle matrices and $P,Q$ for their two-particle matrices. Their traces are $3,5,3,10$ in that order. Use $\Gamma_j$ for the trace-$`\binom Nj`$ marginal. The [alternating identity](https://hexagonmath.org/pdf/2612.01753v1#page=13) gives

```math
F=1-\mathrm{Tr}(AB)+\mathrm{Tr}(PQ)-\langle x,\Gamma_3(y)x\rangle.
```

At a maximizing pair the last term vanishes. Indeed, $y$ must be orthogonal to every $x\wedge h$ with $h$ a two-form. Projecting off that entire subspace preserves the product since $x\wedge x=0$, and reducing the norm would allow a strict improvement by renormalizing. The final expectation is the squared norm of this contraction and is therefore zero. Also $A+B\le I$ by the [occupation argument](B26/Maximum.lean).

Choose $a=2(s-2)/(s-1)$ and put $D=Q-aP$. Its orbital contraction is $R=4B-2aA$, and its trace is $T=10-3a$. In a basis diagonalizing $R$, write $r_i$ for its diagonal entries and $w_{ij}$ for the diagonal of $D$ on occupied pairs. Then $\sum_{j\ne i}w_{ij}=r_i$ and $\sum_i r_i=2T$. The least possible sum of squares of these diagonal pair entries is attained by

```math
w^*_{ij}=\frac{r_i+r_j-2T/(d-1)}{d-2},\qquad i\ne j.
```

Indeed this array has the required row sums, and its inner product with any perturbation of zero row sums vanishes. Consequently

```math
\lVert D\rVert_F^2\ge \sum_{i<j}(w^*_{ij})^2=
\frac{\lVert R\rVert_F^2-2T^2/(d-1)}{d-2}.
```

Define the nonnegative residual $J$ to be the difference between the leftmost and rightmost terms. Using $\lVert P\rVert_F^2=\lVert A\rVert_F^2$ by complementary cuts and expanding $\lVert Q-aP\rVert_F^2$ gives the following exact identity at a maximum.

```math
2a(F-1)=\lVert Q\rVert_F^2+a^2\lVert A\rVert_F^2
-2a\,\mathrm{Tr}(AB)
-\frac{\lVert4B-2aA\rVert_F^2-2(10-3a)^2/(d-1)}{d-2}-J.
```

## A concrete inequality in twelve orbitals

Here $s=5$ and $a=3/2$. The maximum is at most $9/5$ if and only if the maximizing pair satisfies

```math
\lVert Q\rVert_F^2-\frac85\lVert B\rVert_F^2+
\frac{27}{20}\lVert A\rVert_F^2-\frac35\mathrm{Tr}(AB)-J\le\frac{37}{20}.
```

The coefficient $a$ was chosen to make $J=0$ at Yang’s example. To see this take two reserved orbitals $e,f$ and the normalized uniform pair form $g$ on the ten remaining orbitals. Take $x=e\wedge g$ and $y$ proportional to $f\wedge g\wedge g$. On the space of pairs, let $N_e,N_f$ be the projections onto pairs containing the indicated orbital. Direct counting yields

```math
Q-\tfrac32P=\tfrac1{10} I-\tfrac25N_e+\tfrac3{10}N_f.
```

This is diagonal with entries of the minimizing form, giving zero residual. The calculation is checked using [rational arithmetic in determinant coordinates](scripts/eight.py).

**Obstacle.** Dropping $J$ and using just $A+B\le I$ cannot suffice. For disjoint Slater determinants the last displayed inequality without $J$ would require $121/20\le37/20$. They have $F=1$ and are far from maximizing. The six-particle proof can rotate $x,y$ in a single two-dimensional plane to improve the estimate. Here the degrees differ, so those rotations do not preserve particle number. One route is to use more of the extremality conditions to control the residual.

## An upper bound below two

The following argument gives a separate estimate in twelve orbitals. It uses the [six-particle theorem](B26/Six.lean) in dimension eleven, including its validity as an upper bound in odd dimension. The refinement and the transfer in this section have not been formalized.

### A weighted estimate for eleven orbitals

Write $H$ for the maximum of $\lVert u\wedge v\rVert^2$ over unit three-forms in dimension eleven. The [six-particle argument](SIX.md) gives $H\le14/9$. If $H\le3/2$ we already have the desired upper estimate. Otherwise put $a=H/(3/2)-1$, so $`0\lt a\le1/27`$.

Take the three Pauli bases at a maximizing plane as in Section 2 of SIX.md. For each axis and each eigenvector of its difference matrix, write $p,q$ for the two occupations, $r=p+q$, and $z=|p-q|/r$ when $`r\gt 0`$. Put $z=0$ when $r=0$. Summations below include all eleven outcomes on each of three axes. Retaining the true marginal $r/6$ in Cauchy–Schwarz, in place of its upper bound $1/6$, yields

```math
\sum r=18,\qquad W=\sum r z^2\le6,\qquad S=\sum r^2 z^2.
```

Here $S$ is the sum of the three squared matrix norms. Specifically $r z^2=(p-q)^2/r$ is at most six times the sum of $p_\omega b_j(\omega)^2$ over the corresponding outcomes. The zero-mass case contributes zero.

In each such direction, exchange the two forms if needed so $p\ge q$. By [the one-orbital inequality (3)](ESTIMATES.md), $ap\le q(1-r)$. Its two-form constant on the remaining ten orbitals is $2-2/4=3/2$. For positive $r$ it follows that $`z\lt 1`$ and

```math
r\le1-a\frac{1+z}{1-z}.
```

For $`0\le z\lt 1`$, the following exact factorization gives a linear lower bound in $z^2$.

```math
(1-z)\left(z^2\frac{1+z}{1-z}-\frac{61}9 z^2+\frac{64}{63}\right)
=\left(z-\frac47\right)^2\frac{70z+28}9.
```

Multiply the bound on $r$ by $rz^2$ and sum. Since $1-61a/9$ is positive,

```math
S\le(1-61a/9)W+18a\frac{64}{63}
\le6\left(1-\frac{235}{63}a\right).
```

The pair-occupation contraction gives $H-1\le5X/18$ for each axis, where $X$ is that axis’s squared difference norm. Averaging gives $H-1\le5S/54$. Substitution of $H=3(1+a)/2$ now implies

```math
a\le\frac{63}{4051},\qquad H\le\frac{6171}{4051}.
```

### Transfer to eight particles in twelve orbitals

In eleven orbitals the maximum squared product of a three-form and a five-form is also $H$. Indeed it is the maximum squared volume coefficient of the product of three unit forms of degrees $3,5,3$. Optimizing the last form gives the first formulation, and optimizing the middle one gives $H$. The pairing of complementary degrees is isometric on determinant coordinates up to signs and complex conjugation.

Now choose unit forms $x,y$ of degrees three and five in twelve orbitals. Choose an orbital basis in which $x$ has constant occupation $1/4$. One obtains such a basis by applying the normalized discrete Fourier matrix to a basis diagonalizing $A$. Write $q_i$ for the occupation in $y$. Projecting away orbital $i$ commutes with taking the exterior product. Each resulting squared product norm is bounded by $H(3/4)(1-q_i)$. Summing over the twelve deleted orbitals counts each output determinant four times, and $\sum_i q_i=5$. Thus

```math
4\lVert x\wedge y\rVert^2\le\frac{21}4H,
\qquad
\frac95\le F_{\max}\le\frac{129591}{64816}<2.
```

The [exact checks](scripts/eight.py) verify the coefficients of the factorization and the rational endpoint computations. This leaves a gap of less than $0.2$ in the trace-56 convention.

## Refinement to $`9/5\le F_{\max}\lt 19/10`$

Here $d=12$. Work with a maximizing triple of unit forms $x,y,z$ of degrees $3,5,4$ for the squared volume coefficient, and put $F=F_{\max}$. The product of any two inputs has squared norm $F$, since one could otherwise improve the third input. In particular $\lVert x\wedge z\rVert^2=F$. Use $C$ for the trace-four one-particle matrix of $z$, and $D_z$ for its trace-six pair matrix.

For any orbital write $p,q,c$ for its respective occupations. Scaling this orbital in the volume product gives $p+q+c=1$ by the same stationarity argument as in SIX.md. Equivalently $A+B+C=I$. The normalized product $x\wedge y$ has occupation $p+q$ by the two-input version, so the part excluding this orbital has squared norm $Fc$.

### Step 1. A second contraction

Apply the alternating expansion to $x,z$ and discard the nonpositive third-order term. Apply it also to $z,z$ where symmetry of complementary cuts gives $\lVert z\wedge z\rVert^2=2-2\lVert C\rVert_F^2+\lVert D_z\rVert_F^2$. By the [odd-to-even inequality](PARITY.md), $\lVert z\wedge z\rVert^2\le(4/3)F$, using $N=8,d=12,K=4$.

The matrix $D_z-2P$ has trace zero and one-orbital contraction $3C-4A$. The diagonal argument above gives

```math
\lVert D_z-2P\rVert_F^2\ge\frac1{10}\lVert3C-4A\rVert_F^2.
```

Combining these facts yields

```math
\begin{aligned}
4F&\le4-4\mathrm{Tr}(AC)+\lVert D_z\rVert_F^2
 +4\lVert A\rVert_F^2-\tfrac1{10}\lVert3C-4A\rVert_F^2,\\
80F&\le60+33\mathrm{Tr}(C^2)+72\mathrm{Tr}(A^2)-48\mathrm{Tr}(AC).
\end{aligned}
```

### Step 2. Assume $F\ge19/10$

By the eleven-orbital bound $H$ above, deleting a single orbital gives $Fc\le H(1-p)(1-q)=H(c+pq)$. Hence

```math
pq\ge t c,\qquad t=247/1000<\frac{19/10}{6171/4051}-1.
```

The other component obeys $Fp\le (9/5)(p+q)(1-q)$. To prove it, split $x=x_0+e\wedge x_1$ and $y=y_0+e\wedge y_1$. Vary the coefficient on $e\wedge x_1$ alone and apply stationarity and Cauchy–Schwarz as in [the earlier one-orbital estimate](ESTIMATES.md). This gives $(Fp)^2\le F(p+q)\lVert x_1\wedge y_0\rVert^2$. On the remaining eleven orbitals, a two-form times a five-form has squared factor at most $9/5$. In the skew normal form of the two-form there are five pair sites and a leftover orbital. With two full pairs in the five-form the factor is at most $3(5-2)/5=9/5$ by the paired bound. With one or zero full pairs the factor is at most $2(5-1)/5$ or one respectively. The distinct sets of singles give orthogonal outputs. This proves the estimate after division by $Fp$ when $`p\gt 0`$, and the case $p=0$ is immediate.

Consequently $qc\ge p/18$. Since $4pq\le(1-c)^2$ and $4qc\le(1-p)^2$, we have for every orbital

```math
p\le M=0.63,\qquad c\le L=0.385.
```

In particular $\mathrm{Tr}(C^2)\le4L$ and $\mathrm{Tr}(AC)\ge3L-M(12L-4)=0.7644$. The latter follows from $\mathrm{Tr}((MI-A)(LI-C))\ge0$.

### Step 3. Bound the purity of the three-form

The inequality $pq\ge tc$ implies $c\le h(p)=p(1-p)/(p+t)$. Choose an eigenbasis for $A$ and write $u=1/6$. There is an exact tangent remainder

```math
h(u)+h'(u)(p-u)-h(p)=\frac{t(1+t)(p-u)^2}{(u+t)^2(p+t)}.
```

Sum over the twelve orbitals using $\sum c=4$, $\sum p=3$ and $p\le M$. It follows that

```math
\mathrm{Tr}(A^2)\le
6u-12u^2+\frac{(M+t)(u+t)^2}{t(1+t)}
\left[12h(u)+(3-12u)h'(u)-4\right]<1.071.
```

Step 1 now gives $`80F\le60+33(1.54)+72(1.071)-48(0.7644)\lt 152`$, contradicting the assumption in Step 2. The [rational checker](scripts/eight.py) verifies these constants. The remaining interval for the probability is $[9/280,19/560)$, a gap of less than 0.179 percentage points. The argument uses the six-particle bound and the parity theorem. The refinement itself is outside Lean.

## Refining the eleven-orbital estimate to $`H\lt 751/500`$

In the three measurement bases above keep $W=\sum rz^2\le6$ and $S=\sum r^2z^2$. Write $M$ for the sum of the one-particle matrices of the two maximizing three-forms and $P_0=\mathrm{Tr}(M^2)$. Section 5 of [SIX.md](SIX.md) gives $S=P_0+4(H-1)$. This identity holds before imposing equality in the six-particle bound. Indeed the first difference contributes $\lVert A-B\rVert_F^2$ and the two off-diagonal axes together contribute $4\mathrm{Tr}(PQ)$. The alternating identity gives the stated sum.

In each of the three bases, the $r$ values are diagonal entries of $M$. Summing their squares gives at most $3P_0$ across the three bases. Thus

```math
12(H-1)\le 3S-\sum r^2.
```

Suppose $H\ge751/500$. Put $b=1/750$, so $H/(3/2)-1\ge b$. The one-orbital comparison already used above gives $(1-r+b)z\le1-r-b$. This holds also at $r=0$, where $z=0$. For each outcome we claim

```math
(3r-64/25)rz^2\le(r-17/40)^2.
```

If $3r\le64/25$ the left side is nonpositive. Otherwise $v=1-r$ satisfies $b\le v\le3/20$. Substitute $z\le(v-b)/(v+b)$ and clear the denominator. The difference between the two sides, with the right side first, is

```math
\begin{aligned}
&(1-v-17/40)^2(v+b)^2-
(3(1-v)-64/25)(1-v)(v-b)^2\\
&=v\left(\frac{860957}{450000000}-\frac{1094567}{9000000}v+
\frac{3001}{1500}v^2\right)
+2v^3(3/20-v)+\frac7{48000}(v-b).
\end{aligned}
```

The quadratic has negative discriminant and positive leading coefficient. All three terms are nonnegative. Sum the claim over the 33 outcomes and use $\sum r=18$ to get

```math
12(H-1)\le\frac{64}{25}W-\frac{17}{20}(18)+33(17/40)^2
\le\frac{9633}{1600}<12(751/500-1).
```

This proves the improved bound. The conditional Lean theorem `eleven_score` checks the quartic inequality and summation. The orbital comparison is proved in `eleven_direction`. The three-basis identity and the weighted measurement sum still need to be connected to this certificate in Lean.

## Refinement to $`9/5\le F_{\max}\lt 37/20`$

Retain the maximizing triple $x,y,z$ of degrees $3,5,4$, its squared value $F$ and the matrices $A,C,P,D_z$ above. The [direct equality witness](B26/SlaterWitness.lean) supplies the lower bound. The proof of the upper estimate below is partly formalized.

### Keeping the purity in the exterior square

Set $G=\lVert z\wedge z\rVert^2$ and $C_2=\mathrm{Tr}(C^2)$. Work in an eigenbasis of $C$, with $c_i$ the occupation of orbital $i$. Decompose $z=e_i\wedge z_i+z_0$, where $z_i$ and $z_0$ omit that orbital. Contraction of $z\wedge z$ by $e_i$ gives $2z_i\wedge z$. Since $z_i$ has degree three, $z_i\wedge z_i=0$, so this equals $2z_i\wedge z_0$. By [duality](B26/Dual.lean) the squared product of degrees three and four is bounded by $F$ times the squared input norms. Sum over $i$ to obtain

```math
8G\le4F\sum_i c_i(1-c_i)=4F(4-C_2).
```

[The Lean proof](B26/SelfProduct.lean) works in any orbital frame. The trace estimate $C_2\ge4/3$ recovers the earlier $G\le4F/3$. Retaining $C_2$ makes the next estimate stronger.

### Pair contraction with a different coefficient

Let $a=17/10$. Apply the diagonal contraction inequality from the first section to $D_z-aP$, whose one-body contraction is $3C-2aA$ and whose trace is $6-3a$. Use the alternating expansion of $x\wedge z$ and drop its nonpositive last term. With $A_2=\mathrm{Tr}(A^2)$ and $R=\mathrm{Tr}(AC)$ this gives

```math
2a(F-1)\le\lVert D_z\rVert_F^2+a^2 A_2-2aR
-\frac{9C_2+4a^2 A_2-12aR-2(6-3a)^2/11}{10}.
```

Insert $\lVert D_z\rVert_F^2=G-2+2C_2$ and the new estimate on $G$. Collecting terms gives

```math
\frac75(F-1)\le
\left(\frac{11}{10}-\frac F2\right)C_2+
\frac{867}{500}A_2-\frac{34}{25}R+\frac{81}{5500}.
```

### A single bound on the two traces

Suppose $F\ge37/20$. For every orbital the same two comparisons as in Step 2 above give

```math
Fc\le\frac{751}{500}(c+pq),\qquad
Fp\le\frac95(p+qc),\qquad p+q+c=1.
```

The second comparison can use [pair_odd](B26/TwoHoles.lean) in twelve orbitals with both integer parameters equal to two, since forms on the eleven remaining orbitals embed isometrically by giving the deleted orbital coefficient zero. Thus $pq\ge tc$ for $t=23/100$ and $qc\ge p/36$. By $4pq\le(1-c)^2$ and $4qc\le(1-p)^2$,

```math
c\le2/5,\qquad p\le M=18/25,\qquad (p+t)c\le p(1-p).
```

In an eigenbasis of $C$ this gives $C_2\le 4(2/5)$. Now take an eigenbasis of $A$, so $\sum_i p_i^2=A_2$ and $\sum_i p_ic_i=R$. Define

```math
L(p,c)=\frac{1547}{5750}+\frac{6211477}{6365250}p
-\frac{67318453}{50922000}c.
```

The following polynomial identity yields an affine bound on the two terms together.

```math
\begin{aligned}
&(p+t)\left[L(p,c)-\frac{867}{500}p^2+\frac{34}{25}pc\right]\\
&=\left(\frac{67318453}{50922000}-\frac{34}{25}p\right)
\left[p(1-p)-(p+t)c\right]+\frac{1547}{500}(M-p)(p-1/6)^2.
\end{aligned}
```

All factors on the right are nonnegative. Summing the resulting inequality over twelve orbitals uses only $\sum p_i=3$ and $\sum c_i=4$. Hence

```math
\frac{867}{500}A_2-\frac{34}{25}R\le\frac{2210221}{2546100}.
```

Together these imply the contradiction

```math
\frac75\left(\frac{37}{20}-1\right)\le
\frac{7}{40}\frac85+\frac{2210221}{2546100}+\frac{81}{5500}
=\frac75\left(\frac{37}{20}-1\right)-\frac{3807809}{140035500}.
```

The resulting interval for the probability is $[9/280,37/1120)$, a gap of $1/1120$ or about 0.0893 percentage points.

## Scope of the Lean proof

The unrestricted lower bound follows from [slater_attained](B26/SlaterWitness.lean). In fact the upper bound also holds for any test three-form with one fully occupied orbital, for arbitrary even $N$ and $d$. To see this write $x=e\wedge g$ with $e$ unit and $g$ supported on its orthogonal complement. Then $\lVert g\rVert=\lVert x\rVert$, and $\lVert x\wedge y\rVert\le\lVert g\wedge y\rVert$. The two-form bound with $y$ of degree $N-3$ gives exactly the required value. See `occupied_three` below.

[EightEstimate.lean](B26/EightEstimate.lean) contains the following steps.

| Lean declaration | What it establishes |
|---|---|
| `vacant_bound` | A reflection sends any vacant orbital to a coordinate direction, which can then be removed without changing the norms. |
| `occupied_three` | The three-particle bound holds whenever the test vector has a fully occupied orbital. |
| `best_delete`, `best_split` | The two one-orbital inequalities follow from the appropriate smaller exterior bounds. |
| `eleven_split`, `eleven_direction` | The ten-orbital theorem gives the comparison with factor $3/2$ and its consequence for $r,z$. |
| `eleven_score` | Given the weighted measurement and purity estimates, the 33 outcomes force $`H\lt 751/500`$. |
| `eight_split`, `eight_marginal` | The two-form theorem gives the $9/5$ comparison. The two orbital estimates follow together given the eleven-orbital bound. |
| `upper_of_marginals` | The orbital estimates and the pair-matrix inequality, together with [square_purity](B26/SelfProduct.lean), imply $`F\lt 37/20`$. |

The argument from a maximizing pair to the three-basis sums in eleven orbitals, and the pair-matrix expansion, contraction and basis identifications in twelve orbitals, still require formalization. The proposed sharp $9/5$ upper bound remains open in this work.
