# The sharp three-particle bound in even dimension

This proves the three-particle case of [B26](https://openquantumproblems.com/p/B26). It uses the [fourteen-orbital theorem](../paper.md) as a finite base case. Lean checks the whole argument as [`B26.Fock.three_sharp`](../lean/ThreeSharp.lean), and the [last section](#where-each-step-is-in-lean) lists the module for each step. The argument does not cover the higher odd cuts.

**Claim.** For $d=2m$, $N=2n$ and $4\le N\le d$, the largest possible eigenvalue of the three-particle reduced density matrix of trace $\binom N3$ is
```math
\frac{(n-1)(m-n+1)}{m-1}.
```
The [odd-to-even implication](../lean/Parity.lean) then gives the sharp four-particle bound as well. Exchanging the two factors gives the cuts that leave at most four particles (`B26.Fock.sharp_through_four`). Attainment at every cut is in [SlaterWitness.lean](../lean/SlaterWitness.lean).

The key point is to use two different measures of concentration of a three-form. A commutator estimate forces one orbital to have high occupation. On deleting that orbital, a product with a two-form is within a **quadratic** error of its optimum. This controls the spread of the two-form's coefficients. The resulting purity estimate contradicts the necessary conditions at a maximum.

## Setting

By [`B26.Fock.density_iff`](../lean/Density.lean), the largest eigenvalue of the three-particle matrix at trace $\binom N3$ is the maximum of $`\|y\wedge x\|^2`$ over unit forms $y,x$ of degrees $3$ and $N-3$. Mixed states follow by convexity. Below, $x$ has degree $N-3=2b+1$ and there are $d-N=2c$ holes. Thus $b=n-2$, $c=m-n$ and $s=b+c+1=m-1$, and the number $G$ defined below is the claimed value.

If $c=0$ then $y\wedge x$ has top degree. Cauchy–Schwarz gives $`\|y\wedge x\|\le1`$, and $G=1$. From here on $c\ge1$. The star $`*`$ is the conjugate-linear Hodge star, so the one-body matrix of $z$ below is not complex conjugated.

## 1. Choose the largest ratio just for three-particle cuts

Use the orthonormal determinant basis of complex exterior space. Write $`a_i,c_i`$ for annihilation and creation, $`L_v`$ for exterior multiplication and $`R_v=L_v^*`$. Write $`\gamma_x`$ for the one-body matrix, of trace $p$ on a unit $p$-form. The lift $d\Gamma(A)$ of a one-body matrix acts by the sum over particles.

Work at fixed $d=2s+2$. Consider degrees $(3,2b+1,2c)$ with $s=b+c+1$. The third degree counts holes. Put
```math
G=\frac{(b+1)(c+1)}s,\qquad
D=\max_{b,c,y,x}\frac{\|y\wedge x\|^2}{G}
```
over nonnegative $b,c$ with this sum and unit inputs of the indicated degrees. A maximum exists by compactness. Suppose $`D>1`$. At a maximizing choice put
```math
F=DG=\|y\wedge x\|^2,\qquad z=*(y\wedge x)/\sqrt F.
```
By the [base case](../lean/Fourteen.lean), [eight-particle theorem](../lean/Eight.lean) and [two-hole bound](../lean/TwoHoles.lean),
```math
s\ge7,\qquad b\ge3,\qquad c\ge2.
```
Duality rotates the three factors without changing the optimal norm. In particular $F$ bounds the squared norm of multiplication by this $y$ on degree $2b$, using $(3,2c+1,2b)$ and the symmetry of $G$. On degree $2b-1$ the bound is $`DT_0`$ with $`T_0=b(c+2)/s`$.

Use an eigenbasis of $`\gamma_y`$ with occupations $`\mu_i`$. Write
```math
A=d\Gamma(\gamma_y)=\sum_i\mu_i c_i a_i,\quad
P=\sum_i\mu_i^2,\quad X=\langle x,Ax\rangle,\quad Z=\langle z,Az\rangle.
```
The extremal equations give $`R_y L_y x=Fx`$, $`R_y x=0`$ (apply $`R_y`$ and use $`R_y^2=0`$) and $`\gamma_x+\gamma_y+\gamma_z=I`$. Thus $P=3-X-Z$.

Set
```math
w=c+2,\qquad U=\frac{w}{c}(F-1),\quad S=X-\frac{2(F-1)}c,\quad
K=\frac{(b+1)c^2}{b(c+1)(c+2)},\quad Z_0=\frac{2c}s,\quad P_0=1+\frac2s.
```
The first two contraction estimates in [ThreeReal.lean](../lean/ThreeReal.lean) applied in both orders give $S\ge0$ and $(b+1/2)Z\ge 2(F-1)$. For the next bound put $w'=y\wedge x$ and $`r_0=F/(c+1)`$. Since $`R_y x=0`$, the operator $`R_y`$ sends $`R_{a_i y}w'-r_0c_i x`$ to $`(F-r_0)R_{a_i y}x`$. The comparison on degree $2b-1$ above bounds this adjoint by $`DT_0`$. Sum over $i$ using $`\sum_i\|R_{a_i y}w'\|^2=F(2+F-Z)`$, $`\sum_i\langle c_i x,R_{a_i y}w'\rangle=3F`$ and $`\sum_i\|c_i x\|^2=3+2c`$. The left side has $`\sum_i\|R_{a_i y}x\|^2=F-1+X`$ by (3) below. This is the [centered estimate](../lean/Centered.lean), and it gives
```math
K(F-1+X)\le 2+F-Z-\frac{4c+3}{(c+1)^2}F.
```
Equivalently, with $`f=F-G>0`$,
```math
Z\le Z_0-K S-\beta f,\qquad
\beta=\frac{c}{b(c+1)}+\frac{3c+2}{(c+1)^2}.\qquad(1)
```
Since
```math
\beta-\frac{2K}c=\frac{c^2}{b(c+1)(c+2)}+\frac{c^2+6c+4}{(c+1)^2(c+2)}>0,
```
this also gives $`Z+K X< Z_0+2Kb/s`$. In particular, writing $`J=Z_0/((2b+1)K)`$,
```math
0\le S\le J,\qquad Z_0-Z\le \frac{Z_0}{2b+1},
\qquad P_0-P < (1/K-1)(Z_0-Z).\qquad(2)
```

## 2. A weighted contraction estimate

Put $`D_i=R_{a_i y}`$, $`C_{ij}=R_{a_j a_i y}`$, $`u_i=D_i x`$ and $`H=\sum_i D_i^* D_i`$. Use the scalars
```math
T=\sum_i\|u_i\|^2,\qquad M=\sum_i\mu_i\|u_i\|^2,\qquad
E=\sum_i\langle u_i,A u_i\rangle,\qquad L=T-M.
```
Normal ordering gives
```math
R_y L_y+L_y R_y= I-A+H,
\qquad Hx=(F-1+A)x,\qquad T=F-1+X=U+S.\qquad(3)
```
Here $`\sum_{i<j} C_{ij}^* C_{ij}=A`$. In particular $`U=T_0+wf/c`$.

For any $t$ with $`R_y t=0`$ write
```math
W_{jk}(t)=c_j D_k t-c_k D_j t,\quad V_{jk}(t)=C_{jk} t,\qquad
B_{jk}=V_{jk}(x)-W_{jk}(x)/w.
```
The inner product and square of these arrays sum over $`j<k`$. The [first two contraction calculation](../lean/FirstTwo.lean) gives
```math
\langle W(t),V(t)\rangle=2\sum_i\|D_i t\|^2,\qquad
\|W(t)\|^2=(d-\deg t+1)\sum_i\|D_i t\|^2.
```
Indeed $`\sum_i a_iD_i t=3R_y t=0`$ cancels the cross term left by the anticommutation relations. At $t=x$ the factor is $2w$. Thus $`\|B\|^2=X-2T/w=cS/w`$.

The following estimate retains the one-body weights.
```math
E-M+U(P-X)\le 3 S.\qquad(4)
```
To prove it, vary $x$ by $\exp(h A)x$ and $y$ by $\exp(-h A)y$, with the generator fixed. In this paragraph a prime denotes half the derivative at zero. A contraction $`R_y x`$ transforms by $\exp(hA)$, hence stays zero. Each $`u_i`$ transforms by $`\exp(h(A-\mu_i))`$ and $`B_{jk}`$ by $`\exp(h(A-\mu_j-\mu_k))`$. This follows directly from the determinant coefficients. Consequently $T'=E-M$ and $`(\|B\|^2)'\le 3\|B\|^2`$, since $0\le A\le 3I$.

The unnormalized version of (3) reads
```math
\|y\wedge x\|^2=\|y\|^2\|x\|^2-\|V(x)\|^2+T .
```
The first variations of the left side and the norm product are respectively $F(X-P)$ and $X-P$. The identity $`\|B\|^2=\|V(x)\|^2-2T/w`$ is also valid throughout the variation. Substitution gives
```math
(\|B\|^2)'=(F-1)(P-X)+(c/w)(E-M).
```
This proves (4).

## 3. An alternating sum and the first occupation bound

Define
```math
Q=\sum_i\|L_y u_i\|^2,\qquad
R=\sum_{i<j<k}\|C_{jk}u_i+C_{ki}u_j+C_{ij}u_k\|^2.
```
We need the identity and inequality
```math
Q=\|Hx\|^2+L-R,\qquad
2(Q+E-T)\le(c+3)(E-R/3).\qquad(5)
```

For the first, the anticommutation relations give
```math
[D_i,D_j^*]=\langle a_i y,a_j y\rangle I-\sum_k C_{jk}^* C_{ik}.
```
This follows by moving two annihilations past two creations, or by using $`[D_i,c_k]=C_{ik}`$ twice. Expand $`\|Hx\|^2=\sum_{ij}\langle u_i,D_iD_j^*u_j\rangle`$. The commuting $`D_i`$ give the term $`\sum_{ij}\|D_j u_i\|^2`$, and the scalar commutator term gives $M$. In the expansion of $R$, the diagonal terms give $E$, and the cross terms give $`-\sum_{ijk}\langle C_{jk}u_i,C_{ik}u_j\rangle`$ (repeated indices cancel). Therefore
```math
\|Hx\|^2=\sum_{ij}\|D_j u_i\|^2+M+R-E .
```
Each $`R_y u_i=0`$, so (3) gives $`\sum_{ij}\|D_j u_i\|^2=Q+E-T`$.

For the second part of (5), apply the array calculation of section 2 at each $`u_i`$. Here $`d-\deg u_i+1=2(c+3)`$. In the space of arrays indexed by $i$ and $`j<k`$ the fully alternating projection of $`V_{jk}(u_i)`$ is the cyclic sum divided by three. Its squared norm is $R/3$. That projection of $`W_{jk}(u_i)`$ is zero because $`D_iD_j=D_jD_i`$. Subtract the projection of $V$ before Cauchy–Schwarz. This gives $4(Q+E-T)^2\le 2(c+3)(Q+E-T)(E-R/3)$, proving (5) including the zero case.

Since $`Q\le DT_0T`$ and $`\|Hx\|^2\ge T^2`$, we have
```math
R\ge L+T(T-DT_0)\ge L+TS,\qquad(6)
```
using $`U-DT_0=w(D-1)/c`$. For $c=2$ we also need
```math
R\le 3(w/c)(F+2)S.\qquad(7)
```
In fact $`R_y B_{jk}=0`$ by $`\{R_y,c_j\}=D_j`$. The cyclic sum of $`D_i B_{jk}`$ equals $c/w$ times the cyclic sum of $`C_{jk}u_i`$. This uses $`[D_i,c_j]=C_{ij}`$ and cancellation of terms involving $`D_iD_j`$. Cauchy–Schwarz gives
```math
(c/w)^2 R\le 3\sum_{j<k}\langle B_{jk},H B_{jk}\rangle
\le 3(F+2)\|B\|^2 .
```
The last step uses (3), $A\le3I$ and the bound $F$ on degree $2b$.

We now prove
```math
L/T\le 5/16 .\qquad(8)
```
Substitute (5) into (4), using $`\|Hx\|^2\ge T^2`$. This yields
```math
(c+3)L+(c-3)R/3
\le (c+3)T-2T^2-(c+1)U(P-X)+3(c+1)S .
```
Use $P-X=3-2X-Z$, $X=2U/w+S$ and (1). The right side is at most
```math
S\big(4c+6+(2c-2-(c+1)K)U-2S\big)
-c(1/b+1/(c+1))Uf .
```
For $c\ge3$ apply (6). For $c=2$ apply (7) and $U=2(F-1)$. Dropping nonpositive terms gives $L\le S(g+hU)$ with
```math
(g,h)=
\begin{cases}
(3,(5c-3-3(c+1)K)/(4c+6))&c\ge3,\\ (4,(3-3K)/5)&c=2.
\end{cases}
```
Here $g,h\ge0$. Also $`J(g+hT_0)\le(5/16)(J+T_0)`$, checked below. In particular $`Jh<5/16`$. Since $`U\ge T_0`$ and $0\le S\le J$, the same inequality holds with $U,S$ in place of $`T_0,J`$. This proves (8).

## 4. A stability estimate for the two-form

Choose the first orbital $e$ with largest occupation $\mu=1-\epsilon$. By (8), $\epsilon\le L/T\le5/16$. Write
```math
y=\sqrt\mu\,e\wedge\omega+\sqrt\epsilon\,\theta,
```
where $\omega$ is a unit two-form and $\theta$ a unit three-form on $e^\perp$. When $\epsilon=0$ the choice of $\theta$ is immaterial. Let $l,n$ be the occupations of $e$ in $x,z$, so $l+n=\epsilon$. Write $\alpha,\zeta$ for their normalized projections avoiding $e$. Then in the $2s+1$ remaining orbitals,
```math
\alpha\wedge\zeta=\pm h*\omega,\qquad
h^2=\frac{F\mu}{(1-l)(1-n)}=\frac{F\mu}{\mu+ln}.\qquad(9)
```
Indeed $`x\wedge z=\pm\sqrt F *y`$ by the extremal equations. A harmless phase is absorbed in the choice of dual. Thus both $`\|L_\omega\alpha\|^2`$ and $`\|L_\omega\zeta\|^2`$ are at least $h^2$.

For either $t=\alpha,\zeta$, write $k=b,c$ respectively and $j=s-1-k$. Set $`C_t=\operatorname{Tr}(\gamma_\omega\gamma_t)`$. We use the following pair bounds in $2s+1$ orbitals, for degrees of either parity.
```math
h^2\le\|\omega\wedge t\|^2\le (k+1)(1-C_t/2),\qquad
\|R_\omega t\|^2\le (j+2)C_t/2.
```
To prove them, use pair coordinates. The creation estimate uses at most $2k+2$ summands of the number-operator expansion. In odd output degree at least one orbital has no occupied partner. For the second estimate apply the creation bound to the complement of $t$, of degree $2j+2$ for the odd input. The complement of the even input of degree $2k$ has degree $2j+3$, so its odd output costs $2j+4$ summands as well. These arguments also work with a single unpaired orbital.

Two-form normal ordering gives $`\|\omega\wedge t\|^2=1-C_t+\|R_\omega t\|^2\le1+jC_t/2`$. The two affine bounds intersect at $`C_t=2k/s`$ and give $h^2\le G$. Put $\delta=G-h^2$. We have
```math
C_t\ge 2k/s-2\delta/j,\qquad
0\le\delta/h^2\le ln/\mu\le \epsilon^2/(4\mu).\qquad(10)
```
This already excludes $\epsilon=0$ by (9).

In canonical pair coordinates write $`\omega=\sum_{i=1}^s\sqrt{\rho_i}\,e_{2i-1}\wedge e_{2i}`$, with $`\sum_i\rho_i=1`$, allowing zero weights. There is one additional unpaired orbital. We claim
```math
W=\sum_i(\rho_i-1/s)^2\le \epsilon^2/(4\mu).\qquad(11)
```

Put $u=\max(b,c)$, $v=\min(b,c)$ and let $a,t$ be the forms among $\alpha,\zeta$ with respective half-degrees $u,v$ (integer parts). Denote their projected squared norms avoiding both orbitals of pair $i$ by $`p_i,q_i`$ respectively. Each determinant of $t$ uses at least $v$ pair sites, so $`\sum q_i\le u+1`$. By (10),
```math
\sum_i\rho_i p_i\le 1-C_a/2\le (v+1)/s+\delta/v,\qquad
\sum_i\rho_i q_i\le (u+1)/s+\delta/u .
```
The top coefficient in the complement of pair $i$ in (9) has modulus $`h\sqrt{\rho_i}`$. Thus $`p_i q_i\ge h^2\rho_i`$. Put $`r_i=\rho_i-q_i/(u+1)`$. Then
```math
h^2 r_i^2\le \rho_i p_i-2h^2\rho_i/(u+1)+h^2 q_i/(u+1)^2.
```
Indeed the right side is nonnegative by $`p_i q_i\ge h^2\rho_i`$. Multiplication of the right side by $`q_i\le1`$ still dominates the left side by the same product estimate. Sum and use $`\sum r_i=1-\sum q_i/(u+1)`$ to obtain
```math
\sum_i r_i^2+\sum_i r_i/(u+1)\le\frac{s\delta}{v(u+1)h^2}.
```
Now $`W=\sum\rho_i^2-1/s\le\sum\rho_i r_i+\delta/(u(u+1))`$. Use
```math
(\rho_i-1/s)r_i\le\frac{s}{4(u+1)}(\rho_i-1/s)^2+\frac{u+1}{s}r_i^2 .
```
Consequently
```math
\left(1-\frac{s}{4(u+1)}\right)W
\le\left(\frac{v+1}{su}+\frac1v\right)\frac{\delta}{h^2}.
```
The left coefficient is at least the right coefficient. For $v=2$ use $u\ge4$. For $u\ge v\ge3$ and $u\ge4$ use $(v+1)/(su)\le 5/36$ and $1/v\le1/3$. At $u=v=3$ compare $9/16$ with $11/21$. This proves (11).

## 5. Excluding an intermediate occupation

The block of $`\gamma_y`$ perpendicular to $e$ is $`\mu\gamma_\omega+\epsilon\gamma_\theta`$, with no off-diagonal block to $e$ by the choice of eigenbasis. Its largest eigenvalue $\nu$ satisfies
```math
\nu\le \mu/s+\tfrac12\epsilon\sqrt\mu+\epsilon
```
by (11) and one-body exclusion. The contribution $`\|u_e\|^2`$ to $T$ is at most $`\mu T_0`$. Indeed $`a_e y=\sqrt\mu\,\omega`$ and the adjoint pair bound in degrees $(2,2b-1,2c+3)$ is $`T_0`$. It follows that
```math
L\ge \epsilon T+(\mu-\nu)(T-\mu T_0)\ge \epsilon T(1+\mu-\nu).
```
Thus $`\epsilon<6/25`$. Otherwise $\sqrt\mu\le7/8$, and (8) implies
```math
\frac5{16}\ge \epsilon\left(\frac{13}{7}-\left(\frac{13}{7}+\frac7{16}\right)\epsilon\right).
```
This quadratic is strictly larger than $5/16$ at both ends of $[6/25,5/16]$ and is concave.

In decreasing order of $`\rho_i`$, Pauli exclusion and trace three give
```math
\operatorname{Tr}(\gamma_\omega\gamma_\theta)
\le 2\rho_1+\rho_2\le 3/s+\sqrt{(5-9/s)W}.
```
The second inequality is Cauchy–Schwarz after subtracting the mean of the vector $(2,1,0,\ldots,0)$. Also $`\operatorname{Tr}(\gamma_\omega^2)=2/s+2W`$ and $`\operatorname{Tr}(\gamma_\theta^2)\le3`$. Squaring the blocks of $`\gamma_y`$ and using (11) now gives
```math
P_0-P\ge \epsilon\left(2-2/s-
\big[4-4/s+\mu/2+\sqrt{(5-9/s)\mu}\big]\epsilon\right)
\ge \epsilon\left(\frac{12}{7}-\frac{41}{7}\epsilon+\frac{41}{28}\epsilon^2\right).\qquad(12)
```
For the second inequality the first bracketed expression for $`(P_0-P)/\epsilon`$ is decreasing as a function of $1/s$ on $[0,1/7]$. Its derivative is bounded above by $`-2+(4+9/(2\sqrt{26/7}))(6/25)<0`$. Substitute $1/7$ and use $\sqrt{26/7}\le27/14$ and $\sqrt\mu\le1-\epsilon/2$.

For $1/8\le\epsilon\le6/25$ the cubic in (12) is greater than $9/100$ by concavity and the two endpoint values. This contradicts (2), since
```math
(1/K-1)_+\, Z_0/(2b+1)\le9/100.\qquad(13)
```
Here $`t_+=\max(t,0)`$.

For $`0<\epsilon\le1/8`$ the right side of (12) exceeds $9\epsilon/10$. On the other hand, keeping only the contribution of $\zeta$ and the occupation of $e$ to $Z$, we obtain by (10)
```math
Z\ge\mu\big(n+(1-n)(Z_0-2\delta/b)\big).
```
Using $n\le\epsilon$ and $\mu\delta\le G\epsilon^2/4$ gives
```math
Z_0-Z\le\epsilon\big(Z_0+(Z_0-1)_++G/(16b)\big).
```
This contradicts (2) because
```math
(1/K-1)_+\big(Z_0+(Z_0-1)_++G/(16b)\big)\le9/10.\qquad(14)
```
This exhausts the cases and proves the claim.

## Scalar checks

The three rational comparisons used in (8), (13) and (14) are polynomial inequalities after multiplying by positive denominators. In the range $c\ge3$ substitute $b=3+B,c=3+C$. In the range $c=2$ substitute $b=4+B$. For the extra term in (14) when $`Z_0>1`$ use $b=3+B,c=b+2+C$. In each case all numerator coefficients of the desired difference are nonnegative. The [exact check](../scripts/check_three.py) expands the products for arbitrary nonnegative $B,C$. No sampling or floating-point arithmetic is involved.

## Where each step is in Lean

| Step | Module |
| --- | --- |
| Largest ratio, the range of $b,c$, the eigenbasis of $`\gamma_y`$, (1) to (3) and (8) at a maximum | [Moments.lean](../lean/Moments.lean) |
| Estimate (4) | [Weighted.lean](../lean/Weighted.lean) |
| Estimates (5) and (7), and the lower bound on $R$ used in (6) | [Alternating.lean](../lean/Alternating.lean) |
| Change of orbital basis, traces of products of one-body matrices | [View.lean](../lean/View.lean), [Traces.lean](../lean/Traces.lean) |
| Pair coordinates of a two-form | [PairForm.lean](../lean/PairForm.lean) |
| The two pair bounds of section 4 | [Pairs.lean](../lean/Pairs.lean) |
| Estimates (10) and (11), and the trace bounds they give | [PairStability.lean](../lean/PairStability.lean) |
| Equation (9) and section 5 | [Occupied.lean](../lean/Occupied.lean) |
| Scalar inequalities | `ThreeConstants`, `ThreeCap`, `ThreeEnergy`, `ThreeSpread`, `ThreeEnd`, `ThreeJoin` |
| The theorems | [ThreeSharp.lean](../lean/ThreeSharp.lean) |
