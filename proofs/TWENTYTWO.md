# Yang’s sharp bound for 22 orbitals

For $N=2n\le22$ fermions, $K=2k+e\le N$ and $`e\in\{0,1\}`$, the maximum eigenvalue of the reduced matrix with trace $\binom NK$ is
```math
\frac{\binom{n-e}k\binom{11-n+k}k}{\binom{11-e}k}.
```
The [paired construction](../lean/SlaterWitness.lean) attains it. The upper bound holds for arbitrary complex states and extends to mixtures by linearity in the state.

Lean proves this statement for the [quadratic form](../paper.md#normalize-before-comparing-eigenvalues) of the reduced matrix, without hypotheses, as `FermionBounds.sharp_through_twenty_two`, from its own certificates. The [paper](../paper.md#22-orbitals) describes that proof. This note gives a second proof with different certificates.

The second proof is computer-assisted. A [Lean reduction](../lean/TwentyTwo.lean) proves the conclusion from eight averaged inequalities and one coupled inequality. Exact rational arithmetic outside Lean verifies their coefficients. Run the full arithmetic check from the project root with

```sh
python3 -B -S scripts/check_twenty_two.py
```

## Why nine cases suffice

A violation at any cut would give a [largest violating ratio](../lean/NoThree.lean) with ordered exterior degrees $(2b+1,2a+1,2c)$, where $2\le a\le b$, $c\ge2$ and $a+b+c=10$. The following table is exhaustive. The first two degrees are the input sizes, and the third counts holes.

| Degrees | Sharp value | Certificate |
|---|---:|---|
| $(5,5,12)$ | $56/15$ | [Average](../results/average/5-5-12.json) |
| $(7,5,10)$ | $14/3$ | [Average](../results/average/7-5-10.json) |
| $(9,5,8)$ | $5$ | [Average](../results/average/9-5-8.json) |
| $(11,5,6)$ | $14/3$ | [Average](../results/average/11-5-6.json) |
| $(13,5,4)$ | $56/15$ | [Coupled](../results/linked/13-5-4.json) |
| $(7,7,8)$ | $35/6$ | [Average](../results/average/7-7-8.json) |
| $(9,7,6)$ | $35/6$ | [Average](../results/average/9-7-6.json) |
| $(11,7,4)$ | $14/3$ | [Average](../results/average/11-7-4.json) |
| $(9,9,4)$ | $5$ | [Average](../results/average/9-9-4.json) |

Each ordinary [averaged inequality](COLOR.md#a-single-weighted-inequality) excludes its triple even at the maximum of that cut alone. For $(13,5,4)$ the single-polynomial test is not enough. We use the two odd forms and the even hole state together. As shown below, that triple cannot give the largest violating ratio either. Consequently no violation exists.

The [checker](../scripts/check_twenty_two.py) reconstructs each identity using the Python standard library. The kernel-checked result **TwentyTwo.sharp_through_twenty_two** also includes smaller dimensions through `FermionBounds.sharp_through_twenty`, which Lean proves without hypotheses. The nine inequalities in the table are explicit hypotheses of that theorem.

## The three inputs

Suppose that the largest ratio $D$ over all cuts in this dimension exceeds one and occurs at $(13,5,4)$. Take unit maximizing forms $x,y$ of degrees $13,5$ and put
```math
G=Y(6,2,2)=56/15,\qquad F=\|y\wedge x\|^2=DG,\qquad z=*(y\wedge x)/\sqrt F .
```
The unit form $z$ has degree four. The [cyclic maximum equations](../lean/Cyclic.lean) give $`\|y\wedge z\|^2=F`$ and $y\wedge z$ is a phase times $`\sqrt F *x`$.

Write $`T_k(u,v)=\operatorname{Tr}(\Gamma_k(u)\Gamma_k(v))`$, where $`\Gamma_k`$ has trace $\binom{\deg u}{k}$ on a unit form $u$. Put
```math
A_k=T_k(y,x),\qquad B_k=T_k(y,z),\qquad H_k=T_k(y,y)
\qquad (0\le k\le5).
```
Thus $`B_5=0`$. For a list $C$ define $`s(C)=\sum_k(-1)^k(5-k)C_k`$.
By normal ordering $`s(H)=\sum_i\|(a_i y)\wedge y\|^2`$ and $`s(B)=\sum_i\|(a_i y)\wedge z\|^2`$. Indeed each $k$-body marginal of $y$ gets counted $5-k$ times upon summing over the first deletion $i$. Also $`A_4=\sum_i\|R_{a_i y}x\|^2`$, where $`R_v`$ is the adjoint of exterior multiplication by $v$.

## Eight inequalities

Two comparisons give nonnegativity of
```math
\frac5G\,s(H)-A_4,\qquad
\frac5G\left(s(B)-\frac{11}4 F\right)-\frac14 A_4.\qquad(1)
```
For the first use [self-transfer](../lean/SelfTransfer.lean) with the four-form $`a_i y`$ at each orbital. The other cut has degrees $(9,4,9)$ and proposed value $5$. For the second apply [centered transfer](../lean/Centered.lean) at $u=F/2$ to the pair $y,x$. Its other cut has degrees $(5,9,8)$, again with proposed value $5$. Hodge duality gives
$`\sum_i\|R_{a_i y}(y\wedge x)\|^2=F s(B)`$.
Dividing by $F^2$ gives (1).

For each of $C=A,B,H$ the [simultaneous contraction decomposition](#simultaneous-contractions) gives nonnegative $`Q_j(C)`$ by triangular inversion of
```math
C_k=\sum_{j=k}^{\min(5,n)}\binom jk\binom{j+22-5-n+k}k Q_j(C),
```
where $n$ is the degree of the second input. For $`C^*`$ we complement that input, changing $n$ to $22-n$ and replacing the moments by
```math
C^*_k=\sum_{i\le k}(-1)^i\binom{5-i}{k-i}C_i .
```
This substitution is proved below. The six remaining nonnegative quantities are $F-G$ times
```math
Q_1(A),\quad Q_3(A),\quad Q_4(A^*),\quad Q_3(B),\quad Q_3(H),\quad Q_4(H^*).\qquad(2)
```
All use a nonnegative hole count. The assumed violation supplies $`F-G>0`$.

## Reading the moments from two polynomials

Use $`P_0=P_{y,y,x}`$ and $`P_1=P_{y,y,z}`$ with the [orbital convention](COLOR.md). The subscripts here distinguish the two polynomials. Their three slots have indices $0,1,2$.

For unit forms $u,v$ the two-color polynomial evaluated at $`\left(\begin{smallmatrix}a&1\\b&1\end{smallmatrix}\right)`$ is
```math
\sum_i a^{\deg u-i}(-b)^i T_i(u,v).\qquad(3)
```
To see the coefficient formula, split off the $i$ particles from each input that go to the other color. The two block shuffles are the signed cut matrices of $u,v$. Exchanging the two blocks contributes $(-1)^{i^2}=(-1)^i$. Summing the unchanged indices gives the two $i$-particle marginal matrices, and summing the exchanged indices traces their product. With $a=1$ and $b=-t$, crossing the second color gives the original polynomial at $a=1+t,b=t$. Comparing coefficients using (3) proves the formula for $`C^*`$.

For a table $N$ in $`P_j`$ and $i=1,2$, define the following linear functionals by the coefficient they assign to $N$.
* The ordinary moment $`g_{j,i,k}`$ assigns $(-1)^k$ when $`N_{i0}=k`$ and color $3-i$ is untouched. The latter requires its diagonal exponent to equal its whole degree. All other coefficients are zero.
* The merged moment $`h_{j,i,k}`$ assigns $(-1)^k$ when $`N_{i0}=k`$ and $`N_{3-i,0}=0`$, and zero otherwise.

The first reads (3) on colors $0,i$ with the other color fixed. The second multiplies that matrix on the right by the merge of colors $1,2$. The [two mixing identities](../lean/ColorCriterion.lean) therefore give $`h_{j,i,k}=F g_{j,i,k}`$. The lists of ordinary moments for $i=1$ are both $H$. For $i=2$ they are $A$ and $B$ respectively.

There is another expression for the multiplied moments. For $`P_j`$ let $`c_{j,k}`$ assign the coefficient $`\binom{N_{00}}{5-k}`$ to $N$. This extracts $t^{5-k}$ after evaluation at the all-ones matrix with $t$ added to entry $(0,0)$. Merge the last two colors on **both** sides of the inner product. The merged state is $y\wedge x$ or $y\wedge z$, which is $\sqrt F$ times the Hodge dual of $z$ or $x$ up to phase. These phases cancel. Thus for $C=B$ or $A$ respectively, the polynomial in $t$ is
```math
F\sum_i (1+t)^{5-i}(-1)^i C^*_i
= F\sum_i t^{5-i}C_i.\qquad(4)
```
The last step is binomial inversion. This proves $`c_{0,k}=FB_k`$ and $`c_{1,k}=FA_k`$.

## Checking the identity

Take the two scalar evaluations at the identity and the merge on $`P_0`$ to represent $1,F$. Take $H,A$ and their multiples by $F$ from $`P_0`$ using $g,h$. Take $B$ from $g$ on $`P_1`$ and $FB$ from $c$ on $`P_0`$. By linearity each quantity in (2) multiplied by $F-G$ is now a linear functional on the pair of polynomials.

The identity has $G-F$ on the left. On the right it has 76 positive multiples of [Fischer tests](COLOR.md#positive-tests), eight positive multiples of (1) and the products in (2), and 12 signed multiples of identities. Those identities equate the two norms, the two merged values, the two ways to read ordinary or multiplied self moments, and the two ways to read multiplied cross moments in (4). Every signed term vanishes on these inputs.

For each Fischer test the second entry after its weight selects $`P_0`$ or $`P_1`$. The next entry selects no complement, complement of the first color, or complement of the last color. The last two entries specify symmetric tensor degrees and an integer vector using the convention of the [original verifier](../scripts/verify_color.py). The checker expands the tests and both Hodge substitutions. It collects real parts using transpose symmetry and the sign on exchanging the first two rows or columns, since $y$ has odd degree. The residuals vanish on all 60 and 37 independent coefficients. The right-hand side is consequently nonnegative, contradicting $`F>G`$.

More precisely, without assuming maximality over all cuts, leave the two terms in (1) on the left. The resulting inequality is `TwentyTwo.CoupledEstimate` for any maximum of the cut with $F\ge G$. Indeed, the Fischer tests and (2) are still nonnegative and the signed identities still vanish there. At a largest violating ratio the [general comparison lemma](../lean/Coupled.lean) shows that the two terms in (1) are themselves nonnegative. Together with the eight other cases this excludes every possible violation.

## Formal verification

[ColorCorner.lean](../lean/ColorCorner.lean) proves the two-polynomial matching argument for arbitrary degrees. For the normalized complement it uses $`*(x\wedge y)`$, which differs from $`*(y\wedge x)`$ only by a sign. The matrix `corner t` has first column $(1+t,t,t)$ and all other entries equal to one. A table with $`N_{00}=m`$ contributes $(1+t)^m t^{5-m}$, with coefficient $\binom{m}{5-k}$ at $t^k$. This gives the same functional as (4), including $t=0$. The theorem `Maximizes.linked` supplies the two triples of positive polynomials, the common self moments and the two matched evaluations.

This second proof uses written identifications of ordinary moments with marginal overlaps, the contraction-mode calculation and the independent rational checks. The hypotheses of [the Lean reduction](../lean/TwentyTwo.lean) make this boundary explicit.

## Simultaneous contractions

Lean proves this decomposition as `B26.Color.Ladder.spectral` in [Spectral.lean](../lean/Spectral.lean). The letters in this section are independent of the ones above.

Take unit forms $y,x$ of degrees $q\le p$ on $d=q+p+r$ orbitals. Let $`T_k`$ be the trace of the product of the $k$-particle marginals of $x,y$, with $`T_0=1`$. In [Ordering.lean](../lean/Ordering.lean) the quantity $`(q-k)!T_k`$ is expressed by ordered contractions. In particular
```math
F=\|x\wedge y\|^2=\sum_{k=0}^q(-1)^k T_k.
```

On linear maps from degree $q$ to degree $p$ use the operations
```math
Kf=\sum_i a_i f a_i^*,\qquad Lf=\sum_i a_i^* f a_i .
```
They are mutually adjoint in the Hilbert–Schmidt inner product. Both input and output degrees decrease by one for $K$ and increase by one for $L$. The anticommutation rules give $KL-LK=rI$ in the indicated degrees. The eigenvalues of $LK$ therefore belong to the list $j(j+r+1)$ for $0\le j\le q$. Indeed, decompose $Kf$ at the lower degrees where $r$ is replaced by $r+2$. For its component of index $j$, called $`g_j`$, the map $`L g_j/((j+1)(j+r+2))`$ contracts to $`g_j`$ and has eigenvalue $(j+1)(j+r+2)$. Subtraction of all these lifted components leaves a map in the kernel of $K$.

Apply this decomposition to $f=|x\rangle\langle y|$, and let $`Q_j`$ be the squared norm of the orthogonal component of index $j$. After $k$ contractions a component of index $j$ picks up a squared norm factor
```math
\prod_{i=0}^{k-1}(j-i)(j+r+i+1).
```
Expansion of $K^k f$ gives $`\|K^k f\|^2=(k!)^2 T_k`$. Thus
```math
Q_j\ge0,\quad\sum_j Q_j=1,\qquad
T_k=\sum_{j=k}^{q}\binom jk\binom{j+r+k}{k}Q_j,
\qquad F=\sum_{j=0}^q(-1)^j\binom{r+j}{j}Q_j .
```
For the last identity, extract the constant coefficient in
```math
(1+z)^{j+r}\left(1-\frac{1+z}{z}\right)^j=(-1)^j z^{-j}(1+z)^{j+r}.
```
