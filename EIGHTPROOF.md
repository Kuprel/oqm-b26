# Eight particles in any even dimension

For $N=8$ and $d=2m\ge8$, the largest possible eigenvalue at $K=3$ or $5$ is
```math
\frac{3(m-3)}{m-1}.
```
The density matrix here has trace $\binom8K$. For example, in fourteen orbitals the value is $2$, so the maximum probability is $2/56=1/28$.

[Eight.lean](B26/Eight.lean) proves the upper bound for arbitrary complex forms. Theorem `B26.Fock.sharp_eight` combines the upper bound with a nonzero attaining example for every $0\le K\le8$. Theorem `all_eight` includes all smaller even particle counts. The [finite mixture inequality](B26/Density.lean) applies to every one of these upper bounds.

## Two comparisons at one maximum

Work first with degrees $(3,2b+1,2c)$, where $b\ge1$ and $c\ge0$. The last degree counts the holes. Let $y,x$ be unit forms maximizing $`F=\|y\wedge x\|^2`$ at this triple. Put
```math
G=\frac{(b+1)(c+1)}{b+c+1},\qquad D=F/G.
```
Suppose $`D\gt 1`$. The following two comparison bounds suffice when $b\le3c+2$. Each bound means that the squared norm of the product of any two unit forms of the first two degrees is at most the indicated constant.

| Degrees | Required upper bound |
|---|---|
| $(2b-1,2c,5)$ | $D Y(b-1,c,2)=F b(c+2)/(2(b+c))$ |
| $(3,2b-1,2c+2)$ | $D Y(1,b-1,c+1)=F b(c+2)/((b+1)(c+1))$ |

Here $Y(a,b,c)=(a+b)!(a+c)!(b+c)!/(a!b!c!(a+b+c)!)$. The multiplier $D$ is computed solely from the maximum at the starting triple.

To see the role of each comparison, let $a_i$ denote annihilation in orbital $i$ and $R_v$ the adjoint of multiplication by $v$. Put $w=y\wedge x$ and
```math
T=\sum_i\|R_{a_i y}x\|^2,\qquad S=\sum_i\|y\wedge a_i y\|^2.
```
The [first two orders of contraction](B26/FirstTwo.lean), together with $R_y x=0$ and normal ordering, give
```math
(c+2)(F-1)\le cT. \tag{1}
```

Rotate the maximizing triple to $x,z$ with $z=\star w/\sqrt F$. For every two-form $v$, first variation and Cauchy–Schwarz give
```math
F\|R_v x\|^2\le D Y(b-1,c,2)\|y\wedge v\|^2.
```
Indeed, the first comparison bounds $(R_v x)\wedge z$ and $`x\wedge z=\sqrt F\,\star y`$. This is `Maximizes.local_cut`. Taking $v=a_i y$ and summing gives
```math
2(b+c)T\le b(c+2)S. \tag{2}
```

For $u=F/(c+1)$, apply $R_y$ to $R_{a_i y}w-u a_i^*x$. The result is $(F-u)R_{a_i y}x$. The second comparison bounds this adjoint on the required degree. By the [centered calculation](B26/Centered.lean) and [mixed moment identity](B26/Mixed.lean),
```math
(F-u)^2 T\le D Y(1,b-1,c+1)
  \big(F(3-S+T)-6uF+u^2(3+2c)\big).
```
Substitution gives
```math
(b+1)(c+1)c^2T\le b(c+2)\big((c+1)^2(3-S+T)-(4c+3)F\big). \tag{3}
```

Add (1), (2), (3) with respective weights $(c+1)(3c+2-b)$, $(c+1)^2$, $1$. Both $S$ and $T$ cancel, leaving
```math
(3c+2)(c+2)\big((b+c+1)F-(b+1)(c+1)\big)\le0.
```
Thus $F\le G$, contradicting $`D\gt 1`$. Theorem `Maximizes.three_local` checks this implication.

## Why eight particles close the argument

Take $b=2$. The first comparison concerns $(3,2c,5)$. By [duality](B26/Dual.lean), its maximum is exactly the starting maximum $F$ at $(3,5,2c)$. The required upper bound in the table is also $F$. This comparison is therefore automatic, even under the assumption $`F\gt G`$.

The second comparison concerns $(3,3,2c+2)$. The [six-particle theorem](B26/Six.lean) gives its bound with multiplier one. Since $`D\gt 1`$, both hypotheses for the cancellation hold. This proves `three_five` for all $c\ge0$. In the catalogue $c=m-4$. Swapping the inputs gives $K=5$, and the [odd-to-even implication](B26/Density.lean) gives $K=4$ with value $6(m-2)(m-3)/(m(m-1))$. All other cuts have a side of size at most two.

## Consequences for larger systems

The [particle-count induction](B26/ParticleRange.lean) uses the table with the size-five bound at $N=2b+4$ and the size-three bound at $N-2$. Its sign condition is $4n\le3m+4$ for $N=2n$. For at most twelve particles with at least four holes this always holds. The cases with fewer holes already follow from duality.

| Scope | Necessary and sufficient upper bounds still to prove |
|---|---|
| $N=10$ in a fixed even dimension | $K=5$ at $N=10$ |
| All cuts and particle counts at $d=14$ | $K=5$ at $N=10$ with value $12/5$ |
| All cuts and particle counts at $d=16$ | $K=5$ at $N=10$ and $N=12$, each with value $20/7$ |

For the fixed-dimension result in [FiveToThree.lean](B26/FiveToThree.lean), suppose a common multiplier $D\ge1$ is available for all five-particle cuts. If any three-particle cut needs a larger multiplier, maximize the ratio just over the three-particle cuts in that dimension. Its attained ratio $`E\gt D`$ bounds both families. The table above rules out $b\le3c+2$. The [orbital and purity argument](THREEWORST.md#the-remaining-range) rules out the remaining range using those same two families, as checked in [CutComparison.lean](B26/CutComparison.lean) and [NoThree.lean](B26/NoThree.lean). Thus $D$ works for three-particle cuts too. At $D=1$, parity gives the equivalence `through_six_iff_five`.

These are reductions. The proof for eight particles supplies neither a general size-five bound nor the larger odd cuts required for B26.

## A ceiling on the particle count

The [general prefix argument](B26/ParticleFamilies.lean) considers all counts $2n$ with $n\le l$ in a fixed dimension $2m$. Suppose
```math
4l\le 3m+4 \qquad\text{or}\qquad m\le l+2.
```
Then the complete set of upper bounds in the prefix is equivalent to just those with odd $K$ satisfying $5\le K\le n$. Indeed, the first alternative permits the three-particle induction at every count in the prefix. In the second alternative every higher count has at most two holes, so the size-five bounds extend to the entire dimension by duality. This allows the fixed-dimension comparison with size three. In either case the parity step and exchange of the cuts give the rest.

For $l\le13$, the two alternatives cover every even dimension, since $m\ge l+3$ gives $3m+4\ge3l+13\ge4l$. This is a reduction for up to 26 particles. The [two families checked by exact arithmetic](FIVE.md) give the full list of required bounds through twelve particles. For fourteen particles the additional odd degree pairs are $(9,5)$ and $(7,7)$.

## Eight particles with an odd number of orbitals

The same method gives the following two upper bounds for **arbitrary** $d\ge8$. Here $r=d-8$.
```math
B_{3,5}(d)\le\frac{3(r+2)}{r+6},\qquad
 B_{4,4}(d)\le\frac{6(r+2)(r+4)}{(r+6)(r+8)}.
```
The symbol $B_{p,q}$ denotes the maximum squared exterior product of unit forms of degrees $p,q$. [EightReal.lean](B26/EightReal.lean) proves these bounds. For the first, the only comparison constants needed are the maximum itself at the rotated cut and $2-4/(d-2)$ at the [six-particle cut](SIX.md). The first two contractions, self-transfer and centering in (1)–(3) above hold at $b=2$ with $c=r/2$ using real division. For the second bound multiply the first one by $2(d-4)/d$ using [transfer](B26/Parity.lean).

A quantitative implication in the other direction is useful. Suppose $`r\gt 0`$ and a maximizing pair $y,x$ of degrees $3,5$ has value $`F\gt 1`$. There is a nonzero three-form $v$ such that
```math
r(r+4)F(F-1)\|v\|^2 \le
 \big(3(r+2)^2-4(2r+3)F\big)\|y\wedge v\|^2. \tag{4}
```
To see this, use $N_i=R_{a_i y}x$, $u=2F/(r+2)$ and $V_i=R_{a_i y}(y\wedge x)-u a_i^*x$. By (1) and (2), $`r\sum_i\|N_i\|^2\ge(r+4)(F-1)\gt 0`$ and $S\ge T$. The mixed moment identity then gives
```math
(r+2)^2\sum_i\|V_i\|^2\le \big(3(r+2)^2-4(2r+3)F\big)F.
```
On the other hand $`\langle y\wedge N_i,V_i\rangle=(F-u)\|N_i\|^2`$. Cauchy–Schwarz and summation show that at least one nonzero $v=N_i$ satisfies (4). Otherwise the two bounds on the sums would contradict each other. The Lean theorem is `Maximizes.down_three`.

At equality in the first upper bound, (4) implies
```math
\|y\wedge v\|^2=\left(2-\frac4{d-2}\right)\|v\|^2.
```
This is `Maximizes.five_equality`. Thus the same three-form must be extremal in the six-particle problem.

## Structure of equality for eight particles

The rest of this section is a written argument. For $`d\gt 8`$, the [six-particle equality classification](SIX.md#5-structure-of-equality-for-d6) shows that $d=2s+2$ is even and $y=e\wedge g$, where $g$ is the normalized uniform sum on $s$ disjoint pairs perpendicular to the two orbitals $e,f$. The occupation sum at the maximum forces $x$ to avoid $e$.

Separate the five-form $x$ according to the presence of $f$ and the set of singly occupied pair sites, including the choice of orbital at each such site. Multiplication by $g$ preserves these labels. In a sector with $l$ singletons and $k$ complete pairs, each output coefficient is a sum of $k+1$ input coefficients divided by $\sqrt{s}$. Each input occurs $s-l-k$ times, so the squared norm factor is at most $(k+1)(s-l-k)/s$. Equality with $3(s-2)/s$ requires $k=2$, $l=0$ and $f$ present. In this sector all coefficients on the two-subsets of each three-subset must be equal, by equality in Cauchy–Schwarz. Exchanging one site at a time gives a single common coefficient. Thus $x$ is proportional to $f\wedge g^2$.

For the middle cut, fix a unit hole form $z$ giving the maximum. The complex bilinear top coefficient of $x\wedge y\wedge z$ is symmetric in the four-forms. Its norm is also achieved on a square by polarization, since
```math
4x\wedge y=(x+y)^2-(x-y)^2,\qquad
 \|x+y\|^2+\|x-y\|^2=4
```
for unit $x,y$. Take a unit four-form $w$ giving this square maximum $`H=\|w^2\|^2`$. Suppose $H=6(d-6)(d-4)/(d(d-2))$. For each unit orbital $e$, write $`n_e=\|a_e w\|^2`$. First variation gives $`\|a_e(w^2)\|^2=2H n_e`$. Since $a_e(w^2)=2(a_e w)\wedge w$ and the latter product avoids $e$,
```math
H n_e/2=\|(a_e w)\wedge(e\wedge w)\|^2
 \le B_{3,5}(d)n_e(1-n_e).
```
It follows that $n_e\le4/d$. The trace is four, hence every occupation is $4/d$ and every displayed product attains the three-against-five upper bound. The preceding classification forces $d$ even and yields $a_e w$ proportional to $f\wedge g$ and the part of $w$ avoiding $e$ proportional to $g^2$. Indeed the unique fully occupied orbital in the normalized five-form is $e$. Using $n_e=4/d$ fixes the relative moduli, and absorbing phases into the orbitals shows that $w$ is proportional to the square of the uniform pair sum on all $m=d/2$ sites.

Consequently $z$ is proportional to the $`(m-4)`$th power of the same pair sum. For any unit four-form multiplied by this normalized $z$, separate the singleton sectors again. A sector with $k$ complete pairs and $4-2k$ singletons has squared norm factor bounded by
```math
\binom{m-4+k}k^2\big/\binom m4.
```
Both the row and column counts in the disjoint-site product are $\binom{m-4+k}k$. When $`m\gt 4`$ the largest value requires $k=2$. All two-subset coefficients then agree, since any two adjacent two-subsets fit in an $(m-2)$-subset. Both original four-forms must therefore be proportional to $w$.

In particular, both real upper bounds are strict for odd $`d\gt 8`$. The endpoint $d=8$ has zero holes and was excluded from the classification.
