# Earlier bounds for three particles out of six

[The joint measurement argument](SIX.md) supersedes these estimates. This note records an independent approach to the same problem.

Consider **all** six-fermion states in twelve orbitals. The following argument places the maximum probability for a projection onto a single normalized three-particle state in the interval

```math
[8\%, 8.265\%).
```

The upper endpoint corresponds to $1.653$ in the normalization of [B26](https://openquantumproblems.com/p/B26). The proposed sharp value is $1.6$. This is a written argument with exact arithmetic checks. Lean verifies the exterior-product reformulation and the paired estimates used here, as well as a diagonal contraction inequality. The proof below as a whole has not been formalized.

## Notation and two preliminary inequalities

Let $F_d$ be the maximum of $\lVert u\wedge v\rVert^2$ for two unit three-forms in $d$ orbitals. This equals the largest possible eigenvalue of the three-particle matrix with trace $\binom63=20$. See [the coordinate proof](B26/Density.lean). Convex combinations cannot increase the maximum.

Take a maximizing pair, which exists by compactness. It is orthogonal since $u\wedge u=0$ and $`F_d\gt 0`$. Write $F=F_d$, $w=u\wedge v$, and $A,B$ for the one-particle matrices of $u,v$, each of trace three. Set

```math
X=\lVert A-B\rVert_F^2,\qquad P=\lVert A+B\rVert_F^2.
```

The [three-form calculation](SIX.md) gives the two estimates

```math
F-1\le\frac{d-6}{2(d-2)}X,
\qquad
F-1\le\frac{d-6}{2(d+6)}P. \tag{1}
```

The first uses diagonal pair occupations in the eigenbasis of $A-B$. For the second, sum the first over three orthonormal bases of the same plane. The values of $X$ sum to $P+4(F-1)$.

## Fix one orbital

Choose any unit orbital $e$. Split $u=u_0+e\wedge u_1$ into the parts without and with $e$, and likewise for $v$. Let $p,q$ be the squared norms of $u_1,v_1$. Write $r$ for the occupation of $e$ in $w/\sqrt F$. Scaling $e$ by $\sqrt t$ in both inputs and renormalizing gives

```math
F\frac{1+(t-1)r}{(1+(t-1)p)(1+(t-1)q)}.
```

The derivative at $t=1$ vanishes, so $r=p+q$. In particular, $A+B$ is the one-particle matrix of the normalized product, and $0\le r\le1$ in every direction.

Projection onto the component without $e$ now gives

```math
F(1-r)\le F_{d-1}(1-p)(1-q)\le F_{d-1}(1-r/2)^2. \tag{2}
```

The other component gives a complementary estimate. First, set

```math
b=\left\lfloor\frac{d-2}{2}\right\rfloor,\qquad L=2-2/b.
```

On $e^\perp$, whose dimension is $d-1$, the squared norm of the product of a two-form and a three-form is at most $L$ times the product of their squared norms. Here is a direct justification.

1. Put the two-form in an orthonormal orbital basis where it is a sum of multiples of disjoint pairs. One can construct that basis by maximizing the absolute coefficient on an orthonormal pair. If the form is nonzero, rotating either orbital toward any third orbital with arbitrary phase forces both cross coefficients to vanish by stationarity. Continue in the orthogonal complement, appending zero coefficients if needed.
2. Group the terms of the three-form by their singly occupied sites, including a possible final unpaired orbital, and by their singleton choices. The two-form preserves these labels in the product. Different groups have orthogonal outputs.
3. A group with three singletons has product norm at most the product of the norms, since multiplying by an allowed pair gives distinct determinants. A group with one singleton has one full pair on at most $b$ available sites. If the singleton occupies the leftover orbital, all pair sites are available. Otherwise one site is blocked. On $j\ge2$ available sites, the [pair estimate](B26/Constant.lean) with sizes $1,1,j-2$ gives the squared factor $2-2/j\le L$. To apply the trilinear estimate, use the normalized product as the third vector indexed by its vacant sites and take absolute values. For fewer than two sites the product is zero.

Now scale just the occupied part of $u$ by a real parameter $t$, leaving $v$ unchanged. Stationarity of the normalized squared product at $t=1$ gives

```math
\mathrm{Re}\langle w,e\wedge u_1\wedge v_0\rangle=pF.
```

Only the part of $w$ containing $e$ contributes. Cauchy–Schwarz and the preceding two-form estimate give

```math
(pF)^2\le rF Lp(1-q).
```

Exchange $u,v$ if necessary so $p\ge q$. If $`r\gt 0`$, dividing by $pF$ yields

```math
\left(\frac FL-1\right)p\le q(1-r). \tag{3}
```

## Two spectral consequences

Suppose $`F\ge U\gt L`$ and write $a=U/L-1$, with $`0\lt a\lt 1`$ in the applications below. Equation (3) bounds every occupation by $r\le1-a$. Solving the same inequality for $p-q$ gives, also when $r=0$,

```math
|p-q|\le\frac{r(1-r-a)}{1-r+a}
\le H=1+3a-2\sqrt{2a(1+a)}.
```

For the last inequality set $s=1-r+a$. The middle term equals $1+3a-s-2a(1+a)/s$. As $e$ was arbitrary, every eigenvalue of $A-B$ is in $[-H,H]$. In odd dimension the trace-zero condition gives $X\le(d-1)H^2$. Indeed the smaller of the numbers of positive and negative eigenvalues is at most $(d-1)/2$, and the two signs have the same total absolute weight.

For even dimensions we use both endpoints of a spectral interval for $A+B$. Suppose $F_{d-1}\le V$ and $`0\lt l\lt 1`$ satisfies

```math
V(1-l/2)^2\le U(1-l).
```

Equation (2) implies $r\ge l$ because $(1-r/2)^2/(1-r)$ is increasing on $[0,1)$. Thus all $d$ eigenvalues are in $[l,1-a]$ with sum six. The largest possible $P$ is obtained with all but at most one eigenvalue at an endpoint. Moving any two interior values apart while preserving their sum increases their sum of squares. This proves the rule directly.

## Four exact contradictions

Each row assumes $F_d\ge U$ and then forces a strictly smaller value by (1). The odd rows need no bound from a smaller dimension. On even rows use the preceding odd row as $V$. The listed upper bounds on $H$ follow by squaring the radical inequality with positive sides.

| Orbitals | Trial $U$ | Spectral constraint | Forced upper bound on $F_d$ |
|---|---:|---|---:|
| 9 | 1.406 | $H\le0.486$ | $614647/437500$ |
| 10 | 1.527 | $0.439\le r\le0.982$ | $1525633/1000000$ |
| 11 | 1.593 | $H\le0.461$ | $572521/360000$ |
| 12 | 1.653 | $0.320\le r\le0.966875$ | $2115129/1280000$ |

The [rational checker](scripts/six.py) reproduces the implications. At twelve orbitals the [paired construction](B26/Attainment.lean) gives the lower endpoint $8/5$. Dividing by 20 gives the stated probability interval. The remaining gap is less than 0.265 percentage points.

## A refinement using off-diagonal entries

The following refinement gives $`F_{12}\lt 1.643`$. It uses [a certificate](results/contrast.json) with [an exact checker](scripts/contrast.py). The role of linear programming is limited to finding weights.

Set $M=A+B$, $D=A-B$ and $`t=U/V-1\gt 0`$. Write $r$ for the expectation of $M$ in any unit orbital. Equation (2), with the factor $(1-p)(1-q)$ retained, and equation (3) imply

```math
|p-q|\le\min(f(r),g(r)),\qquad
f(r)=\sqrt{r^2-4t(1-r)},\qquad
g(r)=\frac{r(1-r-a)}{1-r+a}.
```

The possible interval is $[2(\sqrt{t(1+t)}-t),1-a]$. Both functions are concave there. For any affine upper bound $h$ obtained from a tangent to either curve and increased slightly to be strictly positive, we get $-h(M)\le D\le h(M)$. Conjugating by $h(M)^{-1/2}$ gives a Hermitian contraction. Thus in an eigenbasis for $M$, every row satisfies

```math
\sum_j\frac{|D_{ij}|^2}{h(r_i)h(r_j)}\le1.
```

The checker encloses the interval by rounding the lower endpoint down, and divides that enclosure into 48 bins. For each tangent $h_k$ it uses a positive upper bound $u_{sk}$ on bin $s$. For $f$ it uses the numerator $(x+2t)r+2t(x-2)$ of the tangent at $x$, divided by a downward rounding of $f(x)$. The numerator is checked nonnegative. For $g$ it uses the exact rational tangent at a rational point. The checker adds $10^{-8}$ to each guard and rounds its maximum up.

For every pair of bins $s,t$ and every endpoint $r$ of bin $s$, the certificate verifies

```math
w_{sk}\ge0,\qquad
\sum_k\frac{w_{sk}+w_{tk}}{u_{sk}u_{tk}}\ge2,\qquad
\sum_k w_{sk}\le c_0+c_1 r+c_2 r^2,\qquad c_2\le0.
```

The last polynomial bound holds throughout the bin by concavity. Replace the denominators in the row inequalities by their bin upper bounds, weight by $w_{sk}$ for each row in bin $s$, and sum. Averaging the resulting left side with its transpose shows it is at least $X$, since $|D_{ij}|=|D_{ji}|$. On the right use $\mathrm{Tr}(M)=6$ and the lower bound on $P$ from (1). Thus

```math
\frac{2(d-2)}{d-6}(U-1)\le X\le dc_0+6c_1+c_2\frac{2(d+6)}{d-6}(U-1).
```

Starting with $V=1.406$ at dimension nine and then using the previous row for $V$, these bounds contradict each other.

| $d$ | $U$ | Required minimum of $X$ | Certified upper bound |
|---|---:|---:|---:|
| 10 | 1.525 | $21/10$ | 1.85255699 |
| 11 | 1.582 | $2619/1250$ | 2.05367575 |
| 12 | 1.643 | $643/300$ | 2.07126468 |

The [verification log](results/contrast.txt) can be reproduced with `python3 -S scripts/contrast.py`. The optional `--generate` mode requires SciPy.
