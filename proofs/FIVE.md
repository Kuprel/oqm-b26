# Ten and twelve fermions in any even dimension

For $N$ particles in $d=2m\ge N$ orbitals, the following values are sharp for the largest eigenvalue of the indicated reduced density matrix.

| $N$ | Cut $K$ | Maximum with trace $\binom NK$ | Divisor for trace one |
|---:|---:|---:|---:|
| 10 | 5 | $6(m-4)(m-3)/((m-2)(m-1))$ | 252 |
| 12 | 5 or 7 | $10(m-5)(m-4)/((m-2)(m-1))$ | 792 |

Together with [the reduction by particle count](../lean/ParticleRange.lean) these bounds prove Yang’s value for **every cut through twelve particles**. In particular, the six-particle cut of twelve particles follows from the size-five bound by the [parity argument](../lean/Parity.lean).

**Both bounds now have a proof checked entirely in Lean, in [TWELVE.md](TWELVE.md).** It uses different and smaller certificates. The calculation below is an independent check of the same bounds.

The proof is computer-assisted. Lean proves the analytic reduction and the equality construction. A separate calculation with integers and rational numbers proves the polynomial inequalities used by that reduction. The calculation has no dependence on a numerical solver and is outside the Lean kernel.

## From exterior products to one linear inequality

Put $p=2b+1$ with $b=2,3$ and $c=m-b-3$. It suffices to bound $`F=\|x\wedge y\|^2`$ for a maximizing pair of unit complex forms of degrees $p,5$. The trace convention and this equivalence are in [Density.lean](../lean/Density.lean). For $c=0,1$ the bound follows by treating the holes as the first input of degree zero or two. In general the target is
```math
Y=Y(b,2,c)=\binom{b+2}2 \frac{(c+1)(c+2)}{(c+b+1)(c+b+2)}.
```

Use the three copies $(x,x,y)$ and the [polynomials and sign conventions](COLOR.md) of the three-color calculation. Denote by $P$ their matrix coefficient, by $`P_2`$ the result of complementing the last input, and by $`P_0`$ the result of complementing the first. Let $`P_{-1}=P`$. Write
```math
A_z=\begin{pmatrix}1&1&0\\-z&1&0\\0&0&1\end{pmatrix},
\qquad J=\begin{pmatrix}1&0&0\\0&1&1\\0&1&1\end{pmatrix},
\qquad
\mathcal L(f)=\sum_{k=0}^p\frac{\Re [z^k] f(z)}{\binom pk}.
```
Define $`g(z)=P(A_z)`$ and $`h(z)=P(A_zJ)`$. First variation gives $h=Fg$ and the transfer decomposition gives $\mathcal L(g)\ge1$. It remains to prove
```math
Y\mathcal L(g)-\mathcal L(h)\ge0.\qquad(1)
```

There are three fixed cases with $`2\le c<b+1`$. The [certificate for (5,5,4)](../results/average/5-5-4.json) uses 46 nonnegative Fischer pairings. The [certificate for (7,5,4)](../results/average/7-5-4.json) uses 77 such pairings and three coefficients that vanish by [orbital degree](COLOR.md#degree-in-the-number-of-orbitals). The [certificate for (7,5,6)](../results/average/7-5-6.json) uses 80 pairings. The rest of the proof treats all integers $c\ge b+1$ at once.

## The parametric identity

Set $t=c-b-1$ and $n=2t+1=2c-p$. Write $`L=\operatorname{lcm}_{0\le k\le p}\binom pk`$.

| Degrees | First $c$ | $L$ | Positive tests | Degree bound | Evaluations |
|---|---:|---:|---:|---:|---:|
| [(5,5,2c)](../results/five-family.json) | 3 | 10 | 125 | 39 | 40 |
| [(7,5,2c)](../results/seven-five-family.json) | 4 | 105 | 230 | 48 | 49 |

Each certificate contains a polynomial $W$ in the field `target`, a common multiple $D$ in `lcm`, and the specified number of records in `terms`. Every polynomial is an integer coefficient list in increasing powers of $t$. A record $i$ gives a color $a$, three tensor degrees $(u,v,l)$, a list of vector coordinates, and two polynomials $`U_i,V_i`$. The coordinates consist of two occupancy triples and one polynomial amplitude. The matrix coefficient $`R_i(t)`$ uses the symmetric tensors of the matrix and cofactor matrix, and the determinant power $l$, exactly as in [the fixed tests](COLOR.md#positive-tests).

For $a=-1$ use the listed degrees and occupancies. For $a=0,2$ add $2t$ to $u$ and to component $a$ of every first occupancy triple. Put $`k_0=p+5`$ and $`k_2=2p`$. The row and column sums in the complemented color become $`n+k_a`$. Put $`b_i=1`$ for $a=-1$ and $`b_i=(n!)^2`$ for $a=0,2$. With $`[\ ,\ ]`$ denoting the bilinear Fischer pairing, the verified identity is
```math
L(c+b+1)(c+b+2)W(t)\big(Y\mathcal L(g)-\mathcal L(h)\big)
=\sum_i \frac{U_i(t)}{V_i(t)}\frac{\Re[P_{a_i},R_i(t)]}{b_i}.\qquad(2)
```
All $`U_i`$ have nonnegative coefficients. Each of $`W,D,V_i`$ has nonnegative coefficients and positive constant term. The vector coordinates may have either sign, since the same vector occurs on both sides of a matrix coefficient. Thus every summand is nonnegative by Fischer positivity, giving (1).

## Why finitely many evaluations suffice

Multiply (2) by $D(t)$. The checker verifies $`V_i\mid D`$ by integer polynomial division. The left side now has degree at most $2+\deg W+\deg D$ as a linear functional of the coefficients of $P$. The substitution expressing $`P_a`$ in terms of $P$ on matrices with the pivot diagonal fixed at one is independent of $t$. The off-diagonal exponents determine the remaining diagonal exponents from the margins.

For $a=0,2$ the following two counts handle the growing factorials.

1. In a symmetric coefficient for the matrix itself the two large occupations are $n+A,n+C$ with $A,C\ge0$. The checker verifies this at $t=0$. Fix all the table entries except its large diagonal entry, which must have the form $n+E$. The only varying factorials, after removing one factor $n!$, give
   ```math
   \frac{(n+A)!(n+C)!}{n!(n+E)!}
   =\prod_{j=1}^A(n+j)\prod_{j=E+1}^C(n+j).
   ```
   The second product vanishes if $`n+E<0`$, precisely when this table is unavailable. The degree is $A+C-E\le u-1$ because $A-E$ counts entries in the large row outside the large column, whose total capacity is $u-1-C$. The cofactor and determinant slots stay fixed.
2. In the Fischer weight the large diagonal is $n+B$, where $`0\le B\le k_a`$ since the other two column sums add to $`k_a`$. Removing the second factor $n!$ leaves a polynomial of degree at most $`k_a`$.

All off-diagonal sums are bounded independently of $t$. For an uncomplemented test both counts are constant. If $`s_i`$ is the largest degree of a vector coordinate, the bound on a summand after clearing denominators is therefore
```math
\deg D+\deg U_i-\deg V_i+2s_i+
\begin{cases}0 & a_i=-1,\\ u_i-1+k_{a_i} & a_i=0,2.\end{cases}
```

Taking the maximum including the target gives the two degree bounds in the table. Using the two exchange signs and transpose, the checker computes the residual for each independent coefficient of $P$. It finds zero in every case at all integer arguments from zero through the degree bound inclusive. This supplies more distinct roots than the degree of any nonzero residual polynomial, proving (2) for the entire family.

## Verification and conclusion

Run the following from the project root.

```sh
python3 -B -S scripts/check_five.py
```

The [checker](../scripts/check_five.py) uses only the Python standard library and the [finite coefficient expansion](../scripts/verify_color.py). Its output includes the three fixed cases. The proof uses the exact certificate data, so how a search selected the positive tests does not affect its correctness.

By (1), $(Y-F)\mathcal L(g)\ge0$, hence $F\le Y$. Together with the cases of zero and two holes this proves the required size-five bounds. The theorem [FiveFamily.bound](../lean/FiveFamily.lean) takes the averaged inequality as an explicit hypothesis and proves the size-five bound. The step to all cuts is [through_twelve_particles](../lean/ParticleRange.lean). [The equality construction](../lean/SlaterWitness.lean) applies to every one of them. The remaining higher-degree cases of B26 still require a general upper bound.
