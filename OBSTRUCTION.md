# A limitation of the three-polynomial criterion

The hypotheses of [Color.Feasible](B26/ColorCriterion.lean) allow an exact example at
$(p,q,r)=(9,3,4)$ with $`F=11/5\gt 15/7=Y`$. There is **no corresponding maximizing pair of exterior states**, as the argument below shows. This rules out the standalone polynomial criterion for all parameters. It leaves Yang’s conjecture open.

## Exact arithmetic

Run `python3 scripts/check_obstruction.py`. The [data](results/obstruction.json) give each polynomial as a positive rational combination of matrix coefficients of the symmetric powers of the defining and cofactor representations tensored with determinant powers. Each coefficient uses the same test vector on the left and right. The normalization is the one in [COLOR.md](COLOR.md). Thus the Fischer pairing with any matrix coefficient of positive type is nonnegative by the word sum of squares. The script uses color order $(\star x,x,y)$ for the third polynomial. Permuting these colors cyclically gives the order $(x,y,\star x)$ used in Lean.

The checker reconstructs all three polynomials. It verifies the margins, transpose symmetry, the two required exchanges, both changes of variables, normalization, the two mixing identities for every two-by-two matrix, and the square evaluation. The first moment list is nonnegative and starts with $1,27/5$. The mixed moment list is $(1,6/5,12/5,0)$. Since the mixing identity multiplies every first-list coefficient by $11/5$, this also disproves the sufficient weighted inequality on abstract polynomial triples.

One way to find the data is to expand the pairing construction formally. Reserve a single orbital $f$, and treat the other fifteen orbitals as $15/2$ pair sites. Use the patterns $\star x\sim f\wedge g^3$, $y\sim f\wedge g$, with $g$ the formal sum of the pair determinants. Expand over the number $k$ of distinct used sites using $\binom{15/2}{k}$. At most $3+3+1=7$ are needed. The formal value is $3(15/2-2)/(15/2)=11/5$. This device for finding coefficients plays no role in checking them.

## Why actual maximizers cannot give these coefficients

Write $X,Y$ for the one-body matrices of $x,y$ and $w=x\wedge y$. The moments above would give
```math
\mathrm{Tr}\,X^2=27/5,\qquad \mathrm{Tr}(XY)=6/5.
```
Indeed, exchanging a single orbital between two copies gives minus their one-body trace overlap. Differentiating the link evaluation with respect to the diagonal entry of the last color gives
```math
\sum_i\|x\wedge a_i y\|^2=3-2(6/5)+12/5=3.
```
To see this directly, write the two-color link with last diagonal entry $1+t$ as the Gram matrix of $(1,0)$ and $(1,\sqrt t)$. The coefficient of $t$ is the squared norm of the part with one particle of $y$ sent to the second output color. In a monomial with $l$ exchanges the last diagonal exponent is $3-l$.

Apply the [one-particle identity](DERIVATIVE.md) with the inputs reversed and $t=2/11$. Put $`V=\mathrm{Tr}\,Y^2`$ and $D=(9Y-2X)/11$. This yields
```math
3\ge\frac{11}{5}\left(\frac{12}{11}-\frac{48}{121}
 +\frac{81V-36(6/5)+4(27/5)}{121}\right).
```
Hence $V\le19/15$. On the other hand
```math
\|Y+13X/9-I\|_F^2=V-19/15.
```
Equality must hold throughout. In particular $Y=I-13X/9$ and creation on $w$ by each row of $D$ vanishes. Since $`\mathrm{Tr}\,D=9/11`$, pick a nonzero row and normalize it to a unit orbital $e$. The occupation of $e$ in $w/\sqrt F$ equals one. Its one-body matrix is $X+Y=I-4X/9$. Thus the occupations in $x,y$ are respectively zero and one. Write $y=e\wedge u$ for a unit two-form $u$. The [two-form result](B26/EightEstimate.lean) gives
```math
F\le\|u\wedge x\|^2\le15/7,
```
a contradiction. This is a written argument with an independent rational check of the polynomials. The exclusion of these specific data has not been formalized end to end.

## A shorter obstruction at a largest ratio

The [comparison with derivatives of the other input](DERIVATIVE.md) gives a second exclusion if this triple were to attain the largest ratio in its dimension. Here $T(x,y)=12/5$ is the two-particle overlap. The alternating overlap formula on a three-form gives $L(y)=3-\mathrm{Tr}(Y^2)$. The square $`\|Y+13X/9-I\|_F^2`$ above gives $\mathrm{Tr}(Y^2)\ge 19/15$ without using stationarity. The necessary inequality is therefore
```math
\frac{3}{4}\frac{12}{5}\le L(y)\le 3-\frac{19}{15}.
```
The left side exceeds the right by $1/15$. The comparison itself is checked in Lean. The moment translations in this example are written calculations.

## An obstruction with both odd inputs at least five

The [coupled comparison](TWENTYTWO.md) now resolves this case for exterior states. The obstruction below explains why the earlier test alone could not do so.

The reduction to larger odd inputs removes $(9,3,4)$ as a candidate for the largest violating ratio. The three-polynomial criterion also fails **inside** the remaining range. In $22$ orbitals take the degrees $(13,5,4)$. The [second data file](results/obstruction-13-5-4.json) passes the polynomial tests with
```math
F=\frac{510}{133}>Y(6,2,2)=\frac{56}{15},\qquad
F-Y=\frac{202}{1995}.
```

Run `python3 -B -S scripts/check_obstruction.py` to check both examples. The [exact output](results/obstructions.txt) includes the moments and the scalar checks below. Each term of the positive decompositions contains at most $22$ minor factors, so the [orbital degree test](COLOR.md#degree-in-the-number-of-orbitals) holds too. The two mixing identities imply $d_k=F c_k$, hence these polynomials also contradict the proposed averaged inequality at this triple. This is an obstruction to the polynomial method. It supplies no fermionic counterexample.

### Why these data cannot occur at the largest violating ratio

Suppose a maximizing triple $x,y,z$ of unit forms could give those data at the largest ratio in dimension $22$. Write $X,Y_1$ for the one-body matrices of $x,y$, and $V=\operatorname{Tr}(Y_1^2)$. The first polynomial moment gives $\operatorname{Tr}(X^2)=169/21$. The mixed list gives the marginal overlaps of $x,y$,
```math
(T_0,T_1,T_2,T_3,T_4,T_5)
=\left(1,\frac{52}{21},\frac{2834}{399},\frac{2860}{399},\frac{715}{133},0\right).
```
For the moment identification, use a shear moving particles from the first color to the complemented last color as in [the moment construction](COLOR.md#a-single-weighted-inequality). A component transferring $k$ particles sums over the $k$-sets removed from one input and inserted in the complemented input. The scalar product of two such terms is the product of the two marginal entries with the indices reversed. Summing gives the trace overlap. In particular $T_1=\operatorname{Tr}(X Y_1)$.

The [derivative expansion](SLOPE.md#removing-high-orders) gives
```math
\sum_i\|(a_i y)\wedge x\|^2=\sum_{k=0}^5(-1)^k(5-k)T_k=\frac{990}{133}.
```
The [one-particle inequality](DERIVATIVE.md) with $t=4/17$ and $D=(13Y_1-4X)/17$ implies
```math
\frac{33}{17}\ge 10t-18t^2+
 (1-t)^2 V - 2t(1-t)T_1+t^2\operatorname{Tr}(X^2).
```
This gives $V\le37/21$. But
```math
\|Y_1+17X/13-I\|_F^2=V-37/21.
```
So $Y_1=I-17X/13$, and equality holds in the derivative estimate. The squared remainders in that estimate imply that creation on $y\wedge x$ by each row of $D$ vanishes. Since $\operatorname{Tr}D=13/17$, normalizing a nonzero row gives a fully occupied orbital $e$ of the product. Its one-body matrix after normalization is $X+Y_1=I-4X/13$. Thus $x$ has zero occupation at $e$ and $y$ has unit occupation there.

Write $y=e\wedge u$ with $u$ a unit four-form avoiding $e$. In a basis starting with $e$, only the derivative at $e$ contributes to the self energy of $y$. By the [eight-particle theorem](EIGHTPROOF.md) at the middle cut in dimension $22$,
```math
S=\sum_i\|y\wedge a_i y\|^2=\|u\wedge u\|^2\le Y(2,2,7)=\frac{216}{55}.
```
At a largest violating ratio the [self-transfer inequality](DERIVATIVE.md#testing-with-derivatives-of-the-other-input) also gives
```math
Y(6,2,2) T_4\le Y(4,2,4) S,\qquad
S\ge\frac{1144}{285}>\frac{216}{55}.
```
The gap is $272/3135$. Consequently the polynomial example cannot represent a largest violating pair. This exclusion uses the analytic constraints on the two forms in addition to the three-polynomial information. The calculation for these specific data is a written argument with rational checks. Its general derivative, self-transfer and eight-particle inequalities are verified in Lean.

### Exclusion even at a maximum of this one cut

The [eight-particle equality argument](EIGHTPROOF.md#structure-of-equality-for-eight-particles) removes the need to maximize a ratio across other cuts in this example. The derivative argument through $y=e\wedge u$ above uses only stationarity at the single maximum. Put $z=\star(x\wedge y)/\sqrt F$. Then $z$ is a unit four-form avoiding $e$ and cyclicity gives $`\|y\wedge z\|^2=F`$. Both $u$ and $z$ are four-forms on the 21-dimensional orthogonal complement of $e$. Hence
```math
F=\|u\wedge z\|^2<\frac{6(21-6)(21-4)}{21(21-2)}=\frac{510}{133},
```
a contradiction. Strictness comes from the odd dimension. The numerical upper bound alone would give equality with the polynomial example. This is a written exclusion, using the classification of the six-particle equality case in addition to the formal upper bounds.
