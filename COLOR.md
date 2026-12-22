# Three copies and a polynomial certificate

This note records a reduction for the **unrestricted** upper bound. The reduction works for every finite dimension. The rational data are finite tests. Finding a proof for every parameter triple remains the central question.

## From exterior products to three polynomials

Put $d=p+q+r$. The maximum $F$ of $`\|x\wedge y\|^2`$ is taken over unit complex forms of degrees $p,q$. Let $x,y$ realize this maximum. The [parity and duality reduction](B26/ColorCriterion.lean) leaves $p=2b+1$, $q=2a+1$, $r=2c$, where $1\le a\le b$, $b\ge2$, $c\ge2$. Write

```math
Y=\frac{(a+b)!(b+c)!(c+a)!}{a!b!c!(a+b+c)!}.
```

Use three copies of the one-particle space, called colors $0,1,2$. For a three-by-three matrix $M$ put

```math
P(M)=\langle x_0\wedge x_1\wedge y_2,
  \Lambda(M\otimes I_d)(x_0\wedge x_1\wedge y_2)\rangle.
```

The subscripts specify the copies. The action $\Lambda$ applies the indicated map to every occupied mode. Ordering the modes by orbital first, the matrix element is a product of minors of $M$, one minor at each orbital. The amplitude of three occupied sets $A,B,C$ must include the three shuffle signs for $A,B$, $A,C$ and $B,C$. This is implemented in [ColorOrbit.lean](B26/ColorOrbit.lean).

Each monomial in $P$ has a nonnegative exponent table with row and column sums $(p,p,q)$. Setting the three diagonal variables to one loses no information because these margins fix their exponents. Exchanging rows 0 and 1 multiplies the polynomial by $(-1)^p$. The same holds for columns. Transposing a table conjugates its coefficient.

Complement either the third input or the first input by the conjugate Hodge star. Write the resulting polynomials as $P_2$ and $P_0$, keeping the original color positions. To complement color $h$, place that color last while doing the following calculation. On matrices with lower right entry one,

```math
P_h\left(\begin{matrix}A&b\\c&1\end{matrix}\right)
 = P\left(\begin{matrix}A-bc&b\\-c&1\end{matrix}\right).
```

Here $b$ is a column and $c$ is a row. At one site, exchange the row and column occupation bits of the last color and complement both. The minor changes by a factor $-1$ exactly when the old row bit was one and the old column bit zero. Over all sites these signs cancel the shuffle and Hodge signs by [cross_sign](B26/ColorSign.lean). The resulting [cross_orbit](B26/ColorCross.lean) equality holds for arbitrary complex amplitudes of fixed degree. The formalization orders the factors in $P_0$ as $x,y,\star x$, a simultaneous permutation of rows and columns.

## Positive tests

For polynomials in the entries of $M$, use the **bilinear** Fischer pairing

```math
[P,R] = \sum_N \left(\prod_{i,j} N_{ij}!\right) P_N R_N.
```

When $R$ is a matrix coefficient $\langle v,M^{\otimes n} v\rangle$, its pairing with any of the three polynomials is real and nonnegative. To see this, first take two tensor coefficients, with word amplitudes $u_i,v_j$. For equal exponent tables the factorial factor counts the bijections between the tensor slots that preserve both the row and column letters. Sum by bijection instead of by table. The contribution of a fixed bijection is the absolute square of the sum of $u_i v_j$ over word pairs that agree along that bijection. Different numbers of slots give zero. The [counting lemma](B26/Matching.lean) and [Fischer identity](B26/Fischer.lean) formalize this calculation. Sums and products of matrix coefficients remain valid tests. Minors have alternating tensor realizations, so the same proof applies to the orbital products and to all the test vectors below.

The rational data use test vectors with $u$ symmetric slots of $M$, $v$ symmetric slots of its cofactor matrix and $h$ determinant factors. In the unnormalized symmetric basis the matrix element with occupations $i,j$ is

```math
\sum_{N:\,N\mathbf{1}=i,\ N^T\mathbf{1}=j}
  \frac{\prod_k i_k! j_k!}{\prod_{k,l}N_{kl}!}\, M^N .
```

Indeed one can sum over words of the specified counts on both sides and scale the orbit sums by the products of the count factorials divided by the square root of the number-of-slots factorial. Each cofactor uses the signed complementary pair of colors. Each test in the JSON files gives a positive rational weight, a polynomial index ($-1$ for $P$), the three slot counts, then an integer vector. A vector entry lists its two triples of occupations followed by its coefficient. No representation-theoretic decomposition is needed to verify a test.

The [Lean certificate through fourteen orbitals](FOURTEEN.md) uses products of three symmetric tensor kernels. It has its own integer data, coefficient extraction and proof of the final identity. It needs neither the JSON files nor a separate arithmetic checker.

## Identities at a maximum

Let $J_{ij}$ be the identity with the two additional entries $ij,ji$ equal to one. Put

```math
A(t)=\begin{pmatrix}1&t&0\\1&1&0\\0&0&1\end{pmatrix},\qquad
G(t)=P(A(t)),\qquad H(t)=P(A(t)J_{12}).
```

The [merge](B26/ColorMerge.lean), [stationarity](B26/ColorStationary.lean), [square](B26/ColorSquare.lean) and [mixing](B26/ColorMix.lean) calculations give

```math
P(I)=1,\qquad P(J_{12})=F,\qquad
P(J_{02}J_{12})=F^2,\qquad H(t)=F G(t).
```

The more general [mixing identity](B26/ColorMix.lean) allows any state in the first slot. Applying it to the reversed maximizing pair and [exchanging colors 1 and 2](B26/ColorWeight.lean) gives
```math
P(BJ_{12})=F P(B)
```
for every matrix $B$ that mixes colors 0 and 2 and fixes color 1. This gives a second set of coefficient constraints for the search.

The two first-variation identities say that contracting $x\wedge y$ against $x$ or $y$ returns $Fy$ or $Fx$ respectively, with the corresponding order of the cut. The product of the two merge matrices tests the squared norm of the first contraction. Mixing the first two colors leaves the third copy intact, so contracting that copy gives the last identity.

For $0\le j\le p$ define

```math
B_j(t)=(1-t)^{p-j}\sum_{i=0}^j\binom ji^2 t^i.
```

Write $b_k$ for its coefficients. For $D(t)=\sum_k d_k t^k$ set

```math
L_j(D) = \frac{\sum_{k=0}^p (k!(p-k)!)^2 b_k d_k}
                   {\sum_{k=0}^p (k!(p-k)!)^2 b_k^2}.
```

Then $L_j(G)\ge0$. Homogenize $B_j$ in the two-by-two submatrix, putting $M_{01}M_{10}$ in each factor of $t$ and $M_{00}M_{11}$ in place of each missing power. This is the product of a determinant power with the middle diagonal coefficient of the symmetric tensor of degree $2j$, by the word count above. Multiply by $M_{22}^q$. Its Fischer pairing with $P$ is precisely $q!$ times the numerator. The denominator is positive.

## Coefficient check

Run the independent standard-library verifier from this directory with

    python3 scripts/verify_color.py

For each file in [results/color](results/color), the verifier expands the following identity over rational numbers, taking real parts of coefficients of the invariant polynomials.

```math
Y-F=\sum_i \alpha_i [P_{h_i}, R_i]
      +\sum_j\beta_j \big(L_j(H)-Y L_j(G)\big)
      +\gamma\big(P(J_{02}J_{12})-2Y F+Y^2\big).
```

The constant terms stand for multiples of $P(I)$. A record marked "max" with index $k$ gives a multiplier for $j=2k$, except that index $\lfloor p/2\rfloor+1$ denotes the last square. All multipliers must be nonnegative. The verifier enumerates the tables with both margins $(p,p,q)$, expands the two complementary substitutions and checks the residuals modulo the two exchange signs and transpose. If $`F\gt Y`$, then every term on the right is nonnegative because $L_j(H)=F L_j(G)$ and the last parenthesis is $(F-Y)^2$. This contradicts the sign of the left side.

The Lean theorem [all_of_odd_family](B26/ColorCriterion.lean) reduces the original upper bound to a bound on all feasible polynomials in the remaining odd family. The finite rational coefficient checks are separate from the Lean development. They do not prove that suitable certificates exist for the unbounded family.

## A single weighted inequality

A second approach uses one linear inequality on the three polynomials. Its hypothesis drops all the relations that involve $F$. Write
```math
A_z=\begin{pmatrix}1&1&0\\-z&1&0\\0&0&1\end{pmatrix},
\qquad P(A_z)=\sum_{k=0}^p c_k z^k,
\qquad P(A_z J_{12})=\sum_{k=0}^p d_k z^k.
```
The candidate bound for the real parts is
```math
\sum_{k=0}^p\frac{\Re d_k}{\binom pk}
\ \le\ Y\sum_{k=0}^p\frac{\Re c_k}{\binom pk}.
```
This keeps the spin-zero test from the earlier calculation. Indeed the coefficient of $t^k$ in $B_0$ is $(-1)^k\binom pk$. Multiplying by the Fischer weight and dividing by the prescribed normalization gives $(-1)^k/((p+1)\binom pk)$. The sign is absorbed into $z$ and $p+1$ cancels. At a maximum all the coefficients are real and $d_k=F c_k$.

Here is a direct sign proof for the right hand sum. Let $N(z)=I+zE_{20}$ and let $u$ be the amplitude of $x,y,\star x$ in that order. Complementing the second copy of $x$ gives
```math
P(A_z)=\langle\Lambda(N(1)\otimes I)u,\Lambda(N(z)\otimes I)u\rangle .
```
Every term with $p-k$ particles remaining in color zero has been multiplied by $z^k$. Consequently $c_k$ is the sum of the squared absolute values of the corresponding entries of $\Lambda(N(1)\otimes I)u$. In particular $c_0=1$ and $c_k\ge0$. The denominator is at least one. This proof works for arbitrary unit inputs, including unequal degrees in the two slots. See [orbit_moments](B26/ColorMoment.lean).

The [weighted reduction](B26/ColorAverage.lean) defines the sufficient inequality for real coefficient lists. It proves that this inequality implies the desired bound at a maximum. The inequality on abstract triples [fails for (9,3,4)](OBSTRUCTION.md). Additional constraints are needed for an argument in arbitrary dimension. The files in [results/average](results/average) use positive tests and, in three cases, the orbital degree identities below. The checker rejects any use of a maximizing equation in these files. Their residual is computed on the original coefficients of $P$ after both complementary substitutions, with the two exchange signs and Hermitian symmetry as before.

## Degree in the number of orbitals

Let $J$ be the three-by-three all-ones matrix. Put $P_t(M)=P(M+tJ)$. Every minor in an orbital factor of $P_t$ has degree at most one in $t$. Indeed, a term choosing the new column in two or more positions has two identical columns. There are $d$ orbital factors in each product. Thus
```math
\deg_t P_t\le d.
```
The theorem [orbit_degree](B26/OrbitalDegree.lean) proves this with coefficients in the polynomial ring in all nine entries of $M$. It applies to arbitrary inputs of the orbital polynomial.

Let $u$ be a nonnegative three-by-three integer table with total $|u|$, and $N$ run over the tables with both margins $(p,p,q)$. If $`2p+q-|u|\gt d`$, the coefficient of $M^u t^{2p+q-|u|}$ vanishes. The binomial theorem gives the exact linear identity
```math
\sum_N P_N \prod_{i,j}\binom{N_{ij}}{u_{ij}}=0.
```
Here a binomial coefficient is zero when the lower argument exceeds the upper one. The condition is strict. At exponent $d$ the coefficient can be nonzero.

In the averaged files a record with kind `degree` contains a signed rational multiplier and the nine entries of $u$ in row order. The verifier checks the degree condition, then expands that multiple of the displayed zero identity. All Fischer tests still require positive weights. The verifier still requires every residual coefficient to be zero. The original seven averaged files use only positive tests.

## The thirteen cases through twenty orbitals

[The largest-ratio reduction](THREEWORST.md#the-remaining-range) leaves only $(p,q,r)=(2b+1,2a+1,2c)$ with $b\ge a\ge2$ and $c\ge2$. In $d\le20$ these integers satisfy $a+b+c\le9$. The complete list and the corresponding averaged certificates are below.

| $d$ | $(p,q,r)$ | $Y$ | Positive tests | Degree identities |
|---:|---|---:|---:|---:|
| 14 | [(5,5,4)](results/average/5-5-4.json) | $12/5$ | 46 | 0 |
| 16 | [(5,5,6)](results/average/5-5-6.json) | $20/7$ | 46 | 0 |
| 16 | [(7,5,4)](results/average/7-5-4.json) | $20/7$ | 77 | 3 |
| 18 | [(5,5,8)](results/average/5-5-8.json) | $45/14$ | 46 | 0 |
| 18 | [(7,5,6)](results/average/7-5-6.json) | $25/7$ | 80 | 0 |
| 18 | [(7,7,4)](results/average/7-7-4.json) | $25/7$ | 119 | 3 |
| 18 | [(9,5,4)](results/average/9-5-4.json) | $45/14$ | 101 | 13 |
| 20 | [(5,5,10)](results/average/5-5-10.json) | $7/2$ | 46 | 0 |
| 20 | [(7,5,8)](results/average/7-5-8.json) | $25/6$ | 80 | 0 |
| 20 | [(7,7,6)](results/average/7-7-6.json) | $100/21$ | 122 | 0 |
| 20 | [(9,5,6)](results/average/9-5-6.json) | $25/6$ | 111 | 3 |
| 20 | [(9,7,4)](results/average/9-7-4.json) | $25/6$ | 179 | 13 |
| 20 | [(11,5,4)](results/average/11-5-4.json) | $7/2$ | 111 | 37 |

For each row the identity has the following meaning. The difference $Y\operatorname{average}(c)-\operatorname{average}(d)$ is a positive combination of Fischer tests plus multiples of the zero identities above. The moment lists $c,d$ here are the ones defined in the preceding section. At a maximizing pair $d_k=F c_k$ and $`\operatorname{average}(c)\gt 0`$, so this identity gives $F\le Y$.

The verification has two parts.

* Lean proves the orbital degree bound and the implication [through_eighteen_of_averages](B26/OrbitalDegree.lean) from the first seven polynomial inequalities to all physical upper bounds through eighteen orbitals. The [first case](FOURTEEN.md) also has an independent proof in Lean. The [implication through twenty orbitals](B26/Twenty.lean) takes the remaining twelve rows as the explicit hypothesis `TwelveAverages`.
* The [rational checker](scripts/verify_color.py) expands and verifies the coefficient identities for this table outside Lean. Run `python3 -S scripts/verify_color.py` to check every file, including the presence of all thirteen required averaged certificates. The [output](results/fischer-checks.txt) reports each residual count.

Twelve rows still require external arithmetic verification. The finite list gives no general construction for larger dimensions.

## Families with unboundedly many holes

[Two parametric identities](FIVE.md) prove the averaged inequality for $(5,5,2c)$ at $c\ge3$ and $(7,5,2c)$ at $c\ge4$. Together with the fixed cases in the table, this covers every $c\ge2$ in both families. The [independent arithmetic log](results/five-checks.txt) records the degree bounds and exact evaluations. [ParticleFamilies.lean](B26/ParticleFamilies.lean) shows how the required families change as the particle count increases.
