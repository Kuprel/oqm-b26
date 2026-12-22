# Simultaneous contractions and their squared norms

Take unit forms $y,x$ of degrees $q\le p$ on $d=q+p+r$ orbitals. This calculation is intended for odd $q=2a+1$, $p=2b+1$, even $r=2c$, although the decomposition is more general. Set $s=a+b+c$ in the odd case. Let $T_k$ be the trace of the product of the $k$-particle marginals of $x,y$, with $T_0=1$. In [Ordering.lean](B26/Ordering.lean) the quantity $(q-k)!T_k$ is expressed by ordered contractions. In particular
```math
F=\|x\wedge y\|^2=\sum_{k=0}^q(-1)^k T_k.
```

## Decomposition

On linear maps from degree $q$ to degree $p$ use the operations
```math
Kf=\sum_i a_i f a_i^*,\qquad Lf=\sum_i a_i^* f a_i .
```
They are mutually adjoint in the Hilbert–Schmidt inner product. Both input and output degrees decrease by one for $K$ and increase by one for $L$. The anticommutation rules give $KL-LK=rI$ in the indicated degrees. The eigenvalues of $LK$ therefore belong to the list $j(j+r+1)$ for $0\le j\le q$. Indeed, decompose $Kf$ at the lower degrees where $r$ is replaced by $r+2$. For its $`j`$th component $g_j$, the map $L g_j/((j+1)(j+r+2))$ contracts to $g_j$ and has eigenvalue $(j+1)(j+r+2)$. Subtraction of all these lifted components leaves a map in the kernel of $K$.

Apply this decomposition to $f=|x\rangle\langle y|$, and let $Q_j$ be the squared norm of the $`j`$th orthogonal component. After $k$ contractions a component of index $`j`$ picks up a squared norm factor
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

## The paired examples

For the usual paired states, the triangular transform above has a simple pattern. The odd weights vanish, and consecutive even weights appear to satisfy
```math
\frac{Q_{2k}}{Q_{2k-2}}=
\frac{(a-k+1)(b-k+1)(2k-1)(2c+2k-1)(2c+4k+1)}
{k(c+k)(2a+2c+2k+1)(2b+2c+2k+1)(2c+4k-3)}
\quad(1\le k\le a).
```
The [exact checker](scripts/check_modes.py) starts with determinant counts and solves for $Q$ by back substitution. It tests the identities on [995 parameter triples](results/modes.txt).

**Open step.** Positivity and normalization of the weights alone permit much larger values. A sharp inequality for weights that arise from an actual pair of forms at a maximum is still needed. The ratio identity above is only a pattern tested on the equality examples.

## Interpolation on the even indices

For $r=2c$ write $t_j=j(j+2c+1)$ and define
```math
B_{c,k}(j)=\prod_{i=0}^{k-1}(t_j-t_{2i}),\qquad
 D_k=\sum_{j=0}^{q}B_{c,k}(j)Q_j .
```
Then
```math
\binom{2c+j}{j}
   =\sum_{k=0}^{c}\frac{\binom ck}{(2k)!} B_{c,k}(j).
```
Here is a proof. On polynomials in $t_j$ use the divided difference
```math
\delta_c u(j)=\frac{u(j+2)-u(j)}{2(2j+2c+3)}.
```
Cancelling common factors gives $\delta_c B_{c,k}=k B_{c+1,k-1}$ for $k\ge1$. The binomial is a polynomial in $t_j$ of degree $c$, by pairing the factors $j+i$ and $j+2c+1-i$. To extract its coefficient at $B_{c,k}$ apply $\delta_c,\ldots,\delta_{c+k-1}$ in succession, evaluate at zero and divide by $k!$. At the $`h`$th stage one uses
```math
\delta_{c+h}\binom{2c+j}{2c-2h}
 =\frac{c-h}{(2c-2h)(2c-2h-1)}\binom{2c+j}{2c-2h-2}
 \qquad(0\le h<c).
```
These factors give the claimed coefficient. This proves the identity on odd indices too.

Consequently
```math
F=1+\sum_{k=1}^{c}\frac{\binom ck}{(2k)!}D_k
       -2\sum_{j\ \mathrm{odd}}\binom{2c+j}jQ_j .
```
For example $D_1=T_1$ and $D_2=4T_2-(2c+4)T_1$. In the paired examples, the rational checks give
```math
D_k=(2k)!\,\frac{\binom ak\binom bk}{\binom sk}
 \qquad(0\le k\le a),
```
with the higher moments zero. Inserting these values and zero odd weights gives exactly the [binomial expansion](HIERARCHY.md) of Yang’s proposed value. The terms $B_{c,k}(j)$ can have either sign on odd indices. Proving the corresponding upper bound on the weighted sum for arbitrary inputs is still open here.

## Exact difference at a largest ratio

Set $M_k=D_k/(2k)!$ and $m_k=\binom ak\binom bk/\binom sk$ for $0\le k\le c$. If the global maximum ratio is $`D\gt 1`$ and is attained at the indicated odd degrees, then
```math
\sum_{k=1}^c\binom ck(M_k-Dm_k)
 =2\sum_{j\ \mathrm{odd}}\binom{2c+j}j Q_j + D-1 .
```
Thus it suffices to bound the left side by the first term on the right at these maxima. Dropping the odd contribution would require a stronger inequality. The unit term at $k=0$ is what leaves the strict difference $D-1$.

Lean’s interactive checker has verified the decomposition for arbitrary complex forms, the interpolation identity and this exact difference. The main declarations are `B26.Color.Ladder.spectral`, `interpolate`, `exact_excess` and `violation`. The recursive calculation in `shell` expands the central $2h$ factors of the binomial first and adds the two outside factors at the next step. The paired recurrence is separate and has only been tested by rational calculations.

## Orthogonal projections after alternating contractions

There is a second expansion in which each positive term is itself a squared Hilbert–Schmidt norm. Assume $`c\gt 0`$. Write $f_j$ for the component of $f$ with eigenvalue $t_j$. Set
```math
H_k=\sum_{j\ge 2k}\frac{K^{2k} f_j}{\prod_{i=0}^{k-1}(t_j-t_{2i+1})},
 \qquad E_k=K H_k-L H_{k+1}.
```
In particular $H_0=f$, $H_{a+1}=0$, and $H_k$ maps degree $q-2k$ to degree $p-2k$. For $j\ge 2k+2$, applying $L$ to the $`j`$th summand for $H_{k+1}$ cancels precisely the last denominator. The term for $2k$ in $H_k$ is killed by $K$. Only the term for $2k+1$ remains in $E_k$, and $K E_k=0$. Equivalently $L H_{k+1}$ is the orthogonal projection of $K H_k$ onto the image of $L$.

Write $R_k(j)=0$ for $`j\lt 2k`$, with
```math
R_k(j)=\prod_{i=0}^{k-1}\frac{t_j-t_{2i}}{t_j-t_{2i+1}}
 \quad (j\ge 2k).
```
The contraction formula gives
```math
\|H_k\|^2=\sum_j R_k(j)Q_j,\qquad
 \|E_k\|^2=(t_{2k+1}-t_{2k}) R_k(2k+1)Q_{2k+1}.
```

The two sums needed for comparison have **the same coefficients**. Set
```math
d_k=\binom{c+k}k^2-\binom{c+k-1}{k-1}^2,\qquad
 h_k^2=\frac{\binom ak\binom bk}{\binom{a+c+k}k\binom{b+c+k}k},
```
where $d_0=1$. Then
```math
Y(a,b,c)=\sum_{k=0}^a d_k h_k^2,\qquad
 \binom{2c+2i}{2i}=\sum_{k=0}^i d_k R_k(2i).
```
Both follow by a finite telescoping sum. In the first sum replace $a,b$ by $n,u$ and interpret each binomial quotient as a product of $k$ linear factors divided by another such product. Call the sum $A_n(u)$. The identity in Lean's **total_step** is
```math
(n+1)(c+n+1+u)A_{n+1}(u)=(n+1+u)(c+n+1)A_n(u).
```
It applies through level $i$ at $u=-c-i-1/2$, giving the second sum there. For the positive parameters use $A_0=1$ and the defining factorial formula for $Y$.

Define a positive coefficient
```math
s_k=\frac{\binom{2c+2k+1}{2k+1}+\sum_{i=0}^k d_i R_i(2k+1)}
 {(t_{2k+1}-t_{2k}) R_k(2k+1)}.
```
Collecting by $Q_j$ gives the exact identity
```math
F+\sum_{k=0}^a s_k\|E_k\|^2=\sum_{k=0}^a d_k\|H_k\|^2 .
```
Lean verified this identity interactively for arbitrary complex forms in **B26.Color.Ladder.harmonic_identity**. The normalization used for each recursive inner product divides by the factorial of the remaining input degree. The [exact checker](scripts/check_modes.py) finds $`\|H_k\|^2=h_k^2`$ and zero residuals on the paired examples.

**Remaining inequality.** At a largest ratio $`D\gt 1`$ one would have
```math
\sum_{k=1}^a d_k(\|H_k\|^2-Dh_k^2)
  =D-1+\sum_{k=0}^a s_k\|E_k\|^2 .
```
It would suffice to bound the left side by the sum of the residual terms. Positivity of the norms and the projection equations do not give that bound by themselves.

## A test at each projection

The following test suffices. Write $`U_k=\|H_k\|^2`$ and $s=a+b+c$ as above. At a violating maximum, some $`0\le k\lt a`$ must satisfy
```math
\frac{s}{2}\|L H_{k+1}\|^2>(a-k)(b-k)\|H_k\|^2.
```
Here the map on the left is precisely the projection of $K H_k$ onto the range of $L$. The [rational checks](scripts/check_modes.py) find equality at every step on paired states. There is no assertion yet that the opposite weak inequality always holds at a maximum.

For the proof, put
```math
A_k=(a+c+k)(b+c+k),\quad B_k=(a-k)(b-k),
 \quad v_0=A_0,\quad v_{k+1}=\tfrac{s}{2}\|L H_{k+1}\|^2.
```
Suppose $v_{k+1}\le B_k U_k$ throughout, including the automatic zero at $k=a$. For $`k\gt 0`$, adjointness and the commutator in the new degrees give
```math
v_k=\tfrac{s}{2}\left((2c+4k)U_k+\|K H_k\|^2\right)
 \ge (A_k-B_k) U_k+v_{k+1}.
```
At $k=0$ the inequality holds by the definition of $v_0$, the hypothesis on $v_1$ and $U_0=1$. Consequently $A_k v_{k+1}\le B_k v_k$. For $`v_k^*=A_k h_k^2`$ we have $`v_{k+1}^*=B_k h_k^2`$, so induction gives $`v_k\le v_k^*`$. Set $`v_{a+1}^*=0`$.

The multipliers $m_k=\binom{c+k-1}k^2$ are nondecreasing for $c\ge1$. Since $`sc\,d_k=m_k(A_k-B_k)`$, summation by parts gives
```math
sc\sum_{k=0}^a d_k(U_k-h_k^2)
 \le \sum_{k=1}^a(m_k-m_{k-1})(v_k-v_k^*)\le0 .
```
Now the nonnegative residual terms in the projection identity imply $F\le Y$. Lean's **projected_comparison** proves the scalar argument and **threshold_violation** applies it to the maps at a largest ratio.
