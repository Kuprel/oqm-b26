# A bound at every size

These bounds hold for every particle number and every number of orbitals. They are weaker than Yang's value, by a factor that depends only on $K$ when $K$, $N$ and $M$ are even. **They do not prove the conjecture.**

$`\lambda_K`$ is the largest eigenvalue of the $K$-particle matrix, with trace $\binom NK$, over all states of $N$ fermions in $M$ orbitals.

| Case | Bound | Lean |
| --- | --- | --- |
| Even $K$, every $N$ and $M$ | $`\lambda_K\le(eN/K)^{K/2}`$ | `FermionBounds.even_density` |
| Odd $K$, every $N$ and $M$ | $`\lambda_K\le\sum_{j=0}^{(K-1)/2}\binom K{2j}\big(\tfrac{e(N-K)}{2j}\big)^j`$, the $j=0$ term being $1$ | `FermionBounds.odd_density` |
| $K=2a$, even $N$ and $M$ | at most $`a!\,e^a/a^a`$ times Yang's value | `FermionBounds.even_yang` |
| $K=2a\ge2$, even $N$ and $M$ | at most $e\sqrt{K/2}$ times Yang's value | `FermionBounds.even_yang_sqrt` |

The theorems are in [Uniform.lean](../lean/Uniform.lean). The main step is in [PairedMax.lean](../lean/PairedMax.lean).

**Comparison.** The order $`N^{\lfloor K/2\rfloor}`$ is due to Yang, with an argument of Bell for odd $K$. [Reuvers](https://arxiv.org/abs/2612.22877) (Theorem 8) proves the sharp leading term $`\frac1{k!}\big(\frac N2(1-\frac NM)\big)^k`$, $k=\lfloor K/2\rfloor$, up to an error $`C_KN^{k-1/2}`$ with a constant that is not explicit. He reports that Coleman's proof, and Yang's for $K=3$ and $K=4$, give leading constants too large by $(K-1)!!$ for even $K$ and $K!!$ for odd $K$.

For fixed $K$, large $N$ and $N/M\to0$ the bounds here are too large by at most $`k!\,e^k/k^k`$ for even $K$, and by $K$ times that for odd $K$. From $K=6$ on this is smaller than the earlier factors. For $K\le5$ it is larger, but for $K\le4$ the sharp value is known at even $N$ and $M$. The last two rows of the table compare with Yang's value at every ratio $N/M$. We have not read the original papers of Yang, Bell and Coleman.

## The triple product

Let $x,y,z$ be unit complex forms of degrees $p,q,r$ in $d=p+q+r$ orbitals and let $T(x,y,z)=\int x\wedge y\wedge z$ be the coefficient of the top form. Then $`\lambda_K`$ is the maximum of $`|T|^2`$ at $(p,q,r)=(K,N-K,M-N)$. Yang's value is
```math
Y(a,b,c)=\frac{(a+b)!(b+c)!(c+a)!}{a!\,b!\,c!\,(a+b+c)!},\qquad a=\lfloor p/2\rfloor,\ b=\lfloor q/2\rfloor,\ c=\lfloor r/2\rfloor .
```

**Theorem A.** Let $d=2m$ and $`\alpha_1=p/d,\ \alpha_2=q/d,\ \alpha_3=r/d`$. Then
```math
|T(x,y,z)|^2\le\mathcal E:=\prod_{i=1}^3\frac{(1-\alpha_i)^{m(1-\alpha_i)}}{\alpha_i^{m\alpha_i}} .
```
If $p=2a,q=2b,r=2c$, then $`\mathcal E\le\dfrac{a!\,e^a}{a^a}\,Y(a,b,c)`$.

**Theorem B** (`FermionBounds.even_mixed`)**.** Unit forms $f,g,h$ of even, possibly mixed, degree in $2m$ orbitals satisfy $`|T(f,g,h)|^2\le(4/3)^m`$.

## Proof

### The sign becomes a kernel

Split an orthonormal basis into $`e_{i\uparrow},e_{i\downarrow}`$, $i\le m$, and write $`f=\sum f_{AB}\,e_A^\uparrow\wedge e_B^\downarrow`$. Let $`\varepsilon(A_1,A_2,A_3)`$ be the sign of $`e_{A_1}\wedge e_{A_2}\wedge e_{A_3}`$ against the top form of $m$ orbitals, zero unless the sets partition $[m]$. Moving the up factors to the left gives the sign $(-1)^R$ with $`R=|B_1||A_2|+|B_1||A_3|+|B_2||A_3|`$. Suppose each form has a definite parity $`\pi_j`$, so $`|A_j|\equiv|B_j|+\pi_j`$. Then
```math
R\equiv \sum_{i<j}|B_i||B_j|+|B_1|(\pi_2+\pi_3)+|B_2|\pi_3 .
```
If $n$ of the $`|B_j|`$ are odd, the first sum is $\binom n2$ mod 2, and $n\equiv m$. Since $`(-1)^{\binom n2}`$ equals $i^n$ for even $n$ and $-i\cdot i^n$ for odd $n$, the whole sign is a constant phase times a product of phases, one for each form, depending only on the parity of $`B_j`$. Absorb these in the matrices, and call the results $`X_1,X_2,X_3`$. They have the same Hilbert–Schmidt norms as the forms, and
```math
T(f_1,f_2,f_3)=\kappa\,\langle\varepsilon,(X_1\otimes X_2\otimes X_3)\varepsilon\rangle,\qquad|\kappa|=1 .
```
With weights $`w_j>0`$, replacing $`f_j`$ by $`w_j^{\deg}f_j`$ replaces $\varepsilon$ by $`\varepsilon_w=\prod w_j^{|A_j|}\varepsilon`$. Call the weighted form $`T_w`$.

### Reflection

By polar decomposition $`X=|X^*|^{1/2}U|X|^{1/2}`$ and Cauchy–Schwarz,
```math
|T_w(f_1,f_2,f_3)|^2\le\langle\varepsilon_w,\textstyle\bigotimes|X_j^*|\,\varepsilon_w\rangle\,\langle\varepsilon_w,\bigotimes|X_j|\,\varepsilon_w\rangle .
```
Both matrices $`|X_j|,|X_j^*|`$ preserve the parity of the index set, so they belong to **even** forms, of the same norm as $`f_j`$. In particular two odd forms and one even form are bounded by the maximum over even forms.

### Some maximizer is paired

Among unit even triples let $S$ be the maximum of $`|T_w|`$. In the compact set of maximizing triples choose one with the largest $`\sum_j\mathrm{Re}\,\mathrm{Tr}X_j`$. The reflected triple $`(|X_j|)`$ is also maximizing, and $`\mathrm{Tr}|X|\ge\mathrm{Re}\,\mathrm{Tr}X`$ with equality only for $X=|X|$. So every $`X_j\ge0`$. Now $`\mathrm{Tr}X=\langle\Omega,f\rangle`$ with $`\Omega=\prod_i(1-i\,e_{i\uparrow}\wedge e_{i\downarrow})`$. The rotation $`\sigma_k:\ e_{k\uparrow}\mapsto e_{k\downarrow},\ e_{k\downarrow}\mapsto-e_{k\uparrow}`$ has determinant one and fixes $\Omega$, so the rotated triple has the same property and its matrices are also positive.

Take $k\in A$, $k\notin B$. Hermiticity of $X$ gives $`\theta f_{BA}=\overline{\theta f_{AB}}`$ with $\theta=1$ or $i$ according to the parity of $|A|\equiv|B|$. Under $`\sigma_k`$ the coefficients $`f_{AB},f_{BA}`$ move, with one common sign, to positions $(A\setminus k,B\cup k)$ and $(B\cup k,A\setminus k)$, where the parity is opposite. Hermiticity there gives the same relation with the other value of $\theta$. The two relations read $`f_{BA}=\overline{f_{AB}}`$ and $`f_{BA}=-\overline{f_{AB}}`$, so $`f_{AB}=0`$. This holds for every $k$. Hence only $A=B$ survives and the three forms are combinations of products of the pairs $`e_{k\uparrow}\wedge e_{k\downarrow}`$.

### Paired forms

For these, $`|T_w|\le\sum_{A\sqcup B\sqcup C=[m]}\prod_j w_j^{2|\cdot|}\,|f_A||g_B||h_C|`$. Splitting off one pair and using induction, this is at most $G^m$, where
```math
G=\max\left(w_1^2u_1v_0t_0+w_2^2u_0v_1t_0+w_3^2u_0v_0t_1\right)\quad\text{over unit vectors }(u_0,u_1),(v_0,v_1),(t_0,t_1).
```

### One pair

Take $`w_1^2=\sqrt{\alpha_1/((1-\alpha_2)(1-\alpha_3))}`$ and its cyclic versions. Then $G\le1$. After rescaling this says that for $`t_i\ge0`$
```math
\Big(\sum_i\alpha_it_i\Big)^2\le\prod_i(1-\alpha_i+\alpha_it_i^2) .
```
Put $`Q=\alpha_2t_2+\alpha_3t_3`$ and let $R$ be the product of the last two factors. The difference is a quadratic in $`t_1`$ with leading coefficient $`\alpha_1(R-\alpha_1)\ge0`$, nonnegative as soon as $`Q^2\le(1-\alpha_1)(R-\alpha_1)`$, and
```math
(1-\alpha_1)(R-\alpha_1)-Q^2=\alpha_1\alpha_2\alpha_3(t_2-t_3)^2+(\alpha_2+\alpha_3)\alpha_2\alpha_3(1-t_2t_3)^2\ge0 .
```

### End of the proof

For homogeneous forms $`T=w_1^{-p}w_2^{-q}w_3^{-r}T_w`$, so $`|T|^2\le w_1^{-2p}w_2^{-2q}w_3^{-2r}=\mathcal E`$. All weights equal to one give Theorem B, where $G=2/\sqrt3$.

With $v(n)=n!/n^n$ and $s=a+b+c$,
```math
\frac{\mathcal E}{Y}=\frac{v(a)v(b)v(c)v(s)}{v(a+b)v(b+c)v(c+a)}=v(a)\,\rho(a),\qquad \rho(0)=1,\qquad
\frac{\rho(a+1)}{\rho(a)}=\frac{w(s)}{w(a+b)\,w(a+c)}\le e ,
```
because $w(n)=(n/(n+1))^n$ decreases to $1/e$. So $`\mathcal E/Y\le v(a)e^a`$. $\square$

## Every $N$ and $M$

**Even $K=2a$.** If $M$ is odd, add one empty orbital. Put $n=N/2$ and $c=(M-N)/2$, which may be half-integers. Theorem A gives
```math
\lambda_K\le\frac{n^n}{a^a(n-a)^{n-a}}\cdot\frac{(a+c)^{a+c}(n-a+c)^{n-a+c}}{c^c(n+c)^{n+c}} .
```
The logarithm of the second factor has derivative $`\ln\big(1+\tfrac{a(n-a)}{c(n+c)}\big)\ge0`$ in $c$ and tends to $0$, so that factor is at most one. The first factor is $`(n/a)^a\,(1+\tfrac a{n-a})^{n-a}\le(en/a)^a`$.

**Odd $K$.** Let $`A_x`$ be the annihilator of the unit $K$-form $x$. Wick's rule gives, for odd $K$,
```math
A_xA_x^*+A_x^*A_x=\sum_{k=1}^{K}(-1)^{k+1}\sum_{|I|=k}A_{a_Ix}^*A_{a_Ix},\qquad \sum_{|I|=k}\|a_Ix\|^2=\binom Kk .
```
Drop the negative terms, which have even $k$. For odd $k$ the form $`a_Ix`$ has even degree $K-k=2j$. Apply this to a unit state $y$ of $N-K$ particles. Since $`\lambda_K`$ is the maximum of $`\|A_x^*y\|^2`$,
```math
\lambda_K\le\sum_{j=0}^{(K-1)/2}\binom K{2j}\lambda_{2j},
```
where $`\lambda_{2j}`$ is the maximum over all states of $N-K$ particles, and the even case finishes the proof. $\square$
