# A reduction using even marginals of an odd input

Write $d=2(a+b+c+1)$ and let $x,y$ be unit complex forms of degrees $2a+1,2b+1$. Denote the largest eigenvalue of the $2k$-particle marginal of $x$ by $L_k(x)$, in the trace $\binom{2a+1}{2k}$ convention. Consider the following candidate inequality.
```math
\|x\wedge y\|^2\le 1+\sum_{k=1}^{a}
 \frac{\binom b k\binom c k}{\binom{b+c+k}k} L_k(x).
```

**The candidate is unproved.** The [conditional Lean theorem](B26/Hierarchy.lean) only needs this inequality in one of the two input orders at each maximum with the largest ratio to Yang’s prediction, if that ratio exceeds one. It uses arbitrary bounds on the marginal Rayleigh quotients in place of the eigenvalues. The case $b=1$ asks for
```math
\|x\wedge y\|^2\le 1+\frac{c}{c+2}L_1(x).
```
For $a=1$ the analogous expression is $`1+bc\,L_1(x)/(b+c+1)`$.

## Why the coefficients are sharp

Write $s=a+b+c$. The [binomial calculation](B26/Convolution.lean) gives
```math
Y(a,b,c)=\sum_{k=0}^{a}\frac{\binom a k\binom b k\binom c k}{\binom s k}
 =\sum_{k=0}^{a}\frac{\binom b k\binom c k}{\binom{b+c+k}k}
     Y(k,a-k,b+c).
```
For the first identity multiply by $\binom{s}a$ and use
```math
\binom{s-k}{a-k}\binom c k
=\sum_{i=0}^a\binom{a+b}i\binom c{a-i}\binom{a-i}k.
```
This follows from Vandermonde’s identity after choosing the $k$ distinguished elements. Multiply by $\binom b k$, interchange the two sums and use Vandermonde’s identity again on $\sum_k\binom b k\binom{a-i}k$. The result is $\binom{a+b}a\binom{a+c}a$. The second equality follows by cancelling binomial factors.

At a [largest ratio](DERIVATIVE.md) $`D\gt 1`$, all even cuts of $x$ satisfy $L_k(x)\le D Y(k,a-k,b+c)$ by the definition of $D$. The positive weights and the exact constant term would therefore give
```math
D Y(a,b,c)=\|x\wedge y\|^2\le
1+D(Y(a,b,c)-1)=D Y(a,b,c)-(D-1),
```
a contradiction. In the standard paired example $x=e\wedge g^a$, $y=f\wedge g^b$ with the powers normalized, the test $g^k$ gives each proposed marginal value. Thus every active coefficient matters on the examples attaining the conjectured value.

## Using the hole state as the third choice

Let $x,y$ have degrees $2b+1,2a+1$ respectively, with $2c$ holes. At the largest violating ratio put $F=D Y(a,b,c)$ and $z=\star(x\wedge y)/\sqrt F$. For $v$ of degree $2k$ and $k\le c$, the rotated [comparison](DERIVATIVE.md) gives
```math
Y(a,b,c)\|R_v z\|^2\le Y(c-k,b,a+k)\|v\wedge y\|^2.
```
The right-hand squared norm is at most $`D Y(k,a,b+c-k)\|v\|^2`$. Cancellation of factorials gives
```math
Y(c-k,b,a+k)Y(k,a,b+c-k)=Y(a,b,c)Y(k,c-k,a+b).
```
Consequently
```math
\|R_v z\|^2\le D Y(k,c-k,a+b)\|v\|^2.
```
The unconditioned comparison in this dimension would have $a+b+1$ in the last slot. For $k=1$ the two-form theorem bounds the product with $y$ without $D$. In particular, the two-body marginal of $z$ has every Rayleigh quotient at most $c(a+b+1)/(a+b+c)$.

This makes $z$ a third choice for the proposed sum of even marginal bounds. If the sum with $z$ as input holds at a largest violating ratio, it yields
```math
F=\|z\wedge y\|^2\le 1+D\big(Y(c,a,b)-1\big)<D Y(a,b,c)=F.
```
The interactive Lean checker accepted **Worst.even_cuts**, **Worst.even_pair** and **all_of_any_hierarchy**. The unproved part is the proposed sum itself in at least one of the three orientations.
