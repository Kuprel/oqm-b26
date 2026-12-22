# Removing an orbital without changing the optimal constant

Let $d=p+q+r$ with all three degrees positive. Inner products use the orthonormal determinant basis. Put

```math
S=\|u\|^2+\|v\|^2+\|w\|^2,\qquad
R=\|u\wedge v\|^2+\|v\wedge w\|^2+\|w\wedge u\|^2.
```

The two inequalities below are equivalent for **every** nonnegative real $B$.

* In $d$ orbitals, $`\|x\wedge y\|^2\le B\|x\|^2\|y\|^2`$ for degrees $p,q$.
* In $d-1$ orbitals, $R\le B$ for degrees $p,q,r$ and $S=2$.

This is `B26.Color.Removal.bound_iff_sum` in [Removal.lean](B26/Removal.lean). Scaling gives the homogeneous version $4R\le BS^2$. The proof uses only the normalized version.

## From a maximizing pair to a triple

For unit maximizers with $`F=\|x\wedge y\|^2\gt 0`$, use the conjugate Hodge star and set $z=*(x\wedge y)/\sqrt F$. Cyclic rotation again gives unit maximizers with the same value. For any unit orbital $e$ write $x_0$ for the projection avoiding $e$ and $`n_x=\|a_e x\|^2`$ for the occupation. Define $y_0,z_0,n_y,n_z$ in the same way. The extremal equations give

```math
n_x+n_y+n_z=1,\qquad
\|x_0\wedge y_0\|^2=F(1-n_x-n_y)=Fn_z.
```

The other two products follow by rotation. Summing gives $S=2$ and $R=F$ on the orthogonal complement of $e$. The identities hold even if a projected component vanishes. In Lean, `Extremal.delete` proves them, and `Extremal.deficit` transports the forms to a space with one fewer orbital.

## Restoring the coordinate

Extend $u,v,w$ by zero on determinants using the new coordinate. Suppose $S=2$ and $`R\gt 0`$, and put $t=1/\sqrt R$. Use

```math
X=u+(-1)^{p(q+r)}t*(v\wedge w),\quad
Y=v+(-1)^{qr}t*(u\wedge w),\quad
Z=w+t*(u\wedge v).
```

Every added term contains the new coordinate, so two such terms have zero product. The original triple product also vanishes by dimension. The real part of the top coefficient of $X\wedge Y\wedge Z$ is $tR=\sqrt R$. Orthogonality gives $`\|X\|^2+\|Y\|^2+\|Z\|^2=2+t^2R=3`$. The product bound, Cauchy–Schwarz and the arithmetic–geometric mean inequality now give $`R\le B\|X\|^2\|Y\|^2\|Z\|^2\le B`$. These are the lemmas `Deficit.restore` and `Deficit.sum_of_bound`.

## Remaining inequality

By `Removal.all_of_sum`, it suffices to prove the sum inequality in $2(a+b+c)+1$ orbitals for degrees $2b+1,2a+1,2c$ with $b\ge a\ge 2$ and $c\ge 2$ at

```math
B=\frac{(a+b)!(b+c)!(c+a)!}{a!b!c!(a+b+c)!}.
```

The equivalence alone supplies no numerical upper bound for this family.

## Two removed orbitals

Theorem `two_vacant` in [TwoVacant.lean](B26/TwoVacant.lean) combines the three smaller-dimensional product bounds. Write $s=a+b+c$, $p=2a+1$, $q=2b+1$, $r=2c$ and $B=Y(a,b,c)$. For the rest of this section the order of $a,b$ is immaterial. In $2s$ orbitals let $x,y,z$ have these degrees. The product of $y,z$ has $p-2$ holes, so its proposed bound is

```math
Y(a-1,b,c)=B\frac{sa}{(a+b)(a+c)}.
```

Set $`X=\|x\|^2/(b+c)`$, $`Y_0=\|y\|^2/(a+c)`$ and $`Z=\|z\|^2/(a+b)`$. Under the bounds in $2s$ orbitals we get

```math
4R/B\le 4s(aY_0 Z+bZX+cX Y_0)\le S^2.
```

For $U=(b+c)(X-Z)$ and $V=(a+c)(Y_0-Z)$ the slack in the last inequality, multiplied by $(a+c)(b+c)$, is $sc(U-V)^2+ab(U+V)^2$.

## The mixed term

In $2s$ orbitals take three more forms $u,v,w$ of degrees $p-1,q-1,r-1$ with $`P=\|u\|^2+\|v\|^2+\|w\|^2`$. Upon adjoining a new orbital $f$ the three forms $x+f\wedge u,y+f\wedge v,z+f\wedge w$ have total squared norm $S+P$ and sum of squared products $R+A$, where

```math
A=\|u\wedge y-x\wedge v\|^2+
\|v\wedge z-y\wedge w\|^2+
\|w\wedge x+z\wedge u\|^2.
```

The remaining estimate `Step` asks for one of the following alternatives:

```math
2A\le BSP\qquad\text{or}\qquad A^2+BRP^2\le BSPA.
```

The first alternative suffices by $4R\le BS^2$. For the second use

```math
BP^2\big(B(S+P)^2-4(R+A)\big)
=(2A-BP(S+P))^2+4(BSPA-A^2-BRP^2).
```

The zero case $P=0$ is immediate. Conversely replacing $u,v,w$ by a common multiple of squared modulus $t$ forces $B(S+tP)^2-4(R+tA)\ge0$ for every $t\ge0$. When $`2A\gt BSP`$ the minimum at $t=(2A-BSP)/(BP^2)$ gives the second alternative.

[RestoreStep.lean](B26/RestoreStep.lean) proves the sufficient implication `all_of_step` by induction on the half dimension. It permits the use of all lower-dimensional bounds in proving `Step` and only requires the step when $b\ge a\ge2$ and $c\ge2$ (with the larger odd degree first in the Lean statement). **The mixed term estimate remains unproved.**
