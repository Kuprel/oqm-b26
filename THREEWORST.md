# Excluding a three-particle cut at the largest ratio

Fix $d=2(b+c+2)$ orbitals, with $b\ge 1$. Consider the largest ratio $D$ to Yang’s coefficient in this dimension, as in [the reduction](DERIVATIVE.md). Suppose $`D\gt 1`$ and the ratio is achieved by unit forms $y,x$ of respective degrees $3$ and $2b+1$, leaving $2c$ holes. Put $w=y\wedge x$ and $`F=\|w\|^2`$. Then
```math
F=D\frac{(b+1)(c+1)}{b+c+1}.
```
We show that $`b\gt 3c+2`$ is necessary. In particular, any counterexample in twelve orbitals would require the choice $(b,c)=(2,2)$ at the largest ratio. This is impossible.

The [eight-particle proof](EIGHTPROOF.md) identifies exactly which other bounds enter the first argument. For $b=2$ they are both available in every dimension.

## Three inequalities

Let $a_i$ be annihilation in orbital $i$ and $R_v$ the adjoint of left multiplication by $v$. Write
```math
B=\tfrac12\sum_{ij}\|R_{a_j a_i y}x\|^2,\quad
 T=\sum_i\|R_{a_i y}x\|^2,\quad
 S=\sum_i\|y\wedge a_i y\|^2.
```
[Normal ordering](B26/Ordering.lean) gives $F=1-B+T$ because $R_y x=0$ at this maximum. Put $U_i=R_{a_i y}x$, $V_{ij}=R_{a_j a_i y}x$ and $W_{ij}=a_i^*U_j-a_j^*U_i$. The anticommutation rules and $\sum_i a_i U_i=3R_y x=0$ give
```math
\sum_{ij}\|W_{ij}\|^2=2(2c+4)T,
 \qquad \sum_{ij}\Re\langle W_{ij},V_{ij}\rangle=4T.
```
[Completing the square](B26/FirstTwo.lean) yields $2T\le(c+2)B$, hence
```math
(c+2)(F-1)\le cT. \tag{1}
```

The [self-transfer inequality](B26/SelfTransfer.lean) gives
```math
2(b+c)T\le b(c+2)S. \tag{2}
```

For a third inequality, use the [centered estimate](B26/Centered.lean) with $u=F/(c+1)$. The required mixed moment is
```math
\sum_i\|R_{a_i y}w\|^2=F(3-S+T).
```
Indeed, writing $B(y,x)=B$, normal ordering on $y$ gives $S=3-B(y,y)$. First variation gives $B(y,w)=F(B(y,y)+B(y,x))$. Apply normal ordering again to $y\wedge w=0$, using $R_y w=F x$. These identities are in [Mixed.lean](B26/Mixed.lean). After cancellation the centered estimate becomes
```math
(b+1)(c+1)c^2 T\le b(c+2)\left((c+1)^2(3-S+T)-(4c+3)F\right). \tag{3}
```

## Cancellation

When $b\le 3c+2$, multiply (1) by $(c+1)(3c+2-b)$, multiply (2) by $(c+1)^2$ and add (3). All coefficients of $S$ and $T$ cancel. The result is
```math
(3c+2)(c+2)\left((b+c+1)F-(b+1)(c+1)\right)\le 0.
```
Thus $D\le 1$, a contradiction. The [Lean proof](B26/ThreeWorst.lean) ends with the theorem `B26.Color.all_through_twelve`, covering all density operators, particle numbers and cuts in the catalogue for $d\le 12$. In larger dimensions this argument excludes a class of candidates for the largest ratio. Other degrees can still achieve that ratio.

## The remaining range

The earlier calculation loses a sign for $`b\gt 3c+2`$. An orbital estimate rules out this range as well. Use $z=\star w/\sqrt F$ and write $G=(b+1)(c+1)/(b+c+1)$. Hence $`F\gt G\ge4/3`$. Pick a unit orbital $u$ maximizing $`\mu=\|R_u y\|^2`$ and put $v=R_u y$. Then
```math
0\le\mu\le1,\qquad \nu=\|R_v y\|^2\le \mu^2.
```
Indeed $\nu=\Re\langle v,R_{R_v y}y\rangle$ and the definition of the maximum gives $`\|R_{R_v y}y\|^2\le\mu\nu`$.

For $j=x,y,z$ put $`M_j=\|v\wedge j\|^2`$, $`A_j=\|R_v j\|^2`$, and $`n_j=\|R_u j\|^2`$. The one-body matrices sum to the identity by first variation and complementation. Since $v$ is a two-form, normal ordering gives
```math
n_x+n_z=1-\mu,\qquad M_x+M_z=\mu+\nu-M_y+A_x+A_z.
```
Set $R(b,c)=(b+1)(c+1)/(b(c+2))$. The centered inequality at this single orbital, with centering coefficient $Fh$, gives
```math
M_z\ge (1-h)^2R(b,c)A_x+F(2h\mu-h^2(1-n_x)).
```
Here we use $`\|R_v w\|^2=F M_z`$ and $\Re\langle u\wedge x,R_v w\rangle=F\mu$. Interchanging $x,z$ and $b,c$ gives a second estimate. Self-transfer gives
```math
2(b+c)A_x\le b(c+2)M_y,\qquad 2(b+c)A_z\le c(b+2)M_y.
```
Take $h=1-\sqrt{1-1/G}$. This ensures $`0\lt h\le1/2`$, $G(2h-h^2)=1$ and $\rho=Gh^2=h/(2-h)\le1/3$. Since $(1-h)^2R(b,c)=c/(c+2)$, the self-transfer bounds imply
```math
A_x+A_z-(1-h)^2(R(b,c)A_x+R(c,b)A_z)\le M_y.
```
Adding the centered estimates and using the normal-ordering identity now gives
```math
F(4h\mu-h^2(1+\mu))\le\mu+\nu.
```
If $`\mu\gt 1/3`$ the parenthesis is positive. Substituting $`F\gt G`$ and $\nu\le\mu^2$ yields
```math
0<\mu+\mu^2-G(4h\mu-h^2(1+\mu))=(1-\mu)(\rho-\mu)\le0.
```
So every occupation is at most $1/3$. The sum $P$ of their squares is at most one because their sum is three. Equivalently $`P=\sum_i\|R_{a_i y}y\|^2`$.

For the opposite inequality use the ordered pair $(y,z)$ and let $`T'=\sum_i\|R_{a_i y}z\|^2\ge F-1`$. The mixed moment for this pair equals $F(P+T')$. Centering at $F/(b+1)$ and collecting terms gives
```math
c(b+2)(b+1)^2 P\ge (b+1)(b^2-3bc-2c)T'+c(b+2)(4b+2)F.
```
For $b\ge 3c+2$ the coefficient of $T'$ is nonnegative. Substituting $T'\ge G-1$ and $`F\gt G`$ gives
```math
c(b+2)(b+1)^2(P-1)>\frac{c(b+1)(5bc+5b+2c+2)}{b+c+1}>0.
```
This contradicts $P\le1$.

The interactive Lean checker has accepted the reduction in `B26.Color.all_of_five`. A violation anywhere would force the largest ratio in that dimension to occur at degrees $(2b+1,2a+1,2c)$ with $b\ge a\ge2$ and $c\ge2$. The [fixed-cut argument](B26/FiveToThree.lean) shows that only the cuts of sizes three and five enter these comparisons. The [independent bound](THREEREAL.md) at size three leaves an explicit additive error in general.
