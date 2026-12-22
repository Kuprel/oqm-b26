# A one-particle identity at equality candidates

Fix unit forms $x,y$ of degrees $p,q$ that maximize the squared exterior product norm, and write $w=x\wedge y$ and $`F=\|w\|^2`$. Denote contraction at orbital $i$ by $a_i$ and its adjoint by $a_i^*$. The one-particle matrices have the convention
```math
X_{ij}=\langle a_i x,a_j x\rangle,\qquad
Y_{ij}=\langle a_i y,a_j y\rangle.
```

The two first-order equations in [ColorStationary.lean](B26/ColorStationary.lean) give
```math
\langle (a_i x)\wedge y,a_j w\rangle
 = \langle (a_j^* a_i x)\wedge y,w\rangle
 = F X_{ij}.
```
Applying the same calculation to the other input and using the product rule yields $\langle a_i w,a_j w\rangle=F(X+Y)_{ij}$.

For any real $t$ put
```math
D=X-t(X+Y),\qquad
u_i=(a_i x)\wedge y-t a_i w,\qquad
b_i=\sum_j \overline{D_{ij}}a_j.
```
Thus $\langle u_i,a_j w\rangle=FD_{ij}$, so that $\langle u_i,b_i w\rangle=F\sum_j |D_{ij}|^2$. The canonical anticommutation relation gives
```math
\|b_i w\|^2 + \|b_i^* w\|^2 = F\sum_j |D_{ij}|^2.
```
Expanding a square now proves the identity
```math
\|u_i\|^2 = F\sum_j |D_{ij}|^2 + \|u_i-b_i w\|^2 + \|b_i^* w\|^2.
```
Taking the sum and using the traces $p$ and $p+q$ gives
```math
\sum_i \|(a_i x)\wedge y\|^2
 \ge F\left(2tp-t^2(p+q)+\sum_{ij}|D_{ij}|^2\right).
```

The Lean declarations [Maximizes.derivative_square and Maximizes.derivative](B26/Derivative.lean) prove the identity and inequality respectively. They hold in any finite dimension and do not require the degrees to have a specified parity.

## Test on the proposed odd-cut maximizers

For $p=2b+1$, $q=2a+1$ with $`a,b\gt 0`$, take normalized forms proportional to $e\wedge g^b$ and $f\wedge g^a$, where $e,f$ are separate orthogonal orbitals and $g$ sums the pair determinants on the $s$ remaining pairs. Set $t=b/(a+b)$. In the paired basis the one-particle matrices have respective entries $b/s$ and $a/s$ on the paired orbitals. Thus $D$ vanishes there. The product rule on $g^{a+b}$ also gives $u_i=0$ on those orbitals. The other two diagonal entries of $D$ are $1-t$ and $-t$. Here $u_i$ equals $b_i w$ and $b_i^*w=0$ since $w$ contains both orbitals. Both squared remainders vanish at every orbital.

This last check explains the choice of $t$ and is a written computation. The inequality gives a sharp necessary condition at these candidates. A proof of the conjecture still requires an upper bound on $F$.

## Higher contractions

Write $R_v$ for the adjoint of left exterior multiplication by $v$, implemented as `rightCut v`. For any homogeneous $v$ and arbitrary test vectors $u,t$, put
```math
U=(R_u x)\wedge y+(-1)^{pq}(R_t y)\wedge x.
```
Associativity and the two first variations give
```math
\langle U,R_v w\rangle=F\left(\langle R_u x,R_v x\rangle+\langle R_t y,R_v y\rangle\right).
```
Consequently
```math
\|U\|^2+\|R_vw\|^2-2F\,\Re\left(\langle R_u x,R_v x\rangle+\langle R_t y,R_v y\rangle\right)
=\|U-R_v w\|^2\ge 0.
```
The [Lean proof](B26/HigherDerivative.lean) allows arbitrary complex superpositions as tests.

## A comparison between different cuts

Fix the dimension $d=2m$. Write $Y(p,q,r)$ for the proposed value with exterior degrees $p,q$ and hole count $r=d-p-q$, taking the integer parts of the three half-degrees. Choose $D$ to be the largest ratio of the maximum to $Y$ among all these triples. If any bound fails, $`D\gt 1`$. The [ratio argument](B26/Ratio.lean) proves that this ratio is attained with $p,q$ odd, $p\ge q\ge3$, $p\ge5$, and $r\ge4$ even. The parity argument works with every proposed constant multiplied by the same $D$.

At such a maximizing pair choose a homogeneous $k$-form $v$, with $k\le p$. In the identity above take $u=v$ and $t=0$. Cauchy–Schwarz and the bound at degrees $p-k,q$ give
```math
F^2\|R_v x\|^4
\le \|(R_v x)\wedge y\|^2\,\|R_v w\|^2
\le D\,Y(p-k,q,r+k)\,\|R_v x\|^2\,\|R_v w\|^2.
```
Use $`F=D\,Y(p,q,r)`$ and cancel to obtain
```math
Y(p,q,r)F\,\|R_v x\|^2\le Y(p-k,q,r+k)\,\|R_v w\|^2.
```
The zero-norm case follows directly. This necessary inequality holds for every $v$, and for the reversed pair as well. In particular, it is legitimate to use this family of comparisons while trying to exclude a violation. The comparison does not assume the conjectured bound at $p-k,q$. The remaining step is to rule out such a maximizing pair with $`D\gt 1`$.

The [cyclic version](B26/Cyclic.lean) sets $z=\star w/\sqrt F$ and proves $`y\wedge z=\sqrt F\,\star x`$. This makes $y,z$ a maximizing pair with the same ratio. Applying the comparison to that pair gives the further condition
```math
Y(p,q,r)\,\|R_v y\|^2 \le Y(q-k,r,p+k)\,\|R_v(\star x)\|^2.
```

## Joint bound for an odd form and its adjoint

Let $L$ be multiplication on the left by an odd unit $p$-form $x$, so $L^2=0$. Suppose $`a\gt 0`$ bounds the squared norm of $L$ on degree $k$ and $b\ge0$ bounds it on degree $p+k$. For any $(p+k)$-form $u$ one has
```math
b\,\|L^*u\|^2+a\,\|Lu\|^2\le ab\,\|u\|^2.
```
Indeed $v=au-LL^*u$ satisfies $Lv=aLu$ and $`\|v\|^2\le a^2\|u\|^2-a\|L^*u\|^2`$. Apply the outgoing bound $`\|Lv\|^2\le b\|v\|^2`$ and divide by $a$. In a maximizing pair the Euler equation $L^*Ly=Fy$ and $L^2=0$ also imply $L^*y=0$ when $`F\gt 0`$. [OddOperator.lean](B26/OddOperator.lean) formalizes both facts at the largest ratio.

## Testing with derivatives of the other input

For a $k$-form $v$, associativity gives $R_v(\star y)=\star(y\wedge v)$ by testing against an arbitrary vector. Thus at a largest ratio
```math
Y(p,q,r)\|R_v x\|^2\le Y(p-k,r,q+k)\|y\wedge v\|^2.
```
Take $k=q-1\le p$. Write
```math
T(x,y)=\sum_i\|R_{a_i y} x\|^2,\qquad L(y)=\sum_i\|y\wedge a_i y\|^2.
```
Test with $v=a_i y$ and sum over $i$. Writing $z=\star(x\wedge y)/\sqrt{F}$ as before, this proves
```math
Y(p,q,r)T(x,y)\le Y(p-q+1,r,2q-1)L(y)
```
and, if $q-1\le r$,
```math
Y(p,q,r)T(z,y)\le Y(r-q+1,p,2q-1)L(y).
```
These bounds are formalized in [SelfTransfer.lean](B26/SelfTransfer.lean). For odd $q$ they are tight on the proposed maximizers. In the standard paired coordinates only the derivative at the reserved orbital in $y$ contributes on either side. Then the test form is precisely a normalized pairing power and the constants agree by factorial cancellation.

## Subtracting the created orbital

In this section take the odd input $y$ **first**, so $w=y\wedge x$ and $q=k+1$ with $k$ even and $p\ge k$. Put
```math
N_i=R_{a_i y}x,\quad A_i=R_{a_i y}w,\quad C_i=a_i^*x.
```
There is a useful cancellation. The product rule for $a_i$ and $R_yx=0$ give $R_yC_i=N_i$. Since $a_i y$ is even, its creation operator commutes with creation by $y$. Hence $R_y A_i=F N_i$. For any real $u$ we get
```math
(F-u)^2\|N_i\|^2
=\|R_y(A_i-u C_i)\|^2
\le D Y(q,p-k,r+k)\|A_i-u C_i\|^2.
```
Moreover $\sum_i\langle C_i,A_i\rangle=qF$ by applying the number operator to $y$, and $`\sum_i\|C_i\|^2=q+r`$. Thus [Worst.centered_transfer](B26/Centered.lean) proves
```math
(F-u)^2 T(x,y)\le D Y(q,p-k,r+k)
 \left(T(w,y)-2uqF+u^2(q+r)\right).
```
The proof in Lean uses real parts of the adjoint pairings and Cauchy–Schwarz. For the paired states with $q=2a+1$, $p=2b+1$, $r=2c$, take $u=aF/(a+c)$. The contributions at the paired orbitals cancel. Only the reserved orbital of $y$ contributes to the remaining estimate, and there it attains equality.

## Second variation with opposite phases

Let $x,y$ be a maximizing pair of unit forms, $w=x\wedge y$ and $`F=\|w\|^2\gt 0`$. For any $u,v$ of the same respective degrees, substitute $x+t u,y+t v$ into the defining inequality for $F$. Adding the estimates at opposite real $t$ and taking the coefficient of $t^2$ gives
```math
\|u\wedge y+x\wedge v\|^2+2\Re\langle u\wedge v,w\rangle
 \le F\left(\|u\|^2+\|v\|^2+4\Re\langle u,x\rangle\Re\langle v,y\rangle\right).
```
No differentiability assumption is needed. A polynomial $At^2+Bt^4$ nonnegative for all real $t$ has $A\ge0$.

Average this with the inequality for $iu,-iv$. The cross term of the first square cancels. The last summand inside the parentheses becomes $2\Re(\langle u,x\rangle\langle v,y\rangle)$. Choosing $F u$ and $v=R_u w$ as the two variations uses
```math
\langle v,y\rangle=F\overline{\langle u,x\rangle},
 \qquad \langle u\wedge v,w\rangle=\|v\|^2 .
```
The resulting inequality is
```math
F^2\|u\wedge y\|^2+\|x\wedge R_u w\|^2+F\|R_u w\|^2
 \le F^3\left(\|u\|^2+2|\langle u,x\rangle|^2\right).
```
The projection of $x\wedge v$ onto $w$ alone contributes $F|\langle v,y\rangle|^2$ to the middle term. Also $`\|R_u w\|^2=F\|u\wedge z\|^2`$ for $z=\star w/\sqrt F$. Substituting these two facts gives
```math
\|u\wedge y\|^2+\|u\wedge z\|^2
 \le F\left(\|u\|^2+|\langle u,x\rangle|^2\right).
```
In particular a test orthogonal to $x$ has just one joint allowance of $`F\|u\|^2`$. The interactive Lean checker verified the two estimates in **B26.Color.Maximizes.combined** and **B26.Color.Worst.joint_tangent**, the latter with the even-hole hypothesis of the remaining cases.

## Relative two-particle bounds in odd degree

Let $v$ be a two-form and $u$ a form of odd degree $p$ in even dimension $d$. Write
```math
B=\sum_i\|R_{a_i v}u\|^2,\qquad M=\|v\wedge u\|^2,\qquad N=\|R_v u\|^2.
```
No normalization is needed. The new inequalities are
```math
4M\le(p+1)(2\|u\|^2\|v\|^2-B),\qquad 4N\le(d-p+1)B.
```
They are sharp. For $d=2s+2$, $p=2b+1$, take $v$ to be a uniform normalized sum on $s$ disjoint pairs and take $u$ proportional to $f\wedge v^b$ with $f$ a separate orbital. Then $B=2b/s$, $M=(b+1)(s-b)/s$ and $N=b(s-b+1)/s$ for unit $u$ and $`s\gt 0`$.

For the first inequality, start in coordinates where $v$ is supported on disjoint pairs. The number operator gives
```math
2v\wedge u=\sum_i a_i^*((a_i v)\wedge u).
```
In each nonzero output determinant there are $p+2$ occupied orbitals. Since this count is odd, one occupied orbital has its partner absent. Its term vanishes. Cauchy–Schwarz therefore costs at most $p+1$. Summing over determinants and dropping the final creation operator, a contraction in norm, gives
```math
4M\le(p+1)\sum_i\|(a_i v)\wedge u\|^2
       =(p+1)(2\|u\|^2\|v\|^2-B).
```
The final equality is one-particle normal ordering. The coordinate proof in Lean uses successive reflections on both inputs, fixing the wedge norm and keeping the contraction norm at least as large as before. This suffices since two-particle normal ordering gives $`B=\|u\|^2\|v\|^2-M+N`$. Applying the first inequality to the Hodge dual of $u$ gives the second one.

The interactive checker accepted **B26.Color.PairEnergy.creation** and **annihilation**. Their scope is arbitrary odd degrees with a two-form as the other input. Application to the higher-degree upper bound is a separate step.

## Adding the same pair to all three forms

Let $u_1=x,u_2=y,u_3=z$ at the largest violating ratio, with $`z=\star(x\wedge y)/\|x\wedge y\|`$, and write $b_j=\lfloor \deg(u_j)/2\rfloor$. Every two-form $v$ satisfies
```math
\sum_{j=1}^3\frac{\|v\wedge u_j\|^2}{b_j+1}\le 2\|v\|^2.
```
Indeed the odd-degree estimate in the preceding section bounds each summand by $`\|v\|^2-\tfrac12\sum_i\|R_{a_i v} u_j\|^2`$. In even degree $p$, Cauchy–Schwarz gives the same result with factor $p+2$ in place of $p+1$ before division. The one-particle matrices of the three forms sum to the identity. Thus the sum of the three subtracted terms equals $`\tfrac12\sum_i\|a_i v\|^2=\|v\|^2`$.

The interactive Lean checker verified this as **Worst.shared_pair**. At the paired example, choosing $v$ to be the common normalized pair form gives equality. With $s=b_1+b_2+b_3$, each summand equals $(s-b_j)/s$.
