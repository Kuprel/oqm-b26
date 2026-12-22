# A bound for every three-particle cut

For $N=2n$ particles in $d=2m$ orbitals with $2\le n\le m$, write $\lambda_3$ for the largest possible eigenvalue in the trace-$`\binom{2n}{3}`$ convention. Then
```math
0\le \lambda_3-\frac{(n-1)(m-n+1)}{m-1}
\le \frac{(m-n)(m-n+1)}{(m-1)(2m-1)}
<\frac12.
```
The lower bound follows from [attainment](B26/SlaterWitness.lean). The two upper estimates are [three_finite and threeGap_lt](B26/ThreeReal.lean). The calculation uses no five-particle bound. The [eight-particle theorem](EIGHTPROOF.md) gives equality with the lower endpoint for $n\le4$.

## Proof with real half-degrees

Take unit forms $y,x$ of degrees $3,p$ in $3+p+r$ orbitals. We prove by induction on $p$ that
```math
F=\|y\wedge x\|^2\le\frac{(b+1)(c+1)}{b+c+1},\qquad b=p/2,\quad c=r/2,
```
using real division. When both $p$ and $r$ are even this gives precisely the integer-argument Yang formula in odd dimension. When either $p$ or $r$ is at most one, duality and Pauli exclusion give $F\le1$.

Now assume $p,r\ge2$ and take a maximizing pair with $`F\gt 0`$. Put $z=\star(x\wedge y)/\sqrt F$. Write $X=\operatorname{Tr}(\gamma_y\gamma_x)$ and $Z=\operatorname{Tr}(\gamma_y\gamma_z)$ for the overlaps of the one-body matrices. Let $S$ and $T$ be as in the [two comparisons](EIGHTPROOF.md#two-comparisons-at-one-maximum). Normal ordering and the extremal equations give
```math
T=F-1+X,\qquad S=X+Z.
```
The second identity follows from $\gamma_y+\gamma_x+\gamma_z=I$ and $S=3-\operatorname{Tr}(\gamma_y^2)$. The proof of `Maximizes.split_three` evaluates these identities on the one-forms $a_j a_i y$.

Apply [the first two contraction estimates](B26/FirstTwo.lean) to $y,x$ and to the rotated maximizing pair $y,z$. This gives
```math
2(F-1)\le cX,\qquad 2(F-1)\le bZ.
```

Suppose the proposed real bound fails. The induction hypothesis bounds the product at degrees $(3,p-2,r+2)$ by
```math
\frac{b(c+2)}{b+c+1} < \frac{b(c+2)F}{(b+1)(c+1)}.
```
The larger constant on the right permits the same [centered estimate](B26/Centered.lean) as in the eight-particle argument. Substitute the identities for $S,T$ to obtain
```math
(b+1)(c+1)c^2(F-1+X)\le b(c+2)\big((c+1)^2(2+F-Z)-(4c+3)F\big).
```
Add the two first-moment bounds with respective multipliers $(b+1)(c+1)c$ and $(c+2)(c+1)^2$. Both overlaps cancel. The inequality becomes
```math
(3c+2)(c+2)\big((b+c+1)F-(b+1)(c+1)\big)\le0.
```
This is the desired contradiction. In the catalogue $p=2n-3$ and $r=2(m-n)$, giving $b=n-3/2$ and $c=m-n$. Subtracting the attained value gives the stated upper error. It is less than $1/2$ because $m-n\le m-2$.

## The remaining difference

For the sharp catalogue value the same argument would need $b=n-2$. A sufficient improvement at a maximizing pair is
```math
2(F-1)\le (n-2)\operatorname{Tr}(\gamma_y\gamma_z)
```
in place of the estimate with $n-3/2$. Theorem `Maximizes.three_both` accepts this improved estimate as a hypothesis together with the preceding cut bound. This note does not prove that strengthening. The [later written argument](THREE_SHARP.md) obtains the sharp three-particle bound by a different route. Even a complete proof for three-particle cuts would still leave the higher odd cuts of B26.
