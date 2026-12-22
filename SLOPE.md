# A cyclic estimate for the three derivative sums

Let $x,y,z$ have degrees $p=2a+1,q=2b+1,r=2c$ in $d=p+q+r$ orbitals. Take a maximizing pair $x,y$ of unit forms with $`F=\|x\wedge y\|^2\gt 0`$ and $z=\star(x\wedge y)/\sqrt F$. Let $X,Y,Z$ be the one-body matrices of the three unit forms. Write $s=a+b+c$ and

```math
P_x=\sum_{ij}|X_{ij}|^2,\qquad
S_{xy}=\sum_i\|(a_i x)\wedge y\|^2.
```

Here $a_i$ denotes orbital annihilation. Use cyclic notation with the three triples $(a,p,x),(b,q,y),(c,r,z)$. Define

```math
N=\sum_{\rm cyc} c(a+b)^2 S_{xy},\qquad
B=\sum_{\rm cyc}\left[ca^2(p-q)+abc\,p+sbc\,P_x\right].
```

## Necessary inequality at a maximum

The [Lean calculation](B26/Slope.lean) gives $N\ge FB$ and $`B\gt 0`$ for positive $a,b,c$ as above. To see the cancellation, apply the [derivative inequality](DERIVATIVE.md) with $t=a/(a+b)$. It gives

```math
(a+b)^2 S_{xy}\ge F\left[2abp+a^2(p-q)+\|bX-aY\|_F^2\right].
```

All three orientations have the same $F$. Moreover $X+Y+Z=I$ by the extremal equations and Hodge duality. Entrywise expansion now gives

```math
\sum_{\rm cyc} c\|bX-aY\|_F^2
=s\sum_{\rm cyc}bc P_x-abc\,d.
```

Consequently a largest-ratio violation must have $`N\gt Y(a,b,c) B`$, where $Y(a,b,c)$ denotes the proposed Yang coefficient. The theorem `all_of_cycle` shows it would suffice to prove $N\le Y(a,b,c) B$ for such candidates, with $a\ge b\ge2,c\ge2$. This upper bound remains open. The lower inequality alone does not settle B26.

## Removing high orders

For any pair of forms of the indicated positive degrees the [second calculation](B26/ShortSlope.lean) gives

```math
S_{xy}-S_{yx}=(p-q)\|x\wedge y\|^2 .
```

This follows by expanding the squared norm of the derivative of the product. The mixed term summed over all orbitals is fixed by the number operator. Write $T_k$ for the trace overlap of the $k$-body matrices of $x,y$ with $T_0=1$ for unit forms. The normal-ordering identity gives

```math
S_{xy}=\sum_{k=0}^p (-1)^k(p-k)T_k.
```

At a largest-ratio violation with $p$ odd, $R_x y=0$, so $T_p=0$. Subtracting the expansion of $F$ cancels the coefficient of $T_{p-1}$. Thus

```math
S_{xy}-F=\sum_{k=0}^{p-2}(-1)^k(p-1-k)T_k.
```

In Lean, `odd_reduced` uses the reverse order of the indices and removes the multiplicities of the ordered contractions by dividing by the appropriate factorials. For $p=5$ this expression is $4-3T_1+2T_2-T_3$.

## One ordered pair is enough

The [single-pair reduction](B26/SingleEdge.lean) permits an arbitrary reordering of the degrees. Choose $p$ largest, with $p+q+r=d$ and two odd degrees, and put $a=\lfloor p/2\rfloor$, $b=\lfloor q/2\rfloor$, $c=\lfloor r/2\rfloor$. Set
```math
L_x=p-P_x,\qquad L_y=q-P_y,\qquad L_z=r-P_z.
```

At a maximizing triple the identity $X+Y+Z=I$ gives
```math
\|bX-aY\|_F^2=b(a+b)P_x+a(a+b)P_y-ab(p+q-r+P_z).
```

Substitution into the derivative estimate yields
```math
\frac{S_{xy}}{F}\ge
p-\frac b{a+b}L_x-\frac a{a+b}L_y+\frac{ab}{(a+b)^2}L_z.
```
Order the two remaining inputs so that $c(a+b)L_y\le b(a+c)L_z$. Swapping the inputs reverses this comparison, so at least one order works. Then
```math
(a+b)(a+c) S_{xy}\ge
 F\big[(a+c)(ap+bP_x)-a^2 L_y\big].
```
The bracket is positive, since it is at least $apc+a^2(p-q)$. Thus a largest-ratio violation forces failure of
```math
(a+b)(a+c) S_{xy}\le
 Y(a,b,c)\big[(a+c)(ap+bP_x)-a^2 L_y\big].
```

The proposed upper inequality in the last display is open here. Its implication for every catalogue upper bound is the theorem **B26.Color.Slope.all_of_edge**. It is enough to establish the inequality for candidates with $p\ge\max(q,r)$, $q,r\ge 4$ and exactly two odd degrees. Only the two forms $x,y$ enter this inequality. At the paired example $L_x=2a(b+c)/s$, $L_y=2b(a+c)/s$ and $S_{xy}/F=p-2ab/(a+b)$, giving equality.
