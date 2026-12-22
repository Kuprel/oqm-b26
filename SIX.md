# The three-particle cut of six fermions

**Claim.** In $d\ge6$ orbitals, any two complex three-forms satisfy

```math
\lVert u\wedge v\rVert^2\le
\left(2-\frac4{d-2}\right)\lVert u\rVert^2\lVert v\rVert^2.
```

For even $d$ the constant is attained. Equivalently, in the trace-20 convention the maximum largest eigenvalue of the three-particle reduced density matrix of six fermions is $2-4/(d-2)$. At $d=12$ this gives a maximum probability of exactly **8%**. In odd dimension this argument gives only an upper bound.

[The Lean proof](B26/Six.lean) gives the unrestricted upper bound and exact attainment at this cut in even dimension. It also proves the upper bound for every other cut of six fermions. The equality classification in Section 5 is a separate written argument. The general [B26](https://openquantumproblems.com/p/B26) problem includes arbitrarily many particles.

[The verification log](results/lean.txt) includes the axiom reports for `B26.Fock.sharp_six` and `B26.Fock.all_six` and the independent replay of every project module.

## 1. The occupation constraint at a maximum

Use unit Slater determinants as the orthonormal basis for exterior powers. Maximize $F=\lVert u\wedge v\rVert^2$ over pairs of unit three-forms. Compactness gives a maximizer. Disjoint Slater determinants give $F\ge1$. The maximizers are orthogonal. Subtracting the component of $v$ parallel to $u$ preserves the product, since $u\wedge u=0$, and normalizing would increase $F$ if that component were nonzero.

Write $A,B$ for the trace-three one-particle matrices of $u,v$. The crucial constraint at a maximum is

```math
A+B\le I. \tag{1}
```

In fact, fix any unit orbital $e$ and let $p,q,r$ be its occupations in $u,v$ and $(u\wedge v)/\sqrt F$. Act on the orbital by $`e\mapsto\sqrt t\,e`$ while leaving its orthogonal complement fixed. On any exterior power, a basis determinant contains $e$ either once or zero times. Applying this transformation to both inputs and renormalizing gives squared product norm

```math
F\frac{1+(t-1)r}{(1+(t-1)p)(1+(t-1)q)}.
```

Its derivative at $t=1$ vanishes. Hence $p+q=r\le1$. This holds for every complex orbital and proves (1). We only use (1) at a maximum.

## 2. Three measurements on different tensor factors

Embed each exterior three-form isometrically as its antisymmetric tensor in $H^{\otimes3}$, so a Slater determinant is the alternating sum over six permutations divided by $\sqrt6$. Form the unit vector

```math
\Psi=\frac{|0\rangle\otimes u+|1\rangle\otimes v}{\sqrt2}
\quad\text{in }\mathbb C^2\otimes H^{\otimes3}.
```

For each of the three Pauli matrices $\sigma_j$, use its two eigenvectors as the qubit measurement basis. The corresponding normalized three-forms $u_j,v_j$ are orthonormal bases of the same plane. Up to signs and order these are $u,v$, the normalized sum and difference of $u,v$, and the normalized sum and difference of $u,iv$. Their wedge products have squared norm $F$ since a unitary basis change multiplies the wedge by its determinant. Their one-particle matrices $A_j,B_j$ satisfy $A_j+B_j=A+B$.

Choose an orthonormal eigenbasis $`(e_{ji})_i`$ for each $`D_j=A_j-B_j`$, with eigenvalues $`x_{ji}`$. Measure tensor factor $j$ of $H^{\otimes3}$ in that basis. **The three measurements act on different factors.** Thus they have a joint outcome $\omega=(i_1,i_2,i_3)$ with probability $p_\omega$. These are mathematical projections on the tensor product. They need not be operations preserving its antisymmetric subspace.

For positive-probability outcomes let $b_j(\omega)$ be the conditional expectation of $\sigma_j$ on the remaining qubit. Set all three expectations to zero for null outcomes. The conditional qubit has Bloch vector of length at most one, so

```math
\sum_{j=1}^3 b_j(\omega)^2\le1.
```

Indeed for a qubit with amplitudes $a,b$, the three unnormalized expectations are $|a|^2-|b|^2$, $2\mathrm{Re}(\overline a b)$ and $2\mathrm{Im}(\overline a b)$. Their squared sum is $(|a|^2+|b|^2)^2$.

Each single tensor factor of an antisymmetric three-form has marginal equal to its one-particle matrix divided by three. Summing out the other two outcomes and using the two equally probable qubit eigenstates for axis $j$ therefore gives

```math
\sum_{\omega:i_j=i}p_\omega=\frac{\langle e_{ji},(A+B)e_{ji}\rangle}{6}\le\frac16,
\qquad
\sum_{\omega:i_j=i}p_\omega b_j(\omega)=\frac{x_{ji}}6.
```

No simultaneous measurement of incompatible qubit observables is needed. Each expectation is evaluated in the same conditional qubit. Cauchy–Schwarz on each set of outcomes yields

```math
x_{ji}^2\le6\sum_{\omega:i_j=i}p_\omega b_j(\omega)^2.
```

Summing over all eigenvalues and the three axes now gives

```math
\sum_{j=1}^3\lVert D_j\rVert_F^2\le6\sum_\omega p_\omega\sum_j b_j(\omega)^2\le6. \tag{2}
```

Select the basis of the plane for which $\lVert D_j\rVert_F^2\le2$, and again call the two forms $u,v$.

## 3. From one-particle differences to the wedge norm

Write $P,Q$ for the trace-three two-particle matrices of this pair. Put $X=\lVert A-B\rVert_F^2$ and $E=\lVert P-Q\rVert_F^2$. The alternating expansion in [Goel, equation (4.16)](https://hexagonmath.org/pdf/2612.01753v1#page=13) gives

```math
F=1-\mathrm{Tr}(AB)+\mathrm{Tr}(PQ)-|\langle u,v\rangle|^2
  =1+\tfrac12(X-E). \tag{3}
```

For the first identity, project the product of the two antisymmetric unit tensors onto the alternating six-tensors and multiply its squared norm by $\binom63$. The terms in the resulting permutation sum are grouped by the number $s$ of slots exchanged between the two triples. After permutations within each triple there are $\binom3s^2$ shuffles with the same signed contribution. A representative swaps $s$ corresponding slots, has sign $(-1)^s$, and has expectation equal to the trace of the product of the two trace-one $s$-slot marginals. The two factors of $\binom3s$ convert these to the occupation convention. For the second identity use orthogonality and equality of the nonzero spectra of the two complementary marginals of each pure three-form.

In an eigenbasis of $`A-B`$ let $x_i$ be its diagonal and $w_{ij}$ the difference of the occupations of the pair $i,j$. Extend $w$ symmetrically with $w_{ii}=0$. Then $\sum_i x_i=0$ and $\sum_jw_{ij}=2x_i$ because each occupied orbital has two partners. Thus

```math
4X=\sum_{i\ne j}(x_i+x_j)w_{ij},\qquad
\sum_{i\ne j}(x_i+x_j)^2=2(d-2)X,\qquad
\sum_{i\ne j}w_{ij}^2\le2E.
```

Cauchy–Schwarz gives $E\ge4X/(d-2)$, including the trivial case $X=0$. The [diagonal contraction inequality](B26/Three.lean) and its [application to the full pair matrices](B26/Joint.lean) are formalized in Lean. Since $d\ge6$ and $X\le2$, (3) yields

```math
F\le1+\frac{d-6}{2(d-2)}X\le2-\frac4{d-2}.
```

## 4. Equality and normalization

For $d=2m$ take two orthogonal orbitals $e,f$ and divide the remaining orbitals into $m-1$ pairs. Let $g$ be the normalized equal sum of the associated pair determinants. Set $u=e\wedge g$ and $v=f\wedge g$. The squared norm of their product is $\lVert g\wedge g\rVert^2=4\binom{m-1}{2}/(m-1)^2=2-4/(d-2)$. Testing the normalized six-form proportional to $u\wedge v$ attains the bound.

The [exterior-product equivalence](B26/Density.lean) transfers this to the reduced quadratic form. Linearity covers mixtures. Divide by $\binom63=20$ for probabilities.

The argument uses three orthogonal tensor slots for three Pauli components. For higher odd degrees the alternating expansion includes additional reduced matrices. Equation (3) in its two-term difference form is specific to three-forms.

### Relation to the Lean proof

The [formal proof of the occupation constraint](B26/Maximum.lean) uses first variations in the two inputs separately. A real quadratic polynomial nonnegative for all parameter values and vanishing at zero has zero linear coefficient. The product rule then identifies the sum of the two occupations with the product occupation.

For the [joint measurement](B26/Joint.lean) the formal amplitudes are the ordered triple contractions divided by $\sqrt2$. A determinant with three orbitals has six orderings, so the total squared mass of the two amplitude arrays is six and each individual marginal is at most one. This is exactly the distribution above scaled by six. For the [alternating expansion](B26/ThreeForm.lean), applying the product rule three times gives eight terms. Antisymmetry collects them into four groups. Applying the same identity to a form and itself yields equality of the one- and two-particle purities. The [matrix spectral theorem](B26/Spectrum.lean) supplies the three required bases.

The [attainment proof](B26/Locked.lean) adds disjoint pair determinants one at a time. If $g$ is the unnormalized sum of $s$ pairs, then $\lVert g\rVert^2=s$ and $\lVert g\wedge g\rVert^2=2s(s-1)$. The two reserved orbitals leave $s=m-1$ available pairs. This construction uses the same unrestricted coordinates as the upper bound.

## 5. Structure of equality for $`d\gt 6`$

Assume equality in the bound. For every choice of orthonormal basis of the maximizing plane, Section 3 forces $X\ge2$. Consequently (2) is an equality, and $X=2$ for each of the three axes. Put $M=A+B$. Whenever $x_{ji}\ne0$, the sum of probabilities over that outcome must be $1/6$. Otherwise Cauchy–Schwarz in Section 2 gives a strict inequality for this term. Thus every eigenvector of each $D_j$ with nonzero eigenvalue belongs to the eigenvalue-one space of $M$, by (1). Since $D_1=A-B$ is nonzero and traceless, there are at least two orthogonal orbitals in that space.

To see that there are exactly two, let $U,V$ be the contraction matrices of the two forms, with rows indexed by orbitals and columns by unordered pairs. Put $`T=UV^*`$. The three differences are $`A-B`$, $`T+T^*`$ and, up to sign, $i(T-T^*)$. Since $\lVert T\rVert_F^2=\mathrm{Tr}(PQ)$, (3) gives

```math
6=\sum_j\lVert D_j\rVert_F^2=\lVert M\rVert_F^2+4(F-1).
```

Hence $\lVert M\rVert_F^2=2+16/(d-2)$. The two unit eigenvalues leave trace four for the remaining $d-2$ eigenvalues. Their squared sum $16/(d-2)$ is the minimum for that trace. All equal $`4/(d-2)\lt 1`$.

In the resulting two-dimensional unit eigenspace $D_1$ has trace zero and squared norm two, so its eigenvalues are $+1,-1$. Let $e,f$ be the corresponding orbitals. The occupations force $u=e\wedge g$ and $v=f\wedge h$ with $g,h$ unit two-forms on the orthogonal complement. In these coordinates $T$ has only one possibly nonzero entry, of magnitude $|\langle g,h\rangle|$. Since $\lVert D_1\rVert_F^2+4\lVert T\rVert_F^2=6$, this magnitude is one. Thus $h$ is a phase times $g$.

The one-particle matrix of $g$ is $2I/(d-2)$ on the complement. A two-form in an orthonormal basis is a sum of multiples of disjoint pairs. To see this, choose a unit orthogonal pair maximizing the modulus of its coefficient. Varying either member towards any perpendicular vector with arbitrary phase forces the coefficients joining the pair to that vector to vanish. Iterate on the complement. The one-particle occupations in this basis are the squared coefficient moduli, each repeated twice. Hence $d$ is even and all coefficients have equal modulus, with phases absorbed into the orbitals. This recovers exactly the construction in Section 4 up to a unitary change of basis and a phase. In particular the upper bound is strict for odd $`d\gt 6`$.

For a pure six-fermion input attaining the bound, maximize its overlap with a wedge. Equality in Cauchy–Schwarz forces it to be proportional to that wedge. For a mixed input attaining the same bound, take its spectral decomposition and a unit maximizing test vector $u$. Each positive-weight component must reach the bound with that same $u$. The one-body matrix of $u$ has a unique unit occupation $e$ and a unique zero occupation $f$, up to phases, and $g$ is fixed by contraction with $e$. The corresponding maximizing six-form is therefore unique up to phase. The mixed input must be pure.

This equality analysis is a written argument. The [numerical checks](scripts/joint.py) test the normalizations, marginal identities and rotated equality examples.
