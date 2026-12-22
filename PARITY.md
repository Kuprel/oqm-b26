# Reduction from an even cut to the preceding odd cut

This reduction is proved for arbitrary complex coefficients in [B26.Fock.density_step](B26/Density.lean). The odd-index upper bounds for $K\ge3$ remain open in general. The following short proof uses a Fourier change of basis. The Lean proof avoids changing the orbital basis and is described afterwards.

## Statement

Write $B_p(M,N)$ for the supremum of the largest eigenvalue of the $p$-particle reduced matrix with trace $\binom Np$. For $1\le p\le N\le M$, we have

```math
B_p(M,N)\le\frac{N(M-N+p)}{pM}\,B_{p-1}(M,N).
```

For $M=2m$, $N=2n$ and $p=2k$, this is the exact ratio of the proposed constants. In particular, the upper bounds for all odd $K\ge3$ imply all the remaining upper bounds of B26. Attainment follows from the paired states.

## Short proof

In the convention of orthonormal ordered Slater determinants, the signed cut matrix of a normalized pure state $\psi$ has entries equal up to the shuffle sign to the coefficient on the union of the row and column sets, and zero when those sets intersect. Its product with its adjoint is the reduced matrix. The operator norm of the cut matrix is the supremum of $|\langle\psi,u\wedge v\rangle|$ over unit forms of degrees $p$ and $q=N-p$. Taking the supremum over $\psi$ gives

```math
B_p(M,N)=\sup_{\lVert u\rVert=\lVert v\rVert=1}\lVert u\wedge v\rVert^2.
```

The same supremum holds for mixed states by linearity of each Rayleigh quotient in the state.

Fix such $u,v$. Choose an orthonormal basis $(e_i)$ in which all diagonal entries of the one-body matrix of $u$ equal $p/M$. For instance take an eigenbasis of this Hermitian matrix and apply the unitary Fourier matrix, whose entries all have squared modulus $1/M$. Let $a_i$ denote contraction with $e_i$ and $a_i^*$ denote exterior multiplication by $e_i$ on the left. Then

```math
\lVert a_i u\rVert^2=p/M,
\qquad
\sum_i\lVert a_i^*v\rVert^2=M-q.
```

The number operator on degree $p$ gives $\sum_i a_i^*a_i u=p u$. Moving the inserted orbital past a form of degree $p-1$ gives

```math
p(u\wedge v)=(-1)^{p-1}\sum_i(a_i u)\wedge(a_i^*v).
```

Set $w_i=(a_i u)\wedge(a_i^*v)$. The two degrees in this product are $p-1$ and $q+1$, with unchanged total $N$. By definition of $B_{p-1}$ we have

```math
\sum_i\lVert w_i\rVert^2\le B_{p-1}(M,N)\frac{p}{M}(M-q).
```

In each output determinant indexed by an $N$-set $S$, only the terms with $i\in S$ contribute. Cauchy–Schwarz in that coordinate therefore costs a factor of $N$. Summing over the determinants yields

```math
p^2\lVert u\wedge v\rVert^2
\le N \sum_i\lVert w_i\rVert^2
\le N B_{p-1}(M,N)\frac{p}{M}(M-q).
```

Division by $p^2$ proves the stated inequality.

## Check of the constants

Let $Y_p$ denote the catalogue expression. Cancelling factorials gives

```math
\frac{Y_{2k}}{Y_{2k-1}}
=\frac{\binom nk}{\binom{n-1}{k-1}}
 \frac{\binom{m-n+k}k}{\binom{m-n+k-1}{k-1}}
 \frac{\binom{m-1}{k-1}}{\binom mk}
=\frac{n(m-n+k)}{km}.
```

This agrees with $N(M-N+p)/(pM)$ exactly. For example, at $M=12,N=6$ the factor from $K=3$ to $K=4$ is $5/4$. The input bound $8/5$ would give $2$, the proposed value at $K=4$. For odd $p$, the same recurrence generally loses a factor. Iterating it from $p=1$ alone does not settle the conjecture.

## How the Lean proof works

Use real vectors $e$ as directions in the orbital space, but allow arbitrary complex coefficients for each fermionic state. Write $a_e$ for annihilation and $c_e$ for creation. The [coordinate definitions](B26/Fock.lean) and [anticommutation relations](B26/Relations.lean) give

```math
a_e c_e+c_e a_e=\lVert e\rVert^2 I,\qquad c_e^2=0,\qquad c_e^*=a_e.
```

Fix $z=u\wedge v$. For each direction $e$ define four real quadratic forms

```math
x(e)=\lVert a_e u\rVert^2,\quad y(e)=\lVert c_e v\rVert^2,\quad
s(e)=\lVert a_e z\rVert^2,\quad t(e)=\mathrm{Re}\langle c_e((a_e u)\wedge v),z\rangle.
```

Their traces are respectively $p\lVert u\rVert^2$, $(M-q)\lVert v\rVert^2$, $N\lVert z\rVert^2$ and $p\lVert z\rVert^2$. Let $\mu$ be the trace of $x$ divided by $M$. In directions satisfying $x(e)=\mu\lVert e\rVert^2$, [the local estimate](B26/Transfer.lean) gives $t(e)^2\le B_{p-1}\mu y(e)s(e)$. To see the extra factor $s(e)$, the first vector in the pairing defining $t$ is killed by $c_e$. Apply the anticommutation relation and Cauchy–Schwarz to the two annihilated vectors.

[The balancing lemma](B26/Balance.lean) converts this estimate to the same inequality on the traces. For clarity, put $C=B_{p-1}\mu$, $T=\mathrm{Tr}(t)$ and $Y=\mathrm{Tr}(y)$. The quadratic form

```math
Q=2TYt-T^2y-CY^2s
```

is nonpositive wherever $D(e)=x(e)-\mu\lVert e\rVert^2$ vanishes, by completing the square. The form $D$ has zero trace. If its diagonal is zero then each diagonal entry of $Q$ is nonpositive. Otherwise choose a coordinate $i$ maximizing $Q_i/D_i$ among positive $D_i$, and call the ratio $b$. For each $`D_j\lt 0`$ the polynomial $D(r e_i+e_j)$ has a root of each sign. At these roots $Q-bD$ is nonpositive. Its quadratic coefficient vanishes, so its value at zero is nonpositive as well. Thus $Q_j\le b D_j$ for every coordinate. Summing gives $\mathrm{Tr}(Q)\le0$, hence $T^2\le CY\mathrm{Tr}(s)$ when $`Y\gt 0`$. The zero vector cases are handled separately.

Substitution of the four traces yields [the transfer inequality](B26/Parity.lean). The same file proves the identity of the catalogue constants. [The reduced-matrix theorem](B26/Density.lean) then transfers the bound to the quadratic form and covers finite mixtures by linearity.
