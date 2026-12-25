# B26 · Yang's conjecture for fermionic reduced density matrices

[Open Quantum Problems B26](https://openquantumproblems.com/p/B26) asks for a proof of Yang's sharp bound on the largest eigenvalue of the $K$-particle reduced density matrix for every $K\ge3$, at finite particle number $2n$ and even orbital number $2m$.

**Status, 23 December 2026: partial result. The general conjecture is open.** The new cases are odd $K\ge5$ with $2n-K\ge5$ and at least four holes, up to 22 orbitals or up to 12 particles. The paper lists [work by others](paper.md#related-work), some of which came first.

## Results

Yang's value is the exact maximum in each of these ranges.

| Range | Proof | Where |
| --- | --- | --- |
| $K\le4$ or $2n-K\le4$, every $n$ and $m$ | Lean | `FermionBounds.three_sharp`, `FermionBounds.sharp_through_four`, explained in [THREE_SHARP.md](proofs/THREE_SHARP.md) |
| Up to 22 orbitals, every $n$ and $K$ | Lean | `FermionBounds.sharp_through_twenty_two`, explained in [paper.md](paper.md#22-orbitals) |
| Up to 12 particles, any $m$, every $K$ | Lean | `FermionBounds.all_twelve`, `FermionBounds.sharp_ten`, `FermionBounds.sharp_twelve`, explained in [TWELVE.md](proofs/TWELVE.md) |
| Two holes ($m=n+1$), every $K$ | Lean | `FermionBounds.sharp_two_holes` |

A weaker bound holds at every size. It is not sharp.

| Range | Bound on the largest eigenvalue | Where |
| --- | --- | --- |
| Even $K$, any number $N$ of particles and any number of orbitals | $(eN/K)^{K/2}$ | `FermionBounds.even_density` |
| Odd $K$, any number $N$ of particles and any number of orbitals | $`\sum_{j=0}^{(K-1)/2}\binom K{2j}\big(\tfrac{e(N-K)}{2j}\big)^j`$, the $j=0$ term being $1$ | `FermionBounds.odd_density` |
| Even $K$, $N$ and $M$ | $e\sqrt{K/2}$ times Yang's value | `FermionBounds.even_yang_sqrt` |

These are proved in Lean and explained in [UNIFORM.md](proofs/UNIFORM.md), which also compares them with earlier work.

Attainment holds for every $m$, $n$ and $K$ (`B26.Fock.slater_attained`). The bound at an odd $K$ implies the bound at $K+1$ (`B26.Fock.density_step`). So the sharp upper bound for odd $K\ge5$ is what remains in general.

Every row of the first table is proved in Lean without hypotheses, as a sharp bound on $`\|R_xz\|^2`$, the quadratic form of the reduced density matrix of a state $z$ at a $K$-form $x$. [Reduced.lean](lean/Reduced.lean) defines the reduced density matrix, for mixed states as well, and proves that such a bound limits all its eigenvalues (`FermionBounds.eigenvalue_le`). It then states the results for the largest eigenvalue: `largest_twenty_two`, `largest_twelve`, `largest_four` and `largest_two_holes`. The [paper](paper.md#normalize-before-comparing-eigenvalues) explains this step. Two notes give second proofs that use exact Python checks. [TWENTYTWO.md](proofs/TWENTYTWO.md) treats 22 orbitals, and [FIVE.md](proofs/FIVE.md) treats ten and twelve particles.

## Files

| Path | Contents |
| --- | --- |
| [paper.md](paper.md) | The results proved entirely in Lean |
| [proofs](proofs) | The three-particle proof, the proof for ten and twelve particles, the bound at every size and the certificate proofs. [COLOR.md](proofs/COLOR.md) explains the certificates |
| [lean](lean) | All Lean files. [FermionBounds.lean](lean/FermionBounds.lean) states the main theorems |
| [scripts](scripts), [results](results) | Exact checkers and their certificates |

## Check

`lake build` builds everything. It ends with [Audit.lean](lean/Audit.lean), which fails if any declaration uses an axiom beyond the three standard ones. Most certificate modules need 8 to 17 GB of memory, and one needs about 37 GB. `LEAN_NUM_THREADS` limits how many run at once.

```sh
lake exe cache get
LEAN_NUM_THREADS=4 lake build
python3 -B -S scripts/check_three.py
python3 -B -S scripts/check_five.py
python3 -B -S scripts/check_twenty_two.py
python3 -B -S scripts/verify_color.py
```

The last three take several minutes each. `verify_color.py` checks the averaged certificates. They are an independent check, since Lean proves the same cases from its own certificates.
