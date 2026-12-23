# B26 · Yang's conjecture for fermionic reduced density matrices

[Open Quantum Problems B26](https://openquantumproblems.com/p/B26) asks for a proof of Yang's sharp bound on the largest eigenvalue of the $K$-particle reduced density matrix for every $K\ge3$, at finite particle number $2n$ and even orbital number $2m$.

**Status, 22 December 2026: partial result. The general conjecture is open.** The submission text, with earlier work by others, is in [drafts/submission.md](drafts/submission.md). A [private repository](https://github.com/Kuprel/oqm-b26) has the full development, including the notes and Lean modules left out here.

## Results

Yang's value is the exact maximum in each of these ranges.

| Range | Proof | Where |
| --- | --- | --- |
| $K\le4$ or $2n-K\le4$, every $n$ and $m$ | Lean | `FermionBounds.three_sharp`, `FermionBounds.sharp_through_four`, explained in [THREE_SHARP.md](proofs/THREE_SHARP.md) |
| Up to 16 orbitals, every $n$ and $K$ | Lean | `FermionBounds.sharp_through_sixteen` |
| Up to 12 particles, any $m$, every $K$ | Lean | `FermionBounds.all_twelve`, `FermionBounds.sharp_ten`, `FermionBounds.sharp_twelve`, explained in [TWELVE.md](proofs/TWELVE.md) |
| Two holes ($m=n+1$), every $K$ | Lean | `FermionBounds.sharp_two_holes` |
| Up to 22 orbitals, every $n$ and $K$ | Lean reduction and exact certificates | [TWENTYTWO.md](proofs/TWENTYTWO.md) |

Attainment holds for every $m$, $n$ and $K$ (`B26.Fock.slater_attained`). The bound at an odd $K$ implies the bound at $K+1$ (`B26.Fock.density_step`). So the upper bound for odd $K\ge5$ is what remains in general.

For the last row the Lean theorem takes the certificate inequalities as hypotheses, and the Python programs check those inequalities. [FIVE.md](proofs/FIVE.md) is a second, independent proof of the bounds for ten and twelve particles.

## Files

| Path | Contents |
| --- | --- |
| [paper.md](paper.md) | The results proved entirely in Lean |
| [proofs](proofs) | The three-particle proof, the proof for ten and twelve particles and the certificate proofs. [COLOR.md](proofs/COLOR.md) explains the certificates |
| [lean](lean) | All Lean files. [FermionBounds.lean](lean/FermionBounds.lean) states the main theorems |
| [scripts](scripts), [results](results) | Exact checkers and their certificates |

## Check

`lake build` builds everything. It ends with [Audit.lean](lean/Audit.lean), which fails if any declaration uses an axiom beyond the three standard ones.

```sh
lake build
python3 -B -S scripts/check_three.py
python3 -B -S scripts/check_five.py
python3 -B -S scripts/check_twenty_two.py
python3 -B -S scripts/verify_color.py
```

The last three take several minutes each. `verify_color.py` covers the certificates through 20 orbitals that the 22-orbital theorem also uses.
