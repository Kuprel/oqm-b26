### Catalogue entry

[B26](https://openquantumproblems.com/p/B26)

### Type of contribution

Partial progress

### Result

**Yang's bound holds for $K=3$ and $K=4$ at every finite size.** In the notation of the entry, for all $4\le N=2n\le M=2m$ and every state $\rho$ on $\wedge^N\mathcal H$,

```math
\lambda_{\max}\big(\gamma^{(3)}_\rho\big)\le\frac{(n-1)(m-n+1)}{m-1},\qquad
\lambda_{\max}\big(\gamma^{(4)}_\rho\big)\le\frac{\binom n2\binom{m-n+2}2}{\binom m2},
```

and Yang's states attain both values. The entry asks for a further value of $K$. The proof for $K=3$ is written, not formalized. It uses the Lean result through 14 orbitals as its base case. The case $K=4$ follows from $K=3$ by a step proved in Lean. The cuts $N-3$ and $N-4$ follow by duality.

**Every cut in small systems.** The conjectured value is also sharp for every $K$ in these cases.

| Case | Status |
| --- | --- |
| All $M\le14$ | Lean |
| $N\le8$, any $M$ | Lean |
| $N=M-2$, any $M$ | Lean |
| All $M\le22$ | Computer-assisted: Lean reduction and exact certificates |
| $N=10$ and $N=12$, any $M$ | Computer-assisted: Lean reduction and exact certificates |

**An implication for every size.** For $1\le k\le n$, the conjectured bound at $K=2k-1$ implies the one at $K=2k$, for the same $M$ and $N$. Only odd $K\ge5$ remains open in general. This step is proved in Lean.

**What was known**

- Zhang and Cui ([#2431](https://github.com/OpenRSI-Foundation/physics-commons/issues/2431), 17–19 December 2026) prove all **even** cuts for $N\le32$ in every even dimension, and classify the maximizers. Their results include the even cuts in the table. They do not treat odd cuts.
- Nie ([17 December 2026](https://github.com/GhoulRabbit/yang-pairing-fixed-order/tree/v1.0)) proves the value for each fixed $K$ when $N-K$ and $M-N$ are large enough. The threshold is not explicit. The result here for $K=3$ and $K=4$ has no such condition.
- Reuvers ([arXiv:2612.22877](https://arxiv.org/abs/2612.22877v1)) proves the leading order for every $K$.

I found no earlier exact bound for $K=3$ at every size.

### Fixed link to the source

Brett Kuprel, [The sharp three-particle bound in even dimension](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/THREE_SHARP.md), 22 December 2026 · [Repository at commit `e865126`](https://github.com/Kuprel/oqm-b26/tree/e8651269eb99e658c5a618ce534d203e7e30b88c)

The other proofs are in [FOURTEEN.md](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/FOURTEEN.md), [EIGHTPROOF.md](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/EIGHTPROOF.md), [HOLES.md](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/HOLES.md), [TWENTYTWO.md](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/TWENTYTWO.md) and [FIVE.md](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/FIVE.md).

### Lean formalization (optional)

Lean 4.33.0 and Mathlib v4.33.0.

| Result | Lean theorem |
| --- | --- |
| Every cut, $M\le14$, with attainment | [`B26.Color.sharp_through_fourteen`](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/B26/Fourteen.lean#L58) |
| Every cut, $N\le8$ | [`B26.Fock.all_eight`](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/B26/Eight.lean#L120) |
| Every cut, $N=M-2$, with attainment | [`B26.Fock.sharp_two_holes`](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/B26/SlaterWitness.lean#L160) |
| Attainment for every $M$, $N$ and $K$ | [`B26.Fock.slater_attained`](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/B26/SlaterWitness.lean#L126) |
| $K=2k-1$ implies $K=2k$ | [`B26.Fock.density_step`](https://github.com/Kuprel/oqm-b26/blob/e8651269eb99e658c5a618ce534d203e7e30b88c/B26/Density.lean#L81) |

The Lean statements bound the quadratic form of the reduced matrix in occupation coordinates, for arbitrary complex amplitudes. That this form is the usual reduced density matrix is explained in the text and is not formalized.

**Not formalized:** the proof for $K=3$ at every size. Lean has only its scalar steps, with the vector estimates as hypotheses. For $M\le22$ and for $N=10$ and $N=12$, the Lean theorems take the certificate inequalities as hypotheses. Exact integer and rational programs check those inequalities.

### Verification and reproducibility (optional)

With [elan](https://github.com/leanprover/elan) and Python 3 installed:

```sh
git clone https://github.com/Kuprel/oqm-b26.git
cd oqm-b26
git checkout e8651269eb99e658c5a618ce534d203e7e30b88c
lake exe cache get
./verify.sh
python3 -B -S scripts/check_three.py
python3 -B -S scripts/check_five.py
python3 -B -S scripts/check_twenty_two.py
```

`verify.sh` builds the library, checks the axioms of the named theorems and replays every module with Lean's kernel checker. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. `check_three.py` checks the polynomial inequalities in the proof for $K=3$ and takes seconds. The other two scripts take several minutes each. All of these passed on Linux on 22 December 2026.

### AI-use statement

Brett Kuprel directed the project. The arguments, software, Lean proofs and notes were produced with AI coding assistants. The project files do not record which assistant wrote which part. Anthropic Claude reran the checks, reread the proof for $K=3$, compared the results with earlier work and wrote this submission. No one outside the project has reviewed the proof.

### Confirmation

- [x] The linked source is public, and it has not been withdrawn by its authors.
- [x] I agree that my contribution is published under the repository's licenses (CC BY 4.0 for content, MIT for code), and I have the right to submit it.
