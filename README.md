# Yang’s conjecture for fermionic reduced density matrices

**Status** The general [B26 conjecture](https://openquantumproblems.com/p/B26) remains open here. Lean verifies the sharp value for **every admissible case through fourteen orbitals**, for **every cut of up to eight fermions in arbitrary even dimension**, and for every cut when there are [exactly two holes](HOLES.md). It proves the proposed value is attainable in all dimensions. A [written proof](THREE_SHARP.md) gives the sharp bound for **three-particle cuts at every size**, and hence for four-particle cuts. It is not formalized. The remaining task is a general upper bound. The [largest-ratio reduction](THREEWORST.md#the-remaining-range) shows it suffices to exclude a largest violating ratio at two odd inputs of degree at least five and at least four holes. The [contraction decomposition](MODES.md) gives another exact test at a largest violating ratio. A [reduction using the even marginals of one input](HIERARCHY.md) gives one possible route.

A [computer-assisted proof through **twenty-two orbitals**](TWENTYTWO.md) now covers every admissible particle count and cut in those dimensions. In 22 orbitals eight ordinary certificates and one coupled certificate suffice. [Lean](B26/ColorCorner.lean) verifies how two orbital polynomials share moments at a maximum, and [the comparison lemma](B26/Coupled.lean) applies in arbitrary dimension. The [integer and rational checks](results/twenty-two.txt) and parts of the correspondence with the certificates remain outside Lean.

The [computer-assisted proof for ten and twelve fermions](FIVE.md) gives every cut in arbitrary even dimension. It uses one polynomial certificate for each of the families $(5,5,2c)$ and $(7,5,2c)$, together with three fixed cases. After clearing positive denominators the [checker](scripts/check_five.py) computes degree bounds of 39 and 48 and verifies the required 40 and 49 identities exactly. The Lean statements take the averaged inequalities as explicit hypotheses. The polynomial arithmetic is verified outside Lean.

The [eight-particle argument](EIGHTPROOF.md) uses just two comparisons. One follows by permuting the degrees of the original problem, and the other follows from the six-particle theorem. The [equality argument](EIGHTPROOF.md#structure-of-equality-for-eight-particles) also shows strictness of two upper bounds in odd dimension, excluding the [polynomial example](OBSTRUCTION.md#exclusion-even-at-a-maximum-of-this-one-cut) already at a maximum for its own cut. In fourteen orbitals the [proof of the middle cut](FOURTEEN.md) gives $12/5$ for ten fermions. Lean checks all 46 nonnegative terms and the complete integer identity, including both particle–hole substitutions. A new [written argument for three-particle cuts](THREE_SHARP.md) gives the sharp bound at every particle count, and implies the four-particle case by parity. The new vector estimates await Lean verification. The earlier [Lean estimate](THREEREAL.md) comes within half a unit of the attained eigenvalue in the catalogue convention.

In twelve orbitals the [full upper bound is equivalent](B26/Dimensions.lean) to the single three-particle cut of eight fermions, with target $9/5$. A [proof using contractions](THREEWORST.md) reaches the target in Lean. The kernel replay includes this proof. The [three-copy approach](COLOR.md#the-thirteen-cases-through-twenty-orbitals) now supplies exact rational certificates for all thirteen cases required by the reduction through **twenty orbitals**. The [Lean reduction through twenty orbitals](B26/Twenty.lean) proves the result assuming twelve of these inequalities. A separate Python checker verifies their coefficient identities. The first also has a [proof entirely in Lean](B26/Fourteen.lean) using a different certificate. An [exact obstruction at twenty-two orbitals](OBSTRUCTION.md#an-obstruction-with-both-odd-inputs-at-least-five) shows the limits of this polynomial test even after the reduction to odd degrees of at least five. The [coupled certificate](TWENTYTWO.md) resolves this case by adding information about the hole state and comparisons with other cuts.

The [verification log](results/lean.txt) records the Lean 4.33.0 build, an axiom audit of 392 named results and a single-process kernel replay of 3,277 declarations across 104 modules. The additional transitive audit followed every replayed declaration through all its dependencies. It found only `propext`, `Classical.choice` and `Quot.sound`. The replay includes the [spectral and projection arguments](MODES.md), [relative two-particle estimates](DERIVATIVE.md), [one-orbital equivalence](REMOVAL.md) the [reduction to one derivative sum](SLOPE.md#one-ordered-pair-is-enough) and the [full fourteen-orbital proof](FOURTEEN.md).

The [two-orbital induction](B26/RestoreStep.lean) derives the unrestricted density bound from a [mixed term inequality](REMOVAL.md#the-mixed-term) that remains unproved. This inequality only uses vectors in the smaller dimension, and the induction allows all the proposed bounds there.

The optional `./verify.sh --batch` uses [Lean’s kernel replay API](scripts/BatchReplay.lean) in a single process. It imports the external dependencies once and replays each local module in dependency order. It rejects local axioms and checks the complete import closure. After replay, it follows every declaration’s type and body through the kernel environment, including private helpers and imported proofs. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. It excludes compiler-generated recursion helpers whose logical definitions are replayed separately. The default command runs `leanchecker`.

## Earlier work

* Xinglang Zhang and Zhiqing Cui prove every **even** cut for up to 32 fermions in every even dimension, and classify the maximizing states ([17–19 December 2026](https://github.com/OpenRSI-Foundation/physics-commons/issues/2431)). They do not treat odd cuts.
* Zirun Nie proves the proposed value at each fixed cut when the numbers of particles and holes are large enough ([17 December 2026](https://github.com/GhoulRabbit/yang-pairing-fixed-order/tree/v1.0)). The threshold is not explicit.
* Robin Reuvers proves the leading order for every cut ([arXiv:2612.22877](https://arxiv.org/abs/2612.22877v1)).

No result or data from the first two is used here.

## The physical question

How much can an arbitrary group of particles in a fermionic system concentrate in one quantum state? Pauli exclusion gives the answer for one particle, and Yang proved the two-particle case. The [higher-particle conjecture](https://arxiv.org/pdf/2612.22877v1#page=12) predicts that arranging the fermions in pairs still gives the maximum.

For example, consider six fermions in twelve orbitals. For a projection onto any one normalized three-particle state, the maximum probability is **8%**. In the catalogue convention the three-particle matrix has trace 20, so the proposed largest eigenvalue is $20(0.08)=8/5$. The example reaching this value keeps one pair occupied and spreads the other two pairs over the five remaining pair sites. The upper bound rules out any improvement from using different pairings or superpositions with unpaired occupations.

## Unrestricted results in Lean

[B26.Fock.density_step](B26/Density.lean) proves that at fixed dimension and total particle number, the proposed upper bound at $K=2k-1$ implies the one at $K=2k$. It permits all complex coefficients in the determinant basis, including coherent superpositions with arbitrary unpaired occupations. Together with [the two-particle proof](B26/Pauli.lean), this reduces the open upper bounds to odd cuts $K\ge3$.

| Result | Lean declaration |
|---|---|
| Balancing a quadratic form using two coordinates | [B26.Balance.balanced](B26/Balance.lean) |
| Fermionic creation and annihilation relations | [B26.Fock.car](B26/Relations.lean) |
| Signed exterior multiplication | [B26.Fock.wedge](B26/Wedge.lean) |
| Inequality for adjacent cuts | [B26.Fock.transfer](B26/Parity.lean) |
| Equivalence between the exterior bound and reduced quadratic form | [B26.Fock.density_iff](B26/Density.lean) |
| Odd-to-even implication and extension to finite mixtures | [B26.Fock.density_step and B26.Fock.density_mixed](B26/Density.lean) |
| Pauli exclusion and the two-particle Yang bound | [B26.Fock.pauli and B26.Fock.yang_two](B26/Pauli.lean) |

The formal definition sums squared amplitudes over all complementary determinants after testing against a vector on the measured side. This is the quadratic form of the reduced matrix with trace $\binom{N}{K}$ for unit inputs. The standard spectral interpretation and the identification with a partial trace in abstract tensor-product coordinates are mathematical explanations outside Lean. The paired and unrestricted developments have separate coordinate definitions. Their identification on the paired subspace is explained below.

## Reductions for the full family

The [three-copy calculation](COLOR.md) turns the remaining upper bounds into inequalities on polynomials in a three-by-three matrix. The Lean proofs include particle–hole substitution, positivity for tensor tests and stationarity at a maximizing pair. [ColorAverage.lean](B26/ColorAverage.lean) proves that one weighted inequality would suffice for each triple. The [arithmetic in Lean](FOURTEEN.md) proves this inequality at $(5,5,4)$. Separate rational certificates cover additional cases.

The [one-particle calculation](DERIVATIVE.md) expresses the error in a derivative bound as two squared norms. [Derivative.lean](B26/Derivative.lean) proves that identity for any finite number of orbitals. [HigherDerivative.lean](B26/HigherDerivative.lean) gives a related identity at every contraction order. [Ratio.lean](B26/Ratio.lean) and [Cyclic.lean](B26/Cyclic.lean) prove that a violation would force comparisons across all cuts at one fixed dimension. [OddOperator.lean](B26/OddOperator.lean) combines the two bounds on multiplication by an odd form and on its adjoint.

## Exact cases and equality witnesses

The [particle–hole argument](HOLES.md) permutes the two cut sizes and the number of holes. In particular, a two-form times an odd-degree form suffices for odd cuts with two holes. The proof changes the orbital basis of both inputs together, isolates a singly occupied pair and deletes its two orbitals. For eight particles in ten orbitals at $K=3$, the resulting maximum is $3/2$, or $3/112$ as a probability.

| Result | Lean declaration |
|---|---|
| Symmetry among the three exterior degrees | [B26.Fock.Bound.cycle](B26/Dual.lean) |
| Disjoint pairs for the two-form, with arbitrary other factor | [B26.Fock.pair_coordinates](B26/Canonical.lean) |
| Three-particle test with one fully occupied orbital, arbitrary input | [B26.Fock.occupied_three](B26/EightEstimate.lean) |
| Two-form bound for either parity | [B26.Fock.pair_any](B26/TwoHoles.lean) |
| Full determinant equality examples for all parameters | [B26.Fock.slater_attained](B26/SlaterWitness.lean) |
| Upper bound and attainment with two holes | [B26.Fock.sharp_two_holes](B26/SlaterWitness.lean) |
| All cuts with up to eight fermions in any even dimension | [B26.Fock.all_eight and B26.Fock.sharp_eight](B26/Eight.lean) |
| Eight-particle bounds for any orbital count and reduction of equality at the third cut to six particles | [B26.Fock.three_five_real, four_four_real and Maximizes.five_equality](B26/EightReal.lean) |
| Three-particle upper bound with explicit additive error | [B26.Fock.three_finite and B26.Fock.threeGap_lt](B26/ThreeReal.lean) |
| All cuts up to size six in a fixed dimension reduce to cut five across particle counts | [B26.Fock.through_six_iff_five](B26/FiveToThree.lean) |
| Ten fermions in any even dimension reduce to the middle cut | [B26.Fock.ten_particles_iff](B26/ParticleRange.lean) |
| Implication from the parametric average to every ten-particle cut and attainment | [B26.Fock.sharp_ten_of_five](B26/FiveFamily.lean) |
| Implication from the two parametric averages to all cuts through twelve particles | [B26.Fock.twelve_of_five](B26/FiveFamily.lean) |
| Reduction to odd cuts of size at least five on the shorter side through 26 particles | [B26.Fock.through_twenty_six_iff](B26/ParticleFamilies.lean) |
| Reductions for fourteen and sixteen orbitals | [B26.Fock.fourteen_iff and B26.Fock.sixteen_iff](B26/ParticleRange.lean) |
| Degree bound for orbital polynomials and conditional proof through eighteen orbitals | [B26.Color.orbit_degree and B26.Color.through_eighteen_of_averages](B26/OrbitalDegree.lean) |
| All cases through fourteen orbitals, with equality witnesses | [B26.Color.sharp_through_fourteen](B26/Fourteen.lean) |
| All cases through twelve orbitals | [B26.Color.all_through_twelve](B26/ThreeWorst.lean) |
| All cases through ten orbitals and the reduction in twelve | [B26.Fock.all_through_ten and B26.Fock.twelve_iff](B26/Dimensions.lean) |

## Six particles

[The proof](SIX.md) starts at a maximum of the exterior product of two unit three-forms. There the Pauli principle bounds the sum of their one-particle matrices by the identity. Place the two forms in the two components of an auxiliary qubit. Use three different orbital bases on the three tensor factors of the antisymmetric tensor. Each marginal bounds the sum of squares of one Pauli component. The three components together give exactly the inequality needed to control the product.

The sharp eigenvalue at this cut is $2-4/(d-2)$ for even $d\ge6$. The [general formula in Reuvers, Appendix D.6](https://arxiv.org/pdf/2612.22877v1#page=40) gives this expression at $K=3$ and $N=6$.

| Orbitals $d$ | Eigenvalue | Probability |
|---:|---:|---:|
| 6 | $1$ | $`5\%`$ |
| 8 | $4/3$ | $`6\tfrac23\%`$ |
| 10 | $3/2$ | $`7.5\%`$ |
| 12 | $8/5$ | $`8\%`$ |
| 14 | $5/3$ | $`8\tfrac13\%`$ |
| 16 | $12/7$ | $`8\tfrac47\%`$ |

[B26.Fock.sharp_six](B26/Six.lean) uses the same determinant coordinates on both sides of the extremal statement. [B26.Fock.six_twelve](B26/Six.lean) specializes the upper bound to $8/5$. [B26.Fock.all_six](B26/Six.lean) covers every integer $0\le K\le6$. The theorem on mixtures applies directly to each of these bounds.

The source files follow the proof in these stages.

| Step | Lean file |
|---|---|
| Graded product rule, existence of a maximum, first variations and the occupation constraint | [Maximum](B26/Maximum.lean) |
| Changes of basis, ordered tensor coefficients and the alternating expansion | [ThreeForm](B26/ThreeForm.lean) |
| Diagonal pair occupations | [Three](B26/Three.lean) |
| Bloch-vector estimate, three marginals and combination of the bounds | [Joint](B26/Joint.lean) |
| Existence of diagonalizing bases | [Spectrum](B26/Spectrum.lean) |
| Explicit attaining pair in unrestricted coordinates | [Locked](B26/Locked.lean) |
| Upper bound and exact attainment using the same reduced quadratic form | [Six](B26/Six.lean) |

The written proof also discusses when equality forces a paired state. This classification is outside the Lean statements.

## Paired inputs in Lean

Fix a basis of $2m$ orbitals grouped into $m$ ordered pairs. The input is an arbitrary superposition of the determinants that occupy both orbitals or neither orbital of each pair. It can also be a statistical mixture supported in this subspace. All components have $N=2n$ particles. The test vector can be any $K$-particle vector, including those with singly occupied sites.

For $0\le K\le 2n$, write $K=2k+r$ with $`r\in\{0,1\}`$. The bound, with the trace of the $K$-body matrix equal to $\binom{2n}{K}$, is

```math
\frac{\binom{n-r}{k}\binom{m-n+k}{k}}{\binom{m-r}{k}}.
```

The Lean statements use the quadratic form in occupation coordinates. For a Hermitian matrix, bounding its quadratic form on all vectors gives the largest-eigenvalue bound. No choice of eigenvector or numerical diagonalization enters the proof.

| Result | Lean declaration |
|---|---|
| Three complementary groups of pair sites | [B26.mean_bound](B26/PairBound.lean) |
| Exact factorial constant | [B26.pair_bound](B26/Constant.lean) |
| A sector with any number of split pairs | [B26.block_bound](B26/Sectors.lean) |
| Arbitrary complex test vectors on both sides of the cut | [B26.paired_yang](B26/Paired.lean) |
| Quadratic form of the reduced matrix | [B26.paired_reduced](B26/Reduced.lean) |
| Exact attainment and mixtures | [B26.reduced_attained and B26.mixed_paired_reduced](B26/PairedMixed.lean) |
| A separate conditional estimate for six particles | [B26.Three.gap_bound](B26/Three.lean) |

## Why the sectors are independent

A determinant in the input is specified by its set of empty sites. Write $z(H)$ for its complex coefficient. In the cut matrix, each row chooses $K$ of the occupied orbitals. The column contains the others. A nonzero entry requires the following data.

- $D$ consists of the sites where the two sides each take one orbital. The subset $E$ specifies where the row takes the first orbital.
- $S$ and $T$ are the sites taken in full by the row and column, respectively. They are disjoint subsets of $V=U\setminus D$, where $U$ is the set of all sites.
- The empty sites are $H=V\setminus(S\cup T)$.

Relabel the columns by the opposite singleton choices. The two sides now carry the same labels $D,E$. In the Slater basis with the two orbitals at each site adjacent, moving all row orbitals to the left gives sign

```math
(-1)^{\binom{|D|}{2}+|D|-|E|}.
```

Crossing a whole pair contributes even parity. Two split sites give one crossing, and taking the second orbital contributes one more at that site. The sign is constant within a block, so it cancels in the reduced quadratic form. Each occupied determinant gives exactly $\binom{2n}{K}$ entries. The sum of the squared absolute values of all entries is the trace in the convention above.

Let $s=|D|$, $a=(K-s)/2$, $b=(2n-K-s)/2$ and $c=m-n$. If these sizes are invalid the block vanishes. Otherwise $|V|=a+b+c$. On that block the squared trilinear norm is bounded by

```math
Y(a,b,c)=\frac{(a+b)!(a+c)!(b+c)!}{a!b!c!(a+b+c)!}.
```

The proof takes absolute values and averages over partitions of $V$ into parts of sizes $a,b,c$. Exposing one site puts it in one of the parts with probabilities proportional to their sizes. The [one-site inequality](B26/Scalar.lean) follows by writing the difference as a sum of squares. Induction yields the product of the three root-mean-square coefficients. Converting to the ordinary Euclidean norms gives $Y$.

Increasing $a$ by one multiplies $Y$ by $1+bc/((a+1)(a+b+c+1))$. Symmetry gives the analogous fact for $b$. The largest bound occurs at the smallest possible $s$, which is $r$. Cauchy–Schwarz sums the blocks without paying for their number.

For equality at even $K$, take all determinants with $n$ full pairs with equal coefficients. For odd $K$, keep one specified pair filled and distribute the other $n-1$ pairs uniformly over the other sites. The witnessing cut splits exactly that specified pair. The formal proof keeps the vectors unnormalized and proves positivity of their squared norms.

This restricted result has precedent. [Reuvers, Section II.5 and reference 97](https://arxiv.org/abs/2612.22877v1) credits Visconti with the hard-core boson result for even cuts. This project makes no priority claim.

## What remains

An unrestricted input can coherently combine different patterns of singly occupied sites. The cut matrix then couples the sectors used above. Applying the triangle inequality to a decomposition of the input loses the sharp constant. A proof for mixtures does not control those cross terms.

[The parity reduction](PARITY.md) shows that it suffices to prove the upper bounds for odd $K$. The [comparison at cut five](B26/FiveToThree.lean) gives a more specific goal. For a fixed even dimension, upper bounds at $K=5$ for every admissible even $N$ would also settle all $K\le6$ in that dimension. Larger odd cuts can still require further work.

[The three-versus-three notes](THREE.md) describe a separate approach that does not assume paired input. The [joint measurement proof](SIX.md) uses the occupation constraint at a maximum to obtain the sharp bound for six particles. The [earlier finite-dimensional estimates](ESTIMATES.md) are included with exact rational certificates.

## Reproduce

Run the following commands from this directory with Lean 4.33.0 and the pinned Mathlib dependency. On a fresh checkout use `lake exe cache get` to fetch Mathlib build artifacts.

```sh
./verify.sh
python3 scripts/check.py
python3 scripts/parity.py
python3 scripts/six.py
python3 -S scripts/contrast.py
python3 -S scripts/eight.py
python3 -S scripts/holes.py
python3 -S scripts/verify_color.py
python3 -B -S scripts/check_obstruction.py
python3 -B -S scripts/check_five.py
python3 -B -S scripts/check_three.py
```

The first command builds the proof, checks the axiom reports against the three standard axioms and replays every project module with Lean's kernel checker. The second uses integer and rational arithmetic to construct sorted Slater matrices directly. It checks the trace and the indicated eigenvalue, and compares the signed entries with the sector formula for all cuts through six sites. The third checks the coefficient ratios and contraction identities from the parity argument. The fourth and fifth check the earlier rational estimates for six particles. The sixth checks the two eight-particle examples and the rational estimates in that argument. The seventh checks complex Hodge signs, the three-axis purity identity, the four-form contraction and the one-orbital decomposition on independent determinant examples. The eighth checks the three-copy certificates with exact rational arithmetic. The ninth checks the two obstructions to the polynomial criterion. The tenth verifies the parametric certificates in all even dimensions. The last checks the scalar inequalities from the written three-particle argument by integer polynomial expansion and rational endpoint evaluation.

The exploratory scripts and the regression test for the joint measurement need NumPy.

```sh
python3 scripts/search.py
python3 scripts/three.py
python3 scripts/odd.py
python3 scripts/transition.py
python3 scripts/joint.py
```

These finite searches can miss a violation. A small residual in floating point cannot certify a universal bound.

## AI use

Brett Kuprel directed the project. The arguments, software, Lean proofs and notes were produced with AI coding assistants. The project files do not record which assistant wrote which part. Anthropic Claude reran the checks in December 2026, reread the [three-particle proof](THREE_SHARP.md) and clarified its text.
