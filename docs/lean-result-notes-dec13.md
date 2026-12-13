# Lean result notes — 13 December 2026

Details relocated from the [authoritative Lean status report](lean-status.md) to keep its GitHub preview available. Statements, checked scopes, and verification receipts are unchanged.

## Checkpoint 1

**Bressoud–Goulden’s unimodality conjecture**

Complete for the disproof of the conjecture as stated, which asserts unimodality for both statistics. `BressoudGoulden.main` proves `¬ BressoudGoulden.Conjecture` from the explicit tournament on five vertices, with the cardinality 1680 and the three coefficients 234, 232, 234 evaluated by the kernel on a duplicate-free enumeration of the words. `BressoudGoulden.family_not_unimodal`, `family_coeff_diff` and `family_coeff_symm` prove Proposition 4 symbolically for every $`m\ge4`$. The four-module closure passed strict compilation, the all-owned axiom audit and stock-kernel replay. Unimodality for the major index alone is neither proved nor refuted. [Lean scope](../results/bressoud-goulden-unimodality/README.md#lean-verification) · [Receipt](../results/bressoud-goulden-unimodality/verification/receipt.json).

The [major-index supplement](../docs/research-results/bressoud-goulden-major-index/README.md) has two partial theorems with no Lean verification. The effective criterion is a written proof and the one-vertex proof uses an exact finite certificate. Neither has independent review.

## Checkpoint 2

**Fu–Tang–Han–Zeng’s gamma-positivity conjecture for 123-avoiding derangements**

Complete for Conjecture 5.11 of Fu–Tang–Han–Zeng in its equivalent form: for every $`n`$, the excedance polynomial of 123-avoiding derangements has natural-number $`\gamma`$-coefficients, and the central one is positive for even $`n\ge2`$. `FtzGamma.main` proves `FtzGamma.Conjecture`. The nine-module closure passed strict compilation, the all-owned axiom audit and stock-kernel replay. The written lower bound $`\gamma_{2m,m}\ge C_m^2`$ is not formalized. [Lean scope](../results/fu-tang-han-zeng-gamma/README.md#lean-verification) · [Receipt](../results/fu-tang-han-zeng-gamma/verification/receipt.json).

## Checkpoint 3

**Erdős’s triangle-free bipartization conjecture (three-colour, domination, independent set and Vega partial theorems)**

No Lean formalization. The [three-colour theorem](../results/erdos-23-vega/THREE-COLOURS.md) uses an exact computer-assisted proof. Its [domination extension](../results/erdos-23-vega/DOMINATION-THREE.md) uses that theorem and three link inequalities. The [half-weight case](../results/erdos-23-vega/LARGE-INDEPENDENT-SET.md) and the [independence cap](../results/erdos-23-vega/INDEPENDENCE.md) have exact five-draw certificates. These additions have author checks only. The [Vega proof](../results/erdos-23-vega/PROOF.md) has [independent AI review](../results/erdos-23-vega/REVIEW.md).

## Checkpoint 4

**Erdős’s triangle threshold at six colors**

The [six-color theorem and sharp deletion bound](../results/erdos-1011/) have written proofs with finite computations. No Lean formalization is included. See the [replay instructions](../results/erdos-1011/CONSTANT.md#6-replay) for the Python and C++ checks. The [seven-color coefficient](../results/erdos-1011/SEVEN.md) uses 80 checked colorings and a published graph census. C++ verifiers check the [87-vertex construction](../results/erdos-1011/small_lift.cpp) and the [order-23 bounds](../results/erdos-1011/deletions.cpp) with 88 further certificates. The additional [support](../results/erdos-1011/SUPPORT.md) and [vertex-cover](../results/erdos-1011/COVERS.md) arguments are written proofs.

## Checkpoint 5

**Cioba–Savvas shutout number conjecture**

Complete for the global degree inequalities underlying Conjectures 3.2 and 3.3 of Cioba–Savvas (2015). The Lean infima are extended natural numbers. The natural-number corollary assumes a nonempty set of winning host degrees. The source paper supplies finiteness and the local-to-global identification. Lean proves for arbitrary finite simple graphs that Breaker prevents an immediate $s$-shutout whenever $s \ge 2$, $D = \Delta(G) \ge 1$, and $2^{1-s} \le D^D / (D+1)^{D+1}$, and via Bernoulli's inequality deduces $\sigma(s) \ge \tau(s) > 2^{s-3}$ for every $s \ge 3$ and $\sigma(s) \ge 2^s / 8$ for every $s \ge 1$. The four-module closure passed strict compilation, the complete 288-declaration all-owned axiom audit (241 theorems, 54 private declarations), and stock-kernel replay. [Lean scope and receipt](../results/cioba-savvas-shutout-number/FORMALIZATION.md).

## Checkpoint 6

**Gaussian cold spots of type-A root lattices**

The [all-rank proof](research-results/root-a-high-rank-cold-spots/CONTOUR.md) and its [complementary parameter range](research-results/root-a-high-rank-cold-spots/UNIVERSAL.md) are written arguments with rational checks and no independent review or Lean formalization. The earlier high-rank theorem, both dimension-independent endpoint intervals, the all-rank ordering of scalar levels, the one-outlier classification and the positive Hessian and paired-displacement estimates have internally reviewed written proofs and exact finite comparisons. These results have no Lean formalization. [All central levels](research-results/root-a-high-rank-cold-spots/ALL-CENTRAL.md) · [One-outlier theorem](research-results/root-a-high-rank-cold-spots/ONE-OUTLIER.md) · [Scope and checks](research-results/root-a-high-rank-cold-spots/README.md)

## Checkpoint 7

**Leech lattice cold-spot limit**

**Lean status:** none. The written proof establishes the limiting deep-hole type. A Python verifier checks the coefficient comparison over all 23 types. [Proof and verification scope](research-results/leech-cold-spots-asymptotics/README.md)

The mixed-hole stability criterion and the local $`A_{24}`$ expansion have written proofs and no Lean formalization. Rational enumeration verifies the two Leech coefficients. [Supplement and checks](research-results/leech-cold-spots-asymptotics/MIXED-HOLES-REVIEW.md)

## Checkpoint 8

**Written results from the November 26 group**

The original group includes written results on finite designs, independence ratios, convex subsets, blocking sets, odd cycles, hypergraph colorings, Steiner sails, projective rigidity and normed spaces. See the [partial-results catalogue](../CONTENTS.md#partial-results-on-open-problems) for the remaining cases and the [verification record](verification.md#written-results-from-the-november-26-group) for finite checks. The [independence-ratio problem](../results/erdos-hajnal-szemeredi-independence/) now has a written relative independence proof. The [45-color construction](../results/multicolor-steiner-sail/mixed-fields.md) and the [five-vertex theorem](../results/gyarfas-nearly-bipartite/) also have written proofs without Lean verification. The [45-color sail constructions and matching bounds](../results/multicolor-steiner-sail/) have written proofs and four finite cross-checks with no Lean formalization.

The [Erdős–Purdy supplement](../results/erdos-block-size-multiplicity/polynomial-layers.md) on polynomial families, including the [dense-set extension](../results/erdos-block-size-multiplicity/quadratic-subsets.md), also has a written proof and no formalization.

## Checkpoint 9

**Wang–Yang's Fuss–Narayana conjecture**

Complete for all six matrices of Conjecture 4.1 at every integer parameter `m ≥ 2` and every finite minor on arbitrary strictly increasing row and column selections. Lean proves total nonnegativity for `[B(n, k)]`, `[A(n, k)]`, `[B(n, n - k)]`, and `[A(n, n - k)]`, and strict total positivity for `[B(n + k, k)]` and `[A(n + k, k)]`, proving Krattenthaler's product determinant (Lemma 3), Cauchy–Binet, the column STP criterion, the triangular flag-minor test, and Galvin–Pacurar Theorem 1.2 from scratch. The five-module closure passed strict compilation, the complete 322-declaration all-owned axiom audit (270 theorems, 79 private declarations), and stock-kernel replay. [Lean scope and receipt](../results/wang-yang-fuss-narayana/FORMALIZATION.md).

## Checkpoint 10

**Circular-index certificates within the package memory limit**

The finite circular-index certificates for degrees 49, 50, 51, 53, 55 and 59 now verify their vertex tables in groups of sixteen. All six modules passed the normal Lake build under the configured 4.5 GB limit. The joint finite, stored-graph and all-degree proof suites also passed strict compilation, full axiom audit and stock-kernel replay twice. [Finite certificates](../results/circular-index-complete-minus-edges/FORMALIZATION.md) · [Stored insertions](../results/circular-index-upper-half-circulants/FORMALIZATION.md) · [All degrees](../results/circular-index-upper-half-remaining-deltas/FORMALIZATION.md).

## Checkpoint 11

**Burstein’s A218225 enumeration conjecture**

Complete for the two outstanding avoidance classes `X = Av(2134, 42153, 24153)` and `Y = Av(2143, 42135, 24135)`. Lean proves literal equinumerosity `countX n = countY n` for every `n : ℕ` (including `n = 0`) and proves that their common nonempty generating series `P ∈ PowerSeries ℤ` is the unique zero-constant-term solution to `P = (1 + P)(x + (1 - x)P^2)`. The six-module closure passed strict compilation, the complete 815-declaration owned axiom audit, and stock-kernel replay. [Lean scope and receipt](../results/burstein-a218225-enumeration/FORMALIZATION.md).

## Checkpoint 12

**Revised Tan–Zhou conjecture**

The [Lean formalization](../results/revised-tan-zhou-luroth/FORMALIZATION.md) proves the exact Hausdorff dimension for every positive nonincreasing approximation function bounded by one. The proof checks the literal unreduced denominators, the cylinder upper bound, and the lower bound by a Hölder decoding of nested target intervals. The eleven-module closure passed strict compilation, the complete owned-declaration axiom audit, and stock-kernel replay. See the [local receipt](../results/revised-tan-zhou-luroth/verification/receipt.json).

## Checkpoint 13

**Braun–Bruegge’s minimum facet conjecture**

Lean proves both global minimum clauses of Conjecture 2 for the actual facets of the symmetric edge polytope. It establishes the exact even and odd formulas and the equality criterion up to graph isomorphism. The scoped gate passed for 19 modules, all 433 owned declarations and 30 required endpoints, followed by pinned kernel replay. The matching-number refinement remains a written supplement. [Lean scope](../results/braun-bruegge-minimum-facets/FORMALIZATION.md) · [Verification receipt](verification/lean-braun-bruegge-complete-20261124/receipt.json)

## Checkpoint 14

**Feldheim–Feldheim’s weighted tail conjecture**

Complete for original Conjecture 1, with every positive weight below one, arbitrary distinct laws and atoms. The terminal theorem uses literal noncompact almost-sure support and an actual infinite limsup. Twenty fresh strict modules, the complete audit of 179 declarations and all thirty required endpoints, and exact stock-kernel replay passed. The higher-dimensional norm and finite-threshold supplements remain unformalized. [Scope](../results/feldheim-weighted-tail/FORMALIZATION.md) · [Independent review](../results/feldheim-weighted-tail/LEAN_REVIEW.md) · [Receipt](../results/feldheim-weighted-tail/verification/receipt.json).

## Checkpoint 15

**Hajdu–Sárközy’s shifted-product total primitivity conjecture**

The [complete Lean formalization](../results/hajdu-sarkozy-shifted-products/FORMALIZATION.md) proves the original conjecture for every exponent pair at least two and every finite modification. It also proves every nonzero-shift two-variable symmetric-difference perturbation at the inverse minimum-exponent scale, and the full summable-family theorem with actual real-threshold counts and a positive retained-count limsup. Coefficient representations may overlap, and the candidate factor sets may be infinite.

The twenty-four-module closure, comprising thirteen new modules and eleven unchanged dependencies, passed strict builds, the complete all-owned/private axiom audit, and exact stock-kernel replay. All fifty-three required endpoints are checked, and only the three standard axioms occur. The [independent review](../results/hajdu-sarkozy-shifted-products/LEAN_REVIEW.md), [proof receipt](../results/hajdu-sarkozy-shifted-products/verification/receipt.json), and [publication binding](../results/hajdu-sarkozy-shifted-products/verification/publication-binding.json) distinguish the proof gate from metadata-only registration checks. The optional extension to more than two variables is not separately formalized. Existing credits, priority uncertainty, and catalogue rank are retained; reused dependencies and corollaries are not additional results.

## Checkpoint 16

**Fractional powers of geometric sums and sharp coefficient-segment bounds**

The original Conjecture 1.2 is complete, with every positive geometric-polynomial length and every section degree proved. The literal Taylor coefficients use iterated complex derivatives. Actual beta measures, their transport identity, the finite-section integral identity, and every closed-disk boundary point are included. Twenty-one fresh strict modules, the complete all-owned/private axiom audit, and exact stock-kernel replay passed; only the three standard logical axioms occur. [Scope](../docs/kovalev-fractional-taylor-sections/FORMALIZATION.md) · [Statement review](../docs/kovalev-fractional-taylor-sections/LEAN_REVIEW.md) · [Receipt](verification/lean-kovalev-zero-free-complete-20261124-162051/receipt.json).

The recorded fractional-exponent and sharp-segment supplements remain unformalized. One original conjecture is counted; individual lengths and degrees are not separate results. The repository-wide cache/hosted/deployment follow-up is [issue #563](https://github.com/1337isnot1337/solved-conjectures/issues/563).

## Checkpoint 17

**Gravgaard–Lee’s mixed upper/lower Lüroth conjecture**

Complete for original Conjecture 2.6 and the stronger exact interval equality, for every k≥2. Lean constructs actual infinite expansions, proves the finite zero-tail repair, and includes the threshold-two boundary. The [scope report](../results/gravgaard-lee-upper-lower-luroth/FORMALIZATION.md) and [independent review](../results/gravgaard-lee-upper-lower-luroth/LEAN_REVIEW.md) record the correspondence. The [complete receipt](verification/lean-gravgaard-lee-upper-lower-complete-20261124-162051/receipt.json) covers 12 strict source builds, 664 declarations, 475 theorems, 173 private declarations, 29 required endpoints, and exact stock replay. Only the three allowed standard axioms occur. Aggregate verification and public deployment remain separate in [#563](https://github.com/1337isnot1337/solved-conjectures/issues/563). The two reused previously completed Lüroth modules are not recounted. The mixed bounded-digit dependency retains its original proof already published through [PR #547](https://github.com/1337isnot1337/solved-conjectures/pull/547).

## Checkpoint 18

**Coulangeon–Lazzarini’s two-shell conjecture**

[Lean refutes Conjecture 21 in dimension ten](../lean/Conjectures/CoulangeonLazzariniRealLattice.lean).
It verifies the full-rank discrete lattice in real space, identifies its first two
positive squared norms as 4 and 8, and checks the two spherical moment
identities and the failure at squared norm 9. The [integer-coordinate proof](../lean/Conjectures/CoulangeonLazzariniShells.lean)
also verifies the arbitrary-delay parity-lattice family.
The orthogonally indecomposable family and height results remain open in Lean.

## Checkpoint 19

**Hajdu–Sárközy’s shifted-power perturbation conjecture**

The [complete Lean formalization](../results/hajdu-sarkozy-shifted-power-perturbations/FORMALIZATION.md) proves the original conjecture for every exponent at least two and the stronger nonzero-shift symmetric-difference theorem. The actual real-threshold error is little-o of the root scale; arbitrary nontrivial positive-integer product decompositions are excluded after every finite modification. The original root-zero convention is included.

The eleven-module closure passed strict compilation, the all-owned/private transitive axiom audit, and exact stock-kernel replay. The audit covers 185 declarations, 157 theorems, and twenty required endpoints, allowing only `propext`, `Classical.choice`, and `Quot.sound`. The [independent review](../results/hajdu-sarkozy-shifted-power-perturbations/LEAN_REVIEW.md) checks the exact source statement, the full argument and the frozen verification evidence. The [portable receipt](../results/hajdu-sarkozy-shifted-power-perturbations/verification/receipt.json) is distinct from the retained lane and interrupted-run records. The optional weaker-hypothesis retained-limsup supplement remains unformalized. Existing proposer/proof-author credits and bounded priority uncertainty are retained; this is one existing conjecture entry.

## Checkpoint 20

**Simultaneous Ulam decompositions in higher uniformity (partial result)**

Not formalized. The [written proofs](../results/ulam-multiple-decompositions/) include the [one-fewer-input case](../results/ulam-multiple-decompositions/one-less.md) and use the [dense unavoidable hypergraph theorem](https://github.com/1337isnot1337/solved-conjectures/issues/1731) with [supplemental finite checks](../results/ulam-multiple-decompositions/sources.md). The [growing-gap theorem](../results/ulam-multiple-decompositions/band.md) and its [extension](../results/ulam-multiple-decompositions/half.md) have analytic proofs. The [two-fewer-input case](../results/ulam-multiple-decompositions/two.md) includes computer-assisted ordering lemmas for [five-sets](../results/ulam-multiple-decompositions/five.md) and [six-sets](../results/ulam-multiple-decompositions/six.md).
