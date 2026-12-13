# Lean verification status

## Bressoud–Goulden’s unimodality conjecture

Complete for the disproof of the conjecture as stated, which asserts unimodality for both statistics. `BressoudGoulden.main` proves `¬ BressoudGoulden.Conjecture` from the explicit tournament on five vertices, with the cardinality 1680 and the three coefficients 234, 232, 234 evaluated by the kernel on a duplicate-free enumeration of the words. `BressoudGoulden.family_not_unimodal`, `family_coeff_diff` and `family_coeff_symm` prove Proposition 4 symbolically for every $`m\ge4`$. The four-module closure passed strict compilation, the all-owned axiom audit and stock-kernel replay. Unimodality for the major index alone is neither proved nor refuted. [Lean scope](../results/bressoud-goulden-unimodality/README.md#lean-verification) · [Receipt](../results/bressoud-goulden-unimodality/verification/receipt.json).

The [major-index supplement](../docs/research-results/bressoud-goulden-major-index/README.md) has two partial theorems with no Lean verification. The effective criterion is a written proof and the one-vertex proof uses an exact finite certificate. Neither has independent review.

## Fu–Tang–Han–Zeng’s gamma-positivity conjecture for 123-avoiding derangements

Complete for Conjecture 5.11 of Fu–Tang–Han–Zeng in its equivalent form: for every $`n`$, the excedance polynomial of 123-avoiding derangements has natural-number $`\gamma`$-coefficients, and the central one is positive for even $`n\ge2`$. `FtzGamma.main` proves `FtzGamma.Conjecture`. The nine-module closure passed strict compilation, the all-owned axiom audit and stock-kernel replay. The written lower bound $`\gamma_{2m,m}\ge C_m^2`$ is not formalized. [Lean scope](../results/fu-tang-han-zeng-gamma/README.md#lean-verification) · [Receipt](../results/fu-tang-han-zeng-gamma/verification/receipt.json).

## Erdős–Selfridge least-common-multiple exceptions

The exact exception list has an independently reviewed written proof and exact integer certificates. The classification has no Lean formalization. Ethan Yang’s separate Lean theorem covers all sufficiently large indices. [Proof and verification scope](../results/erdos-1095-uniform-lcm/)

## Shapiro’s separated generators

The [uniform bound and signed construction](../results/erdos-951-shapiro/) have written partial proofs and arithmetic checks. Neither has Lean verification.

## Erdős–Hajnal local triangles and global cliques (partial theorem)

[Erdős 813](../results/erdos-813-local-triangle/) has a written partial proof with finite checks and no Lean verification.

## Blázsik–Lemons one-intersection conjecture

The [rank theorem, matroid case, strong coloring extension and minimum-order bound](../results/blazsik-lemons-one-intersection/) have written proofs with finite checks. Neither these partial results nor the earlier transversal theorem have Lean verification. [Scope and checks](../results/blazsik-lemons-one-intersection/AUDIT.md) The [reconfiguration theorem](../results/blazsik-lemons-one-intersection/reconfiguration.md) is a written proof with finite checks and no formalization.

## Erdős’s triangle-free bipartization conjecture (three-colour, domination, independent set and Vega partial theorems)

No Lean formalization. The [three-colour theorem](../results/erdos-23-vega/THREE-COLOURS.md) uses an exact computer-assisted proof. Its [domination extension](../results/erdos-23-vega/DOMINATION-THREE.md) uses that theorem and three link inequalities. The [half-weight case](../results/erdos-23-vega/LARGE-INDEPENDENT-SET.md) and the [independence cap](../results/erdos-23-vega/INDEPENDENCE.md) have exact five-draw certificates. These additions have author checks only. The [Vega proof](../results/erdos-23-vega/PROOF.md) has [independent AI review](../results/erdos-23-vega/REVIEW.md).

## Erdős’s triangle threshold at six colors

The [six-color theorem and sharp deletion bound](../results/erdos-1011/) have written proofs with finite computations. No Lean formalization is included. See the [replay instructions](../results/erdos-1011/CONSTANT.md#6-replay) for the Python and C++ checks. The [seven-color coefficient](../results/erdos-1011/SEVEN.md) uses 80 checked colorings and a published graph census. C++ verifiers check the [87-vertex construction](../results/erdos-1011/small_lift.cpp) and the [order-23 bounds](../results/erdos-1011/deletions.cpp) with 88 further certificates. The additional [support](../results/erdos-1011/SUPPORT.md) and [vertex-cover](../results/erdos-1011/COVERS.md) arguments are written proofs.

## Tree chromatic Ramsey numbers (partial)

[Written proof](../results/gyarfas-tree-ramsey/PROOF.md) of a bound linear in the number of edge colors and polynomial in the tree size. A [second proof](../results/gyarfas-tree-ramsey/HEIGHT.md) gives linear dependence on both parameters at bounded edge depth and bounded numbers of shared vertices per edge. [Finite checks and author audit](../results/gyarfas-tree-ramsey/AUDIT.md). No independent review or Lean formalization.

## Erdős–Szekeres on the least binomial gcd

The [exceptional-set, digit and divisor theorems](../results/erdos-700-binomial-gcd/) are written partial results with a [proof audit](../results/erdos-700-binomial-gcd/audit.md). There is no Lean formalization.

## Mubayi’s non-jump interval question

Written partial theorem with exact arithmetic checks. No Lean formalization, independent review or external refereeing. [Statement and proof](../results/mubayi-initial-interval/)

## Heinig’s Andrásfai bipartification conjecture

The result has a written proof. No Lean formalization is registered. [Proof and review record](../results/heinig-andrasfai-bipartification/).

The transfinite stable-core reduction for Komjáth’s property B problem has an independently reviewed written proof and finite checks of its recoloring argument. It has no Lean formalization. [Proof](../results/komjath-property-b/LOW-CODEGREE-PEELING.md) · [Review](../results/komjath-property-b/PEELING-REVIEW.md)

## Erdős’s arbitrary-cardinal bipartization conjecture

The full arbitrary-cardinal construction has a written proof and
finite checks of the shift orientation and the all-orders arguments.
No formalization is registered.
[Proof, review and checks](../results/erdos-arbitrary-cardinal-bipartization/).


## Tree reconstruction after long subdivisions

[Read checkpoint](lean-checkpoints-2.md#tree-reconstruction-after-long-subdivisions).

## Cioba–Savvas shutout number conjecture

Complete for the global degree inequalities underlying Conjectures 3.2 and 3.3 of Cioba–Savvas (2015). The Lean infima are extended natural numbers. The natural-number corollary assumes a nonempty set of winning host degrees. The source paper supplies finiteness and the local-to-global identification. Lean proves for arbitrary finite simple graphs that Breaker prevents an immediate $s$-shutout whenever $s \ge 2$, $D = \Delta(G) \ge 1$, and $2^{1-s} \le D^D / (D+1)^{D+1}$, and via Bernoulli's inequality deduces $\sigma(s) \ge \tau(s) > 2^{s-3}$ for every $s \ge 3$ and $\sigma(s) \ge 2^s / 8$ for every $s \ge 1$. The four-module closure passed strict compilation, the complete 288-declaration all-owned axiom audit (241 theorems, 54 private declarations), and stock-kernel replay. [Lean scope and receipt](../results/cioba-savvas-shutout-number/FORMALIZATION.md).

## Universal Gaussian cold spots of dual type A

The all-rank theorem, its equality cases and its positive Hessian have a reviewed written proof. No Lean formalization is registered. [Statement and verification scope](research-results/dual-a-universal-cold-spots/README.md)

## Gaussian cold spots of type-A root lattices

The [all-rank proof](research-results/root-a-high-rank-cold-spots/CONTOUR.md) and its [complementary parameter range](research-results/root-a-high-rank-cold-spots/UNIVERSAL.md) are written arguments with rational checks and no independent review or Lean formalization. The earlier high-rank theorem, both dimension-independent endpoint intervals, the all-rank ordering of scalar levels, the one-outlier classification and the positive Hessian and paired-displacement estimates have internally reviewed written proofs and exact finite comparisons. These results have no Lean formalization. [All central levels](research-results/root-a-high-rank-cold-spots/ALL-CENTRAL.md) · [One-outlier theorem](research-results/root-a-high-rank-cold-spots/ONE-OUTLIER.md) · [Scope and checks](research-results/root-a-high-rank-cold-spots/README.md)

## Leech lattice cold-spot limit

**Lean status:** none. The written proof establishes the limiting deep-hole type. A Python verifier checks the coefficient comparison over all 23 types. [Proof and verification scope](research-results/leech-cold-spots-asymptotics/README.md)

The mixed-hole stability criterion and the local $`A_{24}`$ expansion have written proofs and no Lean formalization. Rational enumeration verifies the two Leech coefficients. [Supplement and checks](research-results/leech-cold-spots-asymptotics/MIXED-HOLES-REVIEW.md)

## Erdős’s edge-distance problem

The [limit formula and general upper bounds](../results/erdos-934-line-diameter/) have written proofs with supplementary checks. The [diameter-three classification](../results/erdos-934-line-diameter/REGULAR-THREE.md) and [higher-diameter bound](../results/erdos-934-line-diameter/POWER.md) for distance-regular graphs use exact computations. These partial results have no Lean formalization.

## Pattern packing and four-cycle partial results

[Packing cutoff](../results/blitvic-kammoun-steingrimsson-packing-cutoff/), [four-cycle rigidity](../results/erdos-85-four-cycle-threshold/), [Eulerian square](research-results/wang-yang-eulerian-square/) and [cube dissection](research-results/erdos-769-cube-dissection/) have written proofs and checks only, without Lean.

## Transversals of maximum independent sets

The [partial results](../results/bollobas-erdos-tuza-maximum-sets/) have written proofs and finite checks for the [construction](../results/bollobas-erdos-tuza-maximum-sets/network-review.md) and [degree threshold](../results/bollobas-erdos-tuza-maximum-sets/regular-review.md). There is no Lean formalization or independent review.

## Book domination roots and monophonic circulants

Both [all-orders classifications](research-results/README.md#all-orders-graph-classifications) have written proofs and executable checks. Neither manuscript has a registered formalization.

## Erdős–Sauer decomposition conjecture

[Bounded multiplicity](research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) has a written partial proof with finite checks and no Lean verification.

## Written results from the November 26 group

The original group includes written results on finite designs, independence ratios, convex subsets, blocking sets, odd cycles, hypergraph colorings, Steiner sails, projective rigidity and normed spaces. See the [partial-results catalogue](../CONTENTS.md#partial-results-on-open-problems) for the remaining cases and the [verification record](verification.md#written-results-from-the-november-26-group) for finite checks. The [independence-ratio problem](../results/erdos-hajnal-szemeredi-independence/) now has a written relative independence proof. The [45-color construction](../results/multicolor-steiner-sail/mixed-fields.md) and the [five-vertex theorem](../results/gyarfas-nearly-bipartite/) also have written proofs without Lean verification. The [45-color sail constructions and matching bounds](../results/multicolor-steiner-sail/) have written proofs and four finite cross-checks with no Lean formalization. The [Erdős–Hammer lower bound](../results/erdos-hammer-838/LOWER.md) and the [cluster theorem](../results/erdos-hammer-838/CLUSTERS.md) also have written proofs and finite checks only.

The [Erdős–Purdy supplement](../results/erdos-block-size-multiplicity/polynomial-layers.md) on polynomial families, including the [dense-set extension](../results/erdos-block-size-multiplicity/quadratic-subsets.md), also has a written proof and no formalization.

## Wang–Yang's Fuss–Narayana conjecture

Complete for all six matrices of Conjecture 4.1 at every integer parameter `m ≥ 2` and every finite minor on arbitrary strictly increasing row and column selections. Lean proves total nonnegativity for `[B(n, k)]`, `[A(n, k)]`, `[B(n, n - k)]`, and `[A(n, n - k)]`, and strict total positivity for `[B(n + k, k)]` and `[A(n + k, k)]`, proving Krattenthaler's product determinant (Lemma 3), Cauchy–Binet, the column STP criterion, the triangular flag-minor test, and Galvin–Pacurar Theorem 1.2 from scratch. The five-module closure passed strict compilation, the complete 322-declaration all-owned axiom audit (270 theorems, 79 private declarations), and stock-kernel replay. [Lean scope and receipt](../results/wang-yang-fuss-narayana/FORMALIZATION.md).

## Circular-index certificates within the package memory limit

The finite circular-index certificates for degrees 49, 50, 51, 53, 55 and 59 now verify their vertex tables in groups of sixteen. All six modules passed the normal Lake build under the configured 4.5 GB limit. The joint finite, stored-graph and all-degree proof suites also passed strict compilation, full axiom audit and stock-kernel replay twice. [Finite certificates](../results/circular-index-complete-minus-edges/FORMALIZATION.md) · [Stored insertions](../results/circular-index-upper-half-circulants/FORMALIZATION.md) · [All degrees](../results/circular-index-upper-half-remaining-deltas/FORMALIZATION.md).


## Burstein’s A218225 enumeration conjecture

Complete for the two outstanding avoidance classes `X = Av(2134, 42153, 24153)` and `Y = Av(2143, 42135, 24135)`. Lean proves literal equinumerosity `countX n = countY n` for every `n : ℕ` (including `n = 0`) and proves that their common nonempty generating series `P ∈ PowerSeries ℤ` is the unique zero-constant-term solution to `P = (1 + P)(x + (1 - x)P^2)`. The six-module closure passed strict compilation, the complete 815-declaration owned axiom audit, and stock-kernel replay. [Lean scope and receipt](../results/burstein-a218225-enumeration/FORMALIZATION.md).


## Pomerance–Sárközy’s fluctuation conjecture

The two headline arithmetic declarations give the quarter-root Gaussian
law for the literal counting function and its square-root convergence in
probability. The written proof uses the probability limit to obtain a
single density-one set and also gives the second-moment asymptotic.
[Lean scope](../results/pomerance-sarkozy-fluctuations/FORMALIZATION.md#headline-arithmetic-limits).


## Novelli–Thibon's conjecture

Partial. Lean checks the finite commutative monomial product and
actual Jacobi–Trudi/bialternant bridge. The hook coefficients follow
from an explicit stable ordinary Schur expansion; the existence
and stability of that expansion remain outside the check.
[Lean scope and receipt](../results/novelli-thibon/FORMALIZATION.md).

## Gamma moments, log-concavity and real zeros for weighted complete graphs

Complete for the stated equal-variable result. Lean verifies the
literal Laguerre and actual Gamma expectation formulas, the boundary
color formulas, strict ordinary coefficient log-concavity, and the
real-zero count. Schur-log-concavity is outside the stated result.
[Lean scope and receipt](../docs/weighted-complete-graph-moments/FORMALIZATION.md).

## Defant–Engen–Miller’s Lassalle refinement conjecture

Partial. Lean checks the exact 205-box coverage, the 53 base rows,
the Bessel root bracket, and the approximation estimate. The exact
conjecture remains conditional on the original permutation-count bridge
and classical Bessel product data.
[Lean scope and receipt](../results/defant-engen-miller-lassalle/FORMALIZATION.md).

## Sobolewski–Ulas’s binary-partition exception regularity conjecture

Partial. Lean proves exact binary-partition congruences for all inputs, inclusion of the explicit layers in the original exception set, and the layer nonregularity in power-of-two bases. For actual nonregularity, Legendre’s sufficiency direction remains external, together with the Cobham–Durand implication for other bases. [Lean scope and receipt](../results/sobolewski-ulas-exception-regularity/FORMALIZATION.md).

## McNamara–Steingrímsson’s interval rank-unimodality conjecture

Complete for Conjecture 9.4. Lean proves that the actual repeated-sum interval has three consecutive rank sizes 8,598,793,292,661, 8,598,464,986,146 and 8,599,053,474,845. The strict dip refutes rank-unimodality of all classical permutation pattern intervals. [Lean proof and receipt](../results/mcnamara-steingrimsson-rank-unimodality/FORMALIZATION.md).

## Seven upper-half circular chromatic index certificates

Lean verifies the seven graphs and the combined existence result for every maximum degree from eight. Six of the seven exact indices are known from the certificates. The degree-15 graph has a strict upper-half interval. [Graph bounds and all-degree theorem](../results/circular-index-upper-half-remaining-deltas/FORMALIZATION.md).

## Revised Tan–Zhou conjecture

The [Lean formalization](../results/revised-tan-zhou-luroth/FORMALIZATION.md) proves the exact Hausdorff dimension for every positive nonincreasing approximation function bounded by one. The proof checks the literal unreduced denominators, the cylinder upper bound, and the lower bound by a Hölder decoding of nested target intervals. The eleven-module closure passed strict compilation, the complete owned-declaration axiom audit, and stock-kernel replay. See the [local receipt](../results/revised-tan-zhou-luroth/verification/receipt.json).


## Nuttall's conjecture

Complete for Conjecture 1, §4.5. Lean proves strict sign-reverse regularity on every ordered nonnegative grid through any prescribed finite order for all sufficiently high literal cumulants, and proves existence of the least cumulant order. [Lean scope](../results/nuttall-cumulants/FORMALIZATION.md).

## Németh–Seberry–Shu conjecture

Complete for the original prime-order disproof, the quadratic total count, and the middle-density refinement. Ricardo Pinho’s Lean proof derives the numbered-core cardinality bound, the uniform permanent-to-determinant estimate and the unconditional per-row families. A single positive constant works for every row sum between one third and two thirds of the order, for all sufficiently large primes. [Lean scope](../results/nemeth-seberry-shu/FORMALIZATION.md#middle-density-per-row-theorem).

## Burstein’s descent-top shape-Wilf conjecture

Complete disproofs of the original Conjectures 16 and 17 with the same traversable Ferrers board and suffix 1. The stronger every-suffix construction is written only. [Lean scope](../results/burstein-descent-top-shape-wilf/FORMALIZATION.md).

## Benfield–Lippard’s stable Waring-gap parity conjecture

Partial for the source formulation of Conjecture 10.4. Lean proves that the largest pointwise eventual exception and the total number of pointwise exceptions are odd for every exponent at least two. The written proof gives the bridge to uniform stabilization. [Lean scope](../results/benfield-lippard-waring-gap-parity/FORMALIZATION.md).

## Ćurgus–Mascioni’s Fréchet root-matching extremizer question

Pinned strict build, 50-owned-declaration audit, eight endpoints and stock replay passed for the nonuniqueness counterexample. [Lean scope](../results/curgus-mascioni-frechet/FORMALIZATION.md).

## Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture

Strict compilation, a 256-owned-declaration/14-endpoint axiom audit, and stock replay passed for the two relaxed-seam unpinned conventions. The group entry stays partial. [Lean scope](../results/fmp-cylindric/FORMALIZATION.md).

## Csordas–Vishnyakova conjecture

Lean 4.35.0 strict build, 49-owned-declaration/9-endpoint axiom audit, and stock replay passed. [Lean scope](../results/csordas-vishnyakova/FORMALIZATION.md) · [Exact receipt](../results/csordas-vishnyakova/verification/lean-receipt.json).

## Ma–Tang’s random subset-sum threshold conjecture

Lean 4.35.0 passed the 32-module strict build, 1,514-declaration owned-axiom audit, and 32 stock replays. The original target and equation (1) are checked, not the separate bounded-error supplement. [Lean scope](../results/ma-tang-random-subset-sums/FORMALIZATION.md) · [Exact receipt](../results/ma-tang-random-subset-sums/verification/limsup-receipt.json).

## Gravgaard–Lee’s Lüroth diameter question

The [Lean formalization](../results/gravgaard-lee-diameter-condition/FORMALIZATION.md) proves the exact positive sum hull for arbitrary finite lower digit bounds of total diameter at least one, including equality. It also proves necessity of this threshold for modulo-one coverage. The eight-module closure passed strict compilation, the complete owned-declaration axiom audit, and stock-kernel replay. See the [local receipt](../results/gravgaard-lee-diameter-condition/verification/receipt.json).

## Ulas’s disjoint-block square-product conjecture

The [Lean formalization](../results/ulas-disjoint-square-blocks/FORMALIZATION.md) proves the original Conjecture 4 for every common length at least five and the stronger common-length theorem for every positive length. The nine-module source closure passed strict compilation, the complete owned-declaration axiom audit, and stock-kernel replay. The bounded mixed-length supplement remains unformalized. See the [local receipt](../results/ulas-disjoint-square-blocks/verification/receipt.json).

## Braun–Bruegge’s minimum facet conjecture

Lean proves both global minimum clauses of Conjecture 2 for the actual facets of the symmetric edge polytope. It establishes the exact even and odd formulas and the equality criterion up to graph isomorphism. The scoped gate passed for 19 modules, all 433 owned declarations and 30 required endpoints, followed by pinned kernel replay. The matching-number refinement remains a written supplement. [Lean scope](../results/braun-bruegge-minimum-facets/FORMALIZATION.md) · [Verification receipt](verification/lean-braun-bruegge-complete-20261124/receipt.json)

## Feldheim–Feldheim’s weighted tail conjecture

Complete for original Conjecture 1, with every positive weight below one, arbitrary distinct laws and atoms. The terminal theorem uses literal noncompact almost-sure support and an actual infinite limsup. Twenty fresh strict modules, the complete audit of 179 declarations and all thirty required endpoints, and exact stock-kernel replay passed. The higher-dimensional norm and finite-threshold supplements remain unformalized. [Scope](../results/feldheim-weighted-tail/FORMALIZATION.md) · [Independent review](../results/feldheim-weighted-tail/LEAN_REVIEW.md) · [Receipt](../results/feldheim-weighted-tail/verification/receipt.json).

## Hajdu–Sárközy’s shifted-product total primitivity conjecture

The [complete Lean formalization](../results/hajdu-sarkozy-shifted-products/FORMALIZATION.md) proves the original conjecture for every exponent pair at least two and every finite modification. It also proves every nonzero-shift two-variable symmetric-difference perturbation at the inverse minimum-exponent scale, and the full summable-family theorem with actual real-threshold counts and a positive retained-count limsup. Coefficient representations may overlap, and the candidate factor sets may be infinite.

The twenty-four-module closure, comprising thirteen new modules and eleven unchanged dependencies, passed strict builds, the complete all-owned/private axiom audit, and exact stock-kernel replay. All fifty-three required endpoints are checked, and only the three standard axioms occur. The [independent review](../results/hajdu-sarkozy-shifted-products/LEAN_REVIEW.md), [proof receipt](../results/hajdu-sarkozy-shifted-products/verification/receipt.json), and [publication binding](../results/hajdu-sarkozy-shifted-products/verification/publication-binding.json) distinguish the proof gate from metadata-only registration checks. The optional extension to more than two variables is not separately formalized. Existing credits, priority uncertainty, and catalogue rank are retained; reused dependencies and corollaries are not additional results.

## Fractional powers of geometric sums and sharp coefficient-segment bounds

The original Conjecture 1.2 is complete, with every positive geometric-polynomial length and every section degree proved. The literal Taylor coefficients use iterated complex derivatives. Actual beta measures, their transport identity, the finite-section integral identity, and every closed-disk boundary point are included. Twenty-one fresh strict modules, the complete all-owned/private axiom audit, and exact stock-kernel replay passed; only the three standard logical axioms occur. [Scope](../docs/kovalev-fractional-taylor-sections/FORMALIZATION.md) · [Statement review](../docs/kovalev-fractional-taylor-sections/LEAN_REVIEW.md) · [Receipt](verification/lean-kovalev-zero-free-complete-20261124-162051/receipt.json).

The recorded fractional-exponent and sharp-segment supplements remain unformalized. One original conjecture is counted; individual lengths and degrees are not separate results. The repository-wide cache/hosted/deployment follow-up is [issue #563](https://github.com/1337isnot1337/solved-conjectures/issues/563).

## Gravgaard–Lee’s mixed upper/lower Lüroth conjecture

Complete for original Conjecture 2.6 and the stronger exact interval equality, for every k≥2. Lean constructs actual infinite expansions, proves the finite zero-tail repair, and includes the threshold-two boundary. The [scope report](../results/gravgaard-lee-upper-lower-luroth/FORMALIZATION.md) and [independent review](../results/gravgaard-lee-upper-lower-luroth/LEAN_REVIEW.md) record the correspondence. The [complete receipt](verification/lean-gravgaard-lee-upper-lower-complete-20261124-162051/receipt.json) covers 12 strict source builds, 664 declarations, 475 theorems, 173 private declarations, 29 required endpoints, and exact stock replay. Only the three allowed standard axioms occur. Aggregate verification and public deployment remain separate in [#563](https://github.com/1337isnot1337/solved-conjectures/issues/563). The two reused previously completed Lüroth modules are not recounted. The mixed bounded-digit dependency retains its original proof already published through [PR #547](https://github.com/1337isnot1337/solved-conjectures/pull/547).

## Coulangeon–Lazzarini’s two-shell conjecture

[Lean refutes Conjecture 21 in dimension ten](../lean/Conjectures/CoulangeonLazzariniRealLattice.lean).
It verifies the full-rank discrete lattice in real space, identifies its first two
positive squared norms as 4 and 8, and checks the two spherical moment
identities and the failure at squared norm 9. The [integer-coordinate proof](../lean/Conjectures/CoulangeonLazzariniShells.lean)
also verifies the arbitrary-delay parity-lattice family.
The orthogonally indecomposable family and height results remain open in Lean.

## Gravgaard–Lee’s mixed Lüroth sumset

[Lean proves Conjecture 2.2 and the interval from the written proof](../lean/Conjectures/GravgaardLeeMixedLuroth.lean).
The sum of the digit sets bounded above by three and four contains $[2879/3520,2]$
and represents every real residue modulo one. The proof checks the fifteen
branch containments and the geometric approximation argument for the closed
sumsets of infinite Lüroth expansions. The two-module local import closure
passed the pinned kernel replay.

## Gravgaard–Lee’s large-digit Lüroth sumset

[Lean proves Conjecture 2.12 and the stronger interval in the written proof](../lean/Conjectures/GravgaardLeeLargeLuroth.lean).
For every integer $k\ge2$, the sum of the large-digit Lüroth set with itself contains
$(0,1/(k-1)]$. The witnesses have strictly increasing interleaved digits.
The development verifies both the convergence of the source's series and the half-open
digit intervals. See `conjecture_2_12`, `interval_subset_sum` and `interleaved_decomposition`.

## Hajdu–Sárközy’s shifted-power perturbation conjecture

The [complete Lean formalization](../results/hajdu-sarkozy-shifted-power-perturbations/FORMALIZATION.md) proves the original conjecture for every exponent at least two and the stronger nonzero-shift symmetric-difference theorem. The actual real-threshold error is little-o of the root scale; arbitrary nontrivial positive-integer product decompositions are excluded after every finite modification. The original root-zero convention is included.

The eleven-module closure passed strict compilation, the all-owned/private transitive axiom audit, and exact stock-kernel replay. The audit covers 185 declarations, 157 theorems, and twenty required endpoints, allowing only `propext`, `Classical.choice`, and `Quot.sound`. The [independent review](../results/hajdu-sarkozy-shifted-power-perturbations/LEAN_REVIEW.md) checks the exact source statement, the full argument and the frozen verification evidence. The [portable receipt](../results/hajdu-sarkozy-shifted-power-perturbations/verification/receipt.json) is distinct from the retained lane and interrupted-run records. The optional weaker-hypothesis retained-limsup supplement remains unformalized. Existing proposer/proof-author credits and bounded priority uncertainty are retained; this is one existing conjecture entry.

## Parking-function excedance certificate

Lean proves the marked counting recurrence and its bijection with actual parking words, identifies the exact length-17 coefficient row, and proves the existence of a nonreal root. [Lean scope](../results/alexandersson-parking-excedance/FORMALIZATION.md)

## Steinke–Zakynthinou’s agnostic VC learning conjecture

[Read checkpoint](lean-checkpoints-2.md#steinkezakynthinous-agnostic-vc-learning-conjecture).

## Steinke–Zakynthinou threshold theorem

[Lean proves the proper real-threshold case of Conjecture 6](../lean/Conjectures/SteinkeZakynthinou.lean). For every positive sample size the same measurable learner works for every iid labeled distribution and every fixed sample. Its outputs are finite closed thresholds. Lean bounds original paired-pool CMI by 300 nats or 600 bits and expected empirical excess by $`512/\sqrt n`$, including arbitrary ties and label noise. The source statement in bits with the infimum over all thresholds is `SteinkeZakynthinou.properThresholdTheorem_bits`. The written proof supplies sharper information constants and separate efficiency and determinism extensions. All 28 modules in the Lean theorem’s project import closure passed the pinned kernel replay. The standalone audit checked 806 declarations against the standard axiom whitelist.

Gröchenig’s upper-density result is excluded after a [checked earlier resolution](https://github.com/1337isnot1337/solved-conjectures/tree/research/research/bounty-continuation-2026-11-21/grochenig-prior-resolution/). Its independent proof and verification receipts remain in [immutable Git history](https://github.com/1337isnot1337/solved-conjectures/blob/628270dc5e07d7924de265d2ac1beee4b5634b80/docs/verification/lean-grochenig-20261121/receipt.json). The reused KVZ results remain active.

The shared package is in [`lean`](../lean/).
It uses Lean **4.35.0** and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, as pinned in the existing manifest.
The campaign has incorporated the source collection and layout through commit
`daad0edf918f12cd57f6b30d3f16b28e7a12d2c5`. Earlier receipts below retain their
original checked scope.

Unregistered proofs and their separate hosted checks are tracked in
[`lean-candidates.md`](lean-candidates.md). Their presence in the repository
does not expand the accepted scope in the table below.

At candidate snapshot `75df6294`, the six-speed classification-to-bound
adapter passed its 21-module closure and 284-theorem axiom audit. The
hyperplane residue and endpoint-component closures also passed, covering
26 modules/463 theorems and 29 modules/490 theorems respectively. Each job
rebuilt sources, checked the standard axiom whitelist, independently replayed
every project kernel object, and confirmed unchanged sources. These older receipts retain their original scope; the table below records
subsequent registrations. In particular, the adapter retains its five-speed
bound and primitive six-speed classification hypotheses. Exact job links and
scopes are in [`loneliness-75df-component-receipts.json`](loneliness-75df-component-receipts.json).

A complete formalization here means that Lean checks the mathematical conclusion
from the definitions in the indicated files. The correspondence between those
definitions and an external publication remains subject to mathematical review.
Published mathematical theorems that have not been formalized are hypotheses,
never additional Lean axioms.

The README uses ✅ for complete formalization of the stated result, 🟢 for
partial formalization with a computer-assisted proof, 🟡 for partial
formalization, and ⬜ when a result has no Lean verification. Essential computer-assisted
proofs are documented separately in the catalogue and result package.

| Note | Status | Checked scope and remaining gap |
| --- | --- | --- |
| Zamir’s modular linear hashing problem | Not formalized | Two written partial bounds with an [author audit](../results/modular-linear-hashing/audit.md) and finite checks. No independent review. |
| Primitivity of generalized doubly nonnegative matrices | Not formalized | Written bounds in every order and a computer-assisted proof of the exact maxima in orders 10 through 15. [Scope and checks](../results/gdn-primitivity/REVIEW.md). |
| Erdős–Tuza’s rainbow disjoint-triangles problem | Not formalized | [Computer-assisted proof](../results/erdos-tuza-rainbow-triangles/proof.md) for degree at least 104 per color. The [integer certificates](../results/erdos-tuza-rainbow-triangles/audit.md#verification-receipt) have standalone checks. |
| Green 27 and sets without unique sums | Not formalized | [Written partial bound](../results/green-27-no-unique-sums/proof.md) with finite checks of sampling, forests, signed substitutions and determinants. No independent review. |
| Fixed off-diagonal Ramsey numbers | Not formalized | [Written partial bound](../results/off-diagonal-ramsey-order/), [obstruction](../results/off-diagonal-ramsey-order/flag-obstruction.md) and [finite checks](../results/off-diagonal-ramsey-order/review.md). Matching the upper bound in order remains open. |
| Soukup’s complementary graph product problem | Not formalized | The [ZFC induced-matching obstruction](../results/soukup-complementary-graph-product/DIRECTED-OPEN.md), [ordinal thresholds](../results/soukup-complementary-graph-product/SHORT-ORDINALS.md), [higher-arity order patterns](../results/soukup-complementary-graph-product/ARONSZAJN-GRIDS.md), [Boolean order theorem](../results/soukup-complementary-graph-product/BOOLEAN-ORDERS.md), [finite-dimensional obstruction](../results/soukup-complementary-graph-product/ORDER-DIMENSION.md), [one-Cohen construction](../results/soukup-complementary-graph-product/ONE-COHEN.md) and [component description](../results/soukup-complementary-graph-product/COMPONENTS.md) have written proofs with internal review. The general ZFC existence question remains open. |
| Sudakov’s conjecture on degenerate Ramsey numbers | Not formalized | [Written proof](../results/sudakov-degenerate-ramsey/) of a subquadratic exponent, with finite checks of the embedding procedure. |
| Erdős’s edge-distance problem | Not formalized | [Partial results](../results/erdos-934-line-diameter/) with computer-assisted proofs for distance-regular graphs. |
| Sharp GTZ bound for six equal-norm rows | Not formalized | The sharp equal-norm theorem has a written proof with exact arithmetic and polynomial checks. [Review and scope](../results/gtz-real-submatrices/REVIEW.md). |
| Bourin’s crossed-Heinz partial theorems | Not formalized | The [bounded-input-rank decision theorem](../results/bourin-crossed-heinz/FIXED-INPUT-RANK.md) is exact at fixed rational exponents. The [fixed-Ky-Fan-rank computation](../results/bourin-crossed-heinz/EFFECTIVE-GAP.md) gives certified additive accuracy across all finite dimensions and exponents. Local validity at every positive definite centre is independently reviewed in every dimension and for all exponents. [Theorem](../results/bourin-crossed-heinz/ARBITRARY-CENTRES.md). Reviewed written proofs cover a common spectral interval of endpoint ratio at most √2 and give the leading deficit along every common-shift ray. The general conjecture remains open. [Proof](../results/bourin-crossed-heinz/COMMON-SHIFT.md). |
| Xie–Xu for two successive matroid quotients | Not formalized | [Weighted theorem](../results/xie-xu-matroid-quotients/) for a class of additive 2-matroids. Written proof and [finite checks](../results/xie-xu-matroid-quotients/check.py). The unrestricted conjecture remains open. |
| Erdős–Lovász Property B problem | Not formalized | [Written structural theorem](../results/erdos-901-property-b/) with finite checks of the exposure and rank arguments. The unrestricted minimum is open. |
| Nuttall's conjecture | Complete | Literal cumulants are strictly sign-reverse regular on all ordered nonnegative grids through any prescribed finite order for all sufficiently large cumulant indices; the least index exists. |
| Coffey–Smith conjecture | Not formalized | Complete proposed unconditional disproof of Smith’s named conjunction: if RH holds the dyadic coefficient square mass is O(N^(-1/2) log³ N), so both proposed positive-fraction sets have density zero for 0<ε<1/4; without RH the polynomial upper bound fails. The weaker Coffey upper-bound assertion alone is not refuted. Internally reviewed; no Lean verification. |
| Chaudhary–Khmiri–Mazhouda conjecture | Not formalized | Complete proposed computer-assisted disproof of the universal automorphic Li-coefficient monotonicity claim. The admissible GL1 imaginary norm twist L(s+8i,χ₋₃) has Re(λ(2)−λ(1))<−3/2, certified by rational interval bounds. No GRH assumption. Internally reviewed; no Lean verification. |
| Merlini–Sala–Sala conjecture | Not formalized | Complete proposed unconditional refutation of the logarithmic and all-ε subpower growth conjecture for the tiny Li term: limsup $`\lvert\lambda_{\mathrm{tiny}}(n)\rvert/n^{1/4}=\infty`$. The authors’ weaker linear stability conjecture is not resolved. Internally reviewed; no Lean verification. |
| Zeng’s unscaled interlacing question | Not formalized | Consecutive unscaled two-parameter Narayana rows have strictly interlacing negative roots throughout the source domain, with the stronger multiplicative gap $q^2$. [Written proof](../results/zeng-unscaled-interlacing/proof.md) · [Exact check](../results/zeng-unscaled-interlacing/check.py) |
| Davies–Jenssen–Perkins–Roberts independence ratio | Not formalized | [Written partial theorems](../results/triangle-free-independence-ratio/) and [finite checks](../results/triangle-free-independence-ratio/check.py) |
| Strong colorability at fixed partition width | Not formalized | [Written partial theorem](../results/strong-colorability/) and [author checks](../results/strong-colorability/AUDIT.md). No independent review. |
| Alexandersson’s graphical dist conjecture | Partial | Lean verifies the 71-vertex graph and its 310 edges, the triangle insertion law, exactly two nonreal roots of the computed coefficient polynomial, and every limiting root for each positive even order. The full orientation-count identity and convergence to the graph family remain in the written proof. [Formal scope and receipt](../results/alexandersson-graphical-dist/FORMALIZATION.md). |
| Alexandersson’s transportation polytope conjecture | Complete | Lean proves the full-support counterexample and the square-root-logarithmic growth of nonreal roots, counted with multiplicity, for the Ehrhart numerators of the actual lattice polytopes. [Lean theorems and verification receipt](../results/alexandersson-transportation/FORMALIZATION.md). |
| Wang–Yang's Fuss–Narayana conjecture | Complete | All six matrices of Conjecture 4.1 for every integer parameter `m ≥ 2` and every finite minor: TN for `[B(n, k)]`, `[A(n, k)]`, `[B(n, n - k)]`, `[A(n, n - k)]`, and STP for `[B(n + k, k)]`, `[A(n + k, k)]`, including self-contained Lean proofs of Krattenthaler Lemma 3, Cauchy–Binet, and Galvin–Pacurar Theorem 1.2. Five-module strict build, 322-declaration all-owned axiom audit (270 theorems), and stock-kernel replay passed. [Lean scope and receipt](../results/wang-yang-fuss-narayana/FORMALIZATION.md). |
| Wang–Yang's conjecture | Not formalized | Complete proposed disproof of the author-manuscript Conjecture 1.10: for every fixed coefficient index, the signed forward differences of the Xi coefficients have infinitely many values of each strict sign. Final journal wording has not been checked; the adjacent logarithmic conjecture is separate. Internally reviewed; no Lean verification. |
| Pantone–Bóna’s asymptotic conjecture | Not formalized | Full written asymptotic argument with explicit leading constant, checked canonical decomposition and exact independent small counts. |
| Pantone–Bóna’s second-largest-terminal asymptotic conjecture | Partial | Lean verifies the literal four-pattern class, its canonical split by a unique marker gap, the binomial interleaving count, and the block-deletion lemma for tableau walks. The exact leading amplitude follows in Lean from explicit counting and gap estimates. [Lean scope](../results/pantone-bona-second-largest-terminal/FORMALIZATION.md) |
| Pantone–Bóna’s third-largest-terminal asymptotic conjecture | Not formalized | All-order proof with explicit leading constant. Supplementary exact counts do not enter the proof. |
| Pantone–Bóna’s second-smallest-terminal asymptotic conjecture | Not formalized | All-order proof with explicit leading constant. Supplementary exact counts do not enter the proof. |
| Hartke–Stolee–West–Yancey matching-excess conjecture | Complete | Original Conjecture 9.15 for actual finite simple graphs, with exact extremal stabilization and quantitative bounds for both constants and tail minima. All 22 strict sources, the all-owned/private audit and exact stock replay passed. [Scope](../results/hartke-stolee-west-yancey-matching-excess/FORMALIZATION.md) · [Receipt](verification/lean-hartke-matching-excess-complete-20261124-162051/receipt.json). |
| Chappelon–Ramírez Alfonsín–Stamate’s leaf-type conjecture | Complete: original Conjecture 4.4 refuted | Lean verifies the genus-66 leaf of type 33 using actual numerical-semigroup leaf and pseudo-Frobenius definitions. The separate family and sharp asymptotic remain written only. [Scope and source](../results/chappelon-ramirez-stamate-leaf-type/LEAN.md). |
| Arista–Rivero's uniqueness conjecture | Not formalized | [Proof and audit](../results/arista-rivero-uniqueness/) |
| Feldheim–Feldheim’s weighted tail conjecture | Complete original Conjecture 1 | Every positive weight below one and arbitrary independent nonnegative noncompact laws, including atoms; literal infinite limsup. Norm and finite-threshold supplements remain unformalized. [Scope](../results/feldheim-weighted-tail/FORMALIZATION.md) · [Receipt](../results/feldheim-weighted-tail/verification/receipt.json). |
| Alon–Pham’s all-density question for random sumsets | Not formalized | Written solution for prime cyclic groups. Exact examples check witnesses and progression gaps. The fixed-count deficit law uses Eskin and Oh. [Audit](../results/random-sumset-progressions/AUDIT.md) |
| Johnson’s question on blocks in nearly Sidon sumsets | Not formalized | [Written proof](../results/johnson-nearly-sidon-blocks/README.md) with [self-audit and finite checks](../results/johnson-nearly-sidon-blocks/REVIEW.md). No independent review. |
| Hegarty’s conjecture on essential subsets in integer bases | Not formalized | [Written proof for every fixed size](../results/hegarty-essential-subsets/proof.md), [sharp cyclic diameter estimate](../results/hegarty-essential-subsets/diameter.md), [monoid extension](../results/hegarty-essential-subsets/monoids.md) and [uniform group bounds](../results/hegarty-essential-subsets/universal.md). [Gaps](../results/hegarty-essential-subsets/gaps.md) and [intervals](../results/hegarty-essential-subsets/intervals.md) in prime cyclic groups. [Self-review and finite checks](../results/hegarty-essential-subsets/REVIEW.md). |
| Hajdu–Sárközy’s shifted-power perturbation conjecture | Complete original conjecture and general-shift symmetric-difference theorem | All exponents at least two, actual little-o counts, arbitrary nontrivial positive factor sets, and every finite modification. Eleven modules passed strict compilation, complete declaration/axiom audit, and stock replay. The weaker retained-limsup supplement remains unformalized. [Scope](../results/hajdu-sarkozy-shifted-power-perturbations/FORMALIZATION.md). |
| Hajdu–Sárközy’s shifted-product total primitivity conjecture | Complete original conjecture, summable-family theorem and two-variable perturbations | Every exponent pair, every nonzero shift, actual real-threshold counts and every finite modification. Twenty-four modules passed strict compilation, complete axiom audit and stock replay; thirteen modules are new. The optional extension to more than two variables is not separately formalized. [Scope](../results/hajdu-sarkozy-shifted-products/FORMALIZATION.md). |
| Mauldin’s matrix-ring dimension problem | Not formalized | [Written classification](../results/mauldin-matrix-subrings/PROOF.md) and [self-audit](../results/mauldin-matrix-subrings/REVIEW.md) with a supplementary matrix check. No independent review. |
| Akbari–Ghandehari–Hadian–Mohammadian’s commuting-graph conjecture | Not formalized | Independently reviewed written proof of the 2004 commuting-graph conjecture for all odd primes $`m \ge 3`$ and composite odd $`m = rk`$, completing all $`m \ge 2`$ and all finite fields $`\mathbb{F}_q`$, with exact finite-field and matrix-ring verification. [Proof](../results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/PROOF.md) · [Review and checks](../results/akbari-ghandehari-hadian-mohammadian-commuting-graphs/REVIEW.md). |
| Ackelsberg–Richter’s density sumset stability problem | Not formalized | Complete written answer to Question 16.7. The finite checks illustrate the strict inequalities. No independent review. [Proof](../results/ackelsberg-richter-density-stability/PROOF.md) · [Scope and checks](../results/ackelsberg-richter-density-stability/REVIEW.md) |
| Zhu–Lin’s spectral Turán problem with two extra colors | Not formalized | [Spectral characterization](../results/chromatic-turan-second-layer/SPECTRAL.md) and [edge maximum](../results/chromatic-turan-second-layer/PROOF.md) with [exact polynomial checks](../results/chromatic-turan-second-layer/verify.py). |
| Bienvenu–Girard–Lê’s typical order problem for translatable semigroups | Not formalized | [Exact formula for all infinite abelian groups and uniform semigroup bounds](../results/grekos-group-orders/uniform.md) with [symmetric](../results/grekos-group-orders/proof.md) and [prime-field](../results/grekos-group-orders/sharp.md) constructions. [Finite deletions](../results/grekos-group-orders/sets.md) and [sharp asymptotics in bounded exponent as the deletion size dominates the order](../results/grekos-group-orders/bounded.md). [Criterion for monoids](../results/grekos-group-orders/faces.md) and [translatability dichotomy](../results/grekos-group-orders/boundary.md). [Self-review and finite checks](../results/grekos-group-orders/REVIEW.md). |
| Micheli–Papikian’s Drinfeld isogeny stabilization conjecture | Not formalized | Independently reviewed written proof of Conjecture 3.10 for all ranks $`r \ge 2`$, all primes $`\mathfrak{p}`$, and all prime powers $`q`$ including wild $`p \mid r`$, with exact finite-field skew-polynomial and Bruhat–Tits verification. [Proof](../results/micheli-papikian-drinfeld-isogeny-stabilization/PROOF.md) · [Review and checks](../results/micheli-papikian-drinfeld-isogeny-stabilization/REVIEW.md). |
| Chae–Lee’s dense sumset conjecture | Not formalized | Written disproof for every fixed number of summands from three onward. Finite tests check deletion, cancellations, repeated summands and small thresholds. [Author’s audit](../results/chae-lee-threefold-sumsets/AUDIT.md) |
| Weetman’s finiteness conjecture | Not formalized | [Written proof](../results/weetman-locally-strongly-regular/PROOF.md) of the remaining local parameter case and [self-audit](../results/weetman-locally-strongly-regular/REVIEW.md). No independent review. |
| Volkmann’s small Davenport conjecture | Not formalized | [Written high-rank disproof](../results/extraspecial-davenport/REALIZATION.md) and [explicit counterexample](../results/extraspecial-davenport/PROOF.md) with a finite computation for the numerical threshold. No independent review. |
| Kusner’s conjecture in Manhattan space | Not formalized | [General upper bound](../results/kusner-l1/reflection.md) and [equality in two symmetry classes](../results/kusner-l1/). Written proofs with a [residue check](../results/kusner-l1/check.py). |
| Switching for main eigenvalues on trees | Not formalized | [Simultaneous switching for eigenvalues with rational square](../results/switching-main-eigenvalues/). Written partial theorem using two exact finite checks. |
| Sokal’s little Domb and Domb conjectures | Not formalized | [Low and interior coefficients of arbitrary Hankel minors](../results/sokal-domb/). Written partial theorem with exact diagnostics. |
| Shramov’s p-Jordan exponent conjecture (Kourovka 21.121(b)) | Not formalized | Independently reviewed written CFSG proof of Kourovka Problem 21.121(b) showing $`e(\Gamma) \le 3`$ (with attainment at $`3`$ via a characteristic abelian $`p'`$-subgroup) for every $`p`$-Jordan group $`\Gamma`$, backed by exact eight-suite Python verification across 2,892 Lie-type groups, all 27 sporadic/Tits groups, unipotent matrix laws, and brute-force subgroup lattices. [Proof](../results/shramov-kourovka-21-121b-p-jordan/PROOF.md) · [Review and checks](../results/shramov-kourovka-21-121b-p-jordan/REVIEW.md). |
| Billey–Konvalinka–Swanson’s tableau log-concavity conjecture | Not formalized | [Proposed proof](../results/bks-tableau-log-concavity/PROOF.md) of Conjecture 8.4 for uniformly chosen partitions. [Author checks](../results/bks-tableau-log-concavity/AUDIT.md) include exact finite examples. No independent review. |
| Billey–Konvalinka–Swanson’s tableau local limit conjecture | Not formalized | [Proposed proof](../results/bks-tableau-local-limit/PROOF.md) of the big-O estimate in Conjecture 8.5. [Author checks](../results/bks-tableau-local-limit/AUDIT.md) cover the hook and subset identities. No independent review. |
| Billey–Konvalinka–Swanson on rectangular tableaux | Not formalized | [Proposed computer-assisted proof](../results/bks-rectangular-tableaux/RECTANGLES.md) of Conjecture 8.3(1). [Author checks](../results/bks-rectangular-tableaux/RECTANGLE-AUDIT.md) include two exact recurrences and two interval certificates. No independent review. |
| Bogo–Li’s partial Hasse self-reciprocity conjecture | Not formalized | Independently reviewed written proof of self-reciprocity of $`\mathrm{ph}_{\mathfrak{p},j}^{\Pi_{17}}(J)`$ for all primes $`p \neq 2, 17`$ plus the $`p = 31327`$ apparent-singularity degree-drop theorem, backed by exact finite-field Cartier–Manin and Picard–Fuchs verification. [Proof](../results/bogo-li-pi17-partial-hasse/PROOF.md) · [Review and checks](../results/bogo-li-pi17-partial-hasse/REVIEW.md). |
| Djellout–Yang’s Hayashi–Yoshida large-deviation conjecture | Not formalized | Independently reviewed written disproof of Conjecture 5.4 (`conj:speed`) via explicit two-gap partial overlap mechanisms showing strict failure of the conjectured $`\sqrt{n}`$-speed LDP, backed by exact algebraic and numerical checks. [Proof](../results/djellout-yang-hayashi-yoshida-ldp/PROOF.md) · [Review and checks](../results/djellout-yang-hayashi-yoshida-ldp/REVIEW.md). |
| Filipin–Fujita–Jurasić’s triangular D(n)-quadruple conjecture | Not formalized | Independently reviewed written proof of Conjecture 1.3 for every odd $`k \ge 1`$ with $`p = 4k \pm 1`$ prime (including $`k = 1`$) via inert-prime Pell parametrization, self-contained Padé–Rickert approximation, and Pell strong divisibility, backed by exact integer, rational, and 80-digit certified arithmetic verification. [Proof](../results/filipin-fujita-jurasic-triangular-dn-quadruples/PROOF.md) · [Review and checks](../results/filipin-fujita-jurasic-triangular-dn-quadruples/REVIEW.md). |
| Ferroni–Higashitani’s edge-polytope Ehrhart positivity conjecture | Not formalized | Independently reviewed written disproof of Conjecture 4.9(i) via connected spanning hub-clique graphs $`G_{\mathrm{conn}}(4,a)`$ ($`a \ge 15`$) and disconnected $`4K_a`$ ($`a \ge 14`$), with exact rational convex-hull, interpolation, and monotonic tail verification. [Proof](../results/ferroni-higashitani-edge-polytope-ehrhart/PROOF.md) · [Review and checks](../results/ferroni-higashitani-edge-polytope-ehrhart/REVIEW.md). |
| Parashar’s regular constituent conjecture | Not formalized | Independently reviewed written proof of Conjecture 1.3 for all $`n,\ell\ge2`$ and every finite commutative local principal ideal ring, with exact integer and cyclotomic-ring computational verification. [Proof](../results/parashar-gln-regular-principal-series/PROOF.md) · [Review and checks](../results/parashar-gln-regular-principal-series/REVIEW.md). |
| Hàn–Rödl–Szabó density Folkman conjecture | Not formalized | [Written disproof](../results/bollobas-erdos-tuza-maximum-sets/density-folkman.md) with [source comparison and finite checks](../results/bollobas-erdos-tuza-maximum-sets/lines-review.md). No independent review. |
| Erlbacher’s five-positive-summand conjecture | Not formalized | [Exact proof](../results/erdos-866-positive-five/proof.md) with [two implementations of the finite checks](../results/erdos-866-positive-five/review.md). The large-n classification uses no computation. No independent review. |
| Chung–Erdős–Graham’s covering product problem | Not formalized | [Written proof](../results/ceg-covering-extrema/) for all n ≥ r ≥ 3. [Python checks](../results/ceg-covering-extrema/verify.py) cover the finite cases only. [Self-review](../results/ceg-covering-extrema/sources.md) without independent review. |
| Plagne’s exact-order bound for additive bases | Not formalized | [Computer-assisted proof](../results/plagne-exact-order/PROOF.md) of Conjectures 2 and 28. The [finite calculation](../results/plagne-exact-order/verify.py) is essential. [Checks and scope](../results/plagne-exact-order/REVIEW.md). No independent review. |
| Prescribed dice tournaments and recurring ties | Not formalized | [Finite construction](../results/jeffries-dice-tournaments/proof.md) and [recurrence obstruction](../results/jeffries-dice-tournaments/ties.md). [Exact examples and self-review](../results/jeffries-dice-tournaments/review.md). No independent review. |
| Draganić and Girão’s linear chord question | Not formalized | [Written disproof](../results/linear-chord-fraction/PROOF.md) for every positive fraction. [Author audit and checks](../results/linear-chord-fraction/REVIEW.md) of the matching and path estimates. No independent review. |
| Biggs and Ito’s even-girth question and fixed-radius Moore bounds | Not formalized | [Written proofs and supplementary checks](../results/moore-fixed-radius/) · [Diameter-three partial bound](../results/moore-fixed-radius/diameter-three/README.md) |
| Jeffries’s hypertournament conjecture | Not formalized | [Proof](../results/jeffries-hypertournaments/proof.md) and [integer checks with self-review](../results/jeffries-hypertournaments/review.md). No independent review. |
| Green–Ruzsa’s prime sumset prediction | Not formalized | [Written proofs](../results/green-ruzsa-prime-sumsets/) and [finite checks](../results/green-ruzsa-prime-sumsets/REVIEW.md). |
| Asymptotic degree conjecture for path-pairable graphs | Not formalized | [Written proof](../results/path-pairable-degree/PROOF.md) of the sharp first-order degree bound. [Finite checks](../results/path-pairable-degree/verify.py) test both switching constructions. |
| Liu–Mubayi’s conjecture on jumps below 4/9 | Not formalized | A [finite chain](../results/liu-mubayi-nonjump/CHAIN.md) with a rational certificate gives a non-jump below one third. A separate written proof gives [two intervals](../results/liu-mubayi-nonjump/PROOF.md). [Exact checks](../results/liu-mubayi-nonjump/REVIEW.md) cover scalar identities, overlap estimates and finite graph expansions. No independent review. |
| Bollobás–Erdős–Tuza conjecture (Erdős 611) | Not formalized | [Linear counterexamples](../results/erdos-611-clique-transversals/LINEAR-TRANSVERSALS.md) for maximal independent sets and [the threshold order](../results/erdos-611-clique-transversals/THRESHOLD.md). [Self-review and finite tests](../results/erdos-611-clique-transversals/LINEAR-REVIEW.md). No independent review. |
| The logarithmic gap in Fourier dimension | Not formalized | [Self-checked written proof](../results/fourier-sparsity-dimension/PROOF.md) with [finite checks](../results/fourier-sparsity-dimension/check.py), without independent review. |
| Sharp Fourier rank for plateaued spectra and the dimension of bent families | Not formalized | [Self-checked written proof](../results/plateaued-fourier-rank/PROOF.md) with [finite checks](../results/plateaued-fourier-rank/check.py), without independent review. |
| Eriksson’s high-dimensional sparse-ruler conjecture | Not formalized | [Written proof](../results/eriksson-high-dimensional-rulers/PROOF.md) of Conjecture 4.3 and a [separate proof of the planar inequality](../results/eriksson-high-dimensional-rulers/PLANAR.md). [Checks](../results/eriksson-high-dimensional-rulers/REVIEW.md) cover the grid, triangle counts, cyclic lifts and contour estimates. No independent review. |
| Eze–Jajcay’s cage questions and the fixed-degree Moore bounds | Not formalized | [Self-checked all-girth proof](../results/bermond-bollobas-cages/all-girths/REVIEW.md) and [progression proof with a second Codex check](../results/bermond-bollobas-cages/SOURCES.md). No external refereeing. |
| Binary Sidon spaces and cyclic orbit codes at half dimension | Not formalized | [Self-checked written proof](../results/binary-sidon-spaces/PROOF.md) and [exact algebraic checks](../results/binary-sidon-spaces/check.py). No independent referee. |
| Carlet’s linear structure question for APN maps | Not formalized | [Self-checked written proof](../results/carlet-apn-linear-structures/PROOF.md) with [finite checks](../results/carlet-apn-linear-structures/check.py), without independent review. |
| Botsford’s interval-difference and cycle-spectrum conjectures | Not formalized | [Written proofs](../results/botsford-cycle-spectra/) with [finite checks](../results/botsford-cycle-spectra/REVIEW.md). |
| Erdős’s minimum-degree problem for four-critical graphs | Not formalized | [Written proof](../results/erdos-1032-order/PROOF.md) and [graph construction](../results/erdos-1032-order/ROUTING.md) matching Yang’s upper bound. [Finite checks](../results/erdos-1032-order/REVIEW.md) of local colorings. No independent review. |
| Tyomkyn–Uzzell’s twin threshold in strong Turán stability | Not formalized | [Written proof](../results/tyomkyn-uzzell-twins/PROOF.md) using [minimal covers](../results/tyomkyn-uzzell-twins/COVERS.md) and [matching constructions](../results/tyomkyn-uzzell-twins/CONSTRUCTIONS.md). [Finite checks](../results/tyomkyn-uzzell-twins/REVIEW.md). No independent review. |
| Davies–Kang occupancy conjecture | Not formalized | [Written proof](../results/davies-kang-occupancy/) |
| Triangle-free correspondence packing conjecture | Not formalized | [Written proof](../results/triangle-free-correspondence-packing/PROOF.md) of Conjecture 12 and the $r=3$ case of Conjecture 15. [Author audit and finite checks](../results/triangle-free-correspondence-packing/REVIEW.md). No independent review. |
| Kitaev’s half-order bound | Not formalized | [Written proof](../results/kitaev-word-representation/sharp.md) for every order from four on. [Author checks](../results/kitaev-word-representation/AUDIT.md). No independent review. |
| Clique-free correspondence packing conjecture | Not formalized | [Written proof](../results/clique-free-correspondence-packing/PROOF.md) of Conjecture 15 for every fixed forbidden clique size. [Author audit and finite checks](../results/clique-free-correspondence-packing/REVIEW.md). No independent review. |
| Erdős’s spanning hypercube problem | Not formalized | [Written proof](../results/erdos-1035-spanning-hypercube/proof.md) for all dimensions. [Author self-audit and finite checks](../results/erdos-1035-spanning-hypercube/audit.md), no independent review. |
| Ruzsa’s question on progressions in uniform sets | Complete | [Both theorems and Problem 3.2](../lean/Conjectures/RuzsaUniform.lean), including exact cardinalities, the simultaneous limit superior and the nonzero Fourier fourth moment. [Proof and audit](../results/ruzsa-uniform-progressions/audit.md) · [Receipt](verification/ruzsa-uniform-20261213/receipt.json). |
| Cames van Batenburg–Kang’s bounded-codegree graph packing problem | Not formalized | [Written proof](../results/packing-bounded-codegree/PROOF.md) with [finite checks and self-audit](../results/packing-bounded-codegree/REVIEW.md). No independent review. |
| Proper h-conflict-free coloring conjectures | Not formalized | [Written proof](../results/proper-conflict-free-coloring/PROOF.md) and [deductions](../results/proper-conflict-free-coloring/APPLICATIONS.md) of Conjectures 7 and 11. [List extension](../results/proper-conflict-free-coloring/LIST.md). [Ordinary](../results/proper-conflict-free-coloring/AUDIT.md) and [list](../results/proper-conflict-free-coloring/LIST-AUDIT.md) audits and finite checks. [Random quartic graphs](../results/proper-conflict-free-coloring/random/README.md), written proof with exact checks. No independent review. |
| Aistleitner–Blomer–Radziwiłł on bounded gaps with Poissonian correlations | Not formalized | [Deterministic example](../results/poisson-correlations-bounded-gaps/PROOF.md) and [sharp leading asymptotic](../results/poisson-correlations-bounded-gaps/FINITE-ORDER.md) for finite orders. [Author checks](../results/poisson-correlations-bounded-gaps/REVIEW.md), no independent review. |
| Yan–Peng linear hypergraph conjecture | Not formalized | [Written proof](../results/yan-peng-linear-perfection/GENERAL.md) for all fixed uniformities at least three, including the ordinary Turán consequence for Steiner systems. [Self-audit and finite checks](../results/yan-peng-linear-perfection/GENERAL-AUDIT.md). No independent review. |
| Yan–Peng disjoint-union conjecture | Not formalized | [Weighted splitting proof](../results/yan-peng-disjoint-unions/PROOF.md) for all sufficiently large total orders, with [self-audit and finite checks](../results/yan-peng-disjoint-unions/AUDIT.md). No independent review. |
| Zhu’s vertex coloring game questions | Not formalized | [Written counterexample](../results/zhu-coloring-game/reversal.md) for the unrestricted game. [Author checks](../results/zhu-coloring-game/audit.md) include optional endgame searches. No independent review. |
| Erdős’s nine-color critical graph conjecture | Not formalized | [Written disproof](../results/erdos-917-critical-graphs/PROOF.md) at nine colors. [Finite graph checks](../results/erdos-917-critical-graphs/REVIEW.md) cover explicit colorings and small SAT instances. No independent review. |
| Faust–Tait’s fixed-order postage stamp limit | Not formalized | [Written proof](../results/faust-tait-postage-limit/README.md) including the [higher-order restricted limit](../results/faust-tait-postage-limit/restricted.md). [Integer examples](../results/faust-tait-postage-limit/verify.py) and [self-audit](../results/faust-tait-postage-limit/REVIEW.md). No independent mathematical review. |
| Rohrbach’s two-stamp problem (Erdős 791) | Not formalized | [Written proof](../results/rohrbach-finite-bases/README.md) of the range limit and the contradiction to Ford’s proposed value. [Absolute bounds](../results/rohrbach-finite-bases/brackets.md) and [exact certificate](../results/rohrbach-finite-bases/certificate.py). Self-audited, without independent review. |
| Kohonen’s symmetry question for extremal two-stamp bases | Not formalized | [Written disproof](../results/kohonen-extremal-symmetry/README.md) with [extension to all restricted bases](../results/kohonen-extremal-symmetry/restricted.md). [Source and proof audit](../results/kohonen-extremal-symmetry/REVIEW.md) by the originating researcher. No independent review. |
| Erdős–Freud sumsets and quasi-Sidon sets | Not formalized | [Written proof](../results/erdos-819-quasi-sidon/sharp/README.md) for the two leading terms and [Pikhurko's limit](../results/erdos-819-quasi-sidon/sharp/curve.md). [Self-audit and finite checks](../results/erdos-819-quasi-sidon/sharp/REVIEW.md). No independent review. |
| Alon–Bucić–Sudakov’s fixed-power conjecture for locally Ramsey graphs | Not formalized | [Written lower bound](../results/erdos-805-local-ramsey/LOWER.md) and [upper bounds](../results/erdos-805-local-ramsey/PROOF.md), with finite checks and self-review. No independent review. |
| Ulam decompositions of triple systems | Not formalized | [Written proof](../results/ulam-triple-decompositions/) for the growth orders at all fixed multiplicities k ≥ 2. [Source check and self-review](../results/ulam-triple-decompositions/sources.md) without independent review. |
| Erdős’s jump problem for triples | Not formalized | [Computer-assisted partial result](../results/erdos-1075-triples/). |
| Erdős’s jump conjecture for 4-graphs | Not formalized | [Written disproof](../results/erdos-1075-uniformity-four/PROOF.md) at 3/32. [Optional exact checks](../results/erdos-1075-uniformity-four/REVIEW.md) cover small edge sets, scalar bounds and a polynomial inequality. No independent review. |
| Alon–Friedgut–Kalai–Kindler’s random independent-set conjecture | Not formalized | [Written counterexample](../results/afkk-random-induced-subgraphs/proof.md) and [finite checks](../results/afkk-random-induced-subgraphs/verify.py). No independent review. |
| Pikhurko–Yang–Zhu’s augmented pentagon problem | Not formalized | [Written proof](../results/turan-augmented-pentagon/PROOF.md) of order $`1/r`$ for all fixed three-chromatic graphs with a common stem. [Self-audit and finite checks](../results/turan-augmented-pentagon/REVIEW.md). No independent review. |
| Hutchinson–Richter–Seymour’s uniform width question | Not formalized | [Written disproof](../results/hutchinson-richter-seymour/README.md) with a second Codex review of the original arguments. [The five-color extension and checks](../results/hutchinson-richter-seymour/AUDIT.md) have self-review only. No external review. |
| Dyer–Payne–Shalaby–Wicks’s Skolem pivot questions | Not formalized | [Written answers](../results/rosa-skolem-pivots/) and a [partial theorem on Rosa](../results/rosa-skolem-pivots/linear.md). The small-order supplement to Question 2 uses a finite search in Python. No independent review. |
| Yan–Peng’s sparse hypergraph conjecture | Not formalized | [Written proof](../results/yan-peng-sparse-perfection/PROOF.md) with [exact Turán numbers for extensions](../results/yan-peng-sparse-perfection/EXTENSIONS.md). [Optional checks](../results/yan-peng-sparse-perfection/sparse_check.py) cover finite probability and counting identities. [Self-audit](../results/yan-peng-sparse-perfection/AUDIT.md), no independent review. |
| Hall–Tenenbaum’s mean minimum conjecture | Not formalized | [Written proof](../results/hall-tenenbaum-minimum/PROOF.md) of the conjectured order for every fixed length. [Self-audit and finite checks](../results/hall-tenenbaum-minimum/REVIEW.md). No independent review. |
| Gyárfás–Riasanovsky–Sherman-Bennett’s one-intersection question | Not formalized | [Written counterexample](../results/gyarfas-one-intersection/PROOF.md) and [star classification](../results/gyarfas-one-intersection/STARS.md). [Self-audit](../results/gyarfas-one-intersection/AUDIT.md) and [finite check](../results/gyarfas-one-intersection/check.py). No independent review or Lean verification. |
| Unrestricted fast Johnson–Lindenstrauss embeddings | Not formalized | [Written proof](../results/fast-johnson-lindenstrauss/) for all input dimensions, set sizes and relative errors. [Author audit and exact checks](../results/fast-johnson-lindenstrauss/audit.md). No independent review. |
| Unavoidable hypergraphs in the dense range | Not formalized | [Written proof](../results/unavoidable-hypergraphs/) of Conjecture 6.2 in all fixed uniformities and [the full next interval](../results/unavoidable-hypergraphs/interval.md) of Question 6.1 from uniformity [eight](../results/unavoidable-hypergraphs/eight-finish.md). All densities in uniformities [five](../results/unavoidable-hypergraphs/five.md), [six](../results/unavoidable-hypergraphs/six.md) and [seven](../results/unavoidable-hypergraphs/uniform-seven.md). Some supplements use computer-assisted proofs in exact real arithmetic. [Author checks](../results/unavoidable-hypergraphs/sources.md) without independent review. |
| Erdős’s triangle degree-sum problem | Not formalized | [Computer-assisted proof](../results/erdos-1033-triangle-degree-sums/PROOF.md) of the sharp leading coefficient. [Exact checks and mathematical self-audit](../results/erdos-1033-triangle-degree-sums/REVIEW.md). No independent review. |
| Mihaila–Thornburgh’s APN inverse-distance question | Not formalized | [Written proof](../results/apn-inverse-distance/PROOF.md) for all odd dimensions from three, with [finite certificates](../results/apn-inverse-distance/check.py) for dimensions 3, 5, 7 and 9. Only the inverse branch of Open Problem 8.5 is answered. |
| Unavoidable hypergraphs near complete density | Not formalized | [Written proof](../results/unavoidable-near-complete/proof.md) of Question 6.5 in all fixed uniformities at least three. [Author checks](../results/unavoidable-near-complete/sources.md) without independent review. |
| Erdős–Graham’s proportional discrepancy question (Erdős 176) | Not formalized | [Negative answer and audit](../results/erdos-176-proportional/README.md). |
| Costello–Elvin’s interval Ramsey multiplicity limit | Not formalized | [Limit theorem and audit](../results/costello-elvin-interval-limit/README.md). |
| Dong–Mani–Pham–Tidor’s odd-length conjecture | Not formalized | [Conjecture 9 and audit](../results/odd-linear-equations/README.md). |
| Duke–Erdős–Rödl’s strong six-cycle problem | Not formalized | Written disproof of the threefold exponent loss for all fixed $`0\lt\beta\lt1/2`$. No independent review. [Proof](../results/erdos-584-strong-c6/proof.md) · [Self-audit and finite checks](../results/erdos-584-strong-c6/audit.md) |
| Erdős’s unit-circle problem | Not formalized | [Written partial results](../results/erdos-104-unit-circles/) for two or three supported sites. No Lean claim. |
| Ulam decompositions of two odd-uniform hypergraphs | Not formalized | [Written proof](../results/ulam-odd-decompositions/) for each fixed odd uniformity at least five and every edge count. [Self-audit and finite checks](../results/ulam-odd-decompositions/sources.md) without independent review. |
| Keszegh–Pálvölgyi’s Property S conjecture | Not formalized | [Written disproof and uniform extension](../results/keszegh-palvolgyi-property-s/PROOF.md), [self-audit](../results/keszegh-palvolgyi-property-s/AUDIT.md) and [finite check](../results/keszegh-palvolgyi-property-s/check.py). No independent review or Lean verification. |
| Erdős–Faudree–Ordman’s clique-partition ratio | Not formalized | [Computer-assisted proof](../results/erdos-faudree-ordman-clique-ratio/PROOF.md) of the sharp limiting ratio 1/56, including the strict endpoint. [Self-review and finite checks](../results/erdos-faudree-ordman-clique-ratio/REVIEW.md). No independent review. |
| Chae–Lee’s vanishing exponent conjecture | Not formalized | [Written proof](../results/chae-lee-large-order/PROOF.md) of the large-order limit for all finite abelian groups. [Finite checks and author audit](../results/chae-lee-large-order/AUDIT.md). No independent review. |
| Matijasevick’s odd-target conjecture | Not formalized | Written proof of Conjecture 9.4 and a uniform exact theorem. No independent review. [Proof](../results/erdos-361/PROOF.md) · [Checks and sources](../results/erdos-361/REVIEW.md) |
| Ackelsberg–Richter’s Freiman theorem for density | Not formalized | Written solution of Question 16.10 under both width conventions. [Proof](../results/ackelsberg-richter-density-freiman/PROOF.md) · [Self-audit and finite checks](../results/ackelsberg-richter-density-freiman/REVIEW.md). No independent review. |
| Erdős’s additive irreducibility conjecture for perturbed squares | Not formalized | Written proof of total primitivity and the sharp lower limit 1. [Proof](../results/erdos-perturbed-squares/PROOF.md) · [Self-review and finite checks](../results/erdos-perturbed-squares/REVIEW.md) |
| Erdős–Pomerance’s mean matching conjecture | Not formalized | Written proofs for the [integer average](../results/erdos-pomerance-mean-matching/PROOF.md) and [prime average](../results/erdos-pomerance-mean-matching/PRIMES.md). [Finite checks and audit](../results/erdos-pomerance-mean-matching/REVIEW.md) only. No independent mathematical review. |
| Erdős’s square-modulus density question | Not formalized | [Written proof](../results/erdos-676-square-density/proof.md) for arbitrary bases and widths. [Finite arithmetic checks](../results/erdos-676-square-density/check.py). No independent review. |
| Allen–Böttcher–Skokan–Sudakov’s triangle-free packing question (all orders) | Not formalized | [All-orders proof](../results/abss-triangle-free-packing/ALL-ORDERS.md) and [author checks](../results/abss-triangle-free-packing/ALL-ORDERS-AUDIT.md), extending the [large-order theorem](../results/abss-triangle-free-packing/PROOF.md). No independent review or Lean verification. |
| Plasma AI’s rainbow seven-cycle questions and exact odd-cycle thresholds | Not formalized | Written answers to Questions 1–5 and exact extremal theorem with finite arithmetic and cycle checks. No independent review. [Argument and scope](../results/rainbow-seven-cycle/) |
| Duke–Erdős–Rödl’s ten-cycle threshold | Not formalized | Written proof of both directions, with finite routing and line-family checks. [Proofs](../results/duke-erdos-rodl-ten-cycles/) · [Project review](../results/duke-erdos-rodl-ten-cycles/review.md) |
| Tengely–Ulas–Zygadło’s fixed-term multiplicity conjecture | Not formalized | Written proof of Conjecture 3.3 with a quantitative progression theorem and sharp last-index bounds. Exact finite checks, no independent review. [Proof](../results/tengely-ulas-zygadlo/PROOF.md) · [Review and scope](../results/tengely-ulas-zygadlo/REVIEW.md) |
| Erdős–Selfridge least-common-multiple exceptions | Not formalized | Exact exception classification by an independently reviewed written proof and integer certificates. [Proof](../results/erdos-1095-uniform-lcm/PROOF.md) · [Verification scope](../results/erdos-1095-uniform-lcm/REVIEW.md). |
| Erdős’s reciprocal growth question for consecutive sums | Not formalized | [Written disproof](../results/erdos-consecutive-reciprocal-growth/reciprocal-growth.md) of optimality after (20). [Finite checks](../results/erdos-consecutive-reciprocal-growth/reciprocal-sources.md) for prefix sums after symmetric repairs. No independent review. |
| Lê–Qiu’s order ratio for cyclic groups | Not formalized | [Analytic proof of the asymptotic](../results/le-qiu-order-ratio/PROOF.md) and [essential computation](../results/le-qiu-order-ratio/verify.py) for the extra finite range. [Verification details](../results/le-qiu-order-ratio/REVIEW.md). No independent review. |
| Shiu’s harmonic denominator counting conjecture | Not formalized | Independently reviewed written disproof of the two-sided estimate. [Proof](../results/shiu-harmonic-denominators/PROOF.md) · [Scope and checks](../results/shiu-harmonic-denominators/REVIEW.md). |
| Erdős–Graham’s two-colour prime covering problem | Not formalized | [Written construction](../results/erdos-467-two-prime-covers/smooth-split.md) and [sharp bound under a middle-prime restriction](../results/erdos-467-two-prime-covers/middle-interval.md) for Erdős 467. [Tradeoff for balanced partitions](../results/erdos-467-two-prime-covers/balanced-partitions.md). [Scope and attribution](../results/erdos-467-two-prime-covers/audit.md) |
| Erdős–Hajnal–Szemerédi independence-ratio problem | Not formalized | [Positive direction](../results/erdos-hajnal-szemeredi-independence/continuum-tree.md) and [negative consistency direction](../results/erdos-hajnal-szemeredi-independence/iteration.md) relative to ZFC. [Author checks](../results/erdos-hajnal-szemeredi-independence/coloring-audit.md). No independent review. |
| Erdős–Graham’s integer cutoffs for forbidden subset sums | Not formalized | Written proofs of the integer-cutoff formulas, nonconvergence and the optimal inverse range. A computer-assisted [extension](../results/erdos-361-critical/TRANSITIONS.md) gives all limits in the outer thirds. No independent review. [Proof](../results/erdos-361-critical/PROOF.md) · [Source record](../results/erdos-361-critical/REVIEW.md) |
| Hegyvári–Hennecart–Plagne’s restricted-gap conjecture | Not formalized | [Written disproof](../results/hhp-gap-monotonicity/COUNTEREXAMPLE.md) and [finite checks](../results/hhp-gap-monotonicity/REVIEW.md) for the stronger exact-order statement. No independent review yet. |
| Erdős–Graham’s two-set permutation problem | Not formalized | [Written negative answer](../results/erdos-197-two-set-permutations/) to Erdős 197, with an [author audit](../results/erdos-197-two-set-permutations/AUDIT.md) and supplementary finite checks. No independent review. |
| Erdős’s logarithmic representation problem | Not formalized | [Written proof](../results/erdos-66-logarithmic-bases/) of the all-integers limit with [direct audit and finite checks](../results/erdos-66-logarithmic-bases/audit.md). No independent review. |
| Martins’s sharp counting question for minimal covering systems | Not formalized | Both limits in Question 6.7 have a [written proof](../results/erdos-1188-covering-systems/proof.md) and a [self-audit with a finite example](../results/erdos-1188-covering-systems/audit.md). |
| Minimal bases of orders four and five | Not formalized | [Written proof](../results/erdos-nathanson-simultaneous-orders/) for the pair four and five and uniform order after finite deletions. [Finite checks](../results/erdos-nathanson-simultaneous-orders/check.py) cover selected congruences and pair comparisons. Self-review only. |
| Ruzsa’s two-sided stability question at the proposed sublogarithmic rate | Not formalized | [Written proof](../results/ruzsa-slow-bases/) with author checks for the [proposed rate](../results/ruzsa-slow-bases/endpoint/review.md) and [smaller exponents](../results/ruzsa-slow-bases/audit.md). No independent review. |
| Ge–Lê’s polynomial essential-component problem | Not formalized | Written negative answer over every finite field, with deterministic constructions in vector spaces and the integers. [Author checks](../results/ge-le-essential-components/REVIEW.md). No independent review. |
| Grekos’s typical order problem | Not formalized | [Written proof](../results/grekos-typical-order/) of S(3) = 5. [Finite checks](../results/grekos-typical-order/check.py) exercise the prescribed sums and marked pair conditions. Self-review only. |
| Plagne’s asymptotic typical order problem | Not formalized | [Written proof](../results/grekos-order-growth/) with [finite checks](../results/grekos-order-growth/check.py). An [independent formalization report](../results/grekos-order-growth/REVIEW.md#attribution-and-concurrent-work) concerns the same limit via a different bound. Both new bounds and the simultaneous assertion here have only self-review. |
| Van Doorn–Liu–Tang’s eventual uniqueness question | Not formalized | [Written proof](../results/eventual-additive-complements/PROOF.md) of Question 5.1. [Author audit and finite checks](../results/eventual-additive-complements/REVIEW.md). No independent review. |
| Kneser’s theorem for rectangular lower density | Not formalized | A [written counterexample](../results/rectangular-kneser/PROOF.md) with [finite checks and a self-audit](../results/rectangular-kneser/REVIEW.md). No independent mathematical review. |
| Hegyvári’s conjecture | Not formalized | Proves strong completeness of the two-ray set across the remaining rational ratios that are not powers of two, with exact strong-completeness obstructions. |
| Cilleruelo’s infinite quasi-sum-Sidon question | Not formalized | [Written negative answer](../results/cilleruelo-infinite-quasi-sidon/README.md) for all prefixes of one increasing sequence. [Self-audit and finite checks](../results/cilleruelo-infinite-quasi-sidon/REVIEW.md). No independent review. |
| Ma–Tang’s random subset-sum threshold conjecture | Complete for the original conjecture | Exact real-log limsup, the written third-log correction and convergence on the mixed orders. The separate bounded-remainder refinements remain unformalized. [Lean scope](../results/ma-tang-random-subset-sums/FORMALIZATION.md) · [Exact receipt](../results/ma-tang-random-subset-sums/verification/limsup-receipt.json). |
| Johansen–Helleseth–Kholosha exponential-sum conjectures | Not formalized | Written proofs of the [Gold sum](../results/johansen-helleseth-kholosha/PROOF.md) and [companion identity](../results/johansen-helleseth-kholosha/COMPANION.md), with a [moment calculation](../results/johansen-helleseth-kholosha/CORRELATION.md). The [L-polynomial factorization](../results/johansen-helleseth-kholosha/FACTORS.md) holds for every index. Exact finite checks and author review only. |
| Féray’s conjugate-power word-measure conjectures | Partial Lean | Lean verifies the word identity, conditional factor counts, exponential cycle moment and cycle cutoff for both factors on the original uniform inputs. The mixing theorem, sharp rate and two cycle limits retain written proofs. [Theorems and review](../results/feray-conjugate-power-word/FORMALIZATION.md). |
| Buys–van den Heuvel–Kang’s average-degree occupancy conjecture | Not formalized | The [written proof](../results/buys-van-den-heuvel-kang-occupancy/PROOF.md) and [independent review](../results/buys-van-den-heuvel-kang-occupancy/REVIEW.md) cover Conjecture 12. Its [pointwise form](../results/buys-van-den-heuvel-kang-occupancy/POINTWISE.md) has a separate [rational certificate](../results/buys-van-den-heuvel-kang-occupancy/verify_pointwise.py). The [verifier](../results/buys-van-den-heuvel-kang-occupancy/verify.py) checks the score identities and both scalar inequalities on finite graphs. |
| Malen’s five-colour sphere question | Not formalized | [Written proof](../results/malen-five-sphere/proof.md) with [geometric checks](../results/malen-five-sphere/audit.md). |
| Regular-simplex sphere covering conjecture | Not formalized | The [four-dimensional argument](../results/simplex-sphere-cover/global.md) proves sharpness with a [stability estimate](../results/simplex-sphere-cover/stability.md). The [written disproof](../results/simplex-sphere-cover/proof.md) treats every ambient dimension at least five. The [exact script](../results/simplex-sphere-cover/verify.py) checks the constants and graph cases in dimension four, the deformation in dimensions four through nine and the cube construction in the [asymptotic result](../results/simplex-sphere-cover/limit.md). |
| Dall’Ara–Dumitrescu’s higher-dimensional cube covering question | Not formalized | [Written proof](../results/dallara-dumitrescu-cube-covering/PROOF.md), [independent review](../results/dallara-dumitrescu-cube-covering/REVIEW.md) and [exact finite witness checks](../results/dallara-dumitrescu-cube-covering/verify_lift.py). |
| Erdős–Galvin–Hajnal’s repeated-pair partition problem | Not formalized | The [written independence proof](../results/erdos-galvin-hajnal-repeated-pair-partition/PROOF.md) and [independent internal review](../results/erdos-galvin-hajnal-repeated-pair-partition/REVIEW.md) cover both directions of Problem 8/D and the simultaneous negative model for 8/C. The [finite checker](../results/erdos-galvin-hajnal-repeated-pair-partition/verify_amalgamation.py) tests amalgamation patterns. |
| Erdős–Galvin–Hajnal’s link-path partition problem | Not formalized | The [written proof](../results/erdos-galvin-hajnal-link-path-partition/PROOF.md) and [independent review](../results/erdos-galvin-hajnal-link-path-partition/REVIEW.md) establish both consistency directions. The [finite checks](../results/erdos-galvin-hajnal-link-path-partition/verify_encoding.py) exercise the pair coloring. The [companion density dichotomy](../results/erdos-galvin-hajnal-link-path-partition/density/) also has written review and finite checks. |
| Erdős–Galvin–Hajnal’s four-configuration avoidance problem | Not formalized | The [written CH and one-Cohen proofs](../results/erdos-galvin-hajnal-four-configuration-avoidance/CH-WITNESS.md) and the rainbow-model reduction give relative independence of Problem 9/C, with an [independent internal review](../results/erdos-galvin-hajnal-four-configuration-avoidance/REVIEW.md). The finite checkers cover the local path-selection and amalgamation lemmas only. |
| Erdős–Galvin–Hajnal’s half-overlap hypergraph problem | Not formalized | The [written proof](../results/erdos-galvin-hajnal-half-overlap-hypergraphs/PROOF.md) and [independent internal review](../results/erdos-galvin-hajnal-half-overlap-hypergraphs/REVIEW.md) cover all original widths. The [finite verifier](../results/erdos-galvin-hajnal-half-overlap-hypergraphs/verify_rectangles.py) checks rectangle intersections, odd trimming and monochromatic witnesses. |
| Erdős–Galvin–Hajnal’s rainbow-star girth problem | Not formalized | [Written disproof and sharpness construction](../results/erdos-galvin-hajnal-rainbow-star-girth/PROOF.md), [independent internal review](../results/erdos-galvin-hajnal-rainbow-star-girth/REVIEW.md) and [finite replay](../scripts/check_rainbow_star.py). |
| Erdős–Galvin–Hajnal’s continuum rainbow-star problem | Not formalized | [Written proof](../results/erdos-galvin-hajnal-continuum-rainbow-star/PROOF.md) and [independent review](../results/erdos-galvin-hajnal-continuum-rainbow-star/REVIEW.md) cover the exact continuum statement, cardinal transfer, balanced-biclique exclusion and abelian Cayley construction. |
| Zhang’s uncountable triple rainbow problem | Not formalized | [Written ZFC counterexample](../results/zhang-uncountable-triple-rainbow/PROOF.md) to both clauses of Question 5.5, from Todorčević’s square-bracket theorem, with an [independent internal review](../results/zhang-uncountable-triple-rainbow/REVIEW.md). The finite checker covers the matching rule only. |
| Lambie-Hanson–Uhrik’s disjoint-type guessing problem | Not formalized | Unranked later derivation after Ye’s earlier answer to Question 6.1 (Zenodo, 19 September 2026). The [written proof](../results/lambie-hanson-uhrik-disjoint-type-guessing/PROOF.md) and [independent internal review](../results/lambie-hanson-uhrik-disjoint-type-guessing/REVIEW.md) cover the independence of bounded-depth guessing. A [supplement](../results/lambie-hanson-uhrik-disjoint-type-guessing/STRONG-GUESSING.md) establishes a stationary-fiber form of strong guessing. The [orientation and coordinate thresholds](../results/lambie-hanson-uhrik-disjoint-type-guessing/ROLE-EXCHANGE-TAIL.md) also have reviewed written proofs. [Tail review and finite checks](../results/lambie-hanson-uhrik-disjoint-type-guessing/TAIL-REVIEW.md). Preservation after small and Cohen forcing has a [reviewed written proof](../results/lambie-hanson-uhrik-disjoint-type-guessing/SMALL-FORCING-REVIEW.md). |
| Erdős–Galvin–Hajnal’s Shelah-graph avoidance problem | Not formalized | The [proof](../results/erdos-galvin-hajnal-shelah-graph-avoidance/PROOF.md) gives the ZFC reduction and uses the original model theorems for the two directions. The [review](../results/erdos-galvin-hajnal-shelah-graph-avoidance/REVIEW.md) verifies the club argument, stationary refinement and consistency strength. |
| Erdős–Hajnal’s ordinal-square chromatic problem | Not formalized | [Written proof](../results/erdos-hajnal-ordinal-square-chromatic/PROOF.md) gives the exact order-type transfer in ZFC and uses two cited consistency theorems. The [order classification](../results/erdos-hajnal-ordinal-square-chromatic/MIXED-ORDER-SPECTRUM.md) assumes a cardinal-local witness. Existence in ZFC for the smaller chromatic number remains open. |
| Barrett–Evans–Hall–Kempton’s spectrally extreme graph conjecture | Not formalized | [Full proof](../results/barrett-evans-hall-kempton-se/PROOF.md) uses exact finite certificates for small simple endpoint graphs and analytic reduction to arbitrary real weights. |
| Fallat–Xing rank-two spread conjecture | Not formalized | [Proposed proof](../results/fallat-xing-spread/) with essential integer certificates, external computer-assisted dependencies and [self-audit](../results/fallat-xing-spread/REVIEW.md). No independent review. |
| Kostrykin–Makarov–Motovilov subspace perturbation conjectures | Not formalized | [Proposed proofs of both sharp thresholds](../results/kmm-subspace-perturbation/) with [self-review and supplementary checks](../results/kmm-subspace-perturbation/REVIEW.md). No independent review. |
| Abreu–Brondani–de Lima–Oliveira’s adjacency Nordhaus–Gaddum conjecture | Not formalized | The [written proof](../results/abreu-brondani-adjacency-nordhaus-gaddum/PROOF.md) and [independent review](../results/abreu-brondani-adjacency-nordhaus-gaddum/REVIEW.md) cover all orders and all equality cases. The [finite verifier](../results/abreu-brondani-adjacency-nordhaus-gaddum/verify.py) uses exact spectral calculations. |
| Kempton–Zaitzeff–Muthuprakash’s normalized Nordhaus–Gaddum conjecture | Not formalized | The independently reviewed [written proof](../results/normalized-nordhaus-gaddum/PROOF.md) treats all graph orders at least three and both density regimes. [Review](../results/normalized-nordhaus-gaddum/REVIEW.md) · [Rational verifier](../results/normalized-nordhaus-gaddum/verify.py). |
| Unit-distance colourings in three and four dimensions | Not formalized | The [three-space proof](../results/three-space-chromatic/ten.md) gives ten and the [four-space proof](../results/three-space-chromatic/fourteen.md) gives fourteen. Written proofs and finite checks. No independent review. |
| Heinig’s Andrásfai bipartification conjecture | Not formalized | The [written proof](../results/heinig-andrasfai-bipartification/PROOF.md) covers arbitrary vertex weights and all template ranks. [Review record](../results/heinig-andrasfai-bipartification/REVIEW.md). |
| Barrett–Evans–Hall–Kempton’s dandelion conjecture and connected-complement minimum | Not formalized | [Computer-assisted proof](../results/barrett-evans-hall-kempton-dandelion/CONNECTED-EXTENSION.md) with exact finite certificates and an all-orders equality classification throughout the connected complementary class. The [sharp-maximum corollary](../results/barrett-evans-hall-kempton-dandelion/SHARP-MAXIMUM.md) has a written deduction and exact small-order checks. [Independent review](../results/barrett-evans-hall-kempton-dandelion/CONNECTED-REVIEW.md). |
| Gyárfás–Sumner for edge-stable graphs and shift subgraphs | Not formalized | [Stable](../results/gyarfas-sumner-set-defined/edge-stable/PROOF.md), [geometric](../results/gyarfas-sumner-set-defined/algebraic/PROOF.md), [tuple](../results/gyarfas-sumner-set-defined/PROOF.md), [shift](../results/gyarfas-sumner-set-defined/shift/PROOF.md) and [Hasse](../results/gyarfas-sumner-set-defined/hasse/PROOF.md) proofs. |
| Erdős’s arbitrary-cardinal bipartization conjecture | Not formalized | [Written proof](../results/erdos-arbitrary-cardinal-bipartization/PROOF.md), [review](../results/erdos-arbitrary-cardinal-bipartization/REVIEW.md), and [finite regression checks](../results/erdos-arbitrary-cardinal-bipartization/). |
| Chen’s prescribed-parity exact-one-marker conjecture | Not formalized | [Written proof](../results/chen-prescribed-parity-exact-one-marker/PROOF.md), [independent mathematical review](../results/chen-prescribed-parity-exact-one-marker/REVIEW.md) and [finite routing checks](../results/chen-prescribed-parity-exact-one-marker/verify_annulus.py). |
| Chen’s parity-free exact-one-marker conjecture | Not formalized | [Written all-graphs proof](../results/chen-parity-free-exact-one-marker/PROOF.md), [independent mathematical review](../results/chen-parity-free-exact-one-marker/REVIEW.md) and [residual-flow replay](../results/chen-parity-free-exact-one-marker/verify.py). |
| Larsson–Saha–Yokoo’s periodicity and Gurvich–Vyalyi’s semilinearity conjectures | Not formalized | Repository verification covers the [written theorem](../results/planar-subtraction-games/PROOF.md), [independent review](../results/planar-subtraction-games/REVIEW.md) and [finite checks](../results/planar-subtraction-games/check_planar_game.py). The contributor reported a separate Lean 4.19 build in the [source audit](../results/planar-subtraction-games/AUDIT.md). |
| Cameron–Clow’s claw-free path-perfect conjecture | Not formalized | [Three-branch edge-dominating-trail obstruction](../results/cameron-clow-claw-free-path-perfect/PROOF.md); [explicit witness and edge-deletion colorings](../results/cameron-clow-claw-free-path-perfect/verify.py). |
| Cameron–Clow’s 2K₂-free path-perfect conjecture | Not formalized | [Two-clique transversal obstruction](../results/cameron-clow-twok2-free-path-perfect/PROOF.md); [explicit witnesses and vertex-deletion colorings](../results/cameron-clow-twok2-free-path-perfect/verify.py). |
| Cameron–Clow path-perfectness with a forbidden path and three isolates | Not formalized | [Cut criterion](../results/cameron-clow-path-perfect-cut/TRACEABILITY-CUT.md) and [ten-color partial result](../results/cameron-clow-path-perfect-cut/TEN-COLORS.md) with [finite checks](../results/cameron-clow-path-perfect-cut/verify.py). |
| Cameron–Clow’s co-diamond path-perfect conjecture | Not formalized | [Path stitching and Hall criterion](../results/cameron-clow-co-diamond-path-perfect/PROOF.md); [endpoint-pattern and path-construction checks](../results/cameron-clow-co-diamond-path-perfect/verify.py). |
| Gajser–Mohar’s polynomial normal-cover conjecture | Not formalized | [Two written upper bounds and a sharp-degree tree family](../results/gajser-mohar-polynomial-normal-cover/PROOF.md); [small exact checks](../results/gajser-mohar-polynomial-normal-cover/verify.py). |
| de Berg–Sadhukhan–Spieksma’s one-stable domination conjecture | Not formalized | [Counting proof and sharp order of growth](../results/de-berg-sadhukhan-spieksma-one-stable-domination/PROOF.md); [exhaustive small-prefix checks](../results/de-berg-sadhukhan-spieksma-one-stable-domination/verify.py). |
| de Berg–Sadhukhan–Spieksma’s stable domination threshold | Not formalized | [Recourse lower bound and degree-two block algorithm](../results/de-berg-sadhukhan-spieksma-stable-domination-threshold/PROOF.md); [path-gadget and block checks](../results/de-berg-sadhukhan-spieksma-stable-domination-threshold/verify.py). |
| Fernandes et al.’s two-token chromatic conjecture | Complete for Conjecture A.1 | [Lean](../lean/Conjectures/FernandesTwoTokenChromatic.lean) builds the eleven-vertex graph from the five cycle factors and proves it is connected and not complete, with `χ(G) = 6` and `χ(F₂(G)) = 5`. It refutes both the only-if direction and the two-sided classification over all finite graphs. The supplementary [join family](../results/fernandes-two-token-chromatic/JOINS.md) is not formalized. |
| Chen’s diameter bound for neighbor counts | Not formalized | [Written proof](../results/chen-diameter-conjecture/PROOF.md) and [author audit](../results/chen-diameter-conjecture/REVIEW.md). Finite tests of transport and variance identities. No independent mathematical review. |
| Xu–Zhou’s diameter–Laplacian conjecture | Complete for Conjecture 1.1 | Lean proves the original all-parameter bound for the actual connected simple graph and the closed interval, with eigenvalue multiplicity. It also proves attainment for unbounded `c` using `4*t+1` layers and `t` doubled layers. [Lean scope](../results/xu-zhou-laplacian-diameter/FORMALIZATION.md). |
| Han’s simultaneous spherical-harmonic saturation question | Not formalized | Constructs one real orthonormal basis per degree attaining both sharp Lᵖ growth regimes for every basis vector simultaneously. |
| Steinerberger’s closed-geodesic compactness problem | Not formalized | [Written hyperbolic nonattainment proof](../results/steinerberger-closed-geodesic-compactness/HYPERBOLIC.md) and positive attainment theorems for flat manifolds, bi-invariant Lie groups and symmetric or Besse products, with an [independent internal review](../results/steinerberger-closed-geodesic-compactness/REVIEW.md). No Lean formalization. |
| Steinerberger’s small-average eigenfunction norm question | Not formalized | Refutes the proposed near-linear lower bound and constructs real spherical bases with optimal aggregate and per-mode L¹ sizes. |
| Steinerberger’s one-sided delay rigidity conjecture | Not formalized | Unranked later derivation after Garzón–Madrid (arXiv:2610.24953). The written proof gives an explicit smooth periodic counterexample and the exact least-period classification. No Lean formalization. |
| Klotz’s logarithmic density question for one linear equation | Not formalized | [Written proof](../results/klotz-linear-equation/proof.md) for homogeneous Diophantine equations with repetitions. [Verification and scope](../results/klotz-linear-equation/audit.md). No independent review. |
| Pomerance–Sárközy’s fluctuation conjecture | Partial | The quarter-root Gaussian law and the square-root convergence in probability hold for the original count on the full uniform sample. The written proof supplies the single density-one set and the second-moment asymptotic. [Lean scope](../results/pomerance-sarkozy-fluctuations/FORMALIZATION.md#headline-arithmetic-limits). |
| Ulas’s disjoint-block square-product conjecture | Complete | Original Conjecture 4 and the stronger common-length theorem at every positive length. The nine-module strict build, owned-declaration axiom audit, and kernel replay passed. [Scope](../results/ulas-disjoint-square-blocks/FORMALIZATION.md) · [Receipt](../results/ulas-disjoint-square-blocks/verification/receipt.json). |
| Kotrbčík et al.’s double-torus coloring question | Not formalized | [Direct counterexample](../results/grunbaum-even-double-torus/README.md) with a second Codex review. The [minimum proof and finite map classification](../results/grunbaum-even-double-torus/EVEN-AUDIT.md) use computer assistance. The extensions have self-review only. No external review. |
| Kovalev’s linear Lipschitz clustering questions | Not formalized | Constructs convex-hull-preserving finite-subset retractions with a dimension-free linear Lipschitz bound, uniformly for every target size. |
| Revised Tan–Zhou conjecture | Complete | Exact Hausdorff dimension with unreduced Lüroth denominators and every lower order, including zero and infinity. Strict compilation, all-owned axiom audit, and stock-kernel replay passed. [Lean formalization](../results/revised-tan-zhou-luroth/FORMALIZATION.md) · [local receipt](../results/revised-tan-zhou-luroth/verification/receipt.json). |
| Mauldin’s circle subgroup problem | Not formalized | [Written construction](../results/mauldin-circle-origami/PROOF.md) and [self-audit](../results/mauldin-circle-origami/REVIEW.md) with a finite check of the covering rules. No independent review. |
| Simmons–Weiss’s Hausdorff-measure question | Not formalized | Proves natural-Hausdorff-almost-sure non-bad approximation after every irrational translate of a bounded continued-fraction Cantor set. |
| Gravgaard–Lee’s mixed Lüroth sumset conjecture | Complete | Proves that the mixed bounded-digit Lüroth sum represents every residue modulo one, with an explicit ordinary interval in the sum. |
| Gravgaard–Lee’s large-digit Lüroth sumset conjecture | Complete | Gives a positive-length ordinary sum interval for every lower digit threshold, using two expansions whose combined digits strictly increase. |
| Gravgaard–Lee’s Lüroth diameter question | Complete | Exact positive sum hull for actual infinite expansions and the exact threshold for coverage modulo one. The strict build, owned-declaration axiom audit, and stock-kernel replay passed. [Lean formalization](../results/gravgaard-lee-diameter-condition/FORMALIZATION.md) · [local receipt](../results/gravgaard-lee-diameter-condition/verification/receipt.json). |
| Gravgaard–Lee’s mixed upper/lower Lüroth conjecture | Complete | Exact interval equality and original modulo-one conclusion for every k≥2, with actual infinite upper/lower expansions. All 12 strict sources, the complete axiom audit and exact stock replay passed. [Scope](../results/gravgaard-lee-upper-lower-luroth/FORMALIZATION.md) · [Receipt](verification/lean-gravgaard-lee-upper-lower-complete-20261124-162051/receipt.json). |
| Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement conjecture | Partial | Lean checks the actual direct and skew displacement shifts, diagonal fiber counts, and the separation of distinct children at skew nodes. Lean constructs the alternating tree permutations and verifies the finite spine-record counts. Lean checks the exact tree enumeration, critical weights, and conditional transfer from finite record probabilities. The asymptotic and almost-sure hit arguments remain. [Scope and receipt](../results/separable-derangements-limit/FORMALIZATION.md). |
| Dougherty-Bliss–Galván–Polley–Shuster’s separable derangement asymptotic conjecture | Not formalized | Refutes every proposed fixed power exponent by exact finite two-branch counting and saturation of the occupation loss. |
| Fan’s interval Riesz capacity-ratio conjecture | Not formalized | Proves the full negative-exponent conjecture and the nontrivial one-dimensional Clark–Laugesen range, with equality conditions. |
| McNamara–Steingrímsson’s interval rank-unimodality conjecture | Complete | Original Conjecture 9.4, with the exact three literal rank counts and strict dip. [Lean proof and receipt](../results/mcnamara-steingrimsson-rank-unimodality/FORMALIZATION.md). |
| Shumyatsky’s conjugate prime-spectrum conjecture | Partial | Lean proves the exact finite-group statement under four explicit finite-simple-group automorphism and generation inputs. It checks the abelian and nonabelian reductions, actual factor actions, local lifts under those hypotheses, and Gaschütz’s lifting lemma. [Scope and receipts](../results/shumyatsky-conjugate-prime-spectrum/FORMALIZATION.md). |
| Elizalde–Rivera–Zhuang’s big-descent Schur-positivity conjecture | Not formalized | The [all-degree written proof](../results/erz-big-descent-schur/PROOF.md) includes the exact longest-increasing-subsequence refinement. Two [exact checkers](../results/erz-big-descent-schur/AUDIT.md) accompany the proof. |
| Chern–Fu–Lin’s joint Eulerian equidistribution conjecture | Not formalized | Proves the joint descent and inverse-descent equidistribution of Conjecture 6.2 at every length by exact formal generating functions. |
| Dukes’s revstack interlacing conjecture | Partial | Lean proves the literal Eulerian enumeration for every order at least three and the first strict root interlacing transition. The uniform root estimates remain in the written proof. [Lean scope](../results/dukes-revstack/FORMALIZATION.md). |
| Claesson–Dukes–Steingrímsson’s stack-sorting conjecture | Not formalized | The [computer-assisted proof](../results/claesson-dukes-steingrimsson-stack-sorting/PROOF.md) covers every order at least eight. The [replay](../results/claesson-dukes-steingrimsson-stack-sorting/verify.ps1) regenerates the finite coefficient table and checks the exact polynomial identity and the small orders. |
| Almirón–Moyano-Fernández’s Wilf-module questions | Complete | Lean proves the threshold-two counterexample family, all six normalized module clauses, the gap-antichain classification and the exact thresholds over every two-generated semigroup. [Scope and receipt](../results/almiron-moyano-wilf-module-questions/LEAN.md). |
| Defant–Engen–Miller’s Lassalle refinement conjecture | Partial | Lean checks all 53 base rows, the eventual interval and error bounds, and the Bessel root bracket. The exact permutation conjecture follows conditionally on the count bridge and classical Bessel product data. [Lean scope](../results/defant-engen-miller-lassalle/FORMALIZATION.md). |
| Sagan–Wilson’s plactic centralizer conjecture | Not formalized | Proves eventual stability of all plactic centralizers of powers, with an alphabet-only cutoff independent of word length. |
| Sagan–Wilson’s plactic coefficient-mode conjecture | Partial | Lean disproves Conjecture 7.3(d) from the insertion tableaux of actual centralizing words. For length ten the fifth and sixth binomial coefficients are 75,095 and 88,704. The asymptotic mode theorem remains in the written proof. [Lean scope](../results/sagan-wilson-plactic-mode/FORMALIZATION.md) |
| Juhnke’s arbitrary-step lattice-path log-concavity conjecture | Complete | Log-concavity and unimodality of the literal original path counts for every dimension `d ≥ 2` and every step count. All 18 modules passed strict compilation, the all-owned audit (577 declarations, 502 theorems), and stock-kernel replay. [Scope and receipt](../results/juhnke-lattice-paths/LEAN-AUDIT.md). |
| Athanasiadis–Chapoton’s polar preorder duality conjecture | Complete | Lean proves Conjecture 6.2 for every finite preorder. The actual polar dilates have equivalent lattice-point sets, hence equal Ehrhart series and numerators. The real transfer is a positively homogeneous homeomorphism. [Lean scope](../results/athanasiadis-chapoton-polar-duality/FORMALIZATION.md) |
| Gawron–Miska–Ulas’s Thue–Morse valuation conjecture | Complete | Lean proves the literal disproof of Conjecture 5.2 using exponent 17 and verifies the aligned family for every k ≥ 11. All three modules passed strict compilation, the all-owned axiom audit and stock-kernel replay. [Lean](../lean/Conjectures/ThueMorseValuation.lean) · [Local receipt](../docs/verification/lean-thue-morse-valuation-20261124/receipt.json). |
| Sobolewski–Ulas’s binary-partition exception regularity conjecture | Partial | Lean proves the exact source-layer power-of-two obstruction, all actual partition congruences, and inclusion in the exception set. The converse of Legendre’s criterion and the Cobham–Durand implication remain external. [Lean scope](../results/sobolewski-ulas-exception-regularity/FORMALIZATION.md). |
| Gawron–Ulas’s partition-sign nonperiodicity conjecture | Complete for the original conjecture | Lean proves non-eventual periodicity of the signs for parts congruent to 1 modulo 3. The stronger sign assertions on every index progression and for other part moduli remain in the written proof. [Lean scope and receipt](../results/gawron-ulas-partition-signs/FORMALIZATION.md). |
| Steinerberger’s greedy-energy Fourier conjecture | Complete | An actual infinite van der Corput sequence satisfies the greedy rule and violates every eventual logarithmic bound for the stated weighted absolute Fourier sum. Four modules, complete owned/private axiom audit and stock-kernel replay; sharp-constant and all-tie-breaking supplements remain unformalized. |
| Ćurgus–Mascioni’s Fréchet root-matching extremizer question | Partial: nonuniqueness counterexample | Every quadratic has a matching of cost at most one and a continuum of pairwise inequivalent quadratics attain it. General attainment and the cubic comparison are not formalized. [Lean scope](../results/curgus-mascioni-frechet/FORMALIZATION.md). |
| Chern–Fu–Lin’s three-statistic equidistribution conjecture | Complete | For every length and prescribed set of left-to-right minimum positions, Lean equates the fibres of the right-to-left maximum count and inverse descent count on the two literal classes. [Theorem and verification](../results/chern-fu-lin-three-statistic/FORMALIZATION.md). |
| Gawron–Miska–Ulas’s Thue–Morse sign-density conjecture | Complete disproof of original Conjecture 5.8 | Stabilized coefficients of the actual infinite formal product, nonvanishing, signed-block identities, both cardinality bounds for every finite prefix, infinitude and nonzero lower density. Strict compilation, all-owned audit (250 declarations, 212 theorems, 119 private declarations), and independent replay of all three modules passed. The stronger exact-density theorem is separate. [Scope and receipt](../results/gawron-miska-ulas-thue-morse-sign-density/LEAN.md). |
| Fan–Tringali’s power-monoid length-set conjecture | Complete original 2018 conjecture | Both power monoids of every Dedekind-finite monoid with infinitely many distinct positive powers, and the exact reduced natural-number system. All 18 modules passed strict source builds, the complete declaration/axiom audit and stock kernel replay. Survey irreducibles, multiplicities and relative cancellativity remain unformalized. [Scope](../results/fan-tringali-power-monoid-lengths/LEAN.md). |
| Sokal’s Apéry moment threshold | Partial | Lean excludes every parameter with 0 < x ≤ 1/40 and an open neighborhood of one quarter. It checks the moment continuation and the lower-endpoint obstruction under the torus transform identity. The identity and the saddle cusp remain unformalized. [Lean scope](../results/sokal-apery-moment-threshold/FORMALIZATION.md) |
| Burstein’s descent-top shape-Wilf conjecture | Complete | Both original conjectures fail on one valid Ferrers board with suffix 1. The stronger every-suffix construction is written only. |
| Burstein’s A218225 enumeration conjecture | Complete | Both previously unresolved avoidance classes `X = Av(2134, 42153, 24153)` and `Y = Av(2143, 42135, 24135)` are proved literally equinumerous for every `n : ℕ`, with common nonempty generating series uniquely satisfying `P = (1 + P)(x + (1 - x)P^2)`. Six-module strict build, 815-declaration all-owned axiom audit, and stock-kernel replay passed. [Lean scope and receipt](../results/burstein-a218225-enumeration/FORMALIZATION.md). |
| Steinerberger’s quantitative Feldheim-tail conjecture | Complete for both original conjectures | The actual absolutely continuous unbounded nonnegative law violates both proposed ratio bounds for every positive threshold, with its actual expectation and median. All four modules passed strict compilation, the audit of 103 owned declarations (92 theorems), and stock-kernel replay. The smoothing, all-parameter, strict log-concavity, and rate supplements remain unformalized. [Scope and receipt](../results/steinerberger-feldheim-tail/LEAN-AUDIT.md). |
| Benfield–Lippard’s stable Waring-gap symmetry conjecture | Complete | Lean proves a single cutoff at each exponent 64 and 128, together with the largest gap, a reflected pair and the strict cardinality defect. [Lean scope and receipts](../results/benfield-lippard-waring-gap-symmetry/LEAN.md). |
| Benfield–Lippard’s stable Waring-gap parity conjecture | Partial for the source formulation | Both parities for the pointwise gap set for every exponent at least two. The written proof connects the set to uniform stabilization. |
| Heim–Neuhauser–Tröger’s plane-partition polynomial Turán conjecture | Complete | Lean proves strict Turán for every real parameter at least 1 and every index at least 12. The finite coefficient check ends at 250 and the uniform Fourier proof starts at 251. [Lean scope](../results/heim-neuhauser-troeger-plane-partition-turan/FORMALIZATION.md). |
| Heim–Neuhauser’s plane-partition polynomization conjecture | Complete | Lean proves strict consecutive-root decrease for every positive index when the parameter exceeds 5 and from index 6 for every real parameter at least 1. At index 1 the threshold 5 is sharp. [Lean scope](../results/heim-neuhauser-plane-partition-polynomization/FORMALIZATION.md). |
| Heim–Neuhauser’s ordinary D’Arcais root conjecture | Partial | Lean proves the root comparison for indices 6–50 at every real parameter at least one. It constructs the unique positive saddle, proves Fourier inversion for the ordinary coefficients, and reduces strict log-concavity at every index from 501 onward to two explicit inequalities. [Lean scope](../results/heim-neuhauser-ordinary-darcais-root/FORMALIZATION.md) |
| Charlton et al.’s distinct D’Arcais zeros question | Not formalized | Infinitely many distinct right-half-plane zero values via scaled entire limits, with the inverse-index scale on a positive-density family. Prior non-Hurwitz theorem credited. |
| Bonfioli’s double-angle tiling conjecture | Not formalized | [Written disproof](../results/erdos-634-double-angle/) and [exact checks of two dissections](../results/erdos-634-double-angle/REVIEW.md). No independent review. |
| Lángi–Wang’s disk-average question for convex tilings | Not formalized | Written proofs of the disk-average bounds and logarithmic-density theorem. A floating-point check covers one stage of the construction. [Scope](../results/langi-wang-convex-tiling/) |
| Blanco–Criado–Santos on cosimple zonotope containment | Not formalized | [Written proof and grid checks](../results/cosimple-zonotope-containment/). |
| Bétermin’s FCC/BCC cold-spot conjecture | Not formalized | All-scale analytic proof with full equality cases and correction of the printed BCC coordinate. Numerical diagnostic not used in the proof. |
| Meylender–Thalmaier’s truncated-square conjecture | Partial | Lean proves the exact Lebesgue areas and maximal four-shape covering scales of the parallelogram and rational pentagon, and the strict comparisons with the source’s trapezoid formula. The first comparison also holds near the boundary for every first truncation leg. Identifying this scale with symplectic capacity and proving the full strict bound for every convex body remain open in Lean. [Scope and receipt](../results/meylender-thalmaier-truncated-square/FORMALIZATION.md). |
| Rossi’s permutohedron characteristic-polynomial conjecture | Complete for Conjecture 6.16 | Lean proves the all-length original equivalent rank enumerator, counting every ordered face, and the exact positive characteristic root split for Rossi’s signed face sum. The q-deformation and a separate re-proof of the evaluated Möbius formula are outside scope. [Proof and receipt](../results/rossi-permutohedron-roots/FORMALIZATION.md). |
| Ferroni–Higashitani’s first-three interior Ehrhart question | Complete for Question 5.12(a) | The actual dimension-170 IDP lattice polytope has strict failure at the three negative evaluations of its unique Ehrhart polynomial. [Lean scope](../results/ferroni-higashitani-early-interior-ehrhart/FORMALIZATION.md). |
| Ferroni–Morales–Panova’s cylindric Ehrhart-positivity conjecture | Partial: relaxed-seam counterexamples | Both unpinned vertical-edge conventions contradict positivity. Standard-boundary positivity remains written only. [Lean scope](../results/fmp-cylindric/FORMALIZATION.md). |
| Braun–Bruegge’s bicyclic facet conjectures | Complete | Lean proves the geometric facet maximum for every bicyclic order at least four, and the exact theta optimizer for every order at least ten, including uniqueness up to permuting paths. [Formalization and receipt](../results/braun-bruegge-bicyclic-facets/FORMALIZATION.md). |
| Braun–Bruegge’s minimum facet conjecture | Complete for Conjecture 2(3)–(4) | Actual geometric facets, exact even and odd minimum counts, attainment and uniqueness up to graph isomorphism. The 19-module scoped build, all-owned axiom audit and pinned replay passed. The fixed-matching-number refinement remains a written supplement. [Lean scope](../results/braun-bruegge-minimum-facets/FORMALIZATION.md) |
| Cyrusian–Kaplan’s ordinarization quasipolynomial question | Complete | Lean proves exact degree `2r` in every residue on all positive genera and eventual strict increase for each fixed positive ordinarization number. [Scope and receipts](../results/cyrusian-kaplan-ordinarization/FORMALIZATION.md). |
| Coulangeon–Lazzarini’s two-shell conjecture | Complete | The real dimension-ten counterexample and the elementary arbitrary-delay family. Orthogonal indecomposability and height extensions remain open in Lean. |
| Alexandersson’s parking-function excedance conjecture | Complete | Lean proves the marked counting recurrence and its bijection with actual parking words, identifies the exact length-17 coefficient row, and proves the existence of a nonreal root. [Lean scope](../results/alexandersson-parking-excedance/FORMALIZATION.md) |
| Tom–Vailaya’s weighted trace conjecture | Partial | Lean verifies the finite-color trace under literal endpoint closure with directed arc multiplicity, loop vanishing, the matrix product for endpoint gluing, the edge transfer, independence of the weighted path test rows, the path action, symbolic color-basis invertibility, the conditional trace comparison, and endpoint reflection. The general forest-triple matrix identification remains written. [Lean scope](../results/tom-vailaya-weighted-trace/FORMALIZATION.md). |
| Csordas–Vishnyakova conjecture | Complete | Original Conjecture 3.6, including all real arguments and all Taylor orders, with the actual approximation definition. [Lean scope](../results/csordas-vishnyakova/FORMALIZATION.md) · [Exact receipt](../results/csordas-vishnyakova/verification/lean-receipt.json). |
| Cardon–Forgács–Piotrowski–Sorensen–White conjecture | Complete: Question 6.1 and uniform small-damping obstruction | Lean checks the exact cubic at p = 3 and proves failure throughout a small positive-damping interval for each real p > 2. [Scope and source](../results/cardon-zero-sector/LEAN.md). |
| Brown–Cameron’s independence-root sector and stability problems | Not formalized | The [written proof](../results/brown-cameron-stability/PROOF.md) gives limsup lower bounds for right-half-plane roots and failure of log-concavity. The [exact checks](../results/brown-cameron-stability/REVIEW.md#reproducible-checks) are corroboration, not part of the proof. |
| Frankl–Gehér–Sagdeev–Tóth’s strictly convex coloring conjecture | Not formalized | [Written proof](../results/frankl-geher-sagdeev-toth-strict-convexity/PROOF.md) and [independent review](../results/frankl-geher-sagdeev-toth-strict-convexity/AUDIT.md). Exact arithmetic checks are supplementary. |
| de Joannis de Verclos’s projective rigidity conjecture | Not formalized | [Written proof](../results/de-verclos-projective-rigidity/PROOF.md) and [independent review](../results/de-verclos-projective-rigidity/AUDIT.md). Exact arithmetic checks are supplementary. |
| Byrne–Tait’s odd-length Sidon-set question | Complete | The [Lean proof](../lean/Conjectures/ByrneTaitOddSidon.lean) gives the explicit density estimate and the uniform gap for finite groups with an abelian subgroup of bounded index, for every word length at least two. [Kernel replay and axiom audit](../results/byrne-tait-odd-sidon/verification/receipt.json). |
| Nathanson’s linear-form Sidon systems conjecture | Complete | Lean proves all three original questions, the lower bound from the two largest absolute coefficients, the finite upper bound with the common coefficient divisor, and the exact bilinear limit for every choice of nonzero signed coefficients. [Lean scope](../results/nathanson-sidon-systems/FORMALIZATION.md). |
| Fiscus–Hurlbert–Myzelev–Pence grid conjecture | Complete | Lean proves that Player 1 wins on the 14-vertex ladder, verifies all 16,384 positions and identifies all four winning openings. [Lean scope](../results/fiscus-grid-game/FORMALIZATION.md). |
| En Gad–Yaakobi–Jiang–Bruck constant-weight strong WOM coding problem | Not formalized | The [written proof](../results/constant-weight-strong-wom/PROOF.md) proves the capacity and polynomial complexity guarantees. A [reference implementation](../results/constant-weight-strong-wom/verify.py) checks exact-weight encoding and recovery. |
| Mihaila–Thornburgh’s APN power exclude-multiplicity problem | Not formalized | Written proofs for [all APN powers](../results/dobbertin-exclude-multiplicities/ALL-POWERS.md) and the [Dobbertin sharp leading term](../results/dobbertin-exclude-multiplicities/PROOF.md) with [finite checks](../results/dobbertin-exclude-multiplicities/AUDIT.md). [Vertical count](../results/dobbertin-exclude-multiplicities/TRANSFER.md) for all Dobbertin powers. |
| Edel–Pott’s APN switching invariant problem | Not formalized | [Written classification and invariant](../results/inverse-apn-switching/PROOF.md) with [small-field rank checks](../results/inverse-apn-switching/AUDIT.md). |
| Degree and girth in Terwilliger’s finiteness conjecture | Not formalized | Written [amenable case at girth at least five](../results/terwilliger-graph-finiteness/GAP.md), partial theorems [across girths](../results/terwilliger-graph-finiteness/SCALES.md) and for [two](../results/terwilliger-graph-finiteness/TWO.md), [six](../results/terwilliger-graph-finiteness/SIX.md) and [seven](../results/terwilliger-graph-finiteness/PROOF.md) common neighbors, with [finite checks](../results/terwilliger-graph-finiteness/FOUR.md) and a [self-audit](../results/terwilliger-graph-finiteness/REVIEW.md). No independent review. |
| Erdős–Graham odd-cycle Ramsey ratios | Not formalized | The [written construction](../results/erdos-554-odd-cycle-ratios/triangle.md) gives the seven-cycle limit. There is also a [new five-cycle upper bound](../results/erdos-554-odd-cycle-ratios/five.md). The script checks adaptive guesses, a colouring on 108 vertices and all labelled six-vertex graphs without five-cycles. The five-cycle comparison remains open. |
| The Steiner triple system sail problem | Complete | Lean proves the uniform count, existence from order 84, the limiting lower density of 1/49, the one-color disjoint packing with limiting lower rate 1/4802, and the fixed disjoint-union Ramsey consequence. [Lean theorems and verification receipt](../results/steiner-triple-system-sail/FORMALIZATION.md). |
| Fractional general position conjecture for square grids | Not formalized | The [written proof](../results/fractional-general-position-square-grids/PROOF.md) constructs the exact minimum fractional geodesic cover for every square grid. [Exact checker](../results/fractional-general-position-square-grids/verify.py). |
| Bukh’s algebraically independent distance conjecture | Not formalized | The [planar disproof](../results/bukh-independent-distances/planar.md) and [growth theorem](../results/bukh-independent-distances/growth.md) use rigidity. A separate [finite disproof](../results/bukh-independent-distances/finite.md) works in dimension three. |
| Erdős’s one-third pinned-distance conjecture | Complete | Lean proves that, for every sufficiently large planar set with no three collinear or no four cocircular, the average and the maximum number of distinct positive distances from a site both exceed one third of the set size by a fixed positive proportion. The same constants work under either hypothesis. [Proof correspondence](../results/erdos-general-position-pinned-distances/FORMALIZATION.md). [First proof](../results/erdos-general-position-pinned-distances/PROOF.md) · [Arbitrary-collinearity proof](../results/erdos-general-position-pinned-distances/ARBITRARY-COLLINEARITIES.md) · [Review and finite checks](../results/erdos-general-position-pinned-distances/UNRESTRICTED-REVIEW.md). The [site-centered partial results](../results/erdos-general-position-pinned-distances/README.md#circles-centered-at-sites) include [active bisector concentration and a rate for the sampled hull](../results/erdos-general-position-pinned-distances/CONE-EXPANSION.md). The linked page gives the written arguments, reviews and finite checks. These site-centered results have no Lean verification. |
| Cioba–Savvas shutout number conjecture | Complete for the global degree bounds | Lean proves the exponential degree lower bounds for the immediate shutout and free-star games over arbitrary finite simple graphs. [Scope and replay](../results/cioba-savvas-shutout-number/FORMALIZATION.md). |
| Mobile general position complexity | Not formalized | The [written proof](../results/mobile-general-position-complexity/PROOF.md) gives PSPACE-completeness for ordinary, fixed-start, and completely mobile thresholds at diameter two. [Exact move checker](../results/mobile-general-position-complexity/verify.py). |
| Misère Domination Game | Not formalized | The [written proof](../results/misere-domination-game/PROOF.md) gives exact congruences for paths and cycles and solves impartial misère octal 0.337. [Independent game checker](../results/misere-domination-game/verify.py). |
| Plambeck–Siegel infinite quotient conjecture for 0.3312 | Not formalized | [Written transfer proof](../results/plambeck-siegel-03312/PROOF.md) and [exact recurrence certificate](../results/plambeck-siegel-03312/verify.py) prove infinitude. |
| Liang’s 0.3123 slice problem | Not formalized | [Written transfer proof](../results/liang-03123-slice/PROOF.md) and [exact certificate](../results/liang-03123-slice/verify.py) solve Open Problem 6.2. |
| Liang’s slice-period conjecture | Not formalized | [Exact transfer proof](../results/liang-slice-period/PROOF.md) and [certificate](../results/liang-slice-period/check.py) refute Conjecture 4.3 with an unbounded family. |
| Builder–Blocker general position complexity conjecture | Not formalized | The [written proof](../results/builder-blocker-general-position-complexity/PROOF.md) establishes PSPACE-completeness for both starters at diameter two. [Exact minimax checker](../results/builder-blocker-general-position-complexity/verify.py). |
| Permutation digraph general position conjecture | Not formalized | The [written proof](../results/permutation-digraph-general-position/PROOF.md) refutes equality on the entire stated parameter range. [Directed-distance checker](../results/permutation-digraph-general-position/verify.py). |
| General position number of oriented trees | Not formalized | The [written proof](../results/general-position-oriented-trees/PROOF.md) gives a chain-partition formula and a linear-time recurrence. [Independent checker](../results/general-position-oriented-trees/verify.py). |
| Chandran–Di Stefano–Haritha–Thomas–Tuite general-position conjecture | Not formalized | The [written proof](../results/general-position-nordhaus-gaddum/PROOF.md) establishes both general-position clauses in every order. An [exact regression checker](../results/general-position-nordhaus-gaddum/verify.py) tests the constructed partition in the original metric. |
| The lower oriented general position NP-hardness conjecture | Not formalized | The [written proof](../results/lower-oriented-general-position-np-hardness/PROOF.md) establishes NP-completeness, including for planar bipartite two-leaf graphs cubic elsewhere. [Exact checker](../results/lower-oriented-general-position-np-hardness/verify.py). |
| Oriented general position spectrum nonconstancy conjecture | Not formalized | The [written proof](../results/oriented-general-position-spectrum-nonconstancy/PROOF.md) gives two separating orientations for every graph with a vertex of degree at least two. [Executable regression](../results/oriented-general-position-spectrum-nonconstancy/verify.py) tests the witnesses. |
| Welton–Khudairi–Tuite lower general position product conjecture | Not formalized | The [written proof](../results/welton-khudairi-tuite-lower-gp-product/PROOF.md) gives an infinite family with unbounded factor lower general position numbers and a six-vertex maximal set in the product. The [exact regression](../results/welton-khudairi-tuite-lower-gp-product/verify.py) checks the construction by shortest paths. |
| Chandran–Di Stefano–Haritha–Thomas–Tuite monophonic product conjecture | Partial | Lean verifies the 45-vertex counterexample, the exact color counts 20 and 27, and the complement count for every prism length. The original graph’s all-order color formula remains in the written proof. [Formal proof and verification receipt](../results/monophonic-product-nordhaus-gaddum/FORMALIZATION.md). |
| Mallik–Diwan–Kothari degree-count conjecture | Complete | Lean constructs a minimal extendable bipartite counterexample for every stated even order and verifies its exact edge and degree counts. Explicit permutations identify the original 16-vertex search witness with the smallest family member. [Lean theorems and verification receipt](../results/mallik-diwan-kothari-degree-count/FORMALIZATION.md). |
| Asgarli–Ghioca–Yip blocking-pencil problem | Complete for the stated pencil and all-graph bounds | Lean proves `regularOrderingEstimate`, `missing_lines` and `pencil_bounds` with no geometric hypothesis. [Scope and replay](../results/asgarli-ghioca-yip-blocking-pencil/FORMALIZATION.md). |
| Erdős–Pach on rare distances | Not formalized | Written power bound and all-orders criteria under incidence hypotheses, with finite geometric checks. [Power bound](../results/erdos-132-rare-distances/REVIEW.md) and [incidence criteria](../results/erdos-132-rare-distances/middle-audit.md). |
| Erdős 158 on infinite sets with at most two representations | Not formalized | [Uniform counting exponent and digit restriction](../results/erdos-158-two-representations/README.md) with finite integer checks. The square-root question remains open. |
| Erdős–Gyárfás point-degree spectrum conjecture | Complete | Lean bounds the degree spectrum in nontrivial finite linear spaces, rules out the proposed square-root deficit and proves the same bound for real planar sets of at least three points. [Lean scope](../results/erdos-gyarfas-point-degree-spectrum/FORMALIZATION.md). |
| Gyárfás’s nearly bipartite graph conjecture | Not formalized | [Five-vertex bound](../results/gyarfas-nearly-bipartite/PROOF.md) for all nearly bipartite graphs. Written proof with essential finite [checks](../results/gyarfas-nearly-bipartite/AUDIT.md#reproduction). |
| Gyárfás’s planar degree-repetition problem | Complete | For every order from 16, Lean constructs noncollinear rational points in the real plane, proves optimal maximum degree multiplicity two and determines the entire interval of distinct degrees. [Lean scope](../results/gyarfas-planar-degree-repetition/FORMALIZATION.md). |
| Ferroni–Pagaria–Vecchi’s type B real-rootedness conjecture | Not formalized | The [written proof](../results/ferroni-pagaria-vecchi-type-b/PROOF.md) proves Conjecture 4.13 at every rank and strict consecutive-rank interlacing. The exact rational checks validate the algebra and normalized source slice; no Lean code is claimed. |
| Bell–Skandera conjecture | Not formalized | The [written proof](../results/bell-skandera/PROOF.md) covers all degrees. The [exact comparisons](../results/bell-skandera/check_constants.py) check the constants and the short table of possible violations. |
| Alexandersson’s border-strip conjecture | Not formalized | [All-degree proof](../results/alexandersson-border-strip/ALL-DEGREES.md) with a sharp one-third lower bound from degree three. [Four exact computations](../results/alexandersson-border-strip/VERIFICATION.md) are part of the proof. |
| Caiolo–Ferroni–Hoster conjecture | Complete | For every prime power q ≥ 17, Lean constructs the simple rank-five matroid, counts its flat flags, and proves both dual polynomials fail to split over the reals. The quartic is positive on the real line; the quintic has the single simple real root −1. [Theorem](../lean/Conjectures/CaioloFerroniHoster.lean) · [Review and replay](../results/caiolo-ferroni-hoster/LEAN_REVIEW.md) · Supplement: dual Chow real-rootedness holds exactly in ranks at most four ([theorem](../lean/Conjectures/CaioloFerroniHosterRanks.lean), [scope](../results/caiolo-ferroni-hoster/RANKS.md)). The [inverse-KL first-index supplement](../results/caiolo-ferroni-hoster/FIRST-INDEX.md) has independent written review and exact arithmetic checks. Its inverse-polynomial assertions have no Lean formalization. |
| Higashitani–Kummer–Michałek conjecture | Complete for Conjecture 4.10 | Lean constructs the unique literal Ehrhart polynomial for the six-pair witness, establishes every natural-dilation count and the degree bound, and proves an off-line root. The independent Wronskian certificate and the stronger interlacing witness remain written. [Lean scope](../results/hkm-ehrhart/FORMALIZATION.md). |
| Steinke–Zakynthinou’s agnostic VC learning conjecture | Partial | Lean verifies the fixed-pool rate and empirical accuracy. The iid information and measurable learner results retain the hypotheses in the [scope audit](../results/steinke-zakynthinou-agnostic-vc/SCOPE.md). The [Borel selection supplement](../results/steinke-zakynthinou-agnostic-vc/BOREL-AUDIT.md) has a written proof only. |
| Steinke–Zakynthinou agnostic threshold problem | Complete | Lean proves the proper real-threshold prize statement, including measurability, original CMI for arbitrary iid labeled distributions, and empirical accuracy on every fixed sample. The exact source bounds follow with the common constant 1024. The [scope review](../results/steinke-zakynthinou-thresholds/LEAN_REVIEW.md) checks the constant-zero comparator, the Borel Markov kernel, and the KL of the selector and the actual cutoff. |
| Eriksson’s quantum Schrijver and Bethe conjectures | Not formalized | Written proof and counterexample for complex Hermitian inputs, with [order-three](../results/quantum-schrijver/sharp-three.md) and [asymptotic](../results/quantum-schrijver/principal-minors.md) sharpness proofs. Author checks only. [Proof](../results/quantum-schrijver/bounds.md) · [Audit](../results/quantum-schrijver/AUDIT.md) |
| Johnson's conjecture | Complete | The original finite-tuple statement holds for every even order, every positive nonincreasing log-convex kernel, and every perfect matching. The general circular interval-product theorem is also unconditional. All thirty project modules passed strict compilation, the all-owned audit (1,195 declarations, 1,006 theorems), and stock-kernel replay. [Statement audit and receipt](../results/johnson-pfaffian/LEAN-AUDIT.md). |
| Brown–Mol's conjecture | Complete | Lean proves the explicit 1001-vertex counterexample and that all sufficiently large members of the literal tree family have diameter four and a nonzero subtree root in the forbidden disk. It counts actual connected induced vertex sets and establishes the infinite family through local analytic inverses and logarithmic derivatives. Strict standalone compilation, all-owned axiom audit and stock-kernel replay passed; the combined repository gate is pending. |
| Ekhad–Zeilberger’s most unfair bet conjecture | Partial | Lean verifies the exact finite covariance identity and the unrestricted normalized overlap-score maximum with all equality cases. The winning-probability asymptotics and the full-alphabet restriction have a reviewed written proof. [Lean scope](../results/ekhad-zeilberger-unfair-bet/FORMALIZATION.md) · [Written review](../results/ekhad-zeilberger-unfair-bet/REVIEW.md). |
| Kauers–Koutschan recurrence conjecture | Complete | Lean proves Conjecture 10 for the actual A189281 permutation count and the published order-eight operator at every natural index. Lean also proves the order-thirteen supplement for that same count at every index. [Scope and receipts](../results/kauers-koutschan-recurrence/FORMALIZATION.md). |
| Dukes’s step-two inversion conjecture | Not formalized | [Proposed computer-assisted proof](../results/dukes-involution-inversions/INVERSION.md) of Dukes 4.1(ii). [The verification record](../results/dukes-involution-inversions/AUDIT.md) covers the finite enclosure through size 4,095 and the rational Fourier estimates. No independent review. |
| Kurşungöz’s generalized q-Bessel unimodality conjecture | Not formalized | [Proposed computer-assisted proof](../results/kursungoz-generalized-q-bessel/PROOF.md) for every multiplicity vector, with essential exact arithmetic and interval certificates. [Author checks and scope](../results/kursungoz-generalized-q-bessel/VERIFICATION.md) include the type A involution consequence. No independent review. |
| Dukes’s parity conjectures for signed involutions | Not formalized | [Proposed computer-assisted proof](../results/dukes-signed-involutions/PROOF.md) of both type D parity assertions. [Verification](../results/dukes-signed-involutions/VERIFICATION.md) covers the two sign sectors, type B conclusions, exact initial ranks and a second implementation. No independent review. |
| Sokal’s Boros–Moll conjecture | Not formalized | [Uniform positivity away from the midpoint](../results/sokal-boros-moll/) for arbitrary Hankel minors of sufficiently large degree. Written partial theorem with [supplementary checks](../results/sokal-boros-moll/AUDIT.md). |
| Bressoud–Goulden’s unimodality conjecture | Complete | Lean proves the negation of the formal conjecture: for every tournament on `Fin n` and every multiplicity vector, the generating polynomials of `INV_T` and `MAJ_T` over the words are unimodal, which fails for the explicit tournament on five vertices and $`a=(1,1,1,1,4)`$, and, symbolically, for $`a=(1,1,1,1,m)`$ with every $`m\ge4`$. The major-index polynomial alone is not settled. [Lean scope and receipt](../results/bressoud-goulden-unimodality/README.md#lean-verification). |
| Hart–Rowley’s involution length profile conjectures | Not formalized | [Proposed proof](../results/hart-rowley-involution-lengths/PROOF.md) for signed involution classes with [essential computations and type A dependency](../results/hart-rowley-involution-lengths/VERIFICATION.md). [Disproof of (ii)](../results/hart-rowley-involution-lengths/ODD.md) by hand, with [additional checks](../results/hart-rowley-involution-lengths/ODD-AUDIT.md). No independent review. |
| Babson–Steingrímsson’s higher-degree integrality question | Not formalized | [Written counterexamples](../results/babson-steingrimsson-integrality/PROOF.md) for every mean degree at least four at the original length limit. The [finite verifier](../results/babson-steingrimsson-integrality/verify.py) checks the base case. The contributor’s separate quartic development uses `native_decide` and receives no Lean credit here. |
| Fu–Tang–Han–Zeng’s gamma-positivity conjecture for 123-avoiding derangements | Complete | Lean proves Conjecture 5.11 for the literal excedance polynomial of 123-avoiding derangements at every $`n`$: natural-number $`\gamma`$-coefficients and a positive central coefficient for even $`n\ge2`$, which is equivalent to the stated sign assertion. The Catalan lower bound remains a written result. [Lean scope and receipt](../results/fu-tang-han-zeng-gamma/README.md#lean-verification). |
| Kovalev's conjecture | Partial | Lean proves the pointwise transfer inequality, the dimension threshold, the fourth-moment calculation and the exact rational separation. The Gaussian expectations and spherical Hardy-norm identities remain to be formalized. [Lean scope and receipt](../results/kovalev-hardy-duality/FORMALIZATION.md). |
| Pereira–Plosker's trumping conjecture at a boundary zero | Not formalized | Written [counterexamples](../results/pereira-plosker-trumping/counterexample.md) for continuous boundary derivatives and [positive proof](../results/pereira-plosker-trumping/dini.md) at holomorphic simple zeros. [Exact catalyst criteria and checks](../results/pereira-plosker-trumping/). No independent review of the new work. |
| Rivero's tail-equivalence conjecture | Not formalized | [Disproof and checks](../results/rivero-tail-equivalence/) |
| Roos–Seiringer's conjecture | Not formalized | Complete proposed computer-assisted proof of the full radial Dirichlet kernel assertion. Analytic tails and an essential exact certificate over 184 closed intervals cover the entire positive real axis; source scaling covers all positive chemical potentials. Two independent mathematical/code reviews, a separate priority audit and full replays passed. The unaveraged kernel is outside the claim. No Lean formalization is claimed. |
| Dospolova–Germanskov–Zaporozhets's conjecture | Partial | Lean checks the positive factorial family, exact ultra-log-concavity and scaled ratios, countable-limit step, and strict expected sample range for an actual Gaussian process under almost-sure boundedness and deterministic local-range-limit assumptions. Intrinsic volumes, determinism of those local limits, and Vitale's limiting theorem remain unformalized. Strict source compilation, isolated kernel replay and endpoint axiom checks passed; full repository gate pending. |
| Chen–Khare–Sahi's conjecture | Partial: literal source convention unresolved | At q=1/10, t=9/10, Lean proves the complete stable Hall family over all eleven degree-six partitions, literal power-sum coordinates and polynomial injectivity, unique monic dominance-triangular orthogonality, three-variable specialization, positive normalization, and full Muirhead-semiring nonmembership. The degree-three finite-Hall source conflict is formal. All 19 modules passed strict sources, complete owned/private audits and exact stock replay. Broader families remain eigenfunction-characterized; the separate earlier 16-module compatibility replay and the combined repository gate remain pending. |
| Chen–Khare–Sahi’s Jack semiring conjecture | Complete | Lean disproves Conjecture 4 with the rank-five literal Jack witness at source parameter 1 and target parameter 3/2. The larger written family remains unformalized. [Arguments, credits and verification](../results/chen-khare-sahi-jack/SOURCE_BRIDGE.md). |
| Ferreira–Simon's conjecture | Not formalized | Complete proposed analytic proof of the beta-prime self-convolution identity for its full real-parameter range. Two independent mathematical reviews and 18 supplementary exact formal-parameter checks passed. No Lean formalization is claimed. |
| Lyon's conjecture | Not formalized | Complete proposed computer-assisted proof for every positive real shape. Analytic tails and an essential exact integer certificate covering 4256 real intervals establish the derivative sign. Two independent mathematical/code reviews and full certificate replays passed. No Lean theorem or partial Lean credit is claimed. |
| Han–Sabag–Kostina–Hassibi's conjecture | Complete for the later direct disproof; merged-package gate pending | Lean checks the later direct two-mode matrix feasibility and rational witness, the exact sparse infimum and all four individual assignment infima, plus the uniform gap throughout the stated open gain interval. Standalone strict source compilation, all-owned axiom audit and stock-kernel replay passed; the merged-package gate is pending. |
| López Pouso–Segura's node conjecture | Partial | Lean checks the two Legendre roots, standard weight formula, exact cubic quadrature, and the two failed inequalities; the degree-two polynomial and its derivative are connected to mathlib’s shifted Legendre polynomial. Strict source compilation, one-module kernel replay and endpoint axiom checks passed. Lean also verifies the explicit perturbation functions, derivatives, differential equations final coefficient algebra, and the deduction of the scaled limit and eventual violation from three separate factor approximations with vanishing second-order remainders. Controlled ODE and root asymptotics, the gamma-ratio expansion, those factor approximations and the full repository gate remain pending. |
| Vishnyakova's conjecture | Complete | Lean proves the original sampled-sequence and weighted transform-class theorems for every positive degree and weight. The proof uses all finite ordered Toeplitz minors and proves both centered disks and attained exact radii. All 17 modules passed strict sources, the complete axiom audit, and stock-kernel replay. |
| Novelli–Thibon's conjecture | Partial | Lean verifies the finite commutative monomial product, the actual Jacobi–Trudi/bialternant bridge, and the hook coefficients from an explicit stable ordinary Schur expansion. Existence and stability of that expansion are not independently formalized. [Scope and receipts](../results/novelli-thibon/FORMALIZATION.md). |
| López Pouso–Segura's conjectures | Partial | Lean proves all three signs, strict monotonicity and exact limits conditionally on the stated finite mixture, phase ODE, endpoint, zero/weight asymptotics and two resolvent expansions. It also proves the reference kernel integral and the dominated-convergence and comparison steps linking those inputs to the limits. The Bessel identification, special-function inputs, reference Euler–Maclaurin remainder and full repository gate remain open. |
| Simon's stable-infimum conjecture | Not formalized | Complete proposed proof of the full parameterwise convex order, including the Brownian endpoint. The independent review checks the prior Mellin transform, increasing logarithmic Lévy measures, exponential integrability and conditional Jensen argument. No numerical or finite-case inference is used. |
| Simon's Tricomi determinant conjecture | Not formalized | Complete proposed written proof of strict decrease for all orders on the parameter staircase. The [self-audit and exact checks](../results/simon-tricomi-wronskian/audit.md) cover the derivative identity and the boundary indices. No independent review. |
| Ferreira–Simon's stochastic-order conjecture | Not formalized | Complete proposed proof for every pair of real parameters in the source interval. The Poisson-series scale and strict sequence-norm comparison give a simultaneous coupling, both endpoint limits and the associated Mittag–Leffler inequalities. Independent internal review passed. |
| Ferreira–Simon's diagonal Mittag–Leffler conjecture | Partial | Lean proves strict monotonicity of the explicit Pollard density integral and checks termwise differentiation of the Mittag–Leffler series. The diagonal inequality follows under the local Pollard representation hypothesis. [Lean scope](../results/ferreira-simon-diagonal/FORMALIZATION.md) |
| McCrea's conjecture | Not formalized | Complete proposed proof of the unique linear-density crossover for every modulus at least three. Positive coefficient asymptotics handle the floor, and the exponent difference has exactly one zero in the stated interval. Independent internal review and exact profile-word diagnostics passed. |
| Chen–Kitaev–Zhang's record conjectures | Complete | Lean proves the original Conjectures 1 and 3 for actual separable-permutation classes and all four record statistics, with every stated length and singleton case. The credited source-pinned trureturing proof supplies the previously resolved Conjecture 2 tail and permutation decomposition; direct Pell certificates prove the remaining low-record comparisons. Strict standalone compilation, a 1,132-theorem axiom audit and isolated stock-kernel replay passed; the combined repository gate is pending. |
| Zhu's generalized Jacobi–Stirling conjecture | Complete source formalization; merged-package gate pending | Lean proves the original recurrence, the 3×3 determinant identity, the exact coefficient −4, the negation of coefficientwise positivity of all finite Hankel minors, and the stated counterexample region over every linearly ordered field. The standalone source passed strict compilation, an all-owned axiom audit, and stock-kernel replay. The combined repository gate has not yet passed for this registration. |
| Circulants with circular chromatic index in the upper half | Partial overall; main theorems and all stored positive examples complete | Lean proves the actual `4g`-regular and `4g`-connected graph with real circular index `4g+2/3` for every `g ≥ 2`, and the complete degree/connectivity/index statements for C25, C31 and C33. The real-colouring lower bound and atom/subgroup connectivity arguments are proved internally. Strict sources, an all-owned audit of 601 declarations/500 theorem declarations and 171 required endpoints, and exact stock-kernel replay passed. [Local receipt](verification/lean-named-20261121/circular-receipt.json). Lean also verifies all 17 nonregular positive examples in Section 7.3. The additional general structural and insertion lemmas and the complete set of Section 7.4 search exclusions remain outside these receipts. [Nonregular verification](../results/circular-index-upper-half-circulants/FORMALIZATION.md). |
| Graphs with circular chromatic index in the upper half for Δ ≡ 2 mod 4 | Complete | Lean proves Theorems 1 and 1′, Proposition 2 and Corollary 3, including every even maximum degree from 8 and every degree congruent to 1 modulo 4 from 21. It also verifies the base exclusions at parameters 3, 4 and 5. [Lean scope](../results/circular-index-upper-half-delta-2-mod-4/FORMALIZATION.md). |
| Graphs with circular chromatic index in the upper half for Δ ≡ 3 mod 4 | Complete | Lean proves Theorem A for every permitted packing, all nine graphs in Proposition B, Corollary C and the additional claims in Sections 3, 6 and 8. [Lean scope](../results/circular-index-upper-half-delta-3-mod-4/FORMALIZATION.md). |
| Malek's conjecture | Not formalized | Complete written all-degree negative-transform proof with all equality cases, two independent internal reviews and exact scalar identity checks. The permanent endpoint is prior work; the named subsidiary is documented in the Minc site's linked survey. No proof-assistant work is claimed. |
| Mazák–Zrubák conjecture on complete graphs minus an edge | Partial | The actual order, run rigidity, special columns, first-position labels and all assertions of Lemma 5 are verified. The boundary comparisons and final lower bound remain unverified in Lean. [Scope and receipt](../results/circular-index-complete-minus-edge/FORMALIZATION.md). |
| Circular chromatic index of complete graphs minus a few edges | Partial | Lean checks all 32 labelled colourings, including 14 exact indices, six strict upper-half examples and the counterexample on 11 vertices. The other exclusions and the general single-edge theorem are separate. [Lean scope](../results/circular-index-complete-minus-edges/FORMALIZATION.md). |
| Baricz–Pogány's asymptotic-coefficient positivity conjecture | Complete | Original factorial products, formal division, all-degree strict positivity and the explicit lower bound are proved. The source coefficient recurrence uniquely determines the same sequence; its inequality is now an explicit endpoint. Strict compilation, an all-owned audit of 65 declarations/55 theorem declarations and all seven required endpoints, and stock-kernel replay passed. [Local receipt](verification/lean-named-20261121/baricz-receipt.json); combined repository gate pending. Source-access and priority limits are unchanged. |
| Pula–Song–Wanless conjecture | Not formalized | Complete written proof of the all-parameter threshold, including its equality case and unique boundary minimizer. Real-rooted minor equalization and van der Waerden completion replace disputed dependencies. Exact identity checks supplement the proof. The full Minc Problems 14 and 15 remain outside its scope. |
| Jalan–Moshkovitz’s constant-bias problem | Not formalized | Written construction with optimal size order at constant bias, plus a variable-error bound for symmetric subsets. [Author checks](../results/jalan-moshkovitz-abelian-bias/REVIEW.md). |
| Expanding generators for arbitrary permutation groups | Not formalized | Written proof for all permutation groups at any fixed accuracy. The finite programs test selected steps. [Author checks](../results/permutation-group-expanders/REVIEW.md). |
| Eriksson’s dimension-free Bapat–Gurvits stability question | Not formalized | Written proof for complex Hermitian tuples in all dimensions. Author checks only. [Proof](../results/bapat-gurvits-stability/stability.md) · [Audit](../results/bapat-gurvits-stability/AUDIT.md) |
| Perron root of permanental compounds | Not formalized | Written FPRAS proof for every nonnegative rational matrix and every compound degree, with deterministic zero detection. Exact finite checks supplement the argument. This is the randomized approximation formulation of Minc Problem 18; exact polynomial-time eigenvalue computation and the characteristic-polynomial problem are outside its scope. |
| Oravcová–Soták conjecture for five to eight distances | Partial | The formalization uses the actual distance graph on the integers. Its unconditional results include the greedy upper bound, periodic-word transport, loop concatenation, integer base change, the four unbounded one-parameter coloring families, the full two-parameter family, and the exceptional chromatic numbers. Theorem A, the Oravcová–Soták clique conclusion, and the primitive triangle-free corollary retain the explicitly named propositions `R5`, `R6`, `R7`, and `R8` as hypotheses. Those four real-loneliness classifications are not proved by this closure. All nine new modules passed strict compilation with warnings treated as errors. The exact 28-module project closure passed an all-owned audit of 1239 declarations (1084 theorem declarations and 40 required endpoints) and independent stock-kernel replay. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. [Receipt](verification/lean-named-20261121/oravcova-receipt.json). Combined package gate remains pending. |
| Johnson–Kaya–Matzke conjecture on Babai spectra of paths | Complete | Lean proves the exact spectrum interval for every `n ≥ 2` and `1 ≤ k < n`, using the actual `SimpleGraph.chromaticNumber` of the distance graph on `Fin n`. It proves the independence and coloring bounds, greedy coloring, and modular-coloring/clique realization of every allowed value. Strict compilation, an all-owned audit of 43 declarations/39 theorem declarations and all 12 required endpoints, and stock-kernel replay passed. No published input remains a hypothesis. [Local receipt](verification/lean-named-20261121/babai-receipt.json); the combined repository gate and hosted validation remain separate. |
| Ferreira–Simon's Wright log-concavity conjecture | Complete original-conjecture disproof | The actual infinite Wright series has a continuous beta-zero counterexample family, with admissible alpha approaching one. Strict compilation, the complete 25-declaration owned audit including eight private declarations, and independent stock-kernel replay passed. The positive-beta refinements in the written proof and the combined repository gate remain separate and pending. |
| Karp–Vishnyakova–Zhang's gamma-quotient conjecture | Complete | Lean proves the literal gamma quotient on every strictly ordered real grid with c>d and positive denominator arguments. Noninteger differences are strict at every order; integer m gives nonzero minors through order m+1 and zero larger minors. The exact signature and third-order correction are checked. All 15 modules passed strict sources, the complete owned/private audit, and stock-kernel replay. The combined repository gate remains pending. |
| Alexandersson's Fuss–Catalan conjecture | Complete | Lean proves the literal Fuss–Dyck enumeration and closed formula, real-rootedness, the exact simple-negative-root count, and scalar reduction to the ordinary case. It proves that any ordinary-case relation between root multisets transfers; the cited ordinary-case interlacing theorems themselves are not re-proved. Strict standalone compilation, all-owned axiom audit and isolated stock-kernel replay passed; the combined repository gate is pending. |
| Billey–Konvalinka–Swanson’s skew-tableau normality conjecture | Not formalized | [Written proof](../results/bks-skew-normality/PROOF.md) of the Gaussian criterion for all skew shapes, including the fixed positive aft limit. Author checks only. |
| Sagan–Swanson conjecture | Not formalized | Written proof of all four stated asymptotic normality assertions using actual means and variances; finite model checks are supplementary. |
| Bernardi–Morales's delta-process conjecture | Complete | Lean proves published Conjectures 27–28 for all admissible parameters: the literal delta-map tree count for every fixed color map, and the complete marked interval-event count and source probability determinant for every fixed surjection. Full subsets, singleton complements and the singular averaging case are included. The 13-module closure passed strict compilation with warnings treated as errors, an all-owned audit of 269 declarations (205 theorem declarations and 23 required endpoints), and independent replay by the pinned stock kernel. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. [Receipt](verification/lean-named-20261121/bernardi-receipt.json). Combined package gate and hosted validation remain separate. |
| Gilmore's crossing–nesting conjecture | Complete | Lean proves the full crossing–nesting identity for the stabilized product-defined matrix, with alignment and size refinements, over every commutative ring. Canonical matching lists enumerate exactly the literal perfect matchings; their weights count the actual crossing, nesting and alignment inequalities. Fresh strict compilation, the all-owned audit of 449 declarations (346 theorem declarations, including private declarations) and all 20 required endpoints, and stock-kernel replay passed. [Local receipt](verification/lean-named-20261121/gilmore-receipt.json). The combined repository gate and hosted validation are separate. |
| Currie's conjecture on complexity 2n+1 and critical exponent | Not formalized | Written proof for all twenty words of the journal and arXiv versions, computer-assisted in finitely many described places, after one independent model referee pass. The standard-library verifier checks the morphism identities, exact factor sets, the hypotheses of the insertion lemmas, the short bispecial factors and the exact inequalities in `Q(λ)` for the 72 families; brute-force cross-checks cover bounded lengths and prefixes. No proof-assistant formalization is claimed. |
| The binomial equation conjecture of Deng, Tidor and Zhao | Not formalized | Written proof of the six- and ten-term exponents and a class of weighted Sidon bounds, with [finite checks](../results/binomial-sidon/review.md). |
| Rank and affine obstructions for the Erdős box problem | Not formalized | Written rank theorem and affine classification with finite checks. No independent review. [Checks and scope](../results/erdos-1158-affine-boxes/REVIEW.md). |
| Letac’s dice conjecture with at most two representations per sum | Not formalized | [Written partial theorem](../results/letac-unfair-dice/README.md) with [self-review and finite checks](../results/letac-unfair-dice/audit.md). No independent review. |
| Fishburn’s regular-polygon threshold | Not formalized | [Written proof](../results/fishburn-polygon-rigidity/proof.md), [self-review](../results/fishburn-polygon-rigidity/review.md) and [finite checker](../results/fishburn-polygon-rigidity/verify.py). |
| Shallit’s divisibility problem for finite automata | Not formalized | [Classification](../results/shallit-divisibility/regular-divisors.md) and [obstruction](../results/shallit-divisibility/residue-obstruction.md) for regular languages of divisors. The [finite checks](../results/shallit-divisibility/source-and-checks.md) cover the arithmetic steps. The unrestricted problem remains open. |
| Dawkins–Nappo–Tong–Zimbizi wild-number conjecture with seven orders remaining | Not formalized | [Orders 37 and 38](../results/wild-number-complete-graphs/order-37/) have a computer-assisted proof with an exact [checker](../results/wild-number-complete-graphs/order-37/verify_37.py) and no independent review. [Orders 39 and 40](../results/wild-number-complete-graphs/order-39/) have a computer-assisted proof with an exact [checker](../results/wild-number-complete-graphs/order-39/verify_39.py) and no independent review. [Orders 43 and 44](../results/wild-number-complete-graphs/order-43/) have a computer-assisted proof with an exact [checker](../results/wild-number-complete-graphs/order-43/verify_43.py) and no independent review. [Orders 19–20, 25–26, 31–32 and 45–46](../results/wild-number-complete-graphs/subdivision/) have a computer-assisted proof with a [rational checker](../results/wild-number-complete-graphs/subdivision/verify.py) and no independent review. [Orders 51 and 52](../results/wild-number-complete-graphs/order-51/) have a computer-assisted proof with a separate [checker](../results/wild-number-complete-graphs/order-51/verify_51.py) and no independent review. [Prior results](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37#results-by-graph-size) cover the other orders from 35 on. The written proof for every `n >= 155` received one independent model referee pass per theorem. @NOELOO6 reports a separate Lean theorem for every order at least 77 and additional smaller orders. [Pinned external theorem](https://github.com/NOELOO6/wild-number/blob/1e499a486d3f778e59600c0c92ec9f64357ec25b/cases/sieve/AllLarge.lean#L9) · [Merged submission](https://github.com/1337isnot1337/solved-conjectures/pull/1102). The standard-library verifier rechecks the local-lemma and cluster-expansion conditions in exact rationals. |
| Strict consecutive interlacing of type-D Eulerian polynomials | Complete | For the ordinary, unweighted even-signed permutation enumerators, Lean proves weak interlacing from rank two and strict interlacing from rank three. The 11-module proof derives the refinement recurrence and root inequalities internally and passed strict compilation, the declaration audit and stock-kernel replay. The weighted extension has only a written proof. |
| Non-bent components of quadratic APN maps | Not formalized | The [written proof](../results/quadratic-apn-mask-bound/PROOF.md) gives an unbounded factor over the square-root scale in even dimensions. [Finite checks](../results/quadratic-apn-mask-bound/REVIEW.md) cover matrix identities and small Gold maps. |
| Németh–Seberry–Shu conjecture | Complete | Unconditional prime-order limit, quadratic total count, and linear per-row counts in both the near-full and middle-density intervals. [Scope](../results/nemeth-seberry-shu/FORMALIZATION.md). |
| Sonntag–Teichert conjecture | Complete source formalization; merged-package gate pending | Lean proves the tournament theorem, the forward classification of separated oriented-graph cases as two stars, and an explicit realization for every pair of stars with arbitrary additional isolated vertices. The standalone strict source check, all-owned axiom audit and stock-kernel replay passed; the combined repository gate is pending. |
| Horňák–Woźniak conjecture | Partial | Lean proves arbitrary vertex decomposability for tripods with a positive short arm of length at most two, conditional on source tests 1 and 5. For all positive short-arm lengths it proves partitions containing a larger part under those tests, realizes partitions with a sublist summing to the short arm unconditionally, and reduces the remainder to partitions with no mergeable noncentral pair. The general all-small case, four-arm reduction, existence constructions and combined gate remain. Strict compilation, a 958-theorem full-chain axiom audit and isolated kernel replay passed. |
| Sylver Coinage after 16 | Not formalized | [Fixed replies](../results/sylver-coinage-16/) and [finite memory](../results/sylver-coinage-16/memory.md) have written obstructions with finite checks. The optimal outcome is open. |
| L-solitaire | Complete for both the counterexample and corrected theorem | Actual moves for arbitrary layer sets containing 1; all recurrent states; classification and maximality of stable references; one-column interlacing; the explicit uniform profile bound and convergence for every diverging scale. The separate fixed-scale counterexample remains checked. |
| Three-player War | Complete for all three explicit cycling deals | Distinct ranks and round-robin deal sizes; exact transition rules; returns after 90, 180, and 19,320 turns; no earlier positive return; all three players active at every nonnegative time. |
| Pham denominator degree | Complete | Both exact rational identities follow from actual Bulgarian-solitaire cycles and coefficientwise stabilization of their first-entry levels. The primitive period-10 words have reduced denominator degrees 5 and 10, with coprimality and minimality against every nonzero alternative denominator. No published rationality or degree-bound theorem is assumed. |
| Batista Egyptian fractions | Complete | An ordered lexicographically first solution uniquely maximizes the last denominator for every admissible positive `k` outside residue class 1. The proof uses the elementary global comparison and a kernel-reduced exhaustive certificate below 100, with proved denominator bounds; no published comparison theorem is a hypothesis. |
| CUT Family B | Complete | The actual well-founded mex games have identical values at every positive pile size iff `3x < y`, including infinite cut sets. The six-block base formula, preservation under all even cuts, and discrepancy by `4x` are proved internally. |
| CUT arithmetic periodicity | Complete for the supplied-candidate test and examples | The Boolean test terminates for every finite cut set and supplied prefix and tail. Bounded enumeration finds every valid candidate once the bound is large enough. The unbounded search halts when a valid candidate exists. Compact quotient/residue certificates identify both actual example games at every pile size and prove least eventual period 12, saltus 8, and earliest start 7, hence positive-pile preperiod 6. |
| Loneliness on a fixed hyperplane | Complete | Original ordered positive distinct sample; deterministic maximum and velocity bound; uniform O(1/N) error over all shifts; fixed and independent Haar-shift laws; exact finite-subspace and positive-N quasipolynomial counts with degree bound; full-support endpoint formula including k=2; sharp (1,2,3) example. The complete 72-module closure passed strict sources, all-owned/private audit and exact stock replay. |
| Graffiti.pc Conjecture 318 ([@JesterInABarrel](https://x.com/JesterInABarrel/status/2123233964827812334)) | Complete | The all-order theorem uses actual graph distances and undirected complement-edge counts. Every total dominating set contains an adjacent total dominating pair; every minimal set has size two. The stated five-vertex graph proves sharpness of a one-unit relaxation. |
| Erdős’s common-difference discrepancy problem | Not formalized | The entropy, concentration and automatic-sequence theorems have written proofs and [author checks](../results/erdos-177-discrepancy/CHECKS.md). |
| Erdős–Pomerance distinct multiples | Not formalized | The prime reduction has a written proof and exact arithmetic checks. The worst-interval conjecture remains open. [Review and scope](../results/erdos-711-distinct-multiples/REVIEW.md). |
| The arithmetic Kakeya conjecture | Not formalized | Written partial theorem with an [author audit](../results/arithmetic-kakeya/audit.md) and rational arithmetic checks. No independent review. |
| Klotz’s logarithmic densities | Not formalized | [Written theorem](../results/klotz-logarithmic-density/proof.md) for general homogeneous systems. [Source and self-check](../results/klotz-logarithmic-density/prior-art.md). No independent review. |
| Erdős and Graham’s factorial-sum divisibility problem | Not formalized | Written partial results on divisibility at fixed and varying starts. The [finite arithmetic checks](../results/erdos-404-factorial-sums/review.md) cover identities used in the proofs. |
| Erdős–Graham on approximation by unit fractions | Not formalized | [Partial bounds and checks](../results/erdos-312-unit-fractions/REVIEW.md). |
| Erdős’s all-length unit-fraction problem | Not formalized | [Written partial theorem](../results/erdos-301-density/proof.md) on the sharp upper limit and the exceptional sizes in Erdős 301. [Tree removal theorem](../results/erdos-301-density/tree-removal.md) for compatible splits. [Scope and checks](../results/erdos-301-density/tree-audit.md). [Crossing splits](../results/erdos-301-density/crossing/), [fractional transfer](../results/erdos-301-density/transfer/) and [the sharp threshold for four positions](../results/erdos-301-density/four/) have written proofs and finite checks. [Three-summand averaging](../results/erdos-301-density/ordinary/README.md) gives an upper coefficient of $179/240$. No independent review. |
| Overlap-one permutation packings | Not formalized | [Written partial theorems](../results/blitvic-kammoun-steingrimsson-overlap-one/) on Stieltjes moments through length six and for long patterns at fixed gap, Hankel positivity and Stieltjes tails for Part II, Conjecture 10.6. Finite author checks only. No independent review. |
| Erdős–Sárközy squarefree sumsets | Not formalized | [Written partial theorem](../results/erdos-1109-squarefree-sumsets/) on energy and the unrestricted secondary factor using Yu's counting lemma. Finite author checks only. No independent review. |
| Erdős–Hajnal–Tuza local transversal problem | Not formalized | [Written upper bound](../results/erdos-616-local-transversals/LINEAR-ERRORS.md) and [author checks](../results/erdos-616-local-transversals/LINEAR-AUDIT.md). No independent review. The exact problem is open. |
| Burr–Erdős–Graham–Li conjecture on powers | Not formalized | [Uniform density and two-part completeness](../results/erdos-124-powers/) are written partial results with a finite check of the comparison paths. The [general density criterion](../results/erdos-124-powers/quadratic-growth.md) is a written supplement. |
| Local transversals of uniform hypergraphs | Not formalized | Written large-sample bound for every fixed local transversal size plus a quantitative two-point bound and a lower bound for intersecting covers, plus the [fixed-seven result with local scores](../results/erdos-local-transversals/fixed-seven/README.md). All have finite checks. The fixed-sample questions of Erdős 644 remain open. [Proofs and scope](../results/erdos-local-transversals/) |
| Erdős–Sárközy–Sós on gaps in Sidon sumsets | Not formalized | Written proofs with finite Python checks and author audits for the [gap distribution](../results/erdos-153-sidon-gaps/tail-review.md), [triple relations](../results/erdos-153-sidon-gaps/transfer-review.md) and [structured subsets](../results/erdos-153-sidon-gaps/pattern-review.md). The unrestricted problem is open. |
| Erdős–Harzheim distinct consecutive sums | Not formalized | Written proofs with finite Python cross-checks, without independent mathematical review. [Finite bound](../results/erdos-357-distinct-consecutive-sums/lower-review.md), [local arguments](../results/erdos-357-distinct-consecutive-sums/local-review.md), [subquadratic extension](../results/erdos-357-distinct-consecutive-sums/block-review.md) and [other infinite sequences](../results/erdos-357-distinct-consecutive-sums/sequence-review.md). |
| Erdős essential-component conjecture | Not formalized | Written proofs of the density-one digit-change theorem, the [sharp exceptional-count exponent](../results/erdos-1146-expansion/reciprocal-audit.md) and the lower bound on expansion. No independent review. [Checks and scope](../results/erdos-1146-expansion/AUDIT.md). |
| Erdős–Graham on two harmonic intervals | Not formalized | [Growing totals](../results/erdos-288-harmonic-intervals/), written proof with finite checks. |
| Audenaert’s two-row norm-compression conjecture | Not formalized | Written [uniform lower bound through four thirds, signed comparisons in arbitrary width and trace equality theorem](../results/audenaert-norm-compression/). Exact finite checks. The full exponent question remains open. |
| Erdős’s primitive sets at prescribed scales | Not formalized | [Counting and frequency theorems](../results/erdos-primitive-sequence/). |
| Erdős–Ruzsa prime covers and sparse Jacobsthal gaps | Not formalized | [Missing primes and sparse gaps](../results/erdos-ruzsa-prime-covers/). |
| Lehmer and Lehmer’s problem on consecutive power residues | Not formalized | Written partial result for odd prime exponents and a general product criterion. The [finite checks](../results/erdos-436-power-residue-triples/dec-review.md) cover counting and residues. |
| Holroyd–Talbot and unanchored double partitions | Not formalized | [Strict weighted star theorem](../results/holroyd-talbot/). |
| Erdős–Sós on gaps between triangle Ramsey numbers | Not formalized | The [written proof](../results/erdos-544-ramsey-gaps/) gives a uniform gap of four for $`k\ge4`$. The divergence question remains open. |
| Fox–Sudakov’s eight-cycle exponent question | Not formalized | Complete ordinary and strong exponent classifications, with Li’s ordinary positive theorem, a shorter witness for incident edges and a common converse. The sharp order in the intermediate range remains open here. [Proofs](../results/fox-sudakov-eight-cycles/) · [Self-audit](../results/fox-sudakov-eight-cycles/audit.md) |
| Erdős–Graham 349 on geometric floors | Not formalized | Written residue and strong completeness criteria below the plastic constant. [Checks and scope](../results/erdos-349-geometric-completeness/AUDIT.md). |
| Komornik’s upper gap conjecture | Not formalized | Scaled spectra, upper gaps and universal expansions without exact overlaps. [Checks and scope](../results/komornik-upper-gaps/AUDIT.md). |
| Rainbow four-cycles in typical Latin squares | Not formalized | [Written partial theorem](../results/erdos-810-typical-latin/) and [matrix obstruction](../results/erdos-810-typical-latin/COMMUTATION.md) for Erdős 810, with finite checks and an author audit. Arbitrary colorings remain open. |
| Ma’s generalized Zalcman conjecture | Not formalized | [Written partial theorem](../results/ma-zalcman/) with at most finitely many exceptional pairs. [Source and scope audit](../results/ma-zalcman/audit.md) with numerical kernel checks and exact Milin identities. |
| The real van der Waerden radius under an entry bound | Not formalized | [Partial proof](../results/real-van-der-waerden-radius/) with a [rational certificate](../results/real-van-der-waerden-radius/limit/one_side.py) for the [Gaussian bounds](../results/real-van-der-waerden-radius/limit/phase.md). No independent review. |
| Orientations of high-chromatic graphs | Not formalized | [Partial theorems for Erdős 761](../results/erdos-761-orientations/) with [finite diagnostics](../results/erdos-761-orientations/README.md#reproduction). The ordinary conjecture remains open. |
| Four-valued binary Niho decimations | Not formalized | Written proofs for the maximal fourth value and powers of two on the circle. The [finite classification through half-degree 24](../results/niho-four-values/SIEVE.md) is computer-assisted. |
| Grinshpan’s coefficient conjecture | Not formalized | [All-degree proof](../results/goodman-multivalent/all-degrees.md) of the several-variable and polynomial-composition bounds. Written proof with rational checks and [author review](../results/goodman-multivalent/all-degrees-audit.md). |
| Order-three symmetry in quadratic 3-to-1 functions | Not formalized | [Written proofs with author checks](../results/quadratic-triplicate-functions/) of the projection theorem and two local criteria. Both general conjectures are open. |
| Distinct products at even orders | Not formalized | [Written partial bound](../results/erdos-425-even-products/) for multiplicative Sidon sets of even order at least four. The requested exponent in Erdős 425(ii) remains open. |
| Guy’s Sylver Coinage Question 11 | Not formalized | [Written proof of finite coverage](../results/sylver-coinage-grundy-four/coverage.md) and an [exact recurrence check](../results/sylver-coinage-grundy-four/strips.md) for twelve even replies. The upper bound remains open. |
| Erdős–Herzog–Piranian disk-covering conjecture | Not formalized | [Written partial results](../results/erdos-509-disk-covering/) on inverse power maps, rotational symmetry, quadratic compositions, two components with diametral support and a strip around collinear roots. Finite rational checks only. |
| Erdős’s primorial gap problem | Not formalized | Written proofs of the density-one theorem, exceptional count and initial interval bounds. [Scope and finite checks](../results/erdos-854-primorial-gaps/audit.md) |
| Erdős–Purdy equal-volume simplices | Not formalized | [Written partial theorem](../results/erdos-purdy-simplex-volumes/) with [exact example and endpoint checks](../results/erdos-purdy-simplex-volumes/REVIEW.md). No independent review. |
| Erdős’s seven-summand problem | Not formalized | Written reduction and stability proof with finite construction and enlargement checks. No independent review. [Checks and scope](../results/erdos-866-pairwise-sums/REVIEW.md). |
| Turán density on one more vertex than the uniformity | Not formalized | [Written proof](../results/turan-growing-facets/PROOF.md) for growing facet counts and a prime-multiple corollary. The finite checks are supplementary. |
| Strict growth for rectangular density | Not formalized | Written partial result on Bulinski’s questions. [Growth and comparison](../results/bulinski-rectangular-density/PROOF.md) · [Row and strip estimates](../results/bulinski-rectangular-density/ROWS.md) · [Author checks](../results/bulinski-rectangular-density/REVIEW.md). No independent review. |
| Tyomkyn–Uzzell’s question on the number of vertices with twins | Not formalized | Written partial results with finite checks, including the exact triangle-free case. No independent review. [Proofs and checks](../results/tyomkyn-uzzell-tradeoff/). |
| Erdős’s problem on perfect difference sets | Not formalized | The [power saving](../results/erdos-1194-perfect-differences/proof.md) has a written proof with [finite checks](../results/erdos-1194-perfect-differences/audit.md) of the field tests and exponent margins. |
| Hegyvári–Hennecart–Plagne bounded-gap threshold | Not formalized | Internally reviewed written estimate on the double-logarithmic scale with exact finite checks of the construction. [Review](../results/hhp-restricted-sumset-gaps/REVIEW.md) |
| Erdős–Graham dyadic irrationality problem | Not formalized | Written partial theorems for Problem 263(i), including the smooth square-root example. The [arithmetic checks](../results/erdos-263-dyadic/review.md) test finite identities only. No independent review. |
| Erdős and Graham’s factorial excess | Not formalized | Computer-assisted two-factor asymptotics and written general lower bounds. The finite inequalities use Arb. [Scope and checks](../results/erdos-400-factorial-excess/REVIEW.md). |
| Erdős’s minimum overlap problem | Not formalized | The reviewed window-moment reconstruction and two-prefix exclusion have a written proof and rational checks. [Review and scope](../results/erdos-36-minimum-overlap/REVIEW.md). |
| Cohen’s logarithmic question on monochromatic progressions | Not formalized | [Written proof](../results/erdos-187-cohen/PROOF.md) with [author checks](../results/erdos-187-cohen/CHECKS.md) of the rounding and label arguments. |
| Erdős’s Sidon subset problem | Not formalized | Written bound of 95/174. |
| Maximum degree in path-pairable planar graphs | Not formalized | Written [lower bound](../results/planar-path-pairable-degree/square.md) and computer-assisted [integral construction](../results/planar-path-pairable-degree/fullcells.md). The half-integral proof also uses a finite computation. [Proofs](../results/planar-path-pairable-degree/) and [author audit](../results/planar-path-pairable-degree/REVIEW.md). |
| Erdős’s minimum-length unit-fraction conjecture | Not formalized | [Written partial results](../results/erdos-295-unit-fraction-length/short-intervals.md) for Erdős 295. The [finite checker](../results/erdos-295-unit-fraction-length/check_short_intervals.py) covers sieve weights and signed differences. [Scope and attribution](../results/erdos-295-unit-fraction-length/short-intervals-audit.md) |
| Square-free cubes with three endpoint labels | Not formalized | [Computer-assisted bound](../results/erdos-86-ternary/). |
| Exclude multiplicities of plateaued APN maps | Not formalized | Extremal offsets, concentration for quadratic maps and [bounds under scalar symmetry](../results/plateaued-apn-exclude-multiplicities/scalars.md). [Quotient bounds](../results/plateaued-apn-exclude-multiplicities/QUOTIENT.md). [Scope and finite checks](../results/plateaued-apn-exclude-multiplicities/AUDIT.md). |
| Gyires’s inequality under rank, moment or spectral bounds | Not formalized | [Rank-two proof](../results/gyires-rank-two/), [moment theorem](../results/gyires-rank-two/moment/small-entries.md) and [spectral theorem](../results/gyires-rank-two/centered/). Written partial results with [identity checks](../results/gyires-rank-two/moment/AUDIT.md) and [spectral checks](../results/gyires-rank-two/centered/AUDIT.md). No independent review. |
| Balan–Jiang factorization constant | Not formalized | [Written growth bounds](../results/balan-jiang-factorization/) with [polynomial checks](../results/balan-jiang-factorization/REVIEW.md) and [path and Gaussian checks](../results/balan-jiang-factorization/paths-audit.md). No independent review. |
| Even orders in the Erdős–Herzog–Piranian distance product problem | Not formalized | Written proof with an external computer-assisted entropy estimate. No Lean formalization. [Scope and checks](../results/erdos-1045-even/) |
| Erdős’s dissociated-subset problem | Not formalized | Written proofs cover [large sets](../results/erdos-963-dissociated-subsets/DENSE.md), the [uniform estimate](../results/erdos-963-dissociated-subsets/PROOF.md) and the [energy bound](../results/erdos-963-dissociated-subsets/ENERGY.md). The all-size floor bound remains open. |
| Frankl–Füredi's zero-or-two problem | Not formalized | [Written proof](../results/frankl-furedi-zero-two/PROOF.md) of a quadratic lower bound and an extension to every fixed even cap. The finite tests cover all possible parity outputs on small parents. |
| Erdős’s square-mean basis problem | Not formalized | Written partial results with author checks for [signed translates](../results/erdos-1192-quadratic-energy/SIGNED-REVIEW.md) and [polynomial graphs](../results/erdos-1192-quadratic-energy/REVIEW.md). |
| Hadamard order-2396 partial results | Partial overall; automorphism, fixed-border construction and symmetry, and length-598 obstruction complete | The full signed-automorphism group excludes order 479, with both norm proofs checked. The fixed-border common multiplier group is cyclic of order dividing four and every preserving subgroup leaves at least 151 sign orbits. On any finite abelian group with a subgroup of index four, the original four sign rows and raw correlation equations yield an actual bordered Hadamard matrix; normalization, the literal finite border, and all fourteen size-149 baseline patterns are proved. The length-598 order-eleven obstruction is complete. The actual two-row Hadamard construction and quotient transport are checked. For length 1197, the actual common multiplier order is proved to divide 27; exclusion of order 27 and the finite quotient/no-lift certificates remain candidates. |
| Szymanski’s hypercube routing conjecture | Not formalized | [Written proof](../results/szymanski-almost-all/PROOF.md) that one can route almost all the weight, with finite checks of fractional loads and drift compensation. |
| Green’s Problem 12 on the Möbius ladder | Not formalized | Written [quarter-density theorem](../results/green-12-abelian-mobius-ladder/QUARTER.md) and [spectral, rooted and variance bounds](../results/green-12-abelian-mobius-ladder/) with exact checks. The unrestricted problem remains open. |
| Erdős–Graham short monochromatic odd cycles | Not formalized | The [quadratic bound](../results/erdos-609-short-odd-cycles/PROOF.md) has a written proof. Exact tests cover the double-cover identity on all five-vertex graphs and the Clifford relations in dimension 32. The growth order is open. |
| Sparse random Cayley graphs and forbidden sums | Not formalized | Written partial results. Finite checks cover thinning, threshold sums, digit carries, translated intersections and the polynomial lift under resampling. [Scope and audit](../results/random-cayley-independence/AUDIT.md) |
| Lonely-runner two insertions | Complete | Every `p ≥ 3` and arbitrary positive integer speeds have a common witness in `[1/(p+2),1/p]` with clearance at least `1/(p+2)`. The unbounded branch, all small cases, interval-good base insertion, Goddyn–Wong acceleration criterion, common-dilation value bound, and literal three-insertion obstruction are proved. |
| Hofstadter’s consecutive-sum sequence | Not formalized | [Written proofs and finite checks](../results/erdos-423-hofstadter/audit.md) of two partial results, with no independent mathematical review. |
| Zhang's Question 8.4: deletion values of the lonely runner | Complete theorem; full gate pending | Lean proves the exact values in both ranges for every n≥3, 1≤r≤n−1, and the strict inequality for n≥4, using actual real distances and speeds. The small-deletion upper bound is proved internally via rational maximizers and the modular certificate; Liu's theorem is not assumed. The seven-module closure passed local kernel replay, and the theorem endpoints use only allowed axioms. Full repository gate pending. · [Current scoped replay](../results/zhang-deletion-values/FORMALIZATION.md). |
| Opposite edges in Conway’s 99-graph problem | Not formalized | [Written partial theorem](../results/conway-99-transport/PROOF.md) with [finite checks](../results/conway-99-transport/check.py) and a [self-audit](../results/conway-99-transport/REVIEW.md). The [fixed transport and square covers](../results/conway-99-transport/holonomy/README.md) and [binary ranks](../results/conway-99-transport/binary-incidence/README.md) have written proofs and finite checks. The [point-by-triangle rank bound of 89](../results/conway-99-transport/binary-incidence/FOUR-WORDS.md) uses two small integer enumerations. The [exclusion of weight 60](../results/conway-99-transport/binary-incidence/WEIGHT-60.md) is computer-assisted. No independent review. |
| Consecutive governors and Erdős’s binomial divisibility problems | Not formalized | Written density theorems for two sites. Both all-length problems remain open. The [proof audit and finite checks](../results/erdos-727-governor-pairs/pair-checks.md) distinguish the analytic input from local arithmetic computations. No independent review. |
| Seven upper-half circular chromatic index certificates | Complete | Lean checks the seven literal examples and proves the combined upper-half existence theorem for every maximum degree from eight. At degree 15 it establishes the stated bracket. [Complete scope](../results/circular-index-upper-half-remaining-deltas/FORMALIZATION.md). |
| Shifted lonely runner minimizers and strict covers | Partial | [Lean](../results/shifted-lonely-runner-counterexamples/FORMALIZATION.md) verifies exact maxima and attainment at 18–57. The [minimizer theorems and covers at 81 and 84](../results/shifted-lonely-runner-counterexamples/) have no Lean verification. |
| Ruzsa’s finite attainment problem | Not formalized | [Written proofs](../results/ruzsa-periodic-attainment/) of a general analytic criterion and the exact answer for $`x+y=kz`$. [General](../results/ruzsa-periodic-attainment/criterion-checks.md) and [family](../results/ruzsa-periodic-attainment/checks.md) author checks. No independent review. |
| Induced cycles with short factors | Not formalized | [Written partial theorem](../results/induced-cycles-short-factors/) for cubic graphs with a factor of triangles and squares, including the equality classification. [Finite checks](../results/induced-cycles-short-factors/AUDIT.md). |
| Erdős–Gyárfás abelian covers | Complete for the stated voltage-cover theorem and sharpness | Every seven-label voltage cover of the singly subdivided tetrahedron over every abelian group contains an actual simple cycle of length 4, 8, 16, or 32. The 64-node literal certificate, its collision-branch soundness, and voltage normalization are checked. The connected 95-vertex cyclic cover attains least power-of-two cycle length 32. The general minimum-degree-three conjecture is outside this result. The separate [mixed-seam ring certificate](../results/erdos-gyarfas-abelian-covers/RING-WINDOW.md) is not Lean-formalized. |
| Erdős’s subset-sum cardinality problem | Not formalized | A partial result on simultaneous congruences with [author checks](../results/erdos-789-simultaneous-congruences/REVIEW.md). The square-root lower bound remains open. |
| Li coefficient sign | Complete for the explicit counterexample | Full coefficients +29 and −6304, all 6,842 partition types, exact count eight, and `2^30` genuine connected partitions. All 44 source checks, 25 literal contracts, owned and raw-occurrence audits, and 44 exact stock replays passed. Alternative Python proof implementations remain outside this Lean scope. |
| Frankl generating families | Partial: both frequency bounds complete; cyclic span-four pending | The all-point high-girth bound is checked for every `k ≥ 3`: incidence girth at least 16 and exactly three generators through each point imply frequency at least `518208/1000000` among distinct unions. The `k ≥ 15` linear-family bound is also checked with frequency `657/1000`. Both include the empty union. The complete Vaughan shortcut, small-cycle cases, local checker semantics, and conditional all-period assembly are checked. The remaining cyclic span-four graph/transport certificates and unconditional assembly are still being verified. |
| Erdős 607 line sizes | Complete | Lean proves the exact realizability and geometric counting identity for every natural point count, the coefficientwise and analytic generating functions, Fourier extraction, the actual finite-product limit and domination, and the sharp asymptotic for the actual record count with prefactor 3/(16√(6π)A^(1/4)), where A=π²/12+(log 2)²/2. No unproved local-limit, tail, or coefficient-transfer premise remains. |
| Growing rectangles | Complete for the growing-side logarithmic asymptotic | The ratio of the logarithm of the count to the explicit leading term tends to one uniformly for every `w ≥ h` as `h → ∞`. The count uses literal integer-sided real-position tilings counted by block multiset. The real-to-grid bridge, cumulative partition asymptotic, both packing reservations, and exact leading constant are checked. |
| Distance graphs with three missing differences | Complete | The actual extremal densities and circle maxima for `{1,k,k+5}` and `{1,k,k+7}` are classified for every positive `k`, including every small exception. Explicit periodic optima, the exact Conjecture 39 discrepancy, and infinitely many strict counterexamples are proved. |
| Two-difference Motzkin theorem | Complete | The exact compact-group character formula, exhaustive relation-basis trichotomy, all-modulus cyclic formulas, gcd scaling, odd-cycle criterion, and stated example are checked. The literal fixed character window and rational interval unions attain the stated bounds. The exact floor-sum evaluator, Hermite independence number, attaining character, and explicit arithmetic-operation and integer-size bounds are checked and registered. |
| Tight six speeds and critical planes | Partial | The consecutive six-speed set has global value `1/7`. The complete split certificate for the prime-257 minimum-pair-20 probe is checked and registered, including its original normalized-support exclusion without a certificate premise. Full prime coverage, uniqueness, unconditional plane classification, and the large-norm consequence remain open. |
| Six-speed spectrum | Partial; complete realization direction | Every proposed value `(P−1)/(6P)` for `P ≥ 7`, `P % 6 = 1 or 5`, is attained by six distinct positive primitive speeds. The consecutive and progression families, the `P=11` boundary and displayed finite examples have checked exact global values. The universal family and off-family classification remains incomplete. |
| Eight-runner equality cases | Partial | All three displayed sets have global value `1/8`. Exhaustiveness remains open. |
| Nine-runner equality case | Partial | The consecutive set has global value `1/9`. Uniqueness remains open. |
| Symmetric four-point density | Complete | Exact real packing and covering densities for every literal translated symmetric four-point integer set, including common-divisor normalization. Both periodic constructions and the two sharp local interval lengths are proved. |
| Packing with two nonmixed gaps | Complete | The exact three-case packing and real circle formula for every positive gap pair and arbitrary positive gap counts, including gcd normalization, literal tile semantics, periodic attainment, and the stated example. |
| Erdős’s problem on Sidon subsets of cubes | Not formalized | The [infinite construction](../results/erdos-1206-sidon-cubes/infinite.md) has a written proof. The [finite check](../results/erdos-1206-sidon-cubes/check.py) tests collision identities and height bounds. |
| Haralambis three-difference theorem | Complete | Exact equality of actual extremal density and real circle value for every positive triple, with no coprimality premise. An optimal periodic set has a pair-sum period. The proof includes finite balanced orientations, signed defects, odd periods, interval counting, and the explicit `{2,5,9}` example. |
| Five-speed spectrum | Partial | All twelve example values and both critical-family reductions are checked. The unconditional four-speed gap theorem is proved: below `2/9`, precisely the two scaled critical directions occur, both with value `1/5`. This also proves the four-speed runner bound. The unconditional five-speed lower bound `L(v) ≥ 1/6` is also proved by Renault’s argument. All 122,880 indexed plane cases and the five-speed coordinate cutoff are checked, and their gap input is now available. The bounded five-speed classification remains open. |
| Tight nine-speed sets | Partial | The consecutive direction has exact global value `1/10`. The norm cutoff and prime selection are checked under explicit smaller-dimensional runner bounds. Those bounds, exhaustive modular classification and uniqueness remain open. |
| Seven-speed spectrum | Partial | Realization, the 27 displayed exceptional values, and sharp candidate bounds are checked. The critical-plane classification and large-norm family bridge are registered under explicit `LonelyRunnerBound 5` and primitive tight-six classification hypotheses. Unconditional tuple exhaustiveness remains open. |
| Eight-speed spectrum | Partial | All three displayed product families are classified and evaluated within those families, including both exceptional `s=1` values. All 17 displayed sporadic values are checked. The norm bound and exhaustive classification outside the families remain open. |
| Eleven-through-fourteen-runner equality | Partial | The displayed equality directions have their exact global values. Norm cutoffs and prime selection are checked under explicit smaller-dimensional runner bounds. Those bounds, modular exhaustiveness and uniqueness remain open. |

The full verification receipts are collected in [Lean verification checkpoints, part 1](lean-checkpoints-1.md), [Lean verification checkpoints, part 2](lean-checkpoints-2.md).

## Complete gamma-quotient theorem

[Read checkpoint](lean-checkpoints-1.md#complete-gamma-quotient-theorem).

## Complete Chow interlacing theorem

[Read checkpoint](lean-checkpoints-1.md#complete-chow-interlacing-theorem).

## Complete root-radius theorems

[Read checkpoint](lean-checkpoints-1.md#complete-root-radius-theorems).

## Formalizations of previously resolved results

[Read checkpoint](lean-checkpoints-1.md#formalizations-of-previously-resolved-results).

## War

[Read checkpoint](lean-checkpoints-1.md#war).

## Exact denominator certificates

[Read checkpoint](lean-checkpoints-1.md#exact-denominator-certificates).

## Complete Egyptian-fraction theorem

[Read checkpoint](lean-checkpoints-1.md#complete-egyptian-fraction-theorem).

## CUT Family B

[Read checkpoint](lean-checkpoints-1.md#cut-family-b).

## Reverse-solitaire dynamics

[Read checkpoint](lean-checkpoints-1.md#reverse-solitaire-dynamics).

## Exact loneliness certificates

[Read checkpoint](lean-checkpoints-1.md#exact-loneliness-certificates).

## Reproduce

[Read checkpoint](lean-checkpoints-1.md#reproduce).

## Validation receipt, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#validation-receipt-18-november-2026).

## Completed Batista checkpoint, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#completed-batista-checkpoint-18-november-2026).

## CUT automata foundations

[Read checkpoint](lean-checkpoints-1.md#cut-automata-foundations).

## Binary-semantics checkpoint, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#binary-semantics-checkpoint-18-november-2026).

## Complete padding and lower-value semantics

[Read checkpoint](lean-checkpoints-1.md#complete-padding-and-lower-value-semantics).

## Complete two-pile certificate

[Read checkpoint](lean-checkpoints-1.md#complete-two-pile-certificate).

## Numerical error languages

[Read checkpoint](lean-checkpoints-1.md#numerical-error-languages).

## Finite decision tests and paused continuation

[Read checkpoint](lean-checkpoints-1.md#finite-decision-tests-and-paused-continuation).

## Resumed campaign, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#resumed-campaign-18-november-2026).

## Complete general CUT decision test

[Read checkpoint](lean-checkpoints-1.md#complete-general-cut-decision-test).

## Checked analytic solitaire transfer

[Read checkpoint](lean-checkpoints-1.md#checked-analytic-solitaire-transfer).

## Complete symmetric four-point densities

[Read checkpoint](lean-checkpoints-1.md#complete-symmetric-four-point-densities).

## General finite CUT decision theorem

[Read checkpoint](lean-checkpoints-1.md#general-finite-cut-decision-theorem).

## Checked five-speed components

[Read checkpoint](lean-checkpoints-1.md#checked-five-speed-components).

## Local extension validation, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#local-extension-validation-18-november-2026).

## Exact density theorems

[Read checkpoint](lean-checkpoints-1.md#exact-density-theorems).

## Common loneliness interface

[Read checkpoint](lean-checkpoints-1.md#common-loneliness-interface).

## Rectangle combinatorial inputs

[Read checkpoint](lean-checkpoints-1.md#rectangle-combinatorial-inputs).

## Gap-five and gap-seven character classification

[Read checkpoint](lean-checkpoints-1.md#gap-five-and-gap-seven-character-classification).

## Complete Haralambis theorem, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-haralambis-theorem-18-november-2026).

## Combined verified checkpoint, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#combined-verified-checkpoint-18-november-2026).

## Additive integration, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#additive-integration-19-november-2026).

## Complete distance-graph classifications, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-distance-graph-classifications-18-november-2026).

## Rectangle components, 18 November 2026

[Read checkpoint](lean-checkpoints-1.md#rectangle-components-18-november-2026).

## Two-direction plane reduction

[Read checkpoint](lean-checkpoints-1.md#two-direction-plane-reduction).

## Complete Pham denominator result, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-pham-denominator-result-19-november-2026).

## Checked finite Motzkin theorem, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#checked-finite-motzkin-theorem-19-november-2026).

## Pham and finite Motzkin integration receipt

[Read checkpoint](lean-checkpoints-1.md#pham-and-finite-motzkin-integration-receipt).

## Complete rectangle asymptotic, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-rectangle-asymptotic-19-november-2026).

## Finite planes and coordinate cutoffs, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#finite-planes-and-coordinate-cutoffs-19-november-2026).

## Combined rectangle and plane integration, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#combined-rectangle-and-plane-integration-19-november-2026).

## Complete concrete CUT games, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#complete-concrete-cut-games-19-november-2026).

## Erdős 607 checked foundations, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#erdős-607-checked-foundations-19-november-2026).

## Hosted verification of the Pham/finite-Motzkin checkpoint

[Read checkpoint](lean-checkpoints-1.md#hosted-verification-of-the-phamfinite-motzkin-checkpoint).

## CUT and line-size foundation integration, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#cut-and-line-size-foundation-integration-19-november-2026).

## Graph theorem, runner families, and deterministic hyperplane registration

[Read checkpoint](lean-checkpoints-1.md#graph-theorem-runner-families-and-deterministic-hyperplane-registration).

## Concurrent registration union

[Read checkpoint](lean-checkpoints-1.md#concurrent-registration-union).

## Erdős 607 geometry and analytic profile, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#erdős-607-geometry-and-analytic-profile-19-november-2026).

## Complete four-speed gap and runner bound

[Read checkpoint](lean-checkpoints-1.md#complete-four-speed-gap-and-runner-bound).

## General compact Motzkin equality, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#general-compact-motzkin-equality-19-november-2026).

## Relation formulas, Euler correction, and finite tuple reconstruction

[Read checkpoint](lean-checkpoints-1.md#relation-formulas-euler-correction-and-finite-tuple-reconstruction).

## Exact generating function and cyclic Motzkin formulas, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#exact-generating-function-and-cyclic-motzkin-formulas-19-november-2026).

## Full hosted verification of the 397-module checkpoint

[Read checkpoint](lean-checkpoints-1.md#full-hosted-verification-of-the-397-module-checkpoint).

## Hosted replay of the four-speed integration snapshot

[Read checkpoint](lean-checkpoints-1.md#hosted-replay-of-the-four-speed-integration-snapshot).

## Five-speed finite certificate checkpoint, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#five-speed-finite-certificate-checkpoint-19-november-2026).

## Five-speed root candidate and component gates, 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#five-speed-root-candidate-and-component-gates-19-november-2026).

## Frankl counting components — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-counting-components--19-november-2026).

## Frankl large-generator theorem — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-large-generator-theorem--19-november-2026).

## Hadamard automorphism arithmetic

[Read checkpoint](lean-checkpoints-1.md#hadamard-automorphism-arithmetic).

## Hadamard automorphism Fourier component

[Read checkpoint](lean-checkpoints-1.md#hadamard-automorphism-fourier-component).

## Hadamard automorphism permutation component

[Read checkpoint](lean-checkpoints-1.md#hadamard-automorphism-permutation-component).

## Hadamard quadratic field and class-order component

[Read checkpoint](lean-checkpoints-1.md#hadamard-quadratic-field-and-class-order-component).

## Hadamard cyclotomic norm obstruction

[Read checkpoint](lean-checkpoints-1.md#hadamard-cyclotomic-norm-obstruction).

## Complete Hadamard order-479 automorphism obstruction

[Read checkpoint](lean-checkpoints-1.md#complete-hadamard-order-479-automorphism-obstruction).

## Complete independent ideal-class norm obstruction

[Read checkpoint](lean-checkpoints-1.md#complete-independent-ideal-class-norm-obstruction).

## Complete quadratic integer model

[Read checkpoint](lean-checkpoints-1.md#complete-quadratic-integer-model).

## Frankl local certificate checkers — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-local-certificate-checkers--19-november-2026).

## Frankl FC and small cyclic components — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-fc-and-small-cyclic-components--19-november-2026).

## Frankl mask checker and exact domains — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-mask-checker-and-exact-domains--19-november-2026).

## Complete fixed-border multiplier and orbit bounds

[Read checkpoint](lean-checkpoints-1.md#complete-fixed-border-multiplier-and-orbit-bounds).

## Frankl cyclic assembly and weight helpers — 19 November 2026

[Read checkpoint](lean-checkpoints-1.md#frankl-cyclic-assembly-and-weight-helpers--19-november-2026).

## Complete sharp 95-vertex example and arbitrary-voltage normalization

[Read checkpoint](lean-checkpoints-1.md#complete-sharp-95-vertex-example-and-arbitrary-voltage-normalization).

## Fixed-border certificate transport

[Read checkpoint](lean-checkpoints-1.md#fixed-border-certificate-transport).

## Actual row normalization from compression shapes

[Read checkpoint](lean-checkpoints-1.md#actual-row-normalization-from-compression-shapes).

## Exact fixed character-window witness

[Read checkpoint](lean-checkpoints-1.md#exact-fixed-character-window-witness).

## Exact Motzkin evaluator and explicit rational intervals

[Read checkpoint](lean-checkpoints-1.md#exact-motzkin-evaluator-and-explicit-rational-intervals).

## Prime-257 minimum-pair-20 support certificate

[Read checkpoint](lean-checkpoints-1.md#prime-257-minimum-pair-20-support-certificate).

## Checked order-11 fiber component

[Read checkpoint](lean-checkpoints-1.md#checked-order-11-fiber-component).

## Complete universal abelian-cover cycle theorem

[Read checkpoint](lean-checkpoints-1.md#complete-universal-abelian-cover-cycle-theorem).

## Complete literal finite-border certificate

[Read checkpoint](lean-checkpoints-1.md#complete-literal-finite-border-certificate).

## Complete length-598 order-eleven obstruction

[Read checkpoint](lean-checkpoints-1.md#complete-length-598-order-eleven-obstruction).

## Complete two-difference Motzkin theorem

[Read checkpoint](lean-checkpoints-1.md#complete-two-difference-motzkin-theorem).

## Complete conditional fixed-border construction and fourteen patterns

[Read checkpoint](lean-checkpoints-1.md#complete-conditional-fixed-border-construction-and-fourteen-patterns).

## Checked length-1197 reduction to order 27

[Read checkpoint](lean-checkpoints-1.md#checked-length-1197-reduction-to-order-27).

### Exact receipts and registration

[Read checkpoint](lean-checkpoints-1.md#exact-receipts-and-registration).

## Complete Frankl high-girth frequency theorem

[Read checkpoint](lean-checkpoints-2.md#complete-frankl-high-girth-frequency-theorem).

## Complete Erdős 607 line-size asymptotic

[Read checkpoint](lean-checkpoints-2.md#complete-erdős-607-line-size-asymptotic).

## Actual Legendre-pair matrix and quotient transport

[Read checkpoint](lean-checkpoints-2.md#actual-legendre-pair-matrix-and-quotient-transport).

## Complete unrestricted two-speed insertion theorem

[Read checkpoint](lean-checkpoints-2.md#complete-unrestricted-two-speed-insertion-theorem).

## Six-speed spectrum: complete realization

[Read checkpoint](lean-checkpoints-2.md#six-speed-spectrum-complete-realization).

## Complete fixed-hyperplane theorem

[Read checkpoint](lean-checkpoints-2.md#complete-fixed-hyperplane-theorem).

## Conditional nine-through-thirteen speed norm reduction

[Read checkpoint](lean-checkpoints-2.md#conditional-nine-through-thirteen-speed-norm-reduction).

## Six-speed spectrum reduced fraction arithmetic

[Read checkpoint](lean-checkpoints-2.md#six-speed-spectrum-reduced-fraction-arithmetic).

### Six-speed sporadic values and denominator bounds

[Read checkpoint](lean-checkpoints-2.md#six-speed-sporadic-values-and-denominator-bounds).

### Seven- and eight-speed spectrum realizations and exact candidate bounds

[Read checkpoint](lean-checkpoints-2.md#seven--and-eight-speed-spectrum-realizations-and-exact-candidate-bounds).

## Five-runner lower-bound candidate

[Read checkpoint](lean-checkpoints-2.md#five-runner-lower-bound-candidate).

### Higher-speed triangle consequences under primitive classification

[Read checkpoint](lean-checkpoints-2.md#higher-speed-triangle-consequences-under-primitive-classification).

## Renault foundations and six-speed prime pilot, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#renault-foundations-and-six-speed-prime-pilot-19-november-2026).

## Critical seven-coordinate planes and large-norm family

[Read checkpoint](lean-checkpoints-2.md#critical-seven-coordinate-planes-and-large-norm-family).

### Accepted seven-speed low-gap input for the eight-coordinate argument

[Read checkpoint](lean-checkpoints-2.md#accepted-seven-speed-low-gap-input-for-the-eight-coordinate-argument).

### Accepted six-plane direction coverage and certificate chunk joins

[Read checkpoint](lean-checkpoints-2.md#accepted-six-plane-direction-coverage-and-certificate-chunk-joins).

### Six-speed norm geometry from an explicit plane gap

[Read checkpoint](lean-checkpoints-2.md#six-speed-norm-geometry-from-an-explicit-plane-gap).

## Product-plane integer speed bridge (2026-11-19)

[Read checkpoint](lean-checkpoints-2.md#product-plane-integer-speed-bridge-2026-11-19).

## Five-speed norm and prime avoidance, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#five-speed-norm-and-prime-avoidance-19-november-2026).

## Six-coordinate plane semantics (19 November 2026)

[Read checkpoint](lean-checkpoints-2.md#six-coordinate-plane-semantics-19-november-2026).

## Unconditional five-speed bound and primitive transport, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#unconditional-five-speed-bound-and-primitive-transport-19-november-2026).

## Six-speed finite-field prime-product reduction (2026-11-19)

[Read checkpoint](lean-checkpoints-2.md#six-speed-finite-field-prime-product-reduction-2026-11-19).

## Conditional gcd shift test (19 November 2026)

[Read checkpoint](lean-checkpoints-2.md#conditional-gcd-shift-test-19-november-2026).

### Six-speed first-cover support reduction: accepted component

[Read checkpoint](lean-checkpoints-2.md#six-speed-first-cover-support-reduction-accepted-component).

### Accepted six-plane membership-to-family bridge

[Read checkpoint](lean-checkpoints-2.md#accepted-six-plane-membership-to-family-bridge).

## Complete tight-five classification and independent finite lower bound (19 November 2026)

[Read checkpoint](lean-checkpoints-2.md#complete-tight-five-classification-and-independent-finite-lower-bound-19-november-2026).

## Modular support, unit orbits and literal binary lifts, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#modular-support-unit-orbits-and-literal-binary-lifts-19-november-2026).

## Seven-speed norm and reduced prime sets, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#seven-speed-norm-and-reduced-prime-sets-19-november-2026).

## Order-nine automorphism subgroups and orbits

[Read checkpoint](lean-checkpoints-2.md#order-nine-automorphism-subgroups-and-orbits).

## Initial cut pilot and prime-251 binary lifts, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#initial-cut-pilot-and-prime-251-binary-lifts-19-november-2026).

## Rational integer-point lattices and six-speed norm components

[Read checkpoint](lean-checkpoints-2.md#rational-integer-point-lattices-and-six-speed-norm-components).

## Prime filtering and proved runner classes, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#prime-filtering-and-proved-runner-classes-19-november-2026).

## Conditional two-parameter radius estimate

[Read checkpoint](lean-checkpoints-2.md#conditional-two-parameter-radius-estimate).

## Six-speed norm bounds with the four-speed input discharged

[Read checkpoint](lean-checkpoints-2.md#six-speed-norm-bounds-with-the-four-speed-input-discharged).

## Seven-coordinate implications with the five-speed input discharged

[Read checkpoint](lean-checkpoints-2.md#seven-coordinate-implications-with-the-five-speed-input-discharged).

## Four-input prime filtering, 19 November 2026

[Read checkpoint](lean-checkpoints-2.md#four-input-prime-filtering-19-november-2026).

## Li coefficient-sign counterexample

[Read checkpoint](lean-checkpoints-2.md#li-coefficient-sign-counterexample).

## Actual rational-lattice quotient index

[Read checkpoint](lean-checkpoints-2.md#actual-rational-lattice-quotient-index).

## Complete Wright log-concavity disproof

[Read checkpoint](lean-checkpoints-2.md#complete-wright-log-concavity-disproof).

## Fan–Tringali’s power-monoid length-set conjecture

[Read checkpoint](lean-checkpoints-2.md#fantringalis-power-monoid-length-set-conjecture).

## Hartke–Stolee–West–Yancey matching-excess conjecture

[Read checkpoint](lean-checkpoints-2.md#hartkestoleewestyancey-matching-excess-conjecture).

## Simultaneous Ulam decompositions in higher uniformity (partial result)

Not formalized. The [written proofs](../results/ulam-multiple-decompositions/) include the [one-fewer-input case](../results/ulam-multiple-decompositions/one-less.md) and use the [dense unavoidable hypergraph theorem](https://github.com/1337isnot1337/solved-conjectures/issues/1731) with [supplemental finite checks](../results/ulam-multiple-decompositions/sources.md). The [growing-gap theorem](../results/ulam-multiple-decompositions/band.md) and its [extension](../results/ulam-multiple-decompositions/half.md) have analytic proofs. The [two-fewer-input case](../results/ulam-multiple-decompositions/two.md) includes computer-assisted ordering lemmas for [five-sets](../results/ulam-multiple-decompositions/five.md) and [six-sets](../results/ulam-multiple-decompositions/six.md).

## Turán numbers of generalized stars (partial result)

Not formalized. The [proofs](../results/generalized-stars/) include [ordering checks](../results/generalized-stars/sources.md) in four and five.

## Bollobás–Eldridge–Catlin matched clusters (partial results)

Not formalized. The [written packing results](../results/bec-matched-triangle-factors/), [audit](../results/bec-matched-triangle-factors/AUDIT.md), and [chronology](../results/bec-matched-triangle-factors/RESEARCH-CHRONOLOGY.md) cover the structured subcases. No independent review or Lean. Unrestricted BEC remains open. The [cap-ratio-free moderate-population supplement](../results/bec-matched-triangle-factors/HALF-CAP-UNBALANCED-MODERATE.md) is written only. The [balanced source-row theorem](../results/bec-matched-triangle-factors/BALANCED-SOURCE-ROWS.md) is also written only.

The [hard placement-list supplement](../results/bec-matched-triangle-factors/CYCLE-LIST-COMPLEXITY.md) is directly audited in writing, without Lean or independent review.
