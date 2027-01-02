# Lean verification checkpoints, part 3

[Lean verification status and checkpoint index](lean-status.md)

## Erdős–Selfridge least-common-multiple exceptions

The exact exception list has an independently reviewed written proof and exact integer certificates. For 2 ≤ k ≤ 5566 the only exceptions are 2, 3 and 6. For k ≥ 104000000 the sieve proves existence assuming an explicit Chebyshev estimate. The intervening range and the estimate remain outside this shared Lean check. Ethan Yang’s separate Lean theorem covers all sufficiently large indices. [Proof and verification scope](../results/erdos-1095-uniform-lcm/)

## Shapiro’s separated generators

The [uniform bound and signed construction](../results/erdos-951-shapiro/) have written partial proofs and arithmetic checks. A partial [Lean formalization](../results/erdos-951-shapiro/FORMALIZATION.md) proves several steps of both. Neither main theorem is proved in Lean.

## Erdős–Hajnal local triangles and global cliques (partial theorem)

[Erdős 813](../results/erdos-813-local-triangle/) has a written partial proof with finite checks. The bound was [proved in Lean](../results/erdos-813-local-triangle/FORMALIZATION.md) on 2 January 2027.

## Mubayi’s non-jump interval question

Written partial theorem with exact arithmetic checks, [proved in Lean](../results/mubayi-initial-interval/FORMALIZATION.md) on 2 January 2027. No independent review or external refereeing. [Statement and proof](../results/mubayi-initial-interval/)

## Erdős’s arbitrary-cardinal bipartization conjecture

The full arbitrary-cardinal construction has a written proof and
finite checks of the shift orientation and the all-orders arguments.
No formalization is registered.
[Proof, review and checks](../results/erdos-arbitrary-cardinal-bipartization/).

## Universal Gaussian cold spots of dual type A

The all-rank theorem, its equality cases and its positive Hessian have a reviewed written proof. No Lean formalization is registered. [Statement and verification scope](research-results/dual-a-universal-cold-spots/README.md)

## Book domination roots and monophonic circulants

Both [all-orders classifications](research-results/README.md#all-orders-graph-classifications) have written proofs and executable checks. Neither manuscript has a registered formalization.

## Erdős–Sauer decomposition conjecture

[Bounded multiplicity](research-results/erdos-sauer-multiplicity/MULTIPLICITY.md) has a written partial proof with finite checks and no Lean verification.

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

Complete. Lean identifies the first-entry permutation counts with the quotient
rows. A direct inverse-series estimate supplies the uniform error bound.
Together with all 53 base rows and the 205 interval boxes this proves
strict log-concavity in the interior and the original Conjecture 7.1.
[Lean scope and receipt](../results/defant-engen-miller-lassalle/FORMALIZATION.md).

## Sobolewski–Ulas’s binary-partition exception regularity conjecture

Partial. Lean proves exact binary-partition congruences for all inputs, inclusion of the explicit layers in the original exception set, and the layer nonregularity in power-of-two bases. For actual nonregularity, Legendre’s sufficiency direction remains external, together with the Cobham–Durand implication for other bases. [Lean scope and receipt](../results/sobolewski-ulas-exception-regularity/FORMALIZATION.md).

## McNamara–Steingrímsson’s interval rank-unimodality conjecture

Complete for Conjecture 9.4. Lean proves that the actual repeated-sum interval has three consecutive rank sizes 8,598,793,292,661, 8,598,464,986,146 and 8,599,053,474,845. The strict dip refutes rank-unimodality of all classical permutation pattern intervals. [Lean proof and receipt](../results/mcnamara-steingrimsson-rank-unimodality/FORMALIZATION.md).

## Seven upper-half circular chromatic index certificates

Lean verifies the seven graphs and the combined existence result for every maximum degree from eight. Six of the seven exact indices are known from the certificates. The degree-15 graph has a strict upper-half interval. [Graph bounds and all-degree theorem](../results/circular-index-upper-half-remaining-deltas/FORMALIZATION.md).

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

Lean 4.35.0 strict build, 49-owned-declaration/9-endpoint axiom audit, and stock replay passed. [Lean scope](../results/csordas-vishnyakova/FORMALIZATION.md) · [Exact receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/csordas-vishnyakova/verification/lean-receipt.json).

## Ma–Tang’s random subset-sum threshold conjecture

Lean 4.35.0 passed the 32-module strict build, 1,514-declaration owned-axiom audit, and 32 stock replays. The original target and equation (1) are checked, not the separate bounded-error supplement. [Lean scope](../results/ma-tang-random-subset-sums/FORMALIZATION.md) · [Exact receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/ma-tang-random-subset-sums/verification/limsup-receipt.json).

## Gravgaard–Lee’s Lüroth diameter question

The [Lean formalization](../results/gravgaard-lee-diameter-condition/FORMALIZATION.md) proves the exact positive sum hull for arbitrary finite lower digit bounds of total diameter at least one, including equality. It also proves necessity of this threshold for modulo-one coverage. The eight-module closure passed strict compilation, the complete owned-declaration axiom audit, and stock-kernel replay. See the [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/gravgaard-lee-diameter-condition/verification/receipt.json).

## Ulas’s disjoint-block square-product conjecture

The [Lean formalization](../results/ulas-disjoint-square-blocks/FORMALIZATION.md) proves the original Conjecture 4 for every common length at least five and the stronger common-length theorem for every positive length. The nine-module source closure passed strict compilation, the complete owned-declaration axiom audit, and stock-kernel replay. The bounded mixed-length supplement remains unformalized. See the [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/ulas-disjoint-square-blocks/verification/receipt.json).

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

## Parking-function excedance certificate

Lean proves the marked counting recurrence and its bijection with actual parking words, identifies the exact length-17 coefficient row, and proves the existence of a nonreal root. [Lean scope](../results/alexandersson-parking-excedance/FORMALIZATION.md)

## Wang–Yang's Fuss–Narayana conjecture

Complete for all six matrices of Conjecture 4.1 at every integer parameter `m ≥ 2` and every finite minor on arbitrary strictly increasing row and column selections. Lean proves total nonnegativity for `[B(n, k)]`, `[A(n, k)]`, `[B(n, n - k)]`, and `[A(n, n - k)]`, and strict total positivity for `[B(n + k, k)]` and `[A(n + k, k)]`, proving Krattenthaler's product determinant (Lemma 3), Cauchy–Binet, the column STP criterion, the triangular flag-minor test, and Galvin–Pacurar Theorem 1.2 from scratch. The five-module closure passed strict compilation, the complete 322-declaration all-owned axiom audit (270 theorems, 79 private declarations), and stock-kernel replay. [Lean scope and receipt](../results/wang-yang-fuss-narayana/FORMALIZATION.md).

## Circular-index certificates within the package memory limit

The finite circular-index certificates for degrees 49, 50, 51, 53, 55 and 59 now verify their vertex tables in groups of sixteen. All six modules passed the normal Lake build under the configured 4.5 GB limit. The joint finite, stored-graph and all-degree proof suites also passed strict compilation, full axiom audit and stock-kernel replay twice. [Finite certificates](../results/circular-index-complete-minus-edges/FORMALIZATION.md) · [Stored insertions](../results/circular-index-upper-half-circulants/FORMALIZATION.md) · [All degrees](../results/circular-index-upper-half-remaining-deltas/FORMALIZATION.md).

## Burstein’s A218225 enumeration conjecture

Complete for the two outstanding avoidance classes `X = Av(2134, 42153, 24153)` and `Y = Av(2143, 42135, 24135)`. Lean proves literal equinumerosity `countX n = countY n` for every `n : ℕ` (including `n = 0`) and proves that their common nonempty generating series `P ∈ PowerSeries ℤ` is the unique zero-constant-term solution to `P = (1 + P)(x + (1 - x)P^2)`. The six-module closure passed strict compilation, the complete 815-declaration owned axiom audit, and stock-kernel replay. [Lean scope and receipt](../results/burstein-a218225-enumeration/FORMALIZATION.md).

## Revised Tan–Zhou conjecture

The [Lean formalization](../results/revised-tan-zhou-luroth/FORMALIZATION.md) proves the exact Hausdorff dimension for every positive nonincreasing approximation function bounded by one. The proof checks the literal unreduced denominators, the cylinder upper bound, and the lower bound by a Hölder decoding of nested target intervals. The eleven-module closure passed strict compilation, the complete owned-declaration axiom audit, and stock-kernel replay. See the [local receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/revised-tan-zhou-luroth/verification/receipt.json).

## Braun–Bruegge’s minimum facet conjecture

Lean proves both global minimum clauses of Conjecture 2 for the actual facets of the symmetric edge polytope. It establishes the exact even and odd formulas and the equality criterion up to graph isomorphism. The scoped gate passed for 19 modules, all 433 owned declarations and 30 required endpoints, followed by pinned kernel replay. The matching-number refinement remains a written supplement. [Lean scope](../results/braun-bruegge-minimum-facets/FORMALIZATION.md) · [Verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-braun-bruegge-complete-20261124/receipt.json)

## Feldheim–Feldheim’s weighted tail conjecture

Complete for original Conjecture 1, with every positive weight below one, arbitrary distinct laws and atoms. The terminal theorem uses literal noncompact almost-sure support and an actual infinite limsup. Twenty fresh strict modules, the complete audit of 179 declarations and all thirty required endpoints, and exact stock-kernel replay passed. The higher-dimensional norm and finite-threshold supplements remain unformalized. [Scope](../results/feldheim-weighted-tail/FORMALIZATION.md) · [Independent review](../results/feldheim-weighted-tail/LEAN_REVIEW.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/feldheim-weighted-tail/verification/receipt.json).

## Hajdu–Sárközy’s shifted-product total primitivity conjecture

The [complete Lean formalization](../results/hajdu-sarkozy-shifted-products/FORMALIZATION.md) proves the original conjecture for every exponent pair at least two and every finite modification. It also proves every nonzero-shift two-variable symmetric-difference perturbation at the inverse minimum-exponent scale, and the full summable-family theorem with actual real-threshold counts and a positive retained-count limsup. Coefficient representations may overlap, and the candidate factor sets may be infinite.

The twenty-four-module closure, comprising thirteen new modules and eleven unchanged dependencies, passed strict builds, the complete all-owned/private axiom audit, and exact stock-kernel replay. All fifty-three required endpoints are checked, and only the three standard axioms occur. The [independent review](../results/hajdu-sarkozy-shifted-products/LEAN_REVIEW.md), [proof receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-products/verification/receipt.json), and [publication binding](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-products/verification/publication-binding.json) distinguish the proof gate from metadata-only registration checks. The optional extension to more than two variables is not separately formalized. Existing credits, priority uncertainty, and catalogue rank are retained; reused dependencies and corollaries are not additional results.

## Fractional powers of geometric sums and sharp coefficient-segment bounds

The original Conjecture 1.2 is complete, with every positive geometric-polynomial length and every section degree proved. The literal Taylor coefficients use iterated complex derivatives. Actual beta measures, their transport identity, the finite-section integral identity, and every closed-disk boundary point are included. Twenty-one fresh strict modules, the complete all-owned/private axiom audit, and exact stock-kernel replay passed; only the three standard logical axioms occur. [Scope](../docs/kovalev-fractional-taylor-sections/FORMALIZATION.md) · [Statement review](../docs/kovalev-fractional-taylor-sections/LEAN_REVIEW.md) · [Receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-kovalev-zero-free-complete-20261124-162051/receipt.json).

The recorded fractional-exponent and sharp-segment supplements remain unformalized. One original conjecture is counted; individual lengths and degrees are not separate results. The repository-wide cache/hosted/deployment follow-up is [issue #563](https://github.com/1337isnot1337/solved-conjectures/issues/563).

## Gravgaard–Lee’s mixed upper/lower Lüroth conjecture

Complete for original Conjecture 2.6 and the stronger exact interval equality, for every k≥2. Lean constructs actual infinite expansions, proves the finite zero-tail repair, and includes the threshold-two boundary. The [scope report](../results/gravgaard-lee-upper-lower-luroth/FORMALIZATION.md) and [independent review](../results/gravgaard-lee-upper-lower-luroth/LEAN_REVIEW.md) record the correspondence. The [complete receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-gravgaard-lee-upper-lower-complete-20261124-162051/receipt.json) covers 12 strict source builds, 664 declarations, 475 theorems, 173 private declarations, 29 required endpoints, and exact stock replay. Only the three allowed standard axioms occur. Aggregate verification and public deployment remain separate in [#563](https://github.com/1337isnot1337/solved-conjectures/issues/563). The two reused previously completed Lüroth modules are not recounted. The mixed bounded-digit dependency retains its original proof already published through [PR #547](https://github.com/1337isnot1337/solved-conjectures/pull/547).

## Coulangeon–Lazzarini’s two-shell conjecture

[Lean refutes Conjecture 21 in dimension ten](../lean/Conjectures/CoulangeonLazzariniRealLattice.lean).
It verifies the full-rank discrete lattice in real space, identifies its first two
positive squared norms as 4 and 8, and checks the two spherical moment
identities and the failure at squared norm 9. The [integer-coordinate proof](../lean/Conjectures/CoulangeonLazzariniShells.lean)
also verifies the arbitrary-delay parity-lattice family.
The orthogonally indecomposable family and height results remain open in Lean.

## Hajdu–Sárközy’s shifted-power perturbation conjecture

The [complete Lean formalization](../results/hajdu-sarkozy-shifted-power-perturbations/FORMALIZATION.md) proves the original conjecture for every exponent at least two and the stronger nonzero-shift symmetric-difference theorem. The actual real-threshold error is little-o of the root scale; arbitrary nontrivial positive-integer product decompositions are excluded after every finite modification. The original root-zero convention is included.

The eleven-module closure passed strict compilation, the all-owned/private transitive axiom audit, and exact stock-kernel replay. The audit covers 185 declarations, 157 theorems, and twenty required endpoints, allowing only `propext`, `Classical.choice`, and `Quot.sound`. The [independent review](../results/hajdu-sarkozy-shifted-power-perturbations/LEAN_REVIEW.md) checks the exact source statement, the full argument and the frozen verification evidence. The [portable receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/hajdu-sarkozy-shifted-power-perturbations/verification/receipt.json) is distinct from the retained lane and interrupted-run records. The optional weaker-hypothesis retained-limsup supplement remains unformalized. Existing proposer/proof-author credits and bounded priority uncertainty are retained; this is one existing conjecture entry.
