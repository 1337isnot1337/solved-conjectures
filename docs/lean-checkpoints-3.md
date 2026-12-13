# Lean verification checkpoints, part 3

[Lean verification status and checkpoint index](lean-status.md)

## Erdős–Selfridge least-common-multiple exceptions

The exact exception list has an independently reviewed written proof and exact integer certificates. The classification has no Lean formalization. Ethan Yang’s separate Lean theorem covers all sufficiently large indices. [Proof and verification scope](../results/erdos-1095-uniform-lcm/)

## Shapiro’s separated generators

The [uniform bound and signed construction](../results/erdos-951-shapiro/) have written partial proofs and arithmetic checks. Neither has Lean verification.

## Erdős–Hajnal local triangles and global cliques (partial theorem)

[Erdős 813](../results/erdos-813-local-triangle/) has a written partial proof with finite checks and no Lean verification.

## Mubayi’s non-jump interval question

Written partial theorem with exact arithmetic checks. No Lean formalization, independent review or external refereeing. [Statement and proof](../results/mubayi-initial-interval/)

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

## Bollobás–Eldridge–Catlin matched clusters (partial results)

Not formalized. The [written packing results](../results/bec-matched-triangle-factors/), [audit](../results/bec-matched-triangle-factors/AUDIT.md), and [chronology](../results/bec-matched-triangle-factors/RESEARCH-CHRONOLOGY.md) cover the structured subcases. No independent review or Lean. Unrestricted BEC remains open. The [cap-ratio-free moderate-population supplement](../results/bec-matched-triangle-factors/HALF-CAP-UNBALANCED-MODERATE.md) is written only. The [balanced source-row theorem](../results/bec-matched-triangle-factors/BALANCED-SOURCE-ROWS.md) is also written only.

The [hard placement-list supplement](../results/bec-matched-triangle-factors/CYCLE-LIST-COMPLEXITY.md) is directly audited in writing, without Lean or independent review.
