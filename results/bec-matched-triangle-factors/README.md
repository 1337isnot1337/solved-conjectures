# Bollobás–Eldridge–Catlin conjecture

**Lean status:** none.

**Unranked structural partial.** For sufficiently large even class size s and even class count L at least s + 2, arbitrary red graphs of maximum degree at most s pack against blue matched-cluster cycle factors. The cycle length profile, cluster interiors, and interface matchings may be arbitrary within this model. At L = s + 2, full interfaces and clique-minus-perfect-matching interiors reach the exact degree-product threshold with both degree caps s. A separate proof covers every prescribed quotient forest of fixed maximum degree, including branching trees, under the same conditions. Neither proof covers general branching quotients with cycles or settles the unrestricted conjecture.

- [Arbitrary cycle factors: theorem and proof](CYCLE-FACTORS.md)
- [Arbitrary bounded-degree forests: theorem and proof](FORESTS.md)
- [Triangle-factor case](GENERAL.md)
- [Sparse cuts and reservation transfer](CUTS.md)
- [Triangle product lemmas](ROTORS.md)
- [Original extremal-cut proof](PROOF.md)
- [Sources, priority, and verification scope](AUDIT.md)

Direct written self-audit. No independent review or Lean formalization.

## Hard placement-list complexity

[Proofs and scope](CYCLE-LIST-COMPLEXITY.md). For two matchings, the hard-list problem is polynomial-time solvable with four-vertex blue list components and NP-complete with a six-vertex cap on both sides. This does not resolve unrestricted BEC.

[Mixed-factor algorithm](MIXED-LIST-REPAIR.md) and [sharp local density threshold](DENSE-FACTOR-SHARP-REPAIR.md). A balanced blue factor with q slots can always be repaired locally when its minimum allowed degree is at least one more than the ceiling of q/2. With one degree less, there are factors that fail even to admit a placement after the external conflicts are removed.

[Degree-load repair](DEGREE-LOAD-REPAIR.md), [odd-order sharpness](DEGREE-PRODUCT-SHARPNESS.md), and [even-order critical cores](EVEN-FACTOR-CORE.md). The sharp odd-order guarantee grows with the product of the red and blue degree caps. The lower even bound suffices when internally saturated vertices on one side are independent; the general large even case is not resolved.
