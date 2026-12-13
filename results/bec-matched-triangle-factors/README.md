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

The [mixed-interior buffer criterion](MIXED-BUFFER-INTERIORS.md) allows a smooth blue core and a buffer combining clique blocks with large sparse blocks. It is a structural partial, not unrestricted packing.

[Prebooking full-size cliques](PREBOOKED-FULL-CLIQUES.md) handles attached clique blocks of order $s$ by fixing them before sampling the red reserve. The remaining buffer is packed using bounds based on its effective width.

The [clique-to-core extension](PREBOOKED-DIFFUSE-ATTACHMENTS.md) allows diffuse edges from the clique blocks into the smooth core. [Marked clique slots](PREBOOKED-HEAVY-CORE-SLOTS.md) may have arbitrarily concentrated core attachments under the stated reserve budget. These are structural partials at the exact degree threshold.

The [safe-half construction](PREBOOKED-SPLIT-CORE.md) handles marked linear-degree attachments even when the ordinary reserve is too small for the earlier forced-reserve budget, provided each core cluster has a common safe half.

The [row-specific attachment theorem](PREBOOKED-ROW-LISTS.md) also works with no universally safe slot in a core cluster, using a reserve charge for overlapping red neighborhoods only.

The [marked-pair booking theorem](PREBOOKED-MARKED-PAIRS.md) removes the global red codegree restriction under a local marked-pair budget, with at most one marked slot per booked clique.

[Booking several marks per clique](PREBOOKED-MULTIPLE-MARKS.md) preserves arbitrary-red packing when the marked cliques have enough room to choose independent fillers after booking their marked slots.

The [full-capacity variant](PREBOOKED-FULL-CAPACITY-MARKS.md) removes the size loss for multiply marked cliques when fewer cliques need booking.

The [connected-clique extension](PREBOOKED-CONNECTED-CLIQUES.md) allows edges between booked cliques through marked slots, with an explicit charge for affected fillers.

The [unmarked-interface extension](PREBOOKED-UNMARKED-INTERFACES.md) permits edges with neither endpoint marked and preserves the light row bounds after conditioning on packing those interfaces.

The [growing-degree variant](PREBOOKED-GROWING-UNMARKED-DEGREE.md) permits unbounded unmarked external degree by conditioning the layout of whole filler pools before their internal permutations.

The [dense-interface variant](PREBOOKED-QUADRATIC-INTERFACES.md) permits quadratically many unmarked edges in a booked-clique interface by pruning a small number of red candidate fillers.

The [mixed-interface theorem](PREBOOKED-MIXED-INTERFACES.md) handles both growing sparse degree and quadratic dense interfaces in a single booking, charging only the dense interfaces for filler pruning.

The [weighted dense-interface theorem](PREBOOKED-WEIGHTED-DENSE.md) removes the uniform dense quotient cap, replacing it with reciprocal, slotwise, and filler budgets.

[Aggregate row pruning](PREBOOKED-AGGREGATE-PRUNING.md) sums the dense conflict loads before charging filler capacity. [Layout-sensitive pruning](PREBOOKED-LAYOUT-PRUNING.md) instead concentrates the actual aggregate load over layouts, certifying examples with growing interface and quotient degrees at the exact threshold. Both retain the booked smooth-core model.

## Hard placement-list complexity

[Proofs and scope](CYCLE-LIST-COMPLEXITY.md). For two matchings, the hard-list problem is polynomial-time solvable with four-vertex blue list components and NP-complete with a six-vertex cap on both sides. This does not resolve unrestricted BEC.
