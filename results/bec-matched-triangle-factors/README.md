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

## Blue buffers

[Separated and sparsely attached buffers](BLUE-BUFFER.md), [frugal leftovers with heavier attachments](FRUGAL-BUFFER.md), and [uniform reserves with linear buffer-internal and buffer-to-core degree](UNIFORM-RED-RESERVE.md). These give ordinary packing at the exact red cap under a smooth clustered blue core and the stated directional attachment conditions. Unrestricted BEC remains open.

[Average attachment per cluster](AVERAGE-BUFFER-ATTACHMENT.md) can replace a uniform bound on the attachments of individual core vertices.

[Global mean attachment](GLOBAL-BUFFER-ATTACHMENT.md) can replace the per-cluster bound at a width that depends on how concentrated the blue attachments are.

### Dense buffer blocks

[Dense interiors](DENSE-BUFFER-BLOCKS.md) let the buffer contain cliques. [Frugal red reserve classes](FRUGAL-BUFFER-BLOCKS.md) reduce the cost of edges between blocks and to the core. [Concentrated buffer interfaces](CONCENTRATED-BUFFER-INTERFACES.md) remove the per-pair external degree cap between buffer blocks while retaining an explicit total degree and attachment bound. The smooth core assumption remains.
