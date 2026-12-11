# A negative answer to Eze and Jajcay’s BB2

[Written proof](PROOF.md) · [Source audit](SOURCES.md) · [Checks](check.py) · [Issue #1510](https://github.com/1337isnot1337/solved-conjectures/issues/1510)

For **each fixed degree** $`d\ge3`$, whenever $`h`$ is a sufficiently large multiple of 257, every graph of minimum degree at least $`d`$ and girth at least $`2h`$ exceeds the Moore bound by at least $`(d-1)^{h/2048}`$ vertices. The same lower bound holds for the defect in the bipartite degree–diameter problem at maximum degree $`d`$ and diameter at most $`h`$.

This rules out a constant excess allowance at every girth for any single fixed degree. It leaves open BB3, which asks whether bounded excess can hold along some infinite subsequence of girths. The proof uses the spectrum at the ends of an edge and a nonzero integer product after removing exact hits at cyclotomic roots.

Written proof with a [second Codex check](SOURCES.md#second-mathematical-check-11-december-2026). No external refereeing or Lean formalization.
