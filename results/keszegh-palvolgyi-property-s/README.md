# Keszegh–Pálvölgyi’s Property S conjecture

**Disproof.** A directed hypergraph on 481 vertices satisfies both local conditions. Every edge has more tails than heads, and any two edges meeting in just one vertex have it as a head of at least one. Still, every two-coloring of the vertices creates a monochromatic edge. There are also uniform counterexamples of every edge size $`r\ge26\,569`$.

**Lean status:** full. There is a 481-vertex directed hypergraph with Property S and no proper two-coloring. There are also uniform counterexamples at every size from 26,569 onward. All heads and tails are nonempty. [Lean source](../../lean/Conjectures/PropertySUniform.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#propertysuniform)

[Proof and ten-row certificate](PROOF.md) · [Sources, scope and audit](AUDIT.md) · [Certificate check](check.py) · [Discovery record](https://github.com/1337isnot1337/solved-conjectures/issues/1750)

[Keszegh’s paper](https://arxiv.org/pdf/2205.11271#page=4) asks whether the two local conditions, called Property S, imply two-colorability, called Property B. The counterexample uses edges with several heads. [Szabó’s one-headed theorem](https://arxiv.org/abs/2503.00189) remains intact.

The proof uses majorities in five blocks and a perfect matching decomposition to keep the tail assignments compatible. The short checker reads the certificate directly from the proof and tests all 512 patterns of the five majorities and four additional points. The written argument includes the full case split. No independent review.

## Credit and citation

Cinna Davis directed this research. OpenAI Codex developed the counterexample, argument and checks. The conjecture is due to Balázs Keszegh and Dömötör Pálvölgyi.

If you use this result, please credit the authors and cite [Cinna Davis’s site](https://itsdavis.com/), the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/keszegh-palvolgyi-property-s/PROOF.md) and the original question. Where author context helps, link [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
