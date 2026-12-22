# Gyárfás–Riasanovsky–Sherman-Bennett’s one-intersection question

**Disproof.** A hypergraph on 40 vertices has 540 edges of size four. It needs four colors to keep every edge from being monochromatic. Its graph of one-point intersections needs only three colors.

**Lean status:** full. For every odd k ≥ 3 and s ≥ 2 the constructed 2s-uniform hypergraph has weak chromatic number k + 1 and one-intersection chromatic number k. The chromatic Ramsey number for a two-edge star is exactly k + 2. The wider star classification remains written. [Lean source](../../lean/Conjectures/GyarfasRamsey.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#gyarfasramsey)

The same gap occurs for every even edge size $r\ge4$ and every odd number $k\ge3$ of colors on the one-intersection graph. The chromatic Ramsey number of two $r$-edges meeting at one point is exactly $k+2$ in this range.

The [star extension](STARS.md) shows that for every even uniformity at least four, the ordinary Ramsey lower bound for stars with at least two edges and at least two edge colors is attained exactly in the two-edge, two-color case. In particular, the lower bound can fail for trees.

[Proof and four-vertex block design](PROOF.md) · [Sources and audit](AUDIT.md) · [Finite check](check.py) · [Publication record](https://github.com/1337isnot1337/solved-conjectures/issues/1720)

This answers [Question 9 of Gyárfás, Riasanovsky and Sherman-Bennett](https://users.renyi.hu/~gyarfas/Cikkek/176_disc_10594.pdf#page=4) and [Problem 3.3 of Blázsik and Lemons](https://arxiv.org/pdf/2406.12118v1#page=5) by the same family. The separate [even-color conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/842) remains open here.

**Verification.** The proof is combinatorial and does not depend on computation. The Python check constructs the 40-vertex example and counts its proper three-colorings. Author self-audit only. No independent review.

## Credit and citation

Cinna Davis directed this research. OpenAI Codex developed the construction, proof and check. The construction starts from the odd-color complete-graph example in the paper by Blázsik and Lemons.

If you use the result, please credit the authors and cite [Cinna Davis’s site](https://itsdavis.com/), [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gyarfas-one-intersection/PROOF.md) and the original problem. When author context helps, link to [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
