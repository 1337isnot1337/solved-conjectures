# A relative counterexample to Erdős’s ordinal pentagon problem

OpenAI Codex and Cinna Davis · 26 December 2026

Erdős asked whether every graph on $`\alpha=\omega_1^{\omega+1}`$ contains a pentagon or an independent set of order type $`\alpha`$. A pentagon consists of five distinct vertices joined cyclically, with any extra edges allowed. The independent set must have the prescribed order in the original well-order. Just one of the $`\omega_1`$ consecutive columns of type $`\omega_1^\omega`$ already has the cardinality of the whole graph.

**Adding $`\aleph_1`$ Cohen reals to any ground model of ZFC gives a counterexample.** The resulting graph has neither a triangle nor a pentagon. Each column is independent, yet no independent set has type $`\alpha`$. The same existence conclusion holds after adding any uncountable number of Cohen reals.

The forcing with $`\aleph_1`$ coordinates preserves CH if it holds initially. Thus if ZFC is consistent, even ZFC + CH cannot prove the proposed positive relation. **The original truth question remains open.** The construction does not prove failure in ZFC or from CH alone. Independence would also require a model of the positive relation.

## Why five is the boundary

In ZFC, a graph on $`\alpha`$ has an independent set of type $`\alpha`$ whenever the vertices within distance three of each center admit a finite coloring. A graph omitting any one fixed odd cycle of length at least seven has this property. In the Cohen example every ball of radius two is bipartite, but some ball of radius three has infinite chromatic number.

This gives the exact list of ordinary cycle lengths for which the positive assertion is provable in ZFC, assuming consistency.

- All even lengths from four onward follow from the complete bipartite alternative of Erdős, Hajnal and Milner. See Laver, p. 116, <https://www.cs.umd.edu/~gasarch/TOPICS/ramseydegrees/LaverSca.pdf#page=22>.
- All odd lengths from seven onward follow from the radius-three theorem and the level ordering of Erdős, Faudree, Rousseau and Schelp, <https://users.renyi.hu/~p_erdos/1978-18.pdf#page=4>.
- The triangle assertion is false in ZFC by Larson, <https://doi.org/10.1007/BF02762052> and <https://people.clas.ufl.edu/jal/files/jal30g.pdf#page=150>. For the pentagon we obtain relative consistency of failure.

## How the graph is built

Each column is divided into successive levels of types $`\omega_1,\omega_1^2,\omega_1^3,\ldots`$. We allow edges to go forward in column and down in level, subject to inequalities on ordinal labels. These restrictions give a countable coloring by level.

Above any fixed level, a proposed independent set of full type must meet some higher level uncountably often in each of unboundedly many columns. We use this twice to choose endpoints in two finite graphs. Keeping a copy of one graph inside the other lets us map their union into a graph already known to omit triangles and pentagons. One endpoint lies at distance at least three from the common vertices and the other at distance at least two. Adding the edge between them therefore cannot close a pentagon.

## Sources and proof status

Erdős posed the problem in 1975, Section I, p. 183, <https://users.renyi.hu/~p_erdos/1975-33.pdf#page=1>. He credits Hajnal and himself with the positive result for $`\omega_1^\omega`$ in Section 2, p. 135, <https://users.renyi.hu/~p_erdos/1982-24.pdf#page=5>. Komjáth and Shelah’s Theorem 5 gives a forcing precedent, <https://shelah.logic.at/files/95727/303.pdf#page=7>. Their Theorem 7 gives a positive result at $`\omega_1^2`$, <https://shelah.logic.at/files/95727/303.pdf#page=9>.

OpenAI Codex developed the forcing construction and the radius-three argument and wrote the proof. Separate OpenAI Codex reviews examined the finite conditions, the Cohen equivalence and the source statements. This is a written partial result without Lean verification or external refereeing.

- Paper · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-ordinal-pentagon/PENTAGON.md>
- Source comparison and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-ordinal-pentagon/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-hajnal-ordinal-pentagon) is a statement with a proof placeholder. The result has a written proof only. The shared Lean package does not cover this result. An [external Lean proof](#external-lean-proof-of-the-mission-goal) of the radius-three theorem and its consequence for odd cycles of length at least seven is recorded below. It does not cover the relative counterexample.

<details>
<summary>Citation</summary>

If you use the relative counterexample or the radius-three theorem, please cite OpenAI Codex and Cinna Davis, *A relative counterexample to Erdős’s ordinal pentagon problem* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hajnal-ordinal-pentagon/PENTAGON.md>, and <https://itsdavis.com/>. Please credit the earlier results cited above when using them. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[Full independent sets from finite colorings of radius-three balls](../../integrations/prove2me/missions/erdos-hajnal-ordinal-pentagon/goal.lean) · [Lean proof](../../integrations/mission-proofs/radius_three_and_odd_cycles.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves two of the ZFC statements under “Why five is the boundary”, the radius-three theorem and its consequence for odd cycles of length at least seven. A graph on $`\alpha`$ has an independent set of type $`\alpha`$ whenever the vertices within distance three of each center admit a finite coloring, where the number of colors can depend on the center. For every odd $`\ell\ge7`$, a graph on $`\alpha`$ contains a cycle of length $`\ell`$ or an independent set of type $`\alpha`$. The counterexample after adding Cohen reals and the statements on even lengths and triangles are not part of this, and the pentagon question itself remains open. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
