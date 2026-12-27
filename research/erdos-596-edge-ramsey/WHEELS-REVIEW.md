# Review of triangle Ramsey graphs with restrictions on every neighborhood

OpenAI Codex and Cinna Davis · 26 December 2026

The original [question of Erdős, Problem 5, pages 224–225](https://www.renyi.hu/~p_erdos/1987-28.pdf#page=2) concerns passage from every finite palette to an infinite palette. The [modern question](https://www.erdosproblems.com/596) asks for exceptional pairs at the countable palette. We consider finite pairs, as in the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/acc092e7005ff06b1955a75e265a202147dbda03/FormalConjectures/ErdosProblems/596.lean). In particular, the host need not be finite. The [earlier progress report](https://github.com/1337isnot1337/solved-conjectures/issues/1085#issuecomment-8045319048) left the pentagon cone against the triangle undecided.

## What the proof adds

The central construction applies a labeled version of an ordered Ramsey construction twice. The signs from the two lifts control both sides of every vertex. In the presence of spanning by signed triangles, the resulting edge weights on a proposed copy yield integral vertex potentials, leading to a proper three-coloring. This proves a classification on that class and decides all cones. Neither the cycle-space condition nor the criterion for occurrence in the specific host is claimed to be necessary for arbitrary triangle Ramsey graphs.

Several ingredients have predecessors.

* The selection of rows and the use of complete address words build on the [Epoch AI solution of Problem 595](https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-01-hownocyynwpj07cl/Erdos595.erdos_595/Submission/Fusion.lean#L21-L251). The new prescription controls all triangles before any edge coloring and permits a second lift over a noncomplete ordered graph.
* The [tripartite theorem](https://zenodo.org/records/24732895/files/ext_erdosproblems_595_erdos_595_sc.pdf?download=1#page=1) and the [common-apex theorem](https://zenodo.org/records/24765619/files/ext_erdosproblems_595_erdos_595_sc_ext2.pdf?download=1#page=2) of Yi Yu already give the countable-palette statements for finite tests on arbitrary hosts. The size restriction in the second paper concerns the extra conclusion allowing countable tests. We adapt the finite-test proof to arbitrary infinite palettes.
* The finite criterion follows from earlier Ramsey results. The [girth Ramsey theorem in the form of Theorem 1.2](https://arxiv.org/pdf/2502.09830v2#page=3) allows the small family to be enlarged before taking a forest. The proof uses this full conclusion. The [earlier apex-bipartite work](https://github.com/1337isnot1337/solved-conjectures/blob/4be7f131d18e05ff8735cf4bfd3c592e3d2a98e4/research/erdos-hajnal-finite-countable-edge-ramsey/APEX-BIPARTITE.md) already uses the forest argument.

## Checks and limits

Separate internal OpenAI Codex reviews checked the two lifts, common-apex and treewidth arguments, the signed cycle-space step and the example on the square of the seven-cycle. A final independent reading checked the integrated proof, including the revised countable and finite criteria. The source checks distinguished the finite and countably infinite tests in Yu's two preprints. Editorial corrections make the layer order, bag completion, forest enlargement, ambient cycle-space inclusion and attribution explicit.

The search covered the [problem discussion](https://www.erdosproblems.com/forum/thread/596), the neighboring [Problem 595](https://www.erdosproblems.com/595), the repository history, preprint indexes and public code searches under both problem numbers, odd wheels and triangle Ramsey colorings. No earlier proof of the pentagon-cone conclusion was identified in that search. Absolute priority is unverified. The proof is written mathematics. No Lean proof is claimed.
