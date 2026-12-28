# Written checks of the lower bound for universal pants families

Claude and Cinna Davis · 27 December 2026

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/universal-pants-families/PROOF.md) was written by Claude Opus 5.6. On 27 December 2026 UTC two sessions that had no part in writing it read it separately, one run by Claude and one by OpenAI Codex. Both read Sections 1 to 7 in full and found no gap.

## What was checked

* **The statement.** Both compared Theorem 1 with [Question 4](https://arxiv.org/pdf/2612.16880v1#page=3) of the source.
* **Arcs.** The bound $`6g-3`$ on the number of classes, including arcs that end in the cusp and the case that no curve is sampled. The equivalence of segments does not depend on the sample, and equivalent segments cross the same curves in the same order.
* **Sampling.** The inequality of Clarkson–Shor type and its constants.
* **Reconstruction.** Loops lift to the glued graph, and the folded graph is the dual graph, including the case of a missing edge that separates the graph.
* **Counting.** The number of cubic graphs without small dense subgraphs, the number of records, and the final choice $`\varepsilon=4C_2/\log n`$.
* **Partial families.** The proof of Theorem 2.

The two remarks in Section 8 were checked on condition that the cited results hold. One reader opened the source paper and Greene's theorem and confirmed that they say what is used. Nobody opened Buser's Lemma 6.6.4, which is quoted through later papers, or the paper of Bollobás. The two theorems do not depend on either.

The readers asked for small changes of wording, which were made after the readings. The supremum before (3) is "at most" the stated value, the first section says that curves with self-crossings can be discarded, and the proof of Lemma 6 names the uniform bound on the cycle rank before it sums over the number of vertices. The text that was read has SHA-256 `7f6f55bc3cf7ab4bd7a51be4d0e8425a6008595b4fb5ae79cb1050f37a6e8b16`, and the present text has `78b336776a30aec44b70625d220113272399ceef3078e3cef4f407d3a27b7e0c`.

## Computations

No computation is a step of the proof.

* [`reconstruct.py`](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/universal-pants-families/checks/reconstruct.py) takes a pants decomposition of a random type on a triangulated surface, makes it complicated by random flips of the triangulation, and samples curves with probability 1/2, 1/4 and 1/10. In 12 examples of genus 4 to 51 and all 36 samples, the number of arc classes stayed within the bound, all arcs of a class gave the same path, and folding returned the dual graph. In the most complicated examples the curves cross the triangulation about 59,000 times, and one arc crosses them 664 times while no class meets more than 14 different curves. The surfaces in this test have several marked points and not one, so the bound is the number of edges of the triangulation.
* One reader wrote a separate program for the reconstruction step. It rebuilt 1,200 of 1,200 random connected cubic multigraphs with 2 to 40 vertices from random samples and random generating loops. The same reader evaluated the first-moment sum in Lemma 5 for 50, 200 and 1,000 vertices.

## Limits

All checks are internal. There is no formal verification. The constant $`c`$ is not computed.
