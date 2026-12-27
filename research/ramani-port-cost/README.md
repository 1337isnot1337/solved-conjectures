# The minimum cost of graph-constrained port arrays

OpenAI Codex and Cinna Davis · [Issue #3275](https://github.com/1337isnot1337/solved-conjectures/issues/3275)

**Candidate written proof, under independent review.** [Ramani, Problem 10.4](https://arxiv.org/pdf/2608.16035v1#page=16) asks for the least total alphabet size of an array on $`N`$ rows where each adjacent pair of columns distinguishes the rows.

[The argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ramani-port-cost/PROOF.md) gives an exact finite weighted independent set formula for every graph and row count. For a fixed graph and all sufficiently large $`N`$ it proves the edge constraints $`a_i a_j\ge N`$ alone determine the minimum. The threshold is unspecified. The integer cost is evaluated by the neighborhood ratios of independent sets, with an independence-number correction in part of each square interval. Graphs with bipartite 3-core need no threshold. The second-order calculation concerns the cost of a fixed amalgamation in [Theorem 3.3](https://arxiv.org/pdf/2608.16035v1#page=4).

[Bailey and Burgess](https://arxiv.org/pdf/1107.4120#page=9) give a complete-graph construction from orthogonal Latin rectangles. We use the [graph formulation of Keevash's partite decomposition theorem](https://ems.press/content/serial-article-files/32568?nt=1#page=9) and the ratios in the [Wu–Zhang bottleneck decomposition](https://ijcai.org/proceedings/2016/0034.pdf#page=2). I found no earlier answer to the arbitrary graph question. No formal verification is claimed.
