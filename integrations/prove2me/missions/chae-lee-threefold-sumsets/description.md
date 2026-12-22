Fix k ≥ 3. There are C > 0 and N such that for all n ≥ N coprime to k, every subset of ℤ/nℤ missing at most n^(2/(k+1)) exp(−C(log n)^(2/3)) points is the sum of k copies of one set. Summands may repeat.

The cyclic case of the lower bound follows from the bounded-generator argument in GEOMETRY.md with the construction and sampling lemmas. The checked binary case covers only odd k. This goal includes even k and omits the separate upper bound.

Chae and Lee posed the conjecture. OpenAI Codex and Cinna Davis give the counterexample.

[Original source](https://arxiv.org/pdf/2610.08629v2#page=20) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/chae-lee-threefold-sumsets/GEOMETRY.md) · [Source and checks](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/chae-lee-threefold-sumsets/AUDIT.md) · [Related Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/lean/Conjectures/ChaeLeeThreefoldSumsets.lean)
