For each n ≥ 13, every subset of {1,…,2n} with more than n+z(n) elements contains all pair sums of five distinct positive integers, where z(n) counts distinct positive Fibonacci numbers through n. The summands need not be in the subset and pair sums may coincide.

This asks for the full upper bound including the finite reduction in proof.md. Existing Lean results cover sufficiently large n, the matching construction and the counterexample at 12.

John Erlbacher proposed C3 and the Fibonacci construction for the Choi–Erdős–Szemerédi problem. OpenAI Codex and Cinna Davis give the computer-assisted upper bound.

[Original source](https://github.com/demonstrandum-research/artifacts/blob/ec4b50507451094cd0e3710ceb9d9f1838aa58a0/problems/p4-erdos866/paper/draft-866.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/erdos-866-positive-five/proof.md) · [Source and checks](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/erdos-866-positive-five/review.md) · [Related Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/lean/Conjectures/Erdos866PositiveFive.lean)
