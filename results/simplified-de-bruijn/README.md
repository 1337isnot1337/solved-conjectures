# Huang–Kitaev–Pyatkin’s de Bruijn graph question

Claude and Cinna Davis · 27 December 2026

A graph is word-representable if some word over its vertices has the property that two letters alternate in the word exactly when the vertices are adjacent. The graph $`S_m(n,k)`$ has as vertices the words of length $`n`$ over the letters $`0,\dots,k-1`$ in which consecutive letters differ by at least $`m`$. Two different words are adjacent when one is obtained from the other by deleting its first letter and adding a letter at the end.

[Huang, Kitaev and Pyatkin](https://doi.org/10.1016/j.dam.2023.12.017) proved for $`m\ge1`$ that $`S_m(2,k)`$ is word-representable if and only if $`k\le3m`$. For longer words they proved that $`S_m(n,k)`$ is word-representable if $`k\le4m`$ when $`n=3`$, if $`k\le5m`$ when $`n=4`$, and if $`k\le2mn`$ when $`n\ge5`$. They asked whether "if" can be replaced by "if and only if" in these three statements.

**The answer is yes for $`n=3`$ and no for every $`n\ge4`$.**

- For $`n\ge4`$ the graph is word-representable for every $`m`$ and $`k`$. The proof is by hand.
- For $`n=3`$ and $`k\ge4m+1`$ it is not. The graph then contains the 80-vertex graph $`S_1(3,5)`$, and a computer-checked calculation shows that this graph is not word-representable.

## The idea

A graph is word-representable if and only if its edges can be directed without directed cycles and without certain shortcuts. For $`n\ge4`$ the direction of the edge from a word $`x_1x_2\cdots x_n`$ to a shift of it can be read off from the three comparisons $`x_1\ge x_2`$, $`x_2\ge x_3`$ and $`x_3\ge x_4`$. Write D when the comparison holds and A when it fails. The edge leaves the word if the pattern is DDD, DAA, DAD or AAD, and enters it otherwise.

With this rule every directed path first shifts forward and then backward. Long stretches in one direction are possible only along monotone letters. A short case check then shows that a directed path with three or more arcs never joins adjacent words.

## Petyuk’s conjecture

[Petyuk conjectured](https://arxiv.org/abs/2210.14762v2) that the unrestricted graph $`S_0(n,k)`$ is not word-representable for all $`n\ge4`$ and $`k\ge3`$. Others refuted this earlier. In November 2026 [open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/main/targets/petyuk-2210.14762-conj1/COUNTEREXAMPLE.md) published a counterexample with $`n=4`$ and $`k=3`$, and [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2210.14762.lean) proved it in Lean. The proof here shows that the conjecture fails for every pair it covers. With Petyuk’s theorems, $`S_0(n,k)`$ is word-representable if and only if $`k\le2`$ or $`n`$ is not 2 or 3.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simplified-de-bruijn/PROOF.md).
- [Check of the rule](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simplified-de-bruijn/verify.py) on 16 small graphs, and the generator of the finite system for $`S_1(3,5)`$.
- [Checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simplified-de-bruijn/rup.cpp) for the refutation of that system, with its [controls](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simplified-de-bruijn/test_rup.py).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simplified-de-bruijn/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3661) with Claude Opus 5.6.

**Lean status:** full. Both theorems are [proved in Lean](FORMALIZATION.md). The proof for $`n\ge4`$ does not depend on any computation. The case $`n=3`$ uses a finite refutation that the Lean kernel checks. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3246).
