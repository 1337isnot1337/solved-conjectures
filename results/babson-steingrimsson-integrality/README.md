# Babson–Steingrímsson’s higher-degree integrality question

**Counterexamples in every mean degree from four upward.** [NSXSHINOBI](https://github.com/NSXSHINOBI) developed the construction, proof and verifier with Codex and contributed them in [PR #1268](https://github.com/1337isnot1337/solved-conjectures/pull/1268).

**Lean status:** complete on Prove2Me. [@queelius](https://prove2.me/submissions/c12b7c47-3216-42fa-9337-02a1afb9bacb) formalized the [full family](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/babson-steingrimsson-integrality.lean), including the exact eventual mean degree. The [earlier length-26 proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/lean/Conjectures/VincularPermutation.lean) treats the quartic obstruction. [Scope and credits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/babson-steingrimsson-integrality/FORMALIZATION.md#every-mean-degree-above-three).

An open vincular pattern prescribes an order on selected entries of a permutation and can require certain consecutive selections to be adjacent. Can an integer-valued sum of pattern counts with nonnegative real coefficients always be rewritten with nonnegative integer coefficients, keeping the same maximum pattern length? [Babson and Steingrímsson, Remark 6 and Question 7](https://arxiv.org/html/2612.05763v1#Thmtheorem6) describe the result for at most quadratic mean growth and ask about higher degrees.

For each integer $`j\ge4`$, set $`d=7j-2`$. There is a statistic on all permutations whose mean on permutations of size $`n`$ is eventually a polynomial of degree $`j`$. It has a nonnegative half-integer expression using open patterns of length at most $`d`$. Every nonnegative integer expression at that length limit fails.

The proof starts with a table of 64 integers. It can be built by adding sixteen simple indicator functions with weight one half. Giving the indicators nonnegative integer weights would force one of those weights to equal one half. Special test permutations recover the table from any proposed pattern expression.

- [Written proof](PROOF.md)
- [Review, sources and comparison with subsequent results](AUDIT.md)
- [Finite verifier](verify.py)

Run `python3 results/babson-steingrimsson-integrality/verify.py` from the repository root. The finite check covers the table and quartic tests. The written proof establishes the full family.

The conclusion concerns the general extension with a fixed length limit. This construction does not address cubic growth, larger output lengths, additional sufficient hypotheses or the separate questions about Mahonian statistics. The [audit](AUDIT.md#other-constructions) links reports covering cubic growth and the variant with arbitrary output lengths.
