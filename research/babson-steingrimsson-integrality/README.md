# Babson–Steingrímsson higher-degree integrality

For every integer $j\ge 4$ there is an integer-valued permutation statistic of mean degree $j$
with a nonnegative half-integer open $(7j-2)$-expression and no nonnegative integer open
$(7j-2)$-expression. This refutes the same-length extension asked about in
[Question 7](https://arxiv.org/html/2612.05763#Thmquestion7).

- [Complete written proof](PROOF.md)
- [Source and proof audit](AUDIT.md)
- [Exact Python verifier](verify.py)
- [Lean proof and replay](FORMALIZATION.md)

Run `python verify.py` with Python 3. The verifier checks the table and every position
selection in the 64 base test permutations. The standalone Lean package checks the quartic counterexample on permutations of every size. Run `lake build` in this directory. The written proof extends the construction to every mean degree from four upward.

The result was developed with Codex. Independent mathematical review is invited.
