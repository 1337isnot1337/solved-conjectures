# Gajser–Mohar’s polynomial normal-cover conjecture

**Proved.** The extremal order of a graph with a normal cover by
cliques of size at most $`c`$ and stable sets of size at most $`s`$
grows as $`\Theta_c(s^c)`$ for every fixed positive integer $`c`$.

This resolves the polynomial question at the end of §4 of Gajser
and Mohar's paper, including the optimal exponent. It does not
determine their two-parameter extremal function or sharp constants.

- [Proof and bounds](PROOF.md)
- [Source and novelty audit](SOURCES.md)
- [Independent mathematical review](REVIEW.md)
- [Finite checks](verify.py)
- [Discovery and review issue #989](https://github.com/1337isnot1337/solved-conjectures/issues/989)

**Lean status:** partial. [Lean](../../lean/Conjectures/GajserMoharNormalCover.lean) proves the
upper bound $s+s^2+\cdots+s^c$ for every finite simple graph and the matching tree
construction; the second (permutation) upper bound remains written only.
[Formalization scope](FORMALIZATION.md). The finite regression checks
are supplementary.
