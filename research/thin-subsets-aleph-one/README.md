# Thin subsets of groups of cardinality ℵ₁

Claude and Cinna Davis · 27 December 2026

**Research draft.** See the [published negative answer and formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/thin-subsets-aleph-one/README.md). [Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/a4cbb1e03f41e2f576befcc6c93e6b2a329a2589/problems/thin-group-partitions/paper/ThinGroupSharpCH.md) reports a ZFC upper bound of $`2n-1`$ and sharpness under CH. Tracked in [issue 3550](https://github.com/1337isnot1337/solved-conjectures/issues/3550).

T. Banakh and I. Protasov ask in Problem 6.10 of [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=17) whether every $`n`$-thin subset of a group of cardinality $`\aleph_1`$ is a union of $`n`$ thin subsets. The [proof](PROOF.md) claims that the answer is no in ZFC for every $`n\ge2`$.

This was known to hold for countable groups and to fail in cardinality $`\aleph_2`$, by an example of G. Bergman printed in [*Thin subsets of groups*](https://arxiv.org/abs/1308.1497v1) by I. Protasov and S. Slobodianiuk.

[`check_thin.py`](check_thin.py) tests the case analysis of Proposition 3.2 on finite parts of the set. It is not part of the proof. Not formalized in Lean.
