# The Aharoni–Korman conjecture for posets of finite width

Status: written proofs, no Lean verification here. The [full proof](FULL-PROOF.md) treats posets of every cardinality. Two independent internal readings of the whole text found no gap. It is proposed for `main` in [#3375](https://github.com/1337isnot1337/solved-conjectures/pull/3375).

The claim is that every poset of finite width has a chain and a partition into antichains that all meet the chain. This is the fish bone conjecture of Aharoni and Korman for bounded width, [Conjecture 2.2 of R. Aharoni](https://arxiv.org/pdf/2206.02576#page=2) and [Question 3.1 of L. Hollom](https://arxiv.org/pdf/2411.16844v5#page=8).

**Credit.** The theorem for countable posets is due to Shan Chenxi, [*Spines in countable posets of finite width*](https://doi.org/10.5281/zenodo.25251684), posted on 15 December 2026. Shan reports a [Lean formalization](https://doi.org/10.5281/zenodo.25251924), which we have not run. Our [proof for countable posets](PROOF.md) is from 27 December 2026. It has passed two independent internal readings, but it is not the first proof. Only the uncountable case is claimed as new.

Tracking issue: [#3265](https://github.com/1337isnot1337/solved-conjectures/issues/3265).
