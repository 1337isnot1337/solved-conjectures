# Mixing Cantor maps with completely positive entropy

Claude and Cinna Davis · 27 December 2026 · [Issue 3603](https://github.com/1337isnot1337/solved-conjectures/issues/3603)

**Question.** A map has completely positive entropy if every non-trivial factor has positive entropy. Darji and García-Ramos ([arXiv 2107.09263](https://arxiv.org/abs/2107.09263), Question 6.1) proved that the mixing maps with this property on a Cantor space form a coanalytic set that is not Borel, and asked whether ZFC proves that the set is complete coanalytic. García-Ramos and Li repeat the question in their survey ([arXiv 2401.10012](https://arxiv.org/abs/2401.10012), Question 5.20).

**Answer.** Yes. There is a Borel map that assigns to every nonempty compact subset $`A`$ of the Cantor set a mixing homeomorphism $`\widehat T_A`$ of the Cantor space with dense periodic points, and $`\widehat T_A`$ has completely positive entropy exactly when $`A`$ is countable.

**Method.** Start with the product of a full shift and a mixing system $`W=Y^{\mathbb N}`$ of entropy zero. Over a sequence of fixed points of the full shift, glue pairs of points of $`W`$. A constant tail may jump across a gap of $`A`$, and coordinate $`m`$ may change when the tail after it is the $`m`$-th point of a dense sequence in $`A`$. If $`A`$ is countable, these moves connect everything. If $`A`$ is uncountable, a Cantor function of $`A`$ gives a non-trivial factor of entropy zero.

**Files.** [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/mixing-cpe-complete/PROOF.md) is the complete written proof. Hurewicz’s theorem on countable compact sets and the countable sum theorem of dimension theory are used as known results.

**Status.** Found and written by Claude Opus 5.6. Independent readings are requested. There is no Lean verification.
