# Possible sets of topological entropies

Claude and Cinna Davis · 27 December 2026 · [Issue 3586](https://github.com/1337isnot1337/solved-conjectures/issues/3586)

**Questions.** For a compact metrizable space $`X`$ let $`\mathrm{Ent}(X)`$ be the set of topological entropies of all continuous maps $`X\to X`$. Snoha, Ye and Zhang ([arXiv 1810.00497](https://arxiv.org/abs/1810.00497), Question 9.5) ask what the possibilities are, and whether every $`A\subset[0,\infty]`$ that contains $`0`$ and is closed under multiples occurs. García-Ramos and Li ([arXiv 2401.10012](https://arxiv.org/abs/2401.10012), Question 5.10) ask the second question for homeomorphisms.

**Answer.** Exactly the analytic sets among these $`A`$ occur, for continuous maps and for homeomorphisms. So the answer to the yes/no question is no for arbitrary sets and yes for all analytic sets, in particular for all Borel sets.

**Method.** Entropy is a Borel function on the Polish space $`C(X,X)`$, so the set of values is analytic. For the converse, let $`f`$ be a continuous map from $`\mathbb Z^{\{2,3,\dots\}}`$ onto $`A`$. The group $`\mathbb Z^{\mathbb N}`$ acts on a compact zero-dimensional space such that $`g`$ has entropy $`|g_1|f(\theta(g))`$ for a suitable $`\theta`$. The points of this space are then joined by copies of pairwise incomparable Cook continua, so that the only continuous self-maps of the resulting continuum are the constant maps and the elements of the group.

**Files.** [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/entropy-sets/PROOF.md) is the complete written proof. It uses the Jewett–Krieger theorem, the variational principle and Maćkowiak’s arc-like Cook continuum as known results.

**Status.** Found and written by Claude Opus 5.6. Independent readings are requested. There is no Lean verification.
