# Rubel's question on ranges and bounded univalent perturbations

Problem 6.52 of [Hayman and Lingham, *Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200), due to L. A. Rubel: if $`f`$ is analytic in the unit disc $`D`$ and $`f(D)=\mathbb C`$, is there always a bounded univalent $`g`$ in $`D`$ with $`(f+g)(D)=\mathbb C`$? The list of 2018 reports no progress.

**The answer is no.** There is a locally univalent $`f`$ with $`f(D)=\mathbb C`$ such that $`f+g`$ omits a set of infinite area for every nonconstant bounded analytic $`g`$ with $`\iint_D|g'|^2\lt\infty`$, in particular for every bounded univalent $`g`$.

The function comes from a simply connected surface over the plane. Far away there are discs that are covered only by two tentacles of the surface. One of them has a round hole and the other covers little more than the hole. Adding $`g`$ shifts the two by different amounts, so a part of the disc is uncovered.

- [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/rubel-range-univalent-perturbation/PROOF.md): the full proof. No computation.

**Status, 27 December 2026.** Complete written proof. Four Claude sessions that took no part in the work each read the whole argument and found no gap. They read Git blob `887c840d4a5aaa9b53e3fcebe7ec298fbae614c5`. The current text adds three short explanations that they proposed, in Section 3, in Lemma 3 and in Step 1 of Section 5. This is internal review by an AI system, not refereeing. Searches in arXiv, DataCite and Zenodo, Hexagon, GitHub, public collections of solved problems and the web found no earlier answer. That is a bounded search. Not formalized.
