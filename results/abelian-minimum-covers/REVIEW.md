# Review and sources for minimum covers of abelian groups

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3503)

## Exact target

[Peter J. Cameron, David Craven, Hamid Reza Dorbidi, Scott Harper and Benjamin Sambale, *Minimal cover groups*](https://arxiv.org/pdf/2311.15652v3#page=28), Journal of Algebra 660 (2024) 345–372.

> **Question 7.2.** Let $`\mathcal F`$ be a set of abelian $`p`$-groups, for some prime $`p`$. Is there a minimum $`\mathcal F`$-cover which is an abelian $`p`$-group?

[Question 8.2](https://arxiv.org/pdf/2311.15652v3#page=31) asks for which classes of groups, closed under subgroups and direct products, every finite set of groups in the class has a minimum cover in the class. The authors add that they could not resolve it for abelian groups. [Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/PROOF.md) answers Question 7.2 and the abelian case of Question 8.2 in the negative.

Cameron's [Problem 26, Subproblem 2](https://cameroncounts.github.io/web/problems/oldprob_sta.html) asks whether it is true that no smaller non-abelian group can contain all abelian groups of order $`p^m`$. Theorem 2 answers this for $`p=2`$ and every $`m`$. It does not treat odd $`p`$. Question 8.2 for other classes is also outside this result.

## Proof review

An OpenAI Codex session that took no part in the work read the whole [proof page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/PROOF.md) in two stages and passed it (SHA-256 `04e4d1b5db5371955dd552516139bf4cbc8bea07c80967052d00a95eb0ed92d8`). It checked these points.

- The tightest case $`q=3`$ of Lemma 1, where the multipliers are 1, 7, 5 and 3 and both error terms vanish modulo 8.
- The counting bound for a product of two subgroups and the abelian lower bound for every $`q`$.
- The four cases in the proof of Theorem 2, including odd $`m`$ with $`n=K`$.
- The case $`m=5`$, in particular the cancellation that excludes $`a=9`$ and the chain of subgroups in Step 2.
- The wording of Questions 7.2 and 8.2, Corollary 7.6 and Problem 26 at the source.

This is an internal mathematical review by an AI system. The proof has not been refereed or formalized.

## Computer checks

The proof uses no computation. [check_exact.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/check_exact.py) tests it with exact arithmetic.

- It builds the groups of order 64, 128 and 256 and lists the isomorphism types of all their abelian subgroups.
- It confirms that the group of order 128 contains all five abelian groups of order 16.
- It checks the embedding in Theorem 2 for every abelian group of order $`2^m`$ with $`6\le m\le30`$.

## Earlier work

- The source paper finds the smallest abelian cover of any set of abelian $`p`$-groups. It notes that this cover is minimum for all abelian groups of order 4 and for all abelian groups of order 8. It also proves that a set of nilpotent groups has a nilpotent minimum cover, and gives a set of soluble groups without a soluble one.
- [arXiv:2602.06220](https://arxiv.org/abs/2602.06220) (February 2026) answers Question 8.2 negatively for supersolvable and for metabelian groups, and says that the abelian case is unknown.
- [arXiv:2602.06228](https://arxiv.org/abs/2602.06228) (February 2026) does the same for a class of nilpotent groups that contains the abelian groups. It says that the question is still unanswered for abelian groups.

## Search for earlier resolutions

The author searched on 27 December 2026 and found no earlier answer. The search covered arXiv, DataCite including Zenodo, the papers that cite the source on Semantic Scholar and Crossref (only the two listed above), Cameron's [blog post on the paper](https://cameroncounts.wordpress.com/2023/11/28/covers-of-groups/) with its comments, his problem page, MathOverflow, Mathematics Stack Exchange, web searches, public collections of recent AI-assisted results, and the issues of this repository.

**Limits.** A bounded search cannot prove that no other solution exists.
