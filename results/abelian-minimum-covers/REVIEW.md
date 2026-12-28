# Review and sources for minimum covers of abelian groups

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3503)

## Exact target

[Problem 26, Subproblem 2, on Peter J. Cameron's problem page](https://cameroncounts.github.io/web/problems/oldprob_sta.html):

> Is it true that no smaller non-abelian group can contain all abelian groups of order $`p^m`$?

"Smaller" refers to the smallest abelian group with this property, of order $`p^{f(m)}`$ with $`f(m)=\sum_{i=1}^m\lfloor m/i\rfloor`$. That group comes from [Cameron, Craven, Dorbidi, Harper and Sambale, *Minimal cover groups*](https://arxiv.org/pdf/2311.15652v3#page=29), Journal of Algebra 660 (2024) 345–372, Corollary 7.6. [Theorem 2](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/PROOF.md) shows that the statement is false for $`p=2`$, $`m=4`$ and for $`p=2`$ and every $`m\ge6`$, and true for $`p=2`$ and $`m\in\{1,2,3,5\}`$. Theorem 3 shows that it is true for $`p\gt m`$, and the remark after it covers odd $`p`$ with $`m\le5`$. The case of odd $`p\le m`$ with $`m\ge6`$ is not settled here.

## Correction: Question 7.2 and the abelian case of Question 8.2 were answered earlier

An earlier draft of this page claimed the first answer to [Question 7.2](https://arxiv.org/pdf/2311.15652v3#page=28) of the same paper and to the abelian case of [Question 8.2](https://arxiv.org/pdf/2311.15652v3#page=31). That claim was wrong and has been withdrawn. An independent search found the [`yachi/lean-playground` repository](https://github.com/yachi/lean-playground/commit/7f8fe60817bbf468b6f15fbadc0479735148366a) of 6 November 2026. It answers both questions with the set $`\{C_8,C_4^2,C_2^4\}`$ and a group of order 64, with a Lean proof. Credit for both questions belongs there.

We read its [Lean source](https://github.com/yachi/lean-playground/blob/7f8fe60817bbf468b6f15fbadc0479735148366a/LeanPlayground/MinimumCover/AbelianCover.lean), its [search script](https://github.com/yachi/lean-playground/blob/7f8fe60817bbf468b6f15fbadc0479735148366a/scripts/minimum-cover/search.g) and its README. They do not mention Subproblem 2 or the set of all abelian groups of order $`p^m`$. The search covers groups of order at most 64, 243 and 625 for $`p=2,3,5`$. We did not rerun the Lean proof or the search.

## Proof review

An OpenAI Codex session that took no part in the work read the whole [proof page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/PROOF.md) in stages and passed it (SHA-256 `54f5f3e2f63b86ed08de8e7cae7c8dcbcac271bd9ac4d4b103ea7148b84c281c`). Theorems 1 and 2 were passed first. The new introduction with the credit to the earlier work, and Theorem 3, were passed afterwards. The review covered these points.

- The tightest case $`q=3`$ of Lemma 1, where the multipliers are 1, 7, 5 and 3 and both error terms vanish modulo 8.
- The counting bound for a product of two subgroups and the abelian lower bound for every $`q`$.
- The four cases in the proof of Theorem 2, including odd $`m`$ with $`n=K`$.
- The case $`m=5`$, in particular the cancellation that excludes $`a=9`$ and the chain of subgroups in Step 2.
- Theorem 3, in particular the upper central series and the regular subgroup in Lemma 2 and the passage to the quotient in Lemma 3.
- The wording of Questions 7.2 and 8.2, Corollary 7.6 and Problem 26 at the source.

This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean formalization](FORMALIZATION.md) was added later.

## Computer checks

The proof uses no computation. [check_exact.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/abelian-minimum-covers/check_exact.py) tests it with exact arithmetic.

- It builds the groups of order 64, 128 and 256 and lists the isomorphism types of all their abelian subgroups.
- It confirms that the group of order 128 contains all five abelian groups of order 16.
- It checks the embedding in Theorem 2 for every abelian group of order $`2^m`$ with $`6\le m\le30`$.

The first version of the script used `assert`, so `python3 -O` skipped every check and still reported success. Each check now stops with an error by itself. We changed the expected order of the group, the expected order of the cover and one expected subgroup, one at a time. Each change made the script fail, both normally and under `-O`.

## Earlier work

- [Glauberman (2008)](https://doi.org/10.1016/j.jalgebra.2006.08.037) finds normal subgroups of the same order as a given small subgroup. As its [zbMATH review](https://zbmath.org/1154.20015) states the theorem, it seems to contain Lemma 2. We did not read the paper itself, and the proof page gives a direct argument. The case $`m\le5`$ for odd $`p`$ relies on a theorem of Konvisser and Jonah (1975), which we cite as quoted in [arXiv:2611.34205](https://arxiv.org/abs/2611.34205). That preprint also proves a statement that would add $`p=5`$, $`m=6`$.
- The source paper finds the smallest abelian cover of any set of abelian $`p`$-groups. It notes that this cover is minimum for all abelian groups of order 4 and for all abelian groups of order 8. It also proves that a set of nilpotent groups has a nilpotent minimum cover, and gives a set of soluble groups without a soluble one.
- The [`yachi/lean-playground` repository](https://github.com/yachi/lean-playground/commit/7f8fe60817bbf468b6f15fbadc0479735148366a) (November 2026) answers Question 7.2 and the abelian case of Question 8.2, as described above.
- [arXiv:2602.06220](https://arxiv.org/abs/2602.06220) (February 2026) answers Question 8.2 negatively for supersolvable and for metabelian groups, and says that the abelian case was then unknown.
- [arXiv:2602.06228](https://arxiv.org/abs/2602.06228) (February 2026) does the same for a class of nilpotent groups that contains the abelian groups. It says that the question was then unanswered for abelian groups.

## Search for earlier resolutions

The author searched on 27 December 2026. This search missed the repository above. The session that reviewed the proof then searched separately and found it. For Subproblem 2 neither search found an earlier answer, and the reviewing session does not know an earlier statement of Theorem 3. It checked the source paper, Cameron's pages, the two papers of February 2026, web searches with the paper and question identifiers, DataCite and Zenodo records, and a public index of recent AI-assisted results. It judged Subproblem 2 to be a question of its own, not settled by the answer to Question 7.2. The author's search covered arXiv, DataCite including Zenodo, the papers that cite the source on Semantic Scholar and Crossref (only the two listed above), Cameron's [blog post on the paper](https://cameroncounts.wordpress.com/2023/11/28/covers-of-groups/) with its comments, his problem page, MathOverflow, Mathematics Stack Exchange, web searches, public collections of recent AI-assisted results, and the issues of this repository.

**Limits.** A bounded search cannot prove that no other solution exists.
