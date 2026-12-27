# Minimal systems with uniformly positive entropy that are not mixing of higher order

**Question.** S. Zhang and X. Zhou, [Uniformly positive entropy and mixing in minimal systems](https://arxiv.org/abs/2611.24665), Problem 7.4. Let $`(X,T)`$ be a minimal system with uniformly positive entropy (UPE) of order two. Is $`U_0\cap T^{-a}U_1\cap T^{-(a+b)}U_2\ne\emptyset`$ for all nonempty open $`U_0,U_1,U_2`$ and all sufficiently large $`a,b`$? They prove the corresponding statement for two sets.

**Answer.** No. For every $`k\ge2`$ there is a minimal subshift on the letters $`0,\dots,k`$ with UPE of order $`k`$ and integers $`a_n\to\infty`$ such that the letters $`0,1,\dots,k`$ never stand at positions $`p,p+a_n,\dots,p+ka_n`$. The case $`k=2`$ answers Problem 7.4, already with $`a=b`$.

**Also shown.** The same subshift does not have UPE of order $`k+1`$. So for minimal systems too, UPE of order $`k`$ does not imply UPE of order $`k+1`$. For general systems this was known from W. Huang and X. Ye, A local variational relation and applications, Israel J. Math. 151 (2006).

**Idea.** Words are built in levels. Each word has a type that leaves at most $`k`$ letters possible at every position, and most of a word of level $`n+1`$ is a free concatenation of level-$`n`$ words of one type and one length. If $`a_n`$ is a multiple of this length, the $`k+1`$ positions see at most $`k`$ letters. The words that give minimality and independence are inserted into constant stretches, and at most one of the $`k+1`$ positions can meet an insertion, so two of the others carry the same letter.

**Files.** [PROOF.md](PROOF.md) has the complete proof. [check_mix.py](check_mix.py) tests the forbidden pattern on random words of the construction, with a control gap for which the pattern does occur. The proof does not use it.

**Status.** Written proof, independent review pending. Discovery issue: https://github.com/1337isnot1337/solved-conjectures/issues/3530.
