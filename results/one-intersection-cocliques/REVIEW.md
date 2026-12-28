# Review and sources for families with no intersection of size one

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3250)

## Exact target

[Mohammed Aljohani, John Bamberg and Peter J. Cameron, *Synchronization and separation in the Johnson schemes*, Conjecture 6.1](https://arxiv.org/pdf/1706.01365v2#page=16), Portugaliae Mathematica 74 (2017). Let $`\Gamma_q(n,k)`$ be the graph on the $`k`$-subsets of an $`n`$-set in which two sets are joined when they meet in exactly one element. The conjecture says that for $`q\gt2`$ a coclique of maximum size in $`\Gamma_q(q^2+q+1,q+1)`$ must consist of all the $`(q+1)`$-sets containing two given points, "so the chromatic number of this graph is strictly larger than $`q^2+q+1`$". The authors checked $`q=3`$ and $`q=4`$ by computer. Cameron lists the question as [Problem 17](https://cameroncounts.github.io/web/problems/oldprob_sta.html).

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/one-intersection-cocliques/PROOF.md) proves both statements for every integer $`q\ge3`$, whether or not a projective plane of order $`q`$ exists. With $`k=q+1`$ this also answers the uniqueness question of [Cherkashin, Section 4.2](https://arxiv.org/pdf/2408.00484#page=3). It says nothing about other values of $`n`$.

## Proof review

An OpenAI Codex session that took no part in the work read the whole [proof page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/one-intersection-cocliques/PROOF.md) (SHA-256 `f22492d29c88b8e2eb209d733a95bb9c62d8fefc1158be19c7bebadb0e29784b`) and passed it without changes. It checked these points.

- The two contributions to $`\lambda_j`$ and their signs.
- The strict comparisons with the least eigenvalue, including $`q=3`$, and the ratio of the degree to it.
- The equality case, which places the indicator function in $`U_2`$.
- The probability $`i(k-i)/k^2`$ for pairs with one element in each set, and the value $`h(2)=\frac{3-k}{k-1}`$.
- The threshold in Wilson's theorem, and that two 2-stars always share a member.

A Claude session outside the work also read the same version in full and found no gap. It rederived the eigenvalue formula and the equality case, checked the averages in the second step, and compared Conjecture 6.1 with its source. It did not check the cited papers of Wilson and Cherkashin, the $`k=3`$ enumeration or novelty.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Computer checks

The proof uses no computation. [check_exact.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/one-intersection-cocliques/check_exact.py) tests it with exact arithmetic.

- The eigenvalue formula, the least eigenvalue and the size bound for every $`k`$ from 4 to 80.
- The eigenvalues again for $`k=4`$, by applying the graph itself to the product functions.
- The quadratic formula for the averages, with random pair weights.
- The excluded case $`k=3`$, $`n=7`$ by exhaustion. The largest cocliques have five members. There are 56 of them, of which 21 are 2-stars.

## Earlier work

- [Cherkashin](https://arxiv.org/abs/2408.00484) proved that the maximum size is $`\binom{k^2-k-1}{k-2}`$ and that equality puts the indicator function in $`U_2`$. Step 1 of the proof follows this argument. He left uniqueness open.
- [Linz](https://arxiv.org/abs/2604.00418) and [Cherkashin and Shubin](https://arxiv.org/pdf/2605.30092v1#page=3) treated $`3k-3\le n\le k^2-k+1`$. Linz found the maximum size in this range. Cherkashin and Shubin classified the largest families below the upper endpoint and call the case $`n=k^2-k+1`$ open. They also note that for sufficiently large $`k`$ the case is covered, with uniqueness, by general theorems of Kupavskii and Zakharov and of Keller and Lifshitz. The bound on $`k`$ there is not explicit.
- Keevash, Mubayi and Wilson, [*Set systems with no singleton intersection*](https://doi.org/10.1137/050647372) (2006), found the maximum size for $`k=4`$ and every $`n`$.
- The statement about 2-intersecting families is due to [Wilson](https://doi.org/10.1007/BF02579226) (1984).

New here is the short argument that excludes two disjoint members, which gives uniqueness for every $`k\ge4`$.

## Search for earlier resolutions

The author and the reviewer searched separately on 27 December 2026. Neither found an earlier proof of uniqueness for all $`k`$. Together they covered arXiv, DataCite including Zenodo, the papers that cite the four sources above on Semantic Scholar, the September 2026 survey [arXiv:2609.12811](https://arxiv.org/abs/2609.12811), the problem list of the 30th British Combinatorial Conference, Left to Solve, Hexagon, Palomar, GitHub, web searches, and the issues of this repository. Cameron's post ["An ABC conjecture proved"](https://cameroncounts.wordpress.com/2026/05/29/an-abc-conjecture-proved/) is about a different conjecture from the same paper, on large $`n`$.

**Limits.** The text of the 2006 paper was not available to us, so its description comes from its abstract and from Cherkashin's paper. A bounded search cannot prove that no other solution exists.
