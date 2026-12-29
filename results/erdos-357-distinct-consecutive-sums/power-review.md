# Review of the power lower bound for Erdős 357

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1349>

## The statement

[Erdős and Graham, p. 58](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=54) record a question of Erdős and Harzheim. For a strictly increasing list of positive integers at most $`N`$, require that sums over distinct nonempty intervals all differ. Write $`f(N)`$ for the greatest length.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/c4a56f7c150c7a3f3c3d67314a3d5106be860de2/research/erdos-357-distinct-consecutive-sums/power-bound.md) gives $`f(N)\gg N^{2/3}`$ for all sufficiently large $`N`$. The construction produces $`m`$ strictly convex integer marks with distinct positive differences, maximum gap $`O(m^{3/2})`$ and total length $`O(m^{5/2})`$. To prescribe $`m`$, choose the row prime comparable to $`\sqrt m`$ and retain the first $`m`$ marks. This is a finite result. It leaves open the order and the question $`f(N)=o(N)`$ at <https://www.erdosproblems.com/357>.

## Earlier results

The [previous construction](https://github.com/1337isnot1337/solved-conjectures/blob/c13f8d1b4a205e8b35da4bbb4027cc6324589e27/results/erdos-357-distinct-consecutive-sums/lower.md) obtained $`f(N)\gg\sqrt{N\log N}`$ by matching. That proof already answered [Snively’s question](https://github.com/dreadpiratechan/erdos-357/blob/58025bf3b27889103eb32ce4f39c8bf6610a5c76/manuscript/main.tex#L881-L886) about boundedness of $`f(N)/\sqrt N`$. The new proof uses elementary arithmetic and joins portions of rows in an array.

[Hegyvári](https://doi.org/10.1007/BF01949064) treats several consecutive-sum questions. [Hegyvári, Pach and Tang, Sections 2 and 3](https://arxiv.org/abs/2611.30462) discuss convex Sidon sequences and the largest possible last term for given first term and maximum gap. Their Proposition 4.1, also in [Omega's reconstruction entry](https://github.com/the-omega-institute/trureturing/blob/c8c45c1b77e2a3d0e54cdeaaefb47a6ef32bd165/Library/FiniteGeometry/hegyvari2026consecutivesums.md), concerns recovery from the multiset of interval sums. The [infinite questions](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=28) and [Erdős 356](https://www.erdosproblems.com/356), which allows repeated sums, are separate.

The [upper bound of grigiq](https://github.com/grigiq/erdos-357-upper-bound) and a [15 December deposit](https://doi.org/10.5281/zenodo.25252985) give linear upper estimates. The latter reports coefficients $`16/33`$ and $`139/288`$. [Yi Yu’s run estimate](https://zenodo.org/records/24703419/files/ext_erdosproblems_357_i_sc.pdf#page=2) assumes control on the number of runs of equal gaps. The [fixed-period results](https://zenodo.org/records/24765759/files/ext_erdosproblems_357_bigtheta_version_sc_ext2.pdf#page=2) and [one-deletion results](https://zenodo.org/records/24765734/files/ext_erdosproblems_357_bigo_version_sc_ext1.pdf#page=2) also impose restrictions. I did not audit those proofs, and the power lower bound uses none of them.

## Search for an earlier construction

On 27 December 2026 I read the original finite question, the [problem discussion](https://www.erdosproblems.com/forum/thread/357), [posted claims](https://www.erdosproblems.com/forum/thread/357/proof-claims), [A364132](https://oeis.org/A364132), and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/357.lean#L47-L52). I looked for the exponents $`2/3`$ and $`5/2`$, convex Sidon sets, convex Golomb rulers, increasing gaps, distinct consecutive or segment sums, the problem number and the authors’ names. Searches included the following.

* Recent and citing papers, arXiv, aiXiv, DataCite including Zenodo, figshare, ResearchGate and Valency Hub, personal proof repositories, OEIS, Wikipedia, X and the problem-a-day site.
* Omega, Principia, Mathlib, Lee Marshall’s releases and files, Palomar, Hexagon, MathDiscoveries, the Justin Sun Prize, OpenAI’s manuscript index and the other repository catalogues. [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/369461) includes reductions. Its [lower-bound witness](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos357.erdos_357.parts.ii.bigO_version.lean) is at the square-root scale.
* Both repository catalogues, open and closed issues and PRs, and the evidence for [the earlier package](https://github.com/1337isnot1337/solved-conjectures/pull/1403) and [the greedy Lean result](https://github.com/1337isnot1337/solved-conjectures/pull/2726). The [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/issues/1349#issuecomment-8111851178) records the branch comparison.

I found no earlier construction giving this lower bound. This was a bounded search. OpenAlex throttled citation queries, the Ulam problem PDF returned 404 and some Open Math Agents trees were truncated. Semantic Scholar and the primary repositories supplied additional coverage.

## Mathematical review

Sessions 03 and 11 independently read the written proof with SHA-256 `dcbc500e09a172021e129b11fd97f3f1afea466bc21aa4782b5a34c494877528`, before the review paragraph was appended. Both checked that the row distance is determined before taking residues, and that a repeated difference across columns reduces to two equal within-column differences. They checked the coefficient of the sliding parameter and the strict slack $`4/p`$ in the join interval. They also checked that consecutive cuts leave both neighboring gaps and that the final conversion from the two primes works for every large $`N`$. These were internal written checks. Neither covered priority or the checker.

The argument for the power bound is not formalized. The existing Lean module concerns the greedy sequence.

Session 03 also checked the extension after an arbitrary finite beginning at SHA-256 `47cd09359d07dea46a6ef699175971828017a4aa45b0ba7c905084c29adc795d`. This uses the original power construction with the last row shortened. The review covered the new gap following the old list, the mixed two-mark sums including repeated summands, and the dependence of the threshold on the prescribed beginning. The infinite conclusion holds along a subsequence.

## Finite examples

I ran both checkers with Python 3 and assertions enabled on 27 December 2026. The calculations below are finite tests of the construction.

* [Array and row cuts](https://github.com/1337isnot1337/solved-conjectures/blob/c4a56f7c150c7a3f3c3d67314a3d5106be860de2/research/erdos-357-distinct-consecutive-sums/check_power.py) compares the sorted positive differences in six full arrays. It finds and checks each join using actual integer gaps in twelve trimmed arrays, with prime row counts from 3 to 1009. For $`d=3,p=3001`$ it also verifies all 13,999,986 positive differences of the 5,292 retained marks directly. Standard output has SHA-256 `2277b0e069df52b10b7aa719153facd343c178b4a49cd28967d3127f64ea9eee`.
* [Extension check](https://github.com/1337isnot1337/solved-conjectures/blob/56b1967c25fb35aabf90af6da753ffc90060c184/research/erdos-357-distinct-consecutive-sums/check_power_prefix.py) uses the 3,792 new marks of the shortened array at $`d=3,p=3001`$. For all 7,191,528 two-mark sums with repetition it subtracts the largest new mark at most the sum. Each remainder exceeds 29. This rules out a collision of those sums with one new mark plus any integer from 0 to 29. Standard output has SHA-256 `a0ae7e444f0a4180ca07d61d789dae153689d3d2bdd30db8e3900680d5ce51c9`.

Before promotion I rechecked the two catalogues at main `555fcde9793f54d4903abe708f7f5a0ebd2a428a` and research `12a544e0d229f1cc412a6a1cd1d0af9b78983907` and searched the issue and PR records again. The earlier finite construction and the Lean result on greedy choices belong to this same entry. The stronger bound and its [prefix extension](https://github.com/1337isnot1337/solved-conjectures/blob/56b1967c25fb35aabf90af6da753ffc90060c184/research/erdos-357-distinct-consecutive-sums/power-prefix.md) leave the main problem open.
