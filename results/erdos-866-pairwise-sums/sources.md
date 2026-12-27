# What remains open in Erdős #866

[Research note](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1364)

The [source comparison for the logarithmic bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-866-pairwise-sums/spectral-sources.md) includes Koch’s December refinement. The comparison below concerns the earlier seven-summand reduction.

## Exact question

[Choi, Erdős and Szemerédi, Acta Arithmetica 27 (1975), 37–50](https://doi.org/10.4064/aa-27-1-37-50) ask for the order of the excess over half that forces all pairwise sums of distinct integers. See [§1, especially pp. 41–42](https://www.renyi.hu/~p_erdos/1975-39.pdf#page=5). Their six-summand argument already uses two extra summands of the opposite parity and a Sidon construction in one residue class. Their general upper bound uses an iterated intersection to obtain a cube. These are prior ideas.

[Van Doorn, version 1, 28 April 2026](https://arxiv.org/abs/2605.00040) distinguishes integer summands from positive summands. This matters even for the growth rate at five. Theorem 9 gives $g_k(N)\le h_k(N)\lt 4N^{1-2^{2-k}}$ for fixed $k$ and sufficiently large $N$. This gives exponent $31/32$ at seven. A more recent result is essential to the comparison below. [Erdős #866](https://www.erdosproblems.com/866) asks for estimates, with the summands allowed outside the given set. We seek the order at seven and above. We retain both conventions and count only pairs of distinct summands.

[Bennet Luis Koch, *The Eventual Five-Summand Threshold and Growth Bounds in Erdős Problem 866*, 25 November 2026](https://doi.org/10.5281/zenodo.24543678) already uses the same integer half-sum function. [Theorems 2 and 3, Sections 5–7](https://zenodo.org/records/24543678/files/Erdos_866.pdf) give

```math
 1+F_{k-2}(\lfloor N/2\rfloor)\le g_k(N)
 \le 1+2F_{k-2}(\lceil N/2\rceil)+O_k(1).
```

Koch also compares this function to prime-field sum graphs, proves the integer upper exponent $7/8$ at seven, and gives lower exponents $2/3,3/4,4/5$ for the pairs beginning at seven, nine and eleven. His argument splits the interval and reflects one part before extending by two summands. The present proof uses an interior pair of the witness for the extension, then excludes two substantial parity classes and studies extremal sets. We claim no priority for the order-of-growth comparison or those exponents. The deposit was created at 21:22 UTC on 25 November according to [DataCite](https://api.datacite.org/dois/10.5281/zenodo.24543678). It was [flagged on the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1364#issuecomment-7633247668) after the initial search missed it.

The [2 December construction by mnn31](https://github.com/google-deepmind/formal-conjectures/pull/9000) gives $g_7(N)\gg N^{2/3}$. See [the pinned source, Theorems A and C](https://github.com/mnn31/erdos-lean/blob/6d565b2b8a2f2865492364e81f370280ffe6c1f3/ErdosLean/Erdos866.lean). The construction takes all odds and even elements congruent to two modulo four. Its quadratic form over a cubic extension excludes five odd members of a witness. The proof of the reduction uses only the stated lower bound to absorb a square-root alternative. It does not rely on Theorem B or on conditional prime estimates.

The result here replaces the upper factor two at seven by one, with bounded additive error, and forces every extremal set into a single even residue class for large $N$, even within $N^\theta$ of maximum size for fixed $0\lt\theta\lt1/48$. For positive summands the proof gives a transfer with additive logarithmic error and upper exponent $7/8$. The interval from $2/3$ to $7/8$ remains open. The main remaining question is how large a set can be if it forbids five distinct integers with all ten pairwise averages in the set. Neither a one-sided bound nor a computation of initial values settles it.

## Bounded earlier-work search on 11 December 2026

* Read the source paper, [van Doorn's paper](https://arxiv.org/pdf/2605.00040), the [forum](https://www.erdosproblems.com/forum/thread/866) and [proof claims](https://www.erdosproblems.com/forum/thread/866/proof-claims). The [Demonstrandum release](https://github.com/demonstrandum-research/artifacts/tree/main/problems/p4-erdos866), the [paper on four positive summands](https://arxiv.org/abs/2609.39314) and the [aiXiv list](https://aixiv.online/problems/erdos-866) include sharper low-order work. Results about five summands in a set of density one half concern a different extremum from the sparse five-average problem above.
* Searched arXiv, DataCite including the Valency prefix, Semantic Scholar, OpenCitations and the available OpenAlex metadata. Search keys included the original title, the three surnames, “pairwise sums”, “van Doorn”, “Erdos 866” and the arXiv identifiers. Repeating the DataCite search with the exact phrase “Erdős Problem 866” found Koch’s paper. The relevant forward citations concerned four and five summands. Several OpenAlex requests and a later Semantic Scholar request returned HTTP 429. The original scan was accessible through Semantic Scholar.
* Checked GitHub issues, PRs and repositories, including [formal-conjectures PR 8418](https://github.com/google-deepmind/formal-conjectures/pull/8418), [Woett's Lean files](https://github.com/Woett/Lean-files), [the review of the open-math-agents result](https://github.com/lefttosolve2/open-math-agents/issues/234344), Justin Sun Prize JSP-000718, Principia, and the Omega Institute tracker. The open-math-agents statement records known estimates. It does not assert sharp orders for the larger parameters. Additional searches hit shared GitHub rate limits. The Mathlib, graph-theory, AI-result, Lee Marshall and Omega repository screens included local filename inventories, with limited coverage of body text. The Principia screen included statement and solution text.
* Checked Hexagon, Palomar, the OpenAI manuscript index, mathdiscoveries, open-problems-catalog, count-ex-machina, the Erdős Problem a Day report, the unsolved-problems list and indexed social results. The Ulam PDF and the formal-conjectures file on the default branch returned 404. Social indexing was limited. The catalogue and repository screens on main and research found no duplicate discovery, including under the 1975 title or van Doorn's paper number. Repository PR 866 is unrelated.

This is a bounded search. It gives no guarantee of priority. The [verification record](REVIEW.md) describes the checks and their limits.
