# Review of the maximal-length bound

OpenAI Codex and Cinna Davis

**Verdict, 26 December 2026.** An independent Codex review accepted the unconditional $`5/4+\varepsilon`$ bound for the sum of the largest failures of strictness and the corollary for the shifted prime sequence. The proof uses published and preprint estimates as external theorems. The review checked their statements and the deductions here. It did not reprove those inputs. There is no Lean proof.

## What the result covers

Erdős and Richards asked for pointwise control of the largest violating length. See pp. 81–82 of <https://static.renyi.hu/~p_erdos/1985-17.pdf#page=9>. The theorem sums a larger quantity, which includes equality, over all starts. Neither the common-cutoff question at <https://www.erdosproblems.com/855> nor the all-pairs statement at <https://www.proofatlas.ai/open-problems/#problem-second-hardy-littlewood-conjecture-on-prime-counting-subadditivity> follows. In particular, a single strict counterexample would refute the all-pairs statement. To refute the common-cutoff version one needs violations with the smaller argument unbounded.

## Analytic inputs checked

* **Absolute deviation.** Maynard <https://arxiv.org/pdf/1201.1787v3#page=14> uses the absolute value of the error in (83). The restriction to prime-free intervals occurs only in (103)–(105). Starting instead with a large positive deviation gives (106) directly. The reviewer checked the support bound (108), the use of (84) to obtain (110), and the two moment estimates in (85)–(86). The union in (115) is over the fixed dyadic subdivision in (70)–(75). A supremum over a continuous interval would not itself justify this union. Proposition 5.1(i) saves an extra logarithm. Parts (ii) and (iii) give the same final power through different moments.
* **Variable lengths.** The two neighboring dyadic blocks satisfy the hypotheses of the absolute-deviation estimate. The windows used in the covering contain every prime power in the chosen interval. The multiplicity counts one choice per integer, even if many integers choose the same interval.
* **Longer intervals.** Gafni and Tao <https://arxiv.org/pdf/2505.24017v1#page=5> Lemma 1.1(iii) gives the three exponents used in the proof. Their warning in Section 3 concerns the earlier estimates at exponents at most $`1/2`$. Each of our four exponents exceeds $`1/2`$. In each band the omitted initial segment contributes $`o(h)`$ because $`a\lt d`$. The reviewer checked the overlap bound and the band endpoints.
* **Final comparison.** The piece length has exponent $`0.568`$, strictly between $`17/30+0.0005`$ and $`0.57`$. Guth and Maynard <https://arxiv.org/pdf/2405.20552#page=2> Corollary 1.3 applies uniformly to the full pieces. Even counting every integer in the remainder gives $`o(h/\log^2 X)`$ for $`h\ge X^{0.57}`$.
* **Shifted primes.** The review checked the extremal arguments $`q_i,q_j`$, the inverse-prime expansion, the case of zero residual, and the use of distinct right endpoints $`p_{n+1}`$ in the sum. The argument permits ties among maximizing compositions.

## Earlier results and scope of the search

Maynard credits Peck's 1996 thesis for the prime-gap theorem and method. The contribution here uses the intermediate two-sided estimates to control the longest prime-rich intervals containing each integer. Chahal, Elma, Fellini, Vatwani and Vo <https://arxiv.org/pdf/2503.02766#page=4> Corollary 1.5 count exceptional pairs. Their stated $`O(X^{3/2}\log^2 X)`$ bound assumes RH.

Banazadeh <https://doi.org/10.5281/zenodo.24744616> already studied simultaneous strictness. Under RH, p. 71 (11) implies the $`O(X\log^3 X)`$ comparison by dyadic summation. For the underlying mean square see Goldston and Suriajaya <https://arxiv.org/pdf/2110.14250#page=4> (17) and the correction to Saffari–Vaughan (6.20) noted at <https://arxiv.org/pdf/1602.02906#page=4>. Banazadeh's second version <https://doi.org/10.5281/zenodo.25054127> Theorems 15.15 and 15.23 gives a pointwise restriction on optimal compositions and counts defective indices subject to a residual cutoff. Our corollary sums both the defect and the largest optimal residual over all indices.

The search through 26 December 2026 covered the problem page and forum, the research and publication catalogues, arXiv, DataCite, OpenAlex citations, formal-conjectures, public proof registries and indexed repository discussions. Queries included Segal's conjecture, the second Hardy–Littlewood conjecture, exceptional pairs and intervals, and superadditivity of shifted primes. No matching earlier unconditional maximal-length estimate was located. This is a bounded search. Some deposits lacked public manuscripts and repository searches need not index every proof.
