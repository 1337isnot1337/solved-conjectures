# Sources and checks for the factorial excess

## Original question

[Erdős and Graham, *Old and New Problems and Results in Combinatorial Number Theory*, 1980, printed p. 77](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=73) asks for a limit on the $x\log x$ summatory scale and an asymptotic on the $\log x$ scale for almost all integers below $x$. The [problem record](https://www.erdosproblems.com/400) separates these from the optimal pointwise upper bound. The [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/400.lean) allows zero arguments. Replacing zero by one keeps the factorial and increases the excess, so this convention leaves the maximum unchanged.

The two general lower bounds leave both asymptotic questions open for $k\ge3$. The [two-factor argument](two-factors/README.md) treats both questions for $k=2$. A typical limiting coefficient would also give the summatory coefficient by the pointwise logarithmic upper bound. The pointwise **lower** bound in part 2 of our theorem is a different assertion.

## Closest earlier work checked on 11 December 2026

* [Discussion including Sam Korsky, Eric Li and numerical work](https://www.erdosproblems.com/forum/thread/400), [proof claims](https://www.erdosproblems.com/forum/thread/400/proof-claims) and [Peter Rich's data](https://github.com/peter-rich/erdos-problem-400-numerics). Korsky announced the balanced binary and ternary coefficient. [Li v2](https://arxiv.org/abs/2606.23661v2), especially Theorems 1.1–1.4, proves bounds for general $k$. The coefficient $`3/\log12`$ per extra argument is the starting point of the comparison.
* Jacob Branch, [November research drafts](https://github.com/oakplank/mathematics/tree/8dd31629d838fb84831cf430c31e83dd02926c6c/erdos/400-factorial-excess), with Codex assistance. The final section of [the 1.26 note](https://github.com/oakplank/mathematics/blob/8dd31629d838fb84831cf430c31e83dd02926c6c/erdos/400-factorial-excess/density-five.md) gives a fixed additive improvement for every $k$. The [1.361 paper](https://github.com/oakplank/mathematics/blob/8dd31629d838fb84831cf430c31e83dd02926c6c/erdos/400-factorial-excess/logarithmic-exceptions/proof.md) gives a larger gain for $k=2$. See also the [reader report](https://www.erdosproblemaday.com/submission/wnjcky) for the status of that preprint. Our argument uses Branch's [target sieve](https://github.com/oakplank/mathematics/blob/8dd31629d838fb84831cf430c31e83dd02926c6c/erdos/400-factorial-excess/logarithmic-exceptions/target-sieve.md) for power-saving exceptions at $k=2$, with its proof included. The other estimates in that series are comparisons only.
* The construction in [Bloom and Croot, *Integers with small digits in multiple bases*](https://arxiv.org/abs/2509.02835) motivated working by blocks and excluding a sparse set of resonances. Their simultaneous small-digit theorem has hypotheses on the sizes of the bases. Here the two competing bases are 2 and 3. Our argument needs the moment comparison through order four, positivity of within-base correlations, and a bounded change in the law of the child interval, without a multibase independence assertion.
* The [Lean upper-bound repository](https://github.com/laughingbear/erdos-400-lean), [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) reductions and the [closed prize submission](https://github.com/TheJustinSunPrize/awards/pull/2749) concern upper estimates, auxiliary implications or partial formalization. The prize submission was explicitly closed for incomplete coverage. Its linked historical source file was unavailable at the supplied short revision during this check.

## Scope of the search

Searches used the problem number and URL, factorial divisibility, factorial excess, simultaneous digit sums, prime-power rarefaction, Korsky, Li, the arXiv identifier, and after finding Branch's work, the specific coefficients and pointwise lower-bound formulation. Also checked both branch catalogues and research paths, issues and PRs, arXiv and DataCite results, the Omega tracker, Principia Math material, Lee Marshall's releases and result paths, Mathlib and formal-library indexes, other public repository searches, the OpenAI manuscript index, Palomar, Hexagon, aiXiv and Erdős problem trackers. The searches located no earlier proof of the two-factor convergence or of the general law. Some sources are indexes or snapshots. Broader OpenAlex searches were rate limited, its record for Li listed no forward citations, and the attempted citing-work query for Bloom and Croot failed. The Ulam problem URL, direct Wikipedia access and social search gave limited or no coverage. This is a bounded priority check. A new paper, a different formulation or an unindexed source could change the comparison.

## Recheck of the two-factor case

A further search on 11 December covered the exact typical upper coefficient, factorial products with excess, simultaneous digit conditions, sharp logarithmic asymptotics, the authors and the known numerical coefficients. The problem page still had 11 comments and zero proof claims. The indexed Semantic Scholar citations by arXiv identifier gave no citing paper for Li and four for Bloom–Croot. We checked Li and the following three papers.

* [Erdős 728](https://arxiv.org/abs/2601.07421) allows the additional factorial of the excess on the right and seeks infinitely many triples. This does not give divisibility by the target factorial alone.
* [Erdős 731](https://arxiv.org/abs/2606.29062) concerns the least nondivisor of the central binomial coefficient, with no maximization over the splitting variable.
* [Ratio of sum of digits functions in two bases](https://arxiv.org/abs/2608.14241), Theorem 1.3, concerns individual integers realizing specified ratios of digit sums. That problem does not prescribe a typical target sum for two integers.

[Carl Pomerance, *Remarks on the middle binomial coefficient*, Theorem 1](https://math.colgate.edu/~integers/aa47/aa47.pdf) is also relevant to Korsky's initial bound on the forum. The upper and lower estimates of Li, the mixed-digit constructions of Branch and the block method of Bloom and Croot are the closest comparisons found. The two-factor argument uses a conditional carry law and estimates the entropy of the Fourier coefficients of its square root. Its computation does not need the validity of the earlier lower bounds.

## Verification of the two-factor proof

Run the [ball arithmetic verifier](two-factors/verify.py) with Python and `python-flint==0.9.0`. The entire computation was run with assertions enabled and precision 240 bits. It gave a lower bound exceeding 0.33466 for (T3), an upper bound below 0.298556 for the coefficient in (E5) at 3 and an upper bound below 0.032186 at 5. The small-word cross-check compared 1,458 ternary and 1,250 quinary amplitudes with a direct Fourier transform from the word probabilities. This checks digit and transfer conventions. It is separate from the interval verification that the asymptotic proof uses.

## Verification of the general lower bounds

Run `python3 check.py` in this directory with assertions enabled. On 11 December 2026 the exact tests covered

* 22,290 multinomial valuations against direct division,
* 117,936 positions in child intervals including wraparound,
* 12 exact joint integrations of four scores, their variances and the signed change of probability law,
* 110,172 signed digit budgets compared with factorial valuations,
* 19,908 levels in tests with a prescribed nearby high prime power.

[The checker](check.py) needs only the Python standard library. These are independent arithmetic checks of steps in a written argument. The asymptotic estimates depend on the [proof](general.md). No independent review or formal verification is claimed.
