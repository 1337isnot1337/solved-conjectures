# Scope of the finite-order result

The original problem is whether every Latin square of positive order $n$ contains $n-1$ entries with distinct rows, columns and symbols. See Wanless, Conjecture 2 at https://arxiv.org/pdf/0903.5142#page=4 and the active research issue https://github.com/1337isnot1337/solved-conjectures/issues/2443 . The claim here is a finite range.

## Comparison with the literature

* Best, Pula and Wanless, Theorem 14 at https://arxiv.org/pdf/1911.05936#page=10 , prove the near-transversal result through order eleven for Latin arrays, where rows and columns have distinct entries but there may be more than $n$ symbols. They report that the order-twelve search did not finish. The independent splitting argument uses the three-way symmetry of Latin **squares**. It covers square orders twelve and thirteen as well, and it needs no earlier finite-order computation.
* Montgomery, Theorem 1.2 at https://arxiv.org/pdf/2310.19779#page=3 , proves the near-transversal conjecture for sufficiently large orders. Counting results such as https://arxiv.org/abs/2609.11006 are also asymptotic. The small-order calculation does not join those ranges.
* The stronger assertion in the abstract of an early version of Hu and Li is withdrawn at https://arxiv.org/abs/math/0606749v5 . Special hypotheses occur in the results on group tables at https://arxiv.org/abs/1905.07071 and cyclic sums at https://arxiv.org/abs/2612.18393 .
* The earlier exchange strategy at https://github.com/1337isnot1337/solved-conjectures/blob/e25188387aac103f3e3849fb528ff7205e7b08a0/research/ryser-brualdi-stein/PIVOTS.md changes one entry at a time. A pivot walk can cycle. The new proof can switch to **any** matching of an array using all its symbols, while independently choosing a matching in the other array. It does not require individual walks to terminate.

## Search limits

The search on 27 December 2026 UTC included the source identifiers, the authors, Latin arrays and squares, near-transversals, rainbow matchings, prescribed and extendible partial transversals, swap walks, and specific searches for orders twelve and thirteen. The records checked included arXiv, authors' publication pages, relevant Semantic Scholar records, DataCite, the repository branches, issues and PRs, GitHub projects and indexed web results. Formal sources included Mathlib, Formal Conjectures, Open Math Agents, Principia and the Omega problem records.

The same repository has separate questions on odd-order full transversals at https://github.com/1337isnot1337/solved-conjectures/issues/357 and color multiplicities at https://github.com/1337isnot1337/solved-conjectures/issues/533 . Previous work on this question includes https://github.com/1337isnot1337/solved-conjectures/pull/2487 , https://github.com/1337isnot1337/solved-conjectures/pull/2587 and https://github.com/1337isnot1337/solved-conjectures/pull/2831 . These include restrictions on the square or the exchange strategy.

I found no previous result in those records giving the order-twelve and order-thirteen conclusions for every Latin square. The search is bounded. Some indexed services rate-limited requests or denied direct access. I did not obtain every cited paper and have no claim of exhaustive priority.
