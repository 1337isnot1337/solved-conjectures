# Source, scope and checks for primitive density peaks

## The exact target

Erdős, [*A survey of problems in combinatorial number theory*, 1980, p. 101](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=13), asks two questions in succession. First comes domination of an arbitrary increasing sequence $`b_i`$ by a primitive sequence up to a constant factor. Next comes positive density at all the powers $`2^{n_i}`$ for given increasing exponents. The [database entry and forum](https://www.erdosproblems.com/forum/thread/892) also discuss an additional gcd hypothesis. Here the exponents are positive integers and the density constant is independent of the index. A requested cutoff below 2 would be impossible for an infinite primitive set of positive integers.

The [counting theorem](counting-test.md) gives a numerical series using only counts of exponents, under the displayed gap condition (S). It decides the critical growth family, down to the endpoint. The [transport theorem](transport.md) applies to every sequence of integer cutoffs at least two. Its linear programs have size polynomial in the largest cutoff. This can be exponential in a dyadic exponent. The criterion requires a uniform bound over an infinite sequence of programs.

## Earlier results and source search

The source check on 12 December 2026 found the following distinctions.

* [Erdős, Sárközy and Szemerédi, pp. 37–41](https://combinatorica.hu/~p_erdos/1970-09.pdf) give necessary conditions for domination, bounds on short intervals and a construction controlling prime factors at many cutoffs. The latter idea underlies the [November construction](../../docs/research-results/erdos-primitive-sequence/prescribed-scales.md) and the sufficiency proof here. We use its elementary moment estimate with the uniform constants proved there.
* [Ahlswede, Khachatrian and Sárközy](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/147.pdf) and [Martin and Pomerance](https://arxiv.org/abs/1009.1014) study lower bounds for the counting function at every sufficiently large argument. [Alexeev et al.](https://arxiv.org/abs/2605.00301) use divisibility chains for weighted inequalities, including Erdős 1196. These results do not supply the prescribed-peak threshold.
* The [July report](https://www.erdosproblemaday.com/report/892) gives reciprocal summability as a necessary condition on the exponents. For every $`a>0`$ in the example in the counting theorem this sum converges. Thus it cannot distinguish the two regimes on either side of $`1/\sqrt2`$.
* [CGandGameEngineLearner, issue 7834](https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7834), 3 December 2026, and [PR 7835](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/7835) already propose exact tests by counting allowed subsets of each finite interval with inclusion–exclusion and using compactness. Their exposition credits this project's earlier dyadic obstruction. The present transport implication, series criterion and threshold do not follow from the prefix enumeration. We credit that earlier test irrespective of whether it meets the intended standard of simplicity.
* [Shubham Phal's public proof](https://github.com/shubhamphal/erdos-892) concerns the distinct-index gcd condition on the input $`b_i`$, a different question. [Formal Conjectures PR 8805](https://github.com/google-deepmind/formal-conjectures/pull/8805) distinguishes the three statements.

The bounded search compared both project branches and issue and PR histories, the problem page and forum, arXiv, Semantic Scholar citations, Crossref, OpenAlex, DataCite (including repository deposits), Hexagon, Palomar, Omega, Principia, Lee Marshall's catalogue, the Justin Sun Prize, OpenAI's index, Formal Conjectures, Mathlib and individual proof repositories including Open Math Agents. Additional catalogue, forum, preprint and web searches included the graph-theory-AI collections, 10m-u, count-ex-machina, MathDiscoveries, Aixiv, Wikipedia and social search. Terms included the problem number, primitive sets and sequences, domination, density at prescribed dyadic scales, divisibility couplings and upper density. Some checks were by title or index only. OpenAlex list requests were rate limited, as were some repeated Semantic Scholar and GitHub queries. The Ulam problem-specific PDF was unavailable. This records the scope of that search. The comparison below corrects its conclusion about transport.

## Matching and transport

The 12 December search missed [Adam Henriksson’s draft](https://zenodo.org/records/24973807/files/Erdos-892-primitive-scales.pdf#page=1), filed on [8 December](https://zenodo.org/api/records/24973807/files). Its Theorem 1 covers the same arbitrary cutoffs as the [transport criterion](transport.md). Lemmas 2 and 3 already pass through a common fractional weight to one primitive set. The draft calls for independent review.

Here is why the two finite tests give the same gap. Take a prefix of length $h$ and $`m_i`$ copies of each list from 1 to $`X_i`$, with $`T=\sum_i m_i X_i>0`$. Give the uniform law on the $i$th interval weight $`w_i=m_iX_i/T`$. The mass at each integer is its multiplicity divided by $T$. A strict-divisibility matching of size $`\nu`$ therefore transports mass $`\nu/T`$. Henriksson’s minimum chain count divided by $T$ is one minus the maximum such fraction.

Conversely, the finite transport program has rational coefficients, a nonempty bounded feasible region and a rational optimum. Choose a common denominator $T$ for the numbers $`w_i/X_i`$ and all the pair masses at that optimum. Put $`m_i=Tw_i/X_i`$. Each pair now requests an integer number of edges. The row and column bounds let us use separate copies at each end, giving a matching. Thus the infimum over these lists equals $`d_h`$ in the transport proof. The same uniform positive gap over prefixes occurs in both statements.

The [project transport argument](https://github.com/1337isnot1337/solved-conjectures/issues/821#issuecomment-7647345154) was posted on 12 December. Neither this reformulation nor recovery of a single set should be credited as a first here. The [series test](counting-test.md) evaluates admissibility under a spacing condition and the [interval theorem](intervals.md) bounds the number of peaks without one.

## Proof audit

This is an author self-audit. No independent mathematical review, external refereeing or Lean verification is claimed.

1. **Quantifiers in the transport test.** A separate optimizer at each cutoff would not suffice. The common marginal can be any finite mixture. The cut argument uses the strict upward closure, including the case where it intersects the starting set. Finite minimax handles all initial cutoffs at once. The coordinatewise limit preserves the constraints on each finite chain. In the conversion, the set of dividing primes, normalization, threshold, ranks and marking primes are fixed before the cutoff varies. Only the smaller scale in (2) varies. Removing multiples before marking is essential. The reserved integer 2 handles the small cutoffs.
2. **Sufficiency of the counting test.** The uniform moment estimate is needed at parameters tending to zero. In the independent-prime maximum, the process must be frozen at the transfer cutoff because the boundary can jump down just beyond it. The slack added to the summability shift is fixed before the final-cutoff bias is selected. The normal tail for that bias may be very small but is a fixed positive number. The exceptional probabilities are chosen smaller afterwards. Distant blocks use the density at the earlier exponent. Nearby blocks use the separation bound at the later exponent. Counting all pairs before deletion overestimates the loss.
3. **Necessity of the counting test.** In a block minimizing the normalized counting deficit, halving prevents an empty upper half. The change in the normalized deficit is bounded by a quantity tending to zero along the retained indices. The independent primes are chosen in disjoint intervals but can divide the input integers too. The identity for the total number of factors uses multiplicity and needs no coprimality with the input. The diagonal event where all selected primes match is kept separately. For the first mismatched prime, dropping the mismatch restriction before removing its gcd factor would give an invalid estimate. The upper bound on the number of prime factors saves half the leading exponent in the second moment. Finally the **same** prime valuations are used across scales. This gives the overlap bound without any independence assumption between the events.
4. **Endpoint.** All logarithms in the example are natural. Inverting the model growth law introduces an additive $`o(1)`$ in the normalized deficit. A fixed positive shift makes the borderline series summable, whereas no fixed shift repairs the subcritical power.

The proofs invoke standard max-flow min-cut, finite minimax, Mertens' prime estimates, the prime number theorem, Kolmogorov's and Doob's maximal inequalities, and Erdős–Kac for the count with multiplicity. The last form also follows from the distinct-prime version since the expected total number of repeated factors is at most $`\sum_p 1/(p(p-1))`$.

## Reproducible checks

Run from this directory with standard Python 3.12 and assertions enabled.

```sh
python3 check_transport.py
python3 check_divisors.py
```

The first script compared exact maximum matchings with direct enumeration in 858 cases, checked the averaging inequality in 120 finite tests, and tested 271 marked products. The second script checked 2,376 paired choices of scales and multipliers in the exact second moment expansion, including noncoprime inputs, and 1,504 nested-cutoff instances. The scripts use integer and rational arithmetic. They do not prove the limiting estimates or the infinite characterization.

## Unrestricted frequency

The [interval theorem](intervals.md) takes a different quantifier from the counting test. It determines how many peaks are possible when the locations can be chosen. It also bounds the count uniformly over translations, without knowing the gaps. The construction attains the stated asymptotic for a designated set of peaks. There may be additional qualifying exponents.

The same source and duplicate search was extended to the short-interval bound in Erdős–Sárközy–Szemerédi, the [survey on primitive and cross-primitive sequences](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/116.pdf), [McNew's gap result](https://arxiv.org/abs/1809.08355) and [Ford's divisor interval theorem](https://arxiv.org/abs/math/0401223). Ford's estimate concerns the frequency of having at least one divisor in a given interval. It can be used for the cost of an earlier group. McNew treats gaps between integers in the primitive set itself. The harmonic-sum bound gives the weaker order recorded in the introduction of the new proof. The search found no prior matching estimate for counts of positive-density cutoffs. The same limits on priority checking apply.

* In the upper bound the selected maximal density is over all translated windows. The endpoint of the maximizing interval can be arbitrarily large. Its position does not enter (3). Both the row and column bounds and near-full total mass are needed to compare the two marginals.
* For each terminal prime the allowable difference has width less than one only because the multiplicative width was fixed with $`\xi<1/2`$. The prime number theorem is applied at that fixed width before passing to the limit. All small bands lie below all terminal bands. The diagonal and the first different band are bounded separately, with the mismatched gcd factor removed before relaxing its constraint.
* In the lower bound the number of parts for the narrow strip remains fixed as the cutoff grows. The transfer counts the odd integers in an upper half interval and needs both Bonferroni bounds. The cost of deleting the multiples for a whole earlier group is charged only once. The large-prime count in (12) uses multiplicity. The prime-power expansion in (13) includes every repeated factor.

Run `python3 check_intervals.py` with assertions enabled. The exact checks cover 3,550 sliding-window identities, 324 multiplier pairs covering every match pattern in three bands, and 36 weighted prime-power expansions. They do not certify the asymptotic assertions. This extension has the same self-review status as the other results.
