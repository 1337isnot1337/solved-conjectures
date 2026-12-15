# Erdős 949 at singular continuum

Research check on 11 December 2026 for [issue 950](https://github.com/1337isnot1337/solved-conjectures/issues/950). The full problem is the target. None of the special cases below settles it.

## Statement and remaining case

In [Problems and results on combinatorial number theory III, §6](https://www.renyi.hu/~p_erdos/1977-27.pdf#page=15), Erdős asks about an arbitrary subset $`S`$ of the real line with no solution of $`x+y=z`$ in $`S`$. Write $`\kappa=2^{\aleph_0}`$. Must there be a set $`A`$ of size $`\kappa`$ such that

```math
S\cap (A\cup(A+A))=\varnothing\ ?
```

I include repeated summands in both sumsets, as in the [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/949.lean). No regularity of the subset, or assumption about cardinal arithmetic beyond ZFC, is given. The Sidon variant immediately following the question in the source is separate.

The obstruction is attainment. There are admissible sets of every smaller uncountable regular size, by restricting the regular-cardinal theorem to rational subspaces. At singular continuum those sizes are cofinal. A union of such sets can introduce forbidden sums between them. This is why solving the remaining case would give the unrestricted uncountable theorem.

## Earlier results used in the search

* [The repository's 26 November proof](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/regular-cardinal.md) treats regular uncountable cardinals. [The singular analysis](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/bounty-continuation-2026-11-21/erdos949/singular-gluing.md) glues blocks if the sizes of admissible subsets in each conflicting neighborhood are bounded. [Issue 223](https://github.com/1337isnot1337/solved-conjectures/issues/223) records the handoff. The [fixed-direction observation](MIDPOINT-DEFECTS.md), [density theorem](POSITIVE-BANACH-DENSITY.md) and [thinness criterion](THIN-INTERSECTIONS.md) have their own hypotheses.
* [Dominik-O22, 2 December, §§3–6](https://github.com/Dominik-O22/erdos949-regular/blob/5af72c5/docs/zfc.md) gives a sufficient boundedness criterion even for singular cardinals. For every $`c\lt\kappa`$, one needs a set of more than $`c`$ points on which midpoint defect cardinalities have a common bound below $`\kappa`$ in the directions $`p(y-x)`$, for positive integers $`p`$ and averages $`x,y`$ of $`2^{26}`$ points, allowing repetition. The [review and consistency result](https://erdosproblemaday.com/submission/m5yv8g) also explains why this handles some forcing models. The cited partition property is an additional hypothesis.
* [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/949.lean) proves the Sidon case. The [Conjectures contribution](https://github.com/conjectures-io/conjectures-contribution/blob/main/contributions/erdos-949/index.md) handles, among other cases, proper rational span. [Open Math Agents 151775](https://github.com/lefttosolve2/open-math-agents/pull/151775) is a reduction. [180209](https://github.com/lefttosolve2/open-math-agents/pull/180209) and [237884](https://github.com/lefttosolve2/open-math-agents/pull/237884) distinguish regular witness sizes from the final singular case. The [finite-sums work of Jared Wilder](https://github.com/jaredwilder/erdos949-finite-sums) distinguishes the cardinality of the complement from simultaneous pair-sum avoidance.

## Scope of the prior-resolution check

Checked the two permanent branches at `c68431b52` and `248d547ad`, their catalogue and research paths, open issues, and searches including closed issues and PRs. The two relevant campaigns above address the same question. Neither has a final unconditional result on the publication branch. The [community database](https://github.com/teorth/erdosproblems/blob/main/data/problems.yaml) still lists the problem as open. Its status date is old. The [problem](https://www.erdosproblems.com/949) and [forum](https://www.erdosproblems.com/forum/thread/949) could be checked only through indexed text and linked reports. The July [working report](https://www.erdosproblemaday.com/report/949) discusses measurable and Baire cases.

I searched by problem number, author, "sum-free", "continuum", singular cardinality, and complement sumsets. I checked the [original paper's OpenAlex record](https://openalex.org/W2113268225), returned citing titles and available abstract keywords, DataCite records, arXiv and web results, Hexagon, Palomar, the OpenAI manuscript index, local Mathlib and Principia sources, and GitHub issues and PRs including Formal Conjectures, Open Math Agents, the Justin Sun Prize and [Omega 9836](https://github.com/the-omega-institute/trureturing/issues/9836). The Omega recursive file index was truncated. The Ulam PDF address returned 404. I also checked the available indexes or search results for Lee Marshall's releases and results, Math Discoveries, graph-theory-AI, the open-problems catalogue, count-ex-machina, AIxiv, personal repositories, Wikipedia's solved list, social media and preprint sites. These include title, path and keyword screens. They cannot rule out unindexed work, and I found no verified full resolution.

The next step is to use a fixed earlier set to control conflicts across all sufficiently large admissible blocks. The order of choosing the set and the cardinal bounds matters. A separate bound below $`\kappa`$ for every pair of directions need not give one bound for a whole block.
