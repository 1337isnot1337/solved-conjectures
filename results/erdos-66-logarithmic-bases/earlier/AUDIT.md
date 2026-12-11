# Sources, comparison and checks for Erdős 66

**Status on 11 December 2026.** This is the audit of the earlier partial result. The [all-integers limit](../README.md) has its own [proof audit](../audit.md). No Lean verification or independent mathematical review has taken place. This is disclosed under the [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264).

## Which statement is addressed?

[Erdős, 1980, printed p. 98, (4)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=10) asks for the logarithmic asymptotic with constant 1. [Problem 66](https://www.erdosproblems.com/66) and [the formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/66.lean) ask for a positive finite limiting constant. The quantifier runs through every sufficiently large integer. Counts here are ordered, and include the diagonal. Passing between positive and nonnegative summands changes each count by at most two.

The [theorem](PROOF.md) attains the upper constant 1 on a set of logarithmic density one while retaining upper constant 1 and a fixed positive lower constant for the full tail. It also controls the harmonic sum of the discarded integers. The construction itself has intervals of ratio at most $`1/2`$. Thus it neither attains the all-integers limit nor excludes its existence for a different set. This also differs from asking for bounded counts in a basis or positive lower counting density for a generalized Sidon set.

## What comes from earlier work?

- The [discussion of Problem 66](https://www.erdosproblems.com/forum/thread/66) records earlier bounds, including Horváth's fluctuation obstruction on the square-root logarithmic scale. That scale still allows a vanishing relative error. [Táfula](https://arxiv.org/abs/2405.01530) treats prescribed rates under hypotheses covering appropriate superlogarithmic growth.
- The reciprocal parabolas, grouping of equal index sums and quartic character estimate in [Part 1 of the field proof](PLANES.md) follow [Cilleruelo, Ruzsa and Vinuesa, *Generalized Sidon sets*, §3](https://arxiv.org/abs/0909.5024). Two-sided cyclic constructions were already obtained by Cilleruelo, Vinuesa and Zumalacárregui, as credited and described in §5 of the MathLab paper below.
- The linear map, fiber estimates, prefix blocks, line argument and exponential moment bounds come from [Asaka Astronage, *A thin asymptotic basis with sublogarithmic representation function*, 4 December 2026, v1, §§3–4](https://hexagonmath.org/pdf/2612.00888v1). That paper's sublogarithmic upper bound gives limiting ratio zero. The proof here keeps track of the dependence on the row index and on a small fixed parameter. No verification of an earlier proof automatically covers this adaptation.
- The closest source is [MathLab, *Prescribed logarithmic counts for sums of two integers*, 10 December 2026, v1](https://hexagonmath.org/pdf/2612.01081v1), brought to our attention [in the issue](https://github.com/1337isnot1337/solved-conjectures/issues/1382#issuecomment-7633521305). Theorem 2.1 gives eventual lower control and exceptionally sparse failures of exact rounding, allowing large peaks. Theorem 3.1 gives two-sided logarithmic order everywhere and prescribed constants on long windows. Its proof separates the windows and uses an independent random set between them. Theorem 4.1 gives uniform extension from a sparse prefix, using large initial and small final plane sizes. Section 5, especially Proposition 5.4, supplies the signed pairs that handle the origin for several colors. We use these ideas and give the uniform estimates for nested sets in [the field proof](PLANES.md).

The contribution here is the **combination** of the sharp global upper constant, fixed positive global lower constant, equality in the asymptotic sense off an exceptional set, and the harmonic bound in the theorem. The row translations let each individual field solution sample its own carry box at fixed total translation. The concentration argument for the selected rows needs only the distinct subsets cut out on that orbit. This makes it possible to join blocks while limiting the lost harmonic mass. A bounded search found no earlier proof of this combined statement.

## Prior-result checks

Searches used the problem number with Erdős and Erdos, logarithmic representation functions, prescribed logarithmic counts, additive bases, logarithmic density, article identifiers and the cited authors. The checks included the original paper, the problem page and forum, citation listings, arXiv, both repository branches and issue and pull request history, including earlier names. The nearest sources above were compared at the level of their statements and methods.

Further checks included the following.

- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/pull/2945) has a known variant. [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/8931) reduces to a fractional profile and a rounding problem. The [proof of the fractional asymptotic](https://github.com/lefttosolve2/open-math-agents/pull/24562) does not perform that rounding. [The computable basis claim](https://github.com/lefttosolve2/open-math-agents/pull/178899) distinguishes a limiting constant for the counting function from logarithmic order for the representation function. [The Justin Sun Prize record](https://github.com/TheJustinSunPrize/awards/pull/3717) with the matching number lists modular arithmetic components. An [Egyptian fractions hit](https://github.com/flouzzy/erdos-problems/pull/313) concerns a different question.
- The bounded formal and tracker search covered Mathlib at `56a00585`, Principia problem and solution sources at `a1b33719`, Omega issues and pull requests and its separate Problems tree, ai-math-results releases and paths, indexed personal repositories and the OpenAI collection.
- We checked DataCite including Zenodo, figshare, ResearchGate and Valency coverage, Hexagon, Palomar, the Erdős problem trackers, [aiXiv](https://aixiv.online/problems/erdos-66), [the wiki](https://erdosproblems.ai/wiki/problems/additive_bases/E0066), [TheoremDB](https://www.theoremdb.org/statements/P3006/), open-problems-catalog, count-ex-machina, mathdiscoveries.org, the graph-theory-AI repositories, OEIS, Wikipedia and indexed X results. Directory and index checks do not exhaust the contents of every linked work. Some queries were rate limited, and the ULAM route returned 404. The search supports a bounded comparison, not a priority guarantee.

## Proof audit and computation

The author-side checks followed these points in the final argument.

1. The signed points fill the origin for *every* pair of initial color segments, including unequal lengths. The first and last plane estimates use different bounds. A line bound for the largest first index would give insufficient control in the last block.
2. The row indicators for complementary indices in one fixed sum are independent only after grouping reversed pairs and isolating the diagonal. The maximum retained weight after cutting off the two ends is $`O(J^2/W)`$. The number of box tests is polynomial in $`H`$, which is essential for the probability estimate.
3. A carry out of the final low digit changes the sum of row numbers. Both choices appear in the box volumes, and the corresponding two Riemann sums have the same limiting integral.
4. The estimates for constant row parameters are uniform down to $`1/J`$. Thus the starting index $`v_0`$ is fixed before choosing the overlap bound and small lower constant. At an overlap, adding both step counts only overcounts representations in an ordinary union.
5. The last incomplete interval contributes at most the loss budget of that step. No ordinary density-one conclusion is inferred.

Run `python3 check_rotation.py` in this directory. The [source](check_rotation.py) compares direct ordinary addition to the digit conditions with varying sets and a nonidentity linear map. It checks the sum of box volumes for every small target.

| Prime | Digits | Rows | Set size | Distinct sums | No terminal carry | Terminal carry |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 3 | 7 | 31 | 223 | 477 | 484 |
| 3 | 4 | 8 | 102 | 954 | 5189 | 5215 |
| 5 | 3 | 9 | 96 | 1306 | 4662 | 4554 |
| 7 | 3 | 8 | 134 | 3097 | 8832 | 9124 |

All 38,537 ordered pairs matched. The computation checks the integer identities only. Existence of the chosen tables and rows and all asymptotics follow from the written proof. [Research history and tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1382).
