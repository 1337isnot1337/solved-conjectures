# Scope, provenance and verification

## Exact question

The target is a set of positive integers with the ordered count $`r_A(n)`$ satisfying $`r_A(n)/\log n\to c`$ as $`n\to\infty`$ through **all** integers, for some $`0<c<\infty`$. See [Erdős's 1980 paper, printed p. 98, (4)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=10) for $`c=1`$, [Problem 66](https://www.erdosproblems.com/66), [the discussion](https://www.erdosproblems.com/forum/thread/66), and [the formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/66.lean). Neither a fractional sequence nor a choice of a different finite set for each cutoff meets that quantifier.

The [integer construction](README.md) gives a sharp upper envelope and asymptotic equality on a set of logarithmic density one. At the changes of scale it still has a subsequence with ratio tending to zero. It does not resolve Problem 66, the bounded representation basis question, or the lower density problem for generalized Sidon sets.

## Dependencies and nearby statements

- **Closest comparison.** [MathLab, *Prescribed logarithmic counts for sums of two integers*, 10 December 2026, v1](https://hexagonmath.org/pdf/2612.01081v1), brought to our attention in [the issue](https://github.com/1337isnot1337/solved-conjectures/issues/1382#issuecomment-7633521305). Theorem 2.1 gives an eventual lower bound with extremely sparse exceptions to exact rounding, allowing large peaks. Theorem 3.1 gives two-sided bounds of logarithmic order everywhere and near equality on long windows. Theorem 4.1 combines the prefix method with unequal plane sizes, large at the start and small at the end, for extension from a sparse prefix. Section 5 gives two-sided and mixed finite sets and credits Cilleruelo, Vinuesa and Zumalacárregui, Chapter 5 of Zumalacárregui's thesis (2014). We make no priority claim for those steps. Our question here is whether the upper bound can have the **same** constant as the asymptotic on windows that together cover logarithmic density one. The lower bound in this draft still loses a divergent factor, unlike the order bound in Theorem 3.1.

- [Cilleruelo, Ruzsa and Vinuesa, *Generalized Sidon sets*, Theorems 3.1 and 4.1](https://arxiv.org/abs/0909.5024) supply the reciprocal parabolas, the quadratic character averaging, and a middle digit for an upper bound. We use their calculation with explicit treatment of the zero target. The spacer-dependent translations in [the finite model](cyclic.md) address a uniform lower bound.
- [Astronage, *A thin asymptotic basis with sublogarithmic representation function*, 4 December 2026, v1](https://hexagonmath.org/pdf/2612.00888v1) supplies the choice of linear coordinates, the sequence of depths, and the prefix shift method. The reported basis has $`r_A(n)=O(\log n/\log\log n)`$ and hence limiting ratio zero. [The mixed estimate](mixed.md) gives the argument with a growing old set and unequal plane sizes, controlling the dependence on each, and also deals with self-sums after the linear change of coordinates. No formal verification of that paper transfers automatically to this adaptation.
- The classical probabilistic upper and lower bounds allow different constants. The discussion of Problem 66 reports a fluctuation obstruction on the scale $`\sqrt{\log n}`$ from Horváth, *An improvement of a theorem of Erdős and Sárközy* (2007). This allows relative error tending to zero.
- [Táfula, arXiv:2405.01530](https://arxiv.org/abs/2405.01530) treats prescribed growth under hypotheses covering suitable functions growing faster than the logarithm. The boundary scale matters.
- A model with fractional weights or estimates on almost all integers by themselves would not give the global upper bound with the same constant as the typical value.

## Bounded search on 11 December 2026

For [the research claim](https://github.com/1337isnot1337/solved-conjectures/issues/1382), searches combined Erdős and Erdos, the problem number, logarithmic asymptotic bases, prescribed representation functions, ordered sum counts, and the cited authors. We checked the source and discussion, later literature including 2026 preprints, citation listings for the 1980 paper and Táfula, mathematical and public code searches, and the project’s [prior-art venues](../../docs/prior-art-venues.md).

The checks included both branches and the issue and pull request history of this collection, Mathlib, Formal Conjectures, The Justin Sun Prize, Omega's tracker and problem records, Principia's source and solution files, ai-math-results, Open Math Agents, indexed personal repositories, DataCite including Zenodo, figshare and ResearchGate, Hexagon, Palomar, aiXiv, the Erdős problem trackers and wiki, the OpenAI collection, OEIS, open-problems-catalog, count-ex-machina, mathdiscoveries.org, graph theory repositories and indexed X results. Some searches rely on public indexing. OpenAlex rate limiting and an unavailable ULAM route limited coverage. These are bounded negative checks, not a priority certificate.

Relevant hits included [the Open Math Agents thread on a fractional model](https://github.com/lefttosolve2/open-math-agents/pull/8931), [aiXiv](https://aixiv.online/problems/erdos-66), and [the Erdős problem wiki](https://erdosproblems.ai/wiki/problems/additive_bases/E0066). We found no checked proof of the exact all-integers limit in this search. A search for the combination of pointwise upper control and logarithmic density did not turn up the precise intermediate theorem either. Its novelty remains subject to review.

## The strengthened construction

[The rotation argument](rotation.md) uses a common linear field translation per row number. The terminal carry specifies which of two row sums to use. For a given carry pattern, the resulting field equation is constant across the participating rows, which allows a box discrepancy estimate for each solution individually. [The nested construction](nested.md) makes the finite estimates uniform when the number of row types grows. The argument combines a fixed logarithmic lower bound, an upper bound by the logarithm, and an asymptotic with upper constant 1 on a set of logarithmic density one. The intervals of low counts still prevent an all-integers limit. The stronger checkpoint is unreviewed.

## Checks and limits

Run `python3 check_cyclic.py` in this directory with Python 3.12. The five instances compare direct enumeration with the field and cyclic digit identities. The first two numerical columns below specify the modulus and the size of the set.

| Modulus | Size | Minimum count | Maximum count |
| --- | --- | --- | --- |
| 196 | 48 | 0 | 24 |
| 2601 | 432 | 23 | 116 |
| 2116 | 440 | 0 | 134 |
| 15376 | 1920 | 80 | 372 |
| 16641 | 1890 | 60 | 328 |

The proof does not depend on those computations. In particular they do not verify the probabilistic choices, the asymptotic estimates or the passage to infinitely many blocks. This is a written research argument without independent review or Lean verification.
