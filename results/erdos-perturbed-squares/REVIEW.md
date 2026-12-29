# Scope, proof audit and source search

**11 December 2026.** This is an author self-review. There has been no independent mathematical review or external refereeing. See the later [Lean proof](../../docs/verification/shared-lean-20261218.md#perturbedsquaressharp). The [owner’s temporary publication permission](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits a checked written proof with this disclosure. The [first full research argument](https://github.com/1337isnot1337/solved-conjectures/blob/8534f096f35a6f25b402465bf6aecbec51a6839e/research/erdos-perturbed-squares/RESOLUTION.md) followed a [partial theorem](https://github.com/1337isnot1337/solved-conjectures/blob/1ba3971e3/research/erdos-perturbed-squares/LOG-LOSS.md) in [issue 428](https://github.com/1337isnot1337/solved-conjectures/issues/428). The finite weighted estimate and its application to the sharp constant are new arguments in this work. The fixed shifts and the common-neighbor estimate also appear in the partial theorem.

## Which question?

- [A. Sárközy and E. Szemerédi, *A négyzetszámok sorozatáról*, Matematikai Lapok 16 (1965), 76–85](https://real-j.mtak.hu/9363/1/MTA_MatematikaiLapok_1965.pdf#page=78). Page 76 defines total primitivity with respect to eventual equality, uses nonnegative integers and includes the square 0. It attributes the question to P. Erdős. The paper proves a smaller perturbation bound.
- [C. H. Yip, arXiv:2501.16620v3, Conjecture 1.1](https://arxiv.org/html/2501.16620v3#S1) and [Combinatorica 46 (2026)](https://doi.org/10.1007/s00493-025-00193-9) give the modern formulation with positive integers. The unused exponent in the sentence of Conjecture 1.1 does not occur in its square set or its threshold. Adding or removing 0 has a bounded cost. The proof here allows all nontrivial nonnegative summands and proves the stronger lower limit 1.
- [P. Leonetti, arXiv:2212.13852, before Theorem 1.4](https://arxiv.org/pdf/2212.13852#page=2) restates the question in terms of ideals of small sets. This is a specific sequence. Genericity results and almost-everywhere conclusions about sets leave this instance undecided.

## Checks on the argument

A single edge represents each member of $S$. Using every representation would invalidate the bound by $J(d)$, even at zero. The two factors in the Cauchy estimate have opposite shifts. The diagonal in the second moment of $J$ has $K|S|$ terms and takes no bound on the zero difference. The edge argument works with distinct row and column copies even if $U$ and $V$ overlap. In (4) each row common to two columns produces a different ordered pair, and trimming only removes edges. The weights used at the cut are the original weights.

Here is a second derivation of a bound sufficient for both asymptotic conclusions. It uses unweighted differences and allows a logarithm. Retain the notation of (1) and assume $h=|S|-|U|-|V|>0$. Put $`L=\sum_{i=1}^K 1/i`$. While a row has degree below $`h/(4Lm)`$ for the **current** row count $m$, delete it, and use the analogous rule for columns with current count $n$. Recheck both parts after each deletion. Initially each size is at most $K$ by translation. Summing the costs over the successive sizes loses at most $h/4$ edges on each side. The survivors have positive excess at least $h/2$.

For the surviving rows $U'$ put $`r(d)=\lvert\{u\in U':u-d\in U'\}\rvert`$. At least $`r(d)h/(4Lm)`$ distinct original labels translate into $C$ by subtracting $d$. Thus $`r(d)h/(4Lm)\le J(d)`$. For the analogous column count $t(d)$ this gives, by (2),

```math
 (mn)^2/K\le\sum_d r(d)t(d)\le
 (4L/h)^2 mn\cdot 2DK^2.
```

The first inequality counts collisions of sums of surviving vertices by Cauchy–Schwarz. Hence $`mn\le 32L^2 DK^3/h^2`$. By (4),

```math
 h/2\le\sqrt D\,(mn)^{3/4},\qquad
 h\le 4L^{3/5}\sqrt D\, K^{9/10}.
```

This check bypasses the square-root weights. Even this weaker bound is sufficient since $`L\le 1+\log K`$. Neither derivation needs independence or randomness of the representations.

For the lower limit, a bound at an isolated $X$ gives no bound on $R(2X)$. Section 3 uses only rectangles whose entire sumset lies through $X$. At a fixed scale $H$, two different carries cost at most a factor two in the rounded sumset size. Spacing prevents merging two retained squares. Differences of their rounded labels need not be unique, which accounts for the factor $4H+1$. The order of limits is first $X$, then $H$, then the number of intervals. Neither summand needs a growth rate. A bounded summand is treated separately, including the case that both are bounded.

## Computational cross-checks

Running [check.py](check.py) with ordinary Python 3 checked **6,577** selections of at most one edge per sum, including **408** with positive excess. It covers the integer tables on two copies of $`\{0,1,2,3\}`$ and on $`\{0,1,4\}`$ by $`\{0,2,6,11\}`$, and the full cyclic group of order four. The checks compare the translated-edge counts, second moment, ordered common-neighbor counts and the integer tenth-power form of (1). They also exercise both carries, the closed-interval endpoint convention at scales 1 through 12, and the equality example through 10,000. They do not prove an infinite assertion. The written argument is self-contained.

## Prior work and search limits

[Hu and Yip, version 1 of 21 December 2026](https://arxiv.org/html/2612.34858v1), Theorem 1.1, subsumes the lower bound in the [December proof here](https://github.com/1337isnot1337/solved-conjectures/blob/830dca49cbc4ed0c1908702b8ac194e28962661e/results/erdos-perturbed-squares/PROOF.md). For the positive-integer convention, translate each summand by one and use $`f(x)=x^2+2`$. Both sides shift by two, with at most one initial square to account for. The number of target values through $`X`$ is still asymptotic to $`\sqrt X`$. The separate estimate for infinite summands in this project singles out sequences of sparse cutoffs.

I screened the exact additive statement before claiming it and repeated the search before submission. I found no earlier resolution. This is a bounded search, with the following evidence and limitations.

1. I checked the original wording, the revision history listed on [arXiv](https://arxiv.org/abs/2501.16620), the current text, journal metadata and [author page](https://sites.google.com/view/kyle-chi-hoi-yip/). [MathDB 366839](https://mathdb.com/p/366839/erdos-s-additive-irreducibility-conjecture-for-perturbed-squ) has the additive question. Its indexed text was accessible, while the direct request was refused. The [Hajdu–Sárközy proof](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/hajdu-sarkozy-shifted-power-perturbations) corresponding to Yip’s Conjecture 1.2 treats **products** of sets approximating shifted powers. The same-source number and some of the techniques overlap. That theorem does not transfer addition of the original squares.
2. [OpenAlex](https://api.openalex.org/works?filter=cites:W4406950649) and Semantic Scholar returned the same five forward citations of Yip. The titles and abstracts concern generalized Diophantine tuples over polynomial rings, shifted multiplicative subgroups, bipartite Diophantine tuples, product sets in shifted powers and Paley-like graphs. I also inspected citation lists for Leonetti, Bienvenu and the paper *Sumsets in the set of squares*. [Sumsets modulo ideals](https://arxiv.org/abs/2611.21418) proves a category theorem. [Leonetti’s inverse Goldbach paper](https://arxiv.org/abs/2610.15758) concerns primes. [Elsholtz and Stadlmann](https://arxiv.org/abs/2610.20554) study the set of sums of **two** squares. I found no reliable complete forward-citation index for the 1965 article.
3. I searched arXiv, OpenAlex and DataCite using the authors, source number, “perturbed squares”, “totally primitive”, “additive irreducibility”, “squares” and “sumsets” in combinations. DataCite includes Zenodo, figshare, ResearchGate and Valency Hub. Two nearby 2026 records on [isolated sums](https://doi.org/10.5281/zenodo.24752157) and [gaps of Sidon sumsets](https://doi.org/10.5281/zenodo.24751523) assume sparsity of collisions or Sidon hypotheses on the input. Those hypotheses are unavailable for arbitrary summands here.
4. I checked both repository branches and searched issues and pull requests, including closed ones. I checked Omega’s issues, PRs, conjecture page and separate 2,900-entry Problems tree, Principia’s solution sources at `a1b33719`, Lee Marshall’s results and releases, formal-conjectures, Mathlib, open-math-agents, Justin Sun Prize and personal repository searches. The full recursive Omega and open-math-agents trees truncated, so I also used targeted searches. An exact phrase search returned this repository’s issue. Neither a missing formalization nor a tracker’s status by itself establishes priority.
5. The remaining checks included Hexagon, Palomar, OpenAI’s manuscript index, Math Discoveries, both graph-theory-AI repositories, open-problems-catalog, count-ex-machina, and indexed searches of aiXiv, forums, social posts and Wikipedia’s solved list. Some of these were title, path or search-index checks only. No numbered erdosproblems.com record was identified for this statement. A search for its indexed discussions is less conclusive than reading a dedicated thread. The absence of an indexed match cannot rule out a private, differently named or unindexed proof.
