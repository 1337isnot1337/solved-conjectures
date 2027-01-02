# Source comparison and checks for the Ramsey bound

Cinna Davis directed this project. Codex developed the argument,
wrote the verifier and performed the following author audit on
11–12 December 2026. There has been no independent review or external
refereeing. The theorems were later [proved in Lean](FORMALIZATION.md). The [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
applies to this publication.

## Exact question

Let $`c_d`$ be the supremum of $`r(H,H)/|V(H)|`$ over nonempty
$`d`$-degenerate graphs. The proposed bound on $`\log_2 c_d`$
in [Sudakov, §4, pp. 607–608](https://people.math.ethz.ch/~sudakovb/erdos-ramsey-problem.pdf#page=7)
is linear in $`d`$. See the [preprint](https://arxiv.org/abs/1002.0095)
and [Chen–Lin v1, Conjecture 1.3](https://arxiv.org/pdf/2612.04043v1#page=3).
Even cliques require this order of growth. For example, a uniform
independent edge colouring on $`\lfloor 2^{d/3}\rfloor`$ vertices
has expected number of monochromatic $`(d+1)`$-cliques at most
$`2^{1+d(d+1)/3-\binom{d+1}{2}}`$, which tends to zero.

[Lee](https://arxiv.org/abs/1505.04773) proved finiteness for each
$`d`$, settling the original Burr–Erdős conjecture
([Erdős 163](https://www.erdosproblems.com/163)).
[Draganić–Sudakov](https://arxiv.org/abs/2612.02430) treat maximum
degree. Chen–Lin's Theorem 1.4 gives the exponent
$`O(d\chi(H))`$, which gives $`O(d^2)`$ uniformly. The
[proof here](README.md) gives $`O(d^{3/2}\log^2(2d))`$ uniformly,
allowing arbitrary maximum degree. One can use the minimum of
these two upper bounds. This leaves Sudakov's conjecture open.

## Audit of the argument

1. **The two stopping rules are compatible.** The sequence of host
   sets is nested after removing the sets for the ordinary layers.
   The two successive restrictions ensure that either graph colour
   can be selected at the end. For tuples failing the first test,
   the second restriction only reduces the count. Equation (1) uses
   the original host size in its denominator. In (S), a full group
   costs less than the decline in the upper bound for the target
   size over the same number of rounds. The last group can be
   arbitrarily short. The extra group in the exponent of (S) pays
   for it. Stopping for small order leaves zero residual vertices
   before adding back vertices of very high original degree.

2. **The peeling rules are different.** A degree cutoff alone could
   leave many neighbours in the next layer. Closing the high-degree
   set before removing each layer bounds the number of neighbours in
   *all* deeper layers combined. Closing the final core separately
   also controls edges to vertices returned to the core. The union
   of exceptional vertices and those forced in by their prefixes
   involves a third closure. A vertex placed in a reserve sees fewer
   than $`9d`$ earlier neighbours. Before the internal embedding of
   an ordinary layer we have fewer than $`12d`$. No internal edge
   of the ordinary layer is charged to that second list.

3. **The core estimate holds in the original sampling space.**
   [Chen–Lin, Lemma 2.1](https://arxiv.org/pdf/2612.04043v1#page=5)
   permits repeated tuple entries, overlapping sets and a defect
   threshold $`\xi^2m`$. Its parameter $`t`$ must be at least its
   moment order, which holds here. In the [core proof](CORE.md)
   the large moment bounds each individual defect before the random
   partition. This makes every common neighbourhood nonempty even
   for a neutralized process. The second moment estimate for products
   of the assigned sets separates repeated tuples. Their label
   probabilities need not factor. In the final comparison one may
   discard repeated image tuples because one conditions on a successful
   injection *before* using that comparison.

4. **Neutralization does not change the choice order on a specified
   path.** The order in the next independent part is determined by
   earlier images. On paths with positive original probability, changing
   a step to an independent uniform choice preserves support. Given
   the same history, all unchanged transition probabilities cancel.
   The maximum in the definition of $`V`$ includes all neutralizations,
   so the Cauchy–Schwarz estimate can be applied to the defect of an
   arbitrary vertex without an induction on the number of parts.

5. **The rare high scores are allowed to be arbitrarily large.**
   The sum in (4) controls the propagated mass in (6), using the
   maximum degree only outside the core. At weight $`\lambda_v`$
   the number of used images is controlled by the closure of the
   first prefix capturing $`v`$, even if this happens before its own
   position in the weight order. The per-neighbour exclusion from (7)
   falls by the same factor $`\lambda_v`$ as the reserve guarantee.
   A vertex that stays in its ordinary layer has weight one. This
   allows the strict score bound below one to rule out the bad-tuple
   indicator, including when the list combines core, reserve and deeper
   ordinary images. If the core is empty, (1) alone keeps every weight
   equal to one and there is no use of the empty reserves.

## Finite checks

Run `python3 -I -B verify.py` in this directory. The standard-library
[verifier](verify.py) checks the following consequences of the proof.

* It generates all 1,099 labelled simple graphs on one through five
  vertices. Over all 33,866 starting sets it tests successive prefix
  closures, their agreement with direct closure, the earlier-neighbour
  bound and the weight budget. Six blocks grow by more than one vertex.
  Additional tests use distance propagation and reduced degree cutoffs
  on these graphs and on two larger graphs of degeneracy one and two.
* A six-vertex example with three independent parts exercises the
  order by defect and the fallback when there are too few unused
  images. Exact rational summation checks normalization for all
  64 choices of neutralized vertices, uniform product marginals for
  added neutralizations of one or two vertices and 26,282 comparisons
  of path probabilities.
* It checks integer inequalities for the parameters at 207 powers
  $`d=2^k`$, with even $`100\le k\le512`$, in binary logarithms to
  avoid constructing a host.

These are checks on parts of the reasoning. The proof of the
asymptotic estimate uses no enumeration assumption.

## Priority and provenance

The bounded search of 11–12 December covered the published and
preprint statements above, author pages, [the aiXiv tracker](https://aixiv.online/problems/sudakovs-conjecture-on-ramsey-numbers-of-degenerate-graphs),
recent arXiv records, the [Erdős forum](https://www.erdosproblems.com/forum/thread/163),
and citations to Sudakov, Lee and the two December preprints.
Semantic Scholar returned 74 distinct citing records in the initial
combined search. OpenAlex returned 21 citing records for
[the original paper](https://doi.org/10.1016/j.aim.2011.02.004)
on a subsequent check. The new general bound located there was
Chen–Lin's. The coefficient question was searched under degenerate
and sparse Ramsey numbers, the Burr–Erdős constant, Lee, Sudakov
and the preprint identifiers.

The search also included DataCite (including Valency), Hexagon,
Palomar, Omega, the OpenAI index, mathdiscoveries.org, the Justin
Sun Prize, GitHub repositories and trackers, and available copies
or indexes of Principia, Lee Marshall's results, Mathlib,
formal-conjectures, open-math-agents, graph-theory-AI,
open-problems-catalog and count-ex-machina. The formalization claims
about Erdős 163 concern the qualitative theorem. Access to social
media, MathDB and Wikipedia was limited. The Ulam and
erdosproblemaday endpoints tried for 163 returned 404, and some
search and citation queries were rate limited. No earlier proof
of the subquadratic estimate or the conjecture was found in the
sources checked. This search cannot exclude unindexed work.

The checks of both repository branches, issues and pull requests
distinguish [Erdős 568](https://github.com/1337isnot1337/solved-conjectures/issues/1148),
which concerns asymmetric Ramsey size-linearity. This result is tracked
in [issue 1610](https://github.com/1337isnot1337/solved-conjectures/issues/1610).
The [first bound](https://github.com/1337isnot1337/solved-conjectures/commit/c5c7ac111d4064e81687acc05584274e47589dca)
and the [grouped argument](https://github.com/1337isnot1337/solved-conjectures/commit/62e04513d2275fc8ad1c7b564826d5d27afa4c4f)
were first recorded on 11 December 2026.

## The logarithmic question

The [additional estimates](LAYERS.md) concern the upper bound in
[Conlon, Fox and Sudakov, Conjecture 2.16](https://people.math.ethz.ch/~sudakovb/ramsey-survey.pdf#page=19).
The [preprint, v3, p. 14](https://arxiv.org/pdf/1501.02474v3#page=14)
and the [published chapter, p. 66](https://doi.org/10.1017/CBO9781316106853.003)
agree. [Fox, He and Wigderson](https://arxiv.org/pdf/2105.02383#page=4)
also discuss this question in their introduction. Their negative
result is for directed graphs. [Fox and Sudakov, Theorems 2.1 and 3.1](https://people.math.ethz.ch/~sudakovb/2remarks-burr-erdos.pdf)
give the earlier estimates compared in the proof.

For the supplementary target the 12 December search included those
identifiers and formulations, author sites, arXiv, the chapter's
247 Semantic Scholar citations, the repository, proof registries
and available local catalogues above. OpenAlex's forward queries
were rate limited. I found neither a general resolution nor an
earlier proof giving this range of growing degeneracy for general
graphs. The search and initial scope are recorded in
[the tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1610#issuecomment-7640066162).

**Proof checks.** In (A) the chosen colour is determined *after*
preparing all steps. Steps of the unused colour cost host vertices
but preserve containment of every later working set in the earlier
ones. In (B) the iteration uses the full graph even for vertices
outside the current set. A bounded weighted sum prevents the
simultaneous updates from propagating indefinitely. The term
$`N_H(S_{j+K})`$ forbids neighbours in layers starting at
$`j+K+1`$. Therefore every ratio of host sizes needed in the
score argument spans at most $`2+K/g`$ groups, including at a
family stop.

**Further finite checks.** The same verifier compares the simultaneous
set iteration with a local computation of ranks, where rank is layer
index minus one. It uses smaller degree cutoffs to obtain nontrivial
instances. There are 2,210 comparisons across all labelled graphs on
one through five vertices with two span bounds each and three
rooted trees with extra leaves and four span bounds each.
There are also 210 tests of inequalities for (A) and (B) using dyadic
upper approximations to square and cube roots. Both proofs are
asymptotic and do not depend on these numerical tests.
