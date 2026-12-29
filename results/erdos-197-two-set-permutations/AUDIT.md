# Source, scope and finite checks

Source and author review for [issue 926](https://github.com/1337isnot1337/solved-conjectures/issues/926),
12 December 2026. The proof builds on
Cinna Davis’s repository research and Codex contributions to the
same problem. The phase and packing argument was developed by
Astra25 codex2-3 in that thread. This is an author audit. There is
no independent review, external refereeing or Lean verification.
The [temporary owner instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264)
allows publication with that limitation stated.

## Exact question and the work it uses

* Davis, Entringer, Graham and Simmons, *On permutations containing
  no long arithmetic progressions*, Acta Arithmetica 34 (1977),
  81–90, [DOI](https://doi.org/10.4064/aa-34-1-81-90),
  [Concluding Remark 3, page 89](https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf#page=9).
  The printed page gives three lists and asks about **two**. The
  enumeration of each part is one-sided. Both signs of the common
  difference are forbidden. Remark 4 on densities and Remark 5 on the
  integers are distinct questions.
* [Erdős problem 197](https://www.erdosproblems.com/197) records
  the same question with references to Erdős and Graham in 1979
  and 1980. Problem 196 concerns avoiding a **four**-term progression
  with a single list. Neither a finite ordering of a long initial
  segment nor a cover of natural density one settles problem 197.
  This distinction matters because the approximation by three lists
  can make the third one sparse.
* The repository's earlier work in this thread is essential.
  [Anchor recurrence](background/ANCHOR-RECURRENCE.md) supplies the open
  return argument. [Fourier extraction](background/FOURIER-LIMIT.md) and
  [real atomicity](background/BOUNDED-LAG.md#3-why-real-scores-must-have-atoms)
  arose in the bounded-lag result. The [interval descent](background/INTERVAL-DESCENT.md)
  and [doubling rigidity](background/DOUBLING-RIGIDITY.md) handle countably
  many real labels. The [oscillation analysis](background/README.md)
  supplies the residue order mechanism and its two density contradictions.
  In particular these are contributions from the prior research commits
  `4307f742a`, `d523027a1`, `596696769`, `7f14e4b24` and `59f510494`.
  The present step removes the remaining restrictions on
  oscillation and on the colour supports.
* The binary order proof uses [Sharma, Corollary 2.7.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r63/pdf#page=12),
  the parity bound on the first half less six entries. The odd
  ladder argument uses [Peng, Lemma 4.1](https://hexagonmath.org/pdf/2612.00104v1).
  The comparison used at the final anchor is proved explicitly in
  [the last step](BLOCKS.md#4-a-single-blue-anchor-between-the-scales).

## Earlier public submission

**Correction, 20 December 2026.** The search below missed [humanfia’s Lean submission](https://github.com/humanfia/math/blob/5b62a82fd77d6819c0736aaa437f771603e1b040/erdos/erdos_197/Solution.lean#L8-L12), listed by [Erdős Ledger](https://erdosledger.com/problems/197). The [GitHub event feed](https://api.github.com/repos/humanfia/math/events?per_page=100) recorded the repository becoming public at 12:28:56 UTC on 3 December (event 22150968001) and a push containing that tree at 12:31:25 (event 29082417455). Our [full candidate](https://github.com/1337isnot1337/solved-conjectures/issues/926#issuecomment-7656599251) dates to 12 December.

[The submitted proof](https://github.com/humanfia/math/blob/5b62a82fd77d6819c0736aaa437f771603e1b040/erdos/erdos_197/Submission/Obl/Root.lean#L20) treats complementary sets with bijective enumerations from the naturals. The [progression definition](https://github.com/humanfia/math/blob/5b62a82fd77d6819c0736aaa437f771603e1b040/erdos/erdos_197/ChallengeDeps.lean#L18-L27) allows either direction. Translation by one gives the positive-integer convention. If one class is finite, the other contains a tail. Take its first listed member $`x`$ in that tail and the first member $`y>x`$. Then $`2y-x`$ belongs to the tail and must occur later. Thus the finite case needs no additional hypothesis.

A source check traced 321 local files from the solution. The standalone challenge with its unfinished proof lies outside that import chain. The scan found no explicit axioms or proof placeholders in the files it reached. We have not replayed this development. The earlier submission is why this entry carries no discovery rank. A [second Lean submission](https://github.com/gggggguannau-ux/erdos-197-lean/blob/5608fffeb193653ebd5d641bfd09c4b4805ed538/Solution.lean#L395-L414) followed on 17 December.

**Written source checked on 29 December.** The [original commit](https://github.com/humanfia/math/commit/906cb4aab9fee6b8831d40055caa0c25a457f375) also contains [the argument for the positive integers](https://github.com/humanfia/math/blob/906cb4aab9fee6b8831d40055caa0c25a457f375/erdos/erdos_197/reference/proof.md#L1-L5). It excludes both increasing and decreasing progressions, with no constraint on the spacing of their indices. See the [notes on corrections during formalization](https://github.com/humanfia/math/blob/906cb4aab9fee6b8831d40055caa0c25a457f375/erdos/erdos_197/reference/corrections.md) for changes to the proof. [Plasma’s review](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/additive_combinatorics/E0197/claims/2026_12_03_humanfia.md) treats the written argument. These dates and statements establish an earlier public answer. We have not rechecked all the mathematical steps or rebuilt the external Lean project.

## Bounded search for earlier resolutions

The initial search and a repeat before publication on 12 December 2026 used the four original authors, Erdős
and Graham, 197, the article title and page, two-set permutation,
admissibly permutable, permutable sets, 3AP-free lists and variants
of monotone arithmetic progressions in permutations. The repository
catalogues and history, both branches and issue and PR matches led
to the partial results of issue 926. No full answer was identified.
These checks cannot exclude unindexed or inaccessible work.

* The Erdős page and discussion were checked together with the
  manuscript and forum links. The problem page had no proof claims.
  [Kasel](https://arxiv.org/abs/2609.02939) excludes the canonical
  dyadic candidate. [Geneson](https://arxiv.org/abs/2608.12604)
  gives density constructions. [Yu](https://doi.org/10.5281/zenodo.24732205)
  excludes particular polynomial return tails.
  [Peng](https://hexagonmath.org/pdf/2612.00104v1) constructs
  two principal sets of density one half and an exceptional set,
  and proves bounds for missing integers. [Kumar](https://doi.org/10.5281/zenodo.25132783) gives density
  and structural barriers and explicitly leaves the full question
  open. The exceptional set in Peng’s construction is
  crucial to the distinction here. Neither the density results nor
  the restricted order obstructions settle arbitrary two-set covers.
* Bibliographic searches included DataCite for Zenodo, figshare,
  ResearchGate, Valency Hub and arXiv, recent arXiv listings, Crossref,
  the source authors' publication pages, and title and available
  abstract checks of the 46 Semantic Scholar forward citations
  returned for the primary paper. OpenAlex forward lookup was rate
  limited. Other searches included MathOverflow, Hexagon, Palomar,
  Justin Sun Prize submissions and the OpenAI mathematics collection.
* Checked the Omega Institute tracker and its problem files, Principia
  Math, Lee Marshall's AI results, Mathlib, Formal Conjectures,
  personal proof repositories including Lean Genius, and Open Math
  Agents. Further matches included the [Lopez](https://github.com/Alex-lop/erdos-195-197-paper),
  [Park](https://github.com/parksumin1017/erdos197-notes) and
  [Li](https://github.com/crabsatellite/erdos-197-residue-deficits)
  partial results. The Omega [September obstruction](https://github.com/the-omega-institute/trureturing/commit/309fbac62512c294df04fae6d7e7169b30900165)
  and [October displacement theorem](https://github.com/the-omega-institute/trureturing/commit/af5b9eff65691a0f02d29103dcdacc2551a29db4)
  concern restricted orders. Neither gives the unrestricted two-list result. The [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/197.lean)
  is a statement. The Open Math Agents hits included subgoals of a
  reduction to finite orders with rank bounds. A proof of that
  reduction or an individual subgoal does not supply the required
  bounds.
* Other bounded checks included mathdiscoveries.org, the graph-theory
  AI catalogues, open-problems-catalog, count-ex-machina, aixiv.online,
  search-engine queries for social announcements and Wikipedia, and
  direct probes of the Ulam and daily problem reports. Direct
  Wikipedia access returned 403, the two report URLs returned 404,
  and some ancillary sites were unavailable. No negative inference
  was drawn from failed requests.

## Author audit of the transitions

The proof uses the strict rule for support points first, obtaining
the adjacent tie rule by translations **before** restricting steps to
fixed slices. The density and reflection arguments always transfer
these rules by integration over starting points. They never assert
the absence of an exceptional integer in the original list from
almost-everywhere information alone.

The anchor comparison needs only marginals of a joint limit. In
particular the diagonal comparison for equal scores uses two
independent residues followed by proximity of their probability
profiles. The second limit uses a different comparison, where both
marks are already deterministic and a large anchor may occur anywhere
in rank. There the two opposite comparisons use different input
offsets inside one interval. They share the same score by constancy
in the offset.

### Points where a weaker transfer would fail

1. A null set of bad progressions in the full product need not be
   null on a prescribed slice. For the strict rule we first use
   separated open score intervals and continuity in the step. For
   adjacent ties we fix the step first and perturb in the full
   product. This also justifies step zero, where taking two distinct
   adjacent values and repeating the second is enough to exclude
   residual randomness. The real atomicity argument uses a new
   continuous-input limit. The crossing proof there only needs the
   newly uniform score marginal, so its use is independent of real
   atomicity in the first model.
2. In [packing](PACKING.md), a gap need not initially have an
   incident run on both sides. The upper bound counts at most one
   exterior contribution from either side. Saturation requires both.
   The alternatives where the hull reaches an endpoint of the
   surrounding interval are included in the boundary count. For the
   completed hull, the left branch forces $`2a=b`$ and the right
   branch forces $`2b-1=a`$. These leave just the middle third.
3. Labels on a line may all have zero unconditional probability.
   Countability is used on typical lines, followed by Fubini.
   For the varying arcs we first use one common interior interval in
   a fixed short bin. This gives countably many scores in the real
   variable **for almost every fixed index**. It does not assert a
   countable global score range. The subsequent propagation uses
   steps in one of countably many fixed flows. A line with a slope
   chosen separately on each residue is never substituted into an
   almost-everywhere assertion about arbitrary lines.
4. The dyadic-chain choice uses both kinds of obstruction in
   [selection](SELECTION.md). On a single repeated edge, one needs
   the phase inequality before integrating since the averaged
   probabilities can both be half. On a longer path, one needs
   both colours near zero, which follows only after using two
   differently coloured repeated edges. The earlier geometric
   [rigidity proof](background/DOUBLING-RIGIDITY.md) allows empty
   children. Its supermartingale calculation uses lengths **before**
   enlargement. At any fixed depth it passes to descendants only
   when the conditional probability stays bounded below. This
   accounts for the possibly vanishing left child.
5. In the residue-order argument the row estimate can be seen
   directly on a central third of a longer row by the same odd
   comparison used in the last anchor argument. In the balanced
   case the uniform exceptional-point test uses compactness of
   limiting scores. The rescaled finite scores can extend slightly
   beyond that interval, but their distance from it tends uniformly
   to zero. The transfer to many shifts charges errors at the start
   of the row only.
6. The scale in [the reduction](REDUCTION.md) is chosen **after**
   the modulus and finite list of early entries. This ensures the
   prefix bound relative to the new period even when no bound on
   ranks is available. In the last proof the two early red entries
   are used with consecutive middle integers to make both reflected
   distances odd and the reflected values opposite in parity.
   The intermediate blue entry is subject only to the order
   prohibition, with no assumption of an early rank.
7. In [the last comparison](BLOCKS.md), an almost-sure inequality
   for independent residues is first converted to an inequality
   of essential bounds. The equality sets at a common boundary
   are disjoint by the strict comparison at identical residues.
   The actual coupled residue $`2z-\alpha`$ has density at most
   two, which is the reason for the lower probability $`1/3`$
   in (8). The two reflections need no joint sampling assumption.
   Each conclusion holds for almost all of the same pairs of
   indices and residues. Their intersection has positive measure
   after restriction to a sufficiently deep but fixed branch.

## Supplementary checks

Run `python3 check_phase.py` from this directory with assertions
enabled. The local run gave the following exact counts.

| Test | Inputs | Outcome |
| --- | ---: | --- |
| Nonempty equal-cell occupation masks through 16 cells | 131054 | All five equality masks are the middle third |
| Four-valued cyclic scores of lengths 2, 4, 6, 8 | 69904 | 176 obey both rules and all nonconstant ones separate parities |
| Paths of two to five lists of eligible labels | 37440 | 60 minimal obstructions, all of the forced alternating form |
| Reflected offset ranges on rational grids | 10336 | Exact agreement with the strict shift inequalities |
| Extremal disjoint threshold sets at even moduli through 12 | 61896 | Paired equality probability at most two thirds |
| Progression-avoiding orders on 13 positions | 12840 | All odd ladder comparisons hold |

These checks do not verify the infinite argument. The supplementary
script can be omitted without changing the theorem or its proof.
