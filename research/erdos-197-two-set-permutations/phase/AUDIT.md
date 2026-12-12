# Source, scope and finite checks

Research record for [issue 926](https://github.com/1337isnot1337/solved-conjectures/issues/926),
12 December 2026. The proposed argument is written mathematics.
No independent review or Lean verification is claimed.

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
  [Anchor recurrence](../ANCHOR-RECURRENCE.md) supplies the open
  return argument. [Fourier extraction](../FOURIER-LIMIT.md) and
  [real atomicity](../BOUNDED-LAG.md#3-why-real-scores-must-have-atoms)
  arose in the bounded-lag result. The [interval descent](../INTERVAL-DESCENT.md)
  and [doubling rigidity](../DOUBLING-RIGIDITY.md) handle countably
  many real labels. The [oscillation analysis](../oscillation/README.md)
  supplies the residue order mechanism and its two density contradictions.
  In particular these are contributions from the prior research commits
  `4307f742a`, `d523027a1`, `596696769`, `7f14e4b24` and `59f510494`.
  The present step aims to remove the remaining restrictions on
  oscillation and on the colour supports.
* The binary order proof uses [Sharma, Corollary 2.7.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r63/pdf#page=12),
  the parity bound on the first half less six entries. The odd
  ladder argument uses [Peng, Lemma 4.1](https://hexagonmath.org/pdf/2612.00104v1).
  The comparison used at the final anchor is proved explicitly in
  [the last step](BLOCKS.md#4-a-single-blue-anchor-between-the-scales).

## Bounded search for earlier resolutions

Searches on 12 December 2026 used the four original authors, Erdős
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
  and proves bounds for missing integers. The exceptional set is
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
  Agents. The Omega all-residues gadget concerns the restricted order
  problem. The [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/197.lean)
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

## Proof checks to distinguish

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
