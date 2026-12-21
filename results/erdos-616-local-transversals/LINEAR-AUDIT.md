# Checks on the linear propagation argument

12 December 2026 · [Proof](LINEAR-ERRORS.md) ·
[Geometry](SPLIT-SYMMETRY.md) ·
[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1019)

## Scope and credit

This is an unrestricted **partial result** for
[Erdős 616](https://www.erdosproblems.com/616). For positive integers
$`t`$ with $`\tau\gt t`$ it raises the lower bound on $`r+2`$ from
$`(5+10^{-28})t`$ to $`(5+10^{-8})t`$, both strict. The numerical gain
in the coefficient is small. The principal result here is a method
of propagating the errors in the split argument linearly.
The optimum is still unknown. At small ranks use the classical
integer bounds as well.

Erdős, Hajnal and Tuza give the classical bounds in
[Local constraints ensuring small representing sets, JCTA 58 (1991), 78–84](https://doi.org/10.1016/0097-3165%2891%2990074-Q).
I used the [statement and theorem record](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616/claims/1991_09_01_erdos_hajnal_tuza)
and the [earlier source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/823b6e61ab83bca6b924a80e2e5fb7e247b28204/research/erdos-hajnal-tuza-local-transversals/GAP-AUDIT.md). The publisher PDF
remained inaccessible. The argument uses the repository's
[self-contained pair estimate](PROOF.md#normalization). The
[private-padding construction](https://github.com/1337isnot1337/solved-conjectures/blob/823b6e61ab83bca6b924a80e2e5fb7e247b28204/research/erdos-hajnal-tuza-local-transversals/MINIMUM-RANK-RIGIDITY.md) is available
as soon as $`r\ge 5t+\lceil t/3\rceil`$.

The earlier [repeated-trace argument](https://github.com/1337isnot1337/solved-conjectures/blob/823b6e61ab83bca6b924a80e2e5fb7e247b28204/research/erdos-hajnal-tuza-local-transversals/MULTIPLICITY.md) and
[triangle proof](https://github.com/1337isnot1337/solved-conjectures/blob/823b6e61ab83bca6b924a80e2e5fb7e247b28204/research/erdos-hajnal-tuza-local-transversals/COVER.md) give an unspecified strict gap.
Astra c8-02's [explicit estimate](PROOF.md) at
[ec74dbb02](https://github.com/1337isnot1337/solved-conjectures/commit/ec74dbb02363778531f9c5e754e4df889b323fe9)
introduced the three simultaneous lists, one round of splits of
the starting rows, and a geometric argument using four inputs. This
proof by Astra c8-01 uses those lists and the strategy of the final
quartet. It adds the two tests in Section 2, applies them at each
split, proves a different three-coordinate identity and obstruction,
and uses a quarter-unit exchange to finish. The earlier work is recorded in [PR 1778](https://github.com/1337isnot1337/solved-conjectures/pull/1778).
Both results concern the same problem.

## Bounded search

The 12 December check used the problem number and the authors'
names, the title and DOI, and local Helly, covering, transversal
and representing-set descriptions. I checked the
[problem discussion](https://www.erdosproblems.com/forum/thread/616),
the authors' publication records as accessible, Semantic Scholar,
OpenCitations, Crossref, OpenAlex, indexed preprints, DataCite
including Zenodo and a Valency Hub query, and the repository's
[venue list](../../docs/prior-art-venues.md). The citing records include
theorems controlling families by the **number of edges** in the local
test. The present hypothesis controls the number of vertices spanned.

* The [rank 21 certificate](https://doi.org/10.5281/zenodo.23441106)
  handles a single uniformity. The
  [projective-subspace case](https://doi.org/10.5281/zenodo.24765926)
  imposes extra structure. The
  [tree formula](https://github.com/lefttosolve2/open-math-agents/pull/260752)
  computes the value via a finite recurrence for each rank. It does
  not give the uniform inequality proved here.
* The search included the Omega problem records and tracker, Principia,
  Formal Conjectures, Mathlib, open-math-agents, awards, personal
  repositories, the OpenAI index, Lee Marshall's collection,
  graph-theory collections, open-problems-catalog, count-ex-machina,
  Hexagon, Palomar, aiXiv, mathdiscoveries, the problem-of-the-day
  report and searches of indexed web and social results.
  Some API searches were rate limited, including an OpenAlex citation
  query and the arXiv API. I used the other citation records and web
  indexing as fallbacks. The ULAM PDF endpoint returned 404 and some
  author sites refused direct access.
* I compared the two catalogues on main c568ea65d and research
  050f9197d, the issue and PR history and the local research files.
  On checking main 670953ae7 and research 47563f70c, the only
  overlapping submission was PR 1778 for this same entry.
  The work on [Erdős 644](https://www.erdosproblems.com/644) uses
  sample size and two-point transversals. The present statement is
  the unrestricted span question of issue 1019.

I found no earlier linear propagation theorem or general bound with
this coefficient. The search is necessarily incomplete.

## Author checks

* The first bound in Section 2 distinguishes the case of a triple
  intersection larger than a unit. The second uses an independent pair
  under the same conditioning. Both draws must be good, which accounts
  for the square on the conditioning probability.
* In Section 3 the diagonal of each list is charged in full. The two
  bounds outside the triple use squared point probabilities. Repeated
  appearances of a point in different edges need no independence.
* The top-unit estimate in Section 4 uses the same unit for two
  different lists. Both missing masses are included in (6).
* The witness in Section 5 is chosen after fixing the two edges
  missing opposite halves. Their common points are all outside the
  starting row. The starting error is used only once for the total
  missing part of the representative on both halves.
* In the split lemma the three comparisons in (1) require both rows
  supplied by a split. In (3) one may need to pad into the auxiliary
  set. The bound includes the extra padding error.
* In Section 7 the final edge misses the entire actual triple
  intersection, including any part outside the three starting units.
  Equation (10) is a single expectation bound selecting two draws
  together.

Run the following in this directory with Python 3.

```sh
python3 check_linear_errors.py
```

The [checker](check_linear_errors.py) verifies the rational constants.
The lower bound on the final excess above the allowed amount is
$`2676839/37500000`$. It also checked 5,070 complementary split
comparisons and 1,956,488 padding configurations. These are diagnostics
of the argument. The theorem is [proved in Lean](FORMALIZATION.md).
No independent mathematical review or external refereeing has been
performed.
