# Source check and mathematical audit

## What the question asks

[Erdős #805](https://www.erdosproblems.com/805) attributes the local
Ramsey problem to Erdős and Hajnal and cites Erdős (1991), *Problems
and results in combinatorial analysis and combinatorial number theory*,
pp. 397–406. We use the explicit base-two convention of
[Alon, Bucić and Sudakov, arXiv:2004.04718, pp. 2 and 10](https://arxiv.org/pdf/2004.04718#page=10)
([published version](https://doi.org/10.1090/proc/15323)).
The target in their concluding remarks is growth faster than every
fixed power of the logarithm. The power-100 question appears in
[Alon and Sudakov, arXiv:0706.4099, p. 7](https://arxiv.org/pdf/0706.4099#page=7).
The [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/805.lean)
uses natural logarithms in its separate cubic question. No priority is
claimed here for a cubic result in any convention.

## Baselines and prior work

[Balogh, Bucić, Luo and Methuku, *Improved bounds for locally Ramsey graphs*](https://github.com/methuku-git-hub/locally-ramsey-lean)
is represented here by Methuku's public formalization of the
23 November 2026 version, registered as
[Palomar 2026-11-26-000030](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-26-000030&version=1).
Their [Theorem 1 statements](https://github.com/methuku-git-hub/locally-ramsey-lean/blob/c0e129b37ab3fc891b2fb7b7dda9583b2b2530b9/Challenge.lean)
give the lower bound $`(\log_2 n)^{7/2}/(\log_2\log_2 n)^{24}`$
and upper coefficient $`9/2`$. The same repository's
[global bound](https://github.com/methuku-git-hub/locally-ramsey-lean/blob/ef19309407dd1274c720831563a18c5c193fadc2/LocallyRamsey/Upper/GlobalBound.lean)
uses local coefficient above 12 and global order at most
$`33(\log_2 n)^2`$. This comparison uses the public statements and
construction files. We have not replayed their formalization or seen
a separate complete manuscript. Our proof includes all ingredients it
needs. We credit their tree, coupled branch reversals, recursion by
stopping branches and use of final noise.

The four-way merging estimate uses short lists and a four-clique
lower-tail bound. The two-way step chooses one clique at a time from
a packing and retains a set of possible vertices on the other side.
This permits noise of order $`L^2/T`$ at a threshold with binary
logarithm of order $`L^2`$. The matching lower order comes from
[Alon–Sudakov, Theorem 2.2](https://doi.org/10.1002/jgt.20264)
and the elementary Ramsey bound.

## Bounded search on 11 December 2026

Searches used the two arXiv numbers, the authors, the two paper titles,
local and locally Ramsey graphs, global clique and independence bounds,
the fixed-power formulation and Erdős 805. This is a bounded priority
check. Missing records remain possible.

- The [problem discussion](https://www.erdosproblems.com/forum/thread/805),
  author pages, arXiv, Semantic Scholar citing records for both journal
  articles, Crossref and DataCite were checked. OpenAlex lookup returned
  paper records but throttled citation searches. The Semantic Scholar
  records on covering vertices by homogeneous sets and induced
  subgraphs in clique-free graphs concern different objectives.
- [aiXiv](https://aixiv.online/problems/erdos-805) and the DataCite
  records [on block obstructions](https://doi.org/10.5281/zenodo.24701870)
  and [on lexicographic powers](https://doi.org/10.5281/zenodo.24766904)
  treat restricted graph families. None of those restrictions gives
  the universal fixed-power lower bound or the estimates here.
- I checked Hexagon, Palomar, Justin Sun Prize records, Erdős Problems
  pages and proof claims, OpenAI's manuscript index, the Omega tracker,
  its problem list and research pages, and the Principia Math solution
  sources. The Ulam and problem-a-day direct report requests did not
  furnish a manuscript. I also checked the Mathlib file index,
  formal-conjectures and related PRs, personal repositories, Lee
  Marshall's releases and results, the open-math-agents reductions,
  MathDiscoveries, graph-theory-AI indexes and the matching
  [extracted record](https://github.com/graph-theory-AI/graph-conjectures/blob/main/data/arxiv_extracted/2004.04718.json),
  open-problems-catalog, count-ex-machina, Valency deposits,
  Wikipedia's list and indexed social posts. Large GitHub tree indexes
  can be truncated. Some search requests were throttled and indexed
  posts do not cover every announcement.
- I checked both repository catalogues, history, open discussions,
  and open and closed issue and PR searches. Repository issue 805
  concerns coding theory. The local Ramsey problem is distinct from
  the countable edge-Ramsey problem in issue 1085. The campaign
  [issue 1370](https://github.com/1337isnot1337/solved-conjectures/issues/1370)
  records the precise scope.

## Checks and limits

Self-review covered the following potential gaps.

1. Branch-pair independence is conditional on earlier depths. Only
   pairs of distinct branches use independent sets of later coins.
   The estimates inside one pair use union bounds.
2. An edge hitting estimate needs a matching. The sampling is applied
   to fixed matchings after the graph is known. The graph event is
   uniform over **all** short lists. A maximal matching deletes at most
   twice its cardinality in vertices.
3. The large-noise argument first quantifies over all disjoint
   candidates outside a common set. Conditioning on a packing chosen
   using final colours would invalidate an ordinary binomial estimate.
4. The rounded recursion uses fewer than $q$ heavy branches at each
   depth. Stopping branches need different parents counted with
   multiplicity at most two. The order-one case is counted at the
   leaves.
5. [The exact arithmetic replay](check.py) enumerates overlaps of
   pairs of four-sets, checks the affine exponent requirements and
   integrates the cost, then tests integer rounding and halving.
   The asymptotic estimates are proved in the text.

This is an unrefereed written argument. No independent review or Lean
verification of this work has taken place.
