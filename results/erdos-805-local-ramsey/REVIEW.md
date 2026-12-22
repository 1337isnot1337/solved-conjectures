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

### Additional search before promoting the fixed-power proof

I repeated the eligibility search on 11 December under the two paper identifiers and the phrases locally Ramsey, fixed power, superpolynomial, entropy, homogeneous subsets and Erdős 805. I rechecked the preprints, the formal statements, BBLM's repository and Palomar entry, the literature and issue indexes, the relevant registered partial results and the citation records available from Semantic Scholar by DOI. The mathematical questions are on page 10 of the 2020 preprint and page 7 of the 2007 preprint. The formal-conjectures variants named after these authors state their earlier bounds. The corresponding open-math-agents entries and the cubic case do not assert this fixed-power conclusion. The earlier repository screening note listed the older bounds. The other matching branches and open issue belong to [this campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1370).

DataCite also returned records on [near-homogeneous blocks](https://doi.org/10.5281/zenodo.24738186), [mean inter-block impurity](https://doi.org/10.5281/zenodo.24738175) and [powers of odd cycles](https://doi.org/10.5281/zenodo.24738116). These impose structural hypotheses. OpenAlex citation searches and some Semantic Scholar requests by arXiv number were throttled. Some author and problem report URLs returned errors. I found no prior resolution of the fixed-power assertion in the material checked.

## The lower bound and its scope

The [lower bound](LOWER.md) proves the fixed-power assertion for every fixed exponent and all sufficiently large orders. It also applies to the natural-logarithm target in Alon and Sudakov, since the proof only needs the target to be proportional to the logarithm of the number of vertices. Taking a set of the exact requested size inside a larger set missing one kind of clique preserves the omission. The exact rate of growth between the two bounds remains open. No priority is claimed for the separate cubic problem.

### Self-review of the minimax step

Each test uses **two** probability densities, so each side of a pair can be changed separately. A finite mixture of signals still has the prescribed means. In the separation argument the net is taken only after fixing the finite spaces and the density bound. No uniform bound on the number of net points is needed. The separating functional gives one bad law per color under the assumption of failure.

The trimming ensures pointwise mean at most one. Merely dividing every trimmed function by its own integral could change this mean. The common residual density instead fills exactly the missing mass of each individual function and the missing pointwise means simultaneously. Mixing with weight seven eighths keeps the density bound even for an arbitrarily small mean loss. In the final product estimate the two adverse tests are independent. The left and right overlaps of those tests need not be independent. The inequality used there follows by truncating each overlap at one and adding the two deficits.

### Self-review of the information bound

I checked the data given to each conditional law separately.

- The underlying experiment chooses the next signal and its assigned color using previous signals only. Revealing a vertex earlier is legitimate precisely when all of its incident pairs have been processed. Conditional on past signals, the already revealed vertices are then independent of all future signals.
- After conditioning on a bad event, the reverse channel of the original model is still the reference law in the divergence. The conditioned distribution of a signal can differ from its prescribed law. Its divergence is counted at most twice in the potential calculation. Including this cost is essential.
- A conditioned vertex density need not satisfy the cap in Lemma 1. Lemma 2 truncates using relative entropy. The integrated error uses the pointwise mean of the signal, so it has no factor of the cap. The mean of the marginal divergence at each history is bounded by the cost of the entire event. Summing the truncation error over at most half the square of the branching number is harmless with the chosen cap.
- The mutual information of the two endpoints is conditional on the history **after** their signal. In a row, the second endpoint never appears in a later pair. This lets the remaining information gains of that marginal in that row pay for the pair. Even if many pairs carry the same correlation, their charges use disjoint terms of the chain rule.
- In a proper subset of the children, signals with only one active endpoint still contribute its full change to the potential. Signals with no active endpoints can still convey information. No cost is omitted by summing over all reveals.

### Self-review of the tree argument

The global pair colors in the given graph and the adaptive assignments on the child pairs are different objects. The transversal bound conditions on an event involving both and is uniform in the incoming measures. For a fixed choice of descendant leaves the law reduces to one draw per relevant child by averaging all lower levels. We take a union bound over all these choices before picking the subtree. The atom estimate excludes duplicates independently of the pruning argument.

At a type B node the independent child set has at least the required order by the average-degree estimate. In the induction the two maximum heights need not be attained by the same subtree. They are compared separately and only one is used at the root. Both resulting maximum clique orders of the forbidden color are bounded by the square root of the target. The floors and ceilings do not affect the displayed leading constants because both depths diverge.

### Finite checks and review status

The [script](check.py) tests trimming and filling with 2,025 pairs of probability vectors on a nonuniform space. It builds the full joint table of six adaptive binary signals and four binary vertices with rational masses. It conditions on a joint event involving both the signals and the vertices, tests all four children and two proper subsets, and computes divergences from projected tables. It verifies the chain rule and both information budgets numerically to tolerance $`10^{-9}`$. This checks the accounting on a finite model. The binary signals in that test use only the mean constraints of the accounting argument. They are not asserted to attain the minimax guarantee. Lemmas 1–3 and the asymptotic tree argument are proved in the text.

The authorship is Cinna Davis with OpenAI Codex. The [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies. This is a self-review, with no independent review or peer review. Lean [verifies](README.md#verification) the upper bounds. It also verifies the statement of the lower bound, through the external proof credited there. The written argument for the lower bound is not formalized.

## Checks of the upper bound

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

No independent review or Lean
verification of this work has taken place.
