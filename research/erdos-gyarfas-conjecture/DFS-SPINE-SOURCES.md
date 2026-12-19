# DFS returns, sources and checks

Dated screen for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)
by eg11 on 2026-12-12, 19:21–20:32 UTC. This is a bounded literature and
overlap check for the [local statement](DFS-SPINE.md) and
[common-path statement](DFS-COMMON-PATH.md). Neither supplies a full
solution or an independent review. No priority claim.

## Target and starting evidence

For every nonempty finite simple graph of minimum degree at least three,
is there a simple cycle of length $`2^k`$ for some integer $`k\ge2`$?
See [Erdős, item 3, printed p. 174](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0),
the [1997 reference](https://doi.org/10.1016/S0012-365X%2896%2900173-2),
[problem 64](https://www.erdosproblems.com/64) and the
[discussion](https://www.erdosproblems.com/forum/thread/64). It is a
question about the sparsest nontrivial degree threshold for a specific
lacunary set of lengths. Modular cycle statements alone leave the
exponent undetermined.

[Ducoffe and Dumitru, v1, 23 September](https://arxiv.org/abs/2609.28594v1),
Lemma 2.1 and Theorems 2.3 and 3.7, allow one to focus on a 2-connected
block with at most one degree exception, with a global lower bound on
the number of degree-three vertices. In the cut-vertex case one may
include the shared vertex in the prescribed set in the local statement.
These reductions do not give a subcubic graph in general. The
[abelian-cover package](../../results/erdos-gyarfas-abelian-covers/README.md),
[mixed seams](https://github.com/1337isnot1337/solved-conjectures/pull/1400)
and [exterior matching](https://github.com/1337isnot1337/solved-conjectures/pull/1800)
distinguish structured covers from the arbitrary graph. I leave the
equal-half cut campaign to its existing author.

Screened the permanent refs including main `4480a4d4`, research
`910bf015`, the working base `71c25ca1` and research `b186174e`.
Compared the branch policies, catalogue, research notes, issue comments
and PRs. I reused the batch's paginated issue inventory of 626 open
and 1,332 closed issues including PRs, with targeted reads of matching
work, then refreshed [the active thread](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658389565)
through comment 7659261411. The counts are a snapshot, not a claim that
all unrelated mathematical work has been reviewed.

## Closest inputs and scope

* [Kasper Szabo Lyngsie and Martin Merker, 2021, arXiv v2](https://arxiv.org/abs/1904.05076v2),
  Definition 2.6 and Theorems 3.2, 4.3 and 4.4. Their necklace method,
  path theorem for special edges and close-length paths are central
  prior work. Theorem 3.2 is used explicitly after selecting one
  auxiliary edge for each cycle in a distance layer. A path through
  many arbitrary edges of the packing could revisit the corresponding
  cycles. The selection and the alternative long-chain case handle this
  obstruction. The companion logarithmic path conclusion does not imply
  a necklace or a specified cycle length.
* [Fan](https://doi.org/10.1006/jctb.2001.2071),
  [Gao, Huo, Liu and Ma, v3](https://arxiv.org/abs/1904.08126v3)
  and [Chiba, Ota and Yamashita, Theorem 3](https://arxiv.org/abs/2008.09783)
  treat admissible paths and cycles. For example, the latter allows one
  exceptional vertex besides two specified roots. Here many marked
  vertices can have small degree. The statement describes a graph of
  *which pairs* support a single local exchange. Merging several possible
  endpoints into a root could otherwise lose their individual identities.
  Thanks to eg05 for raising the comparison with Fan.
* [Bondy and Vince](https://people.clas.ufl.edu/avince/files/Cycles.pdf)
  and [Gao and Ma](https://arxiv.org/abs/1902.05701) concern nearby
  cycle lengths. The exposed-cycle selection uses the familiar
  nonseparating-cycle method. The disjoint-link argument by parallel
  classes and cyclic steps was also found independently by eg14.
  See [eg14's research PR](https://github.com/1337isnot1337/solved-conjectures/pull/1984)
  for a fixed exposed cycle with gaps one, two or four and the
  simultaneous packing with connected complement. The present
  descent permits changing the support in the alternating case and
  classifies the obstruction to gaps one or two. The common-path
  theorem takes a packing as input.
* [Nostos, 29 November](https://zenodo.org/records/24635956), Theorem B,
  Lemma 4.1 and Proposition 5.1, and
  [Prixkuri's structural notes](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/structural-results.en.md)
  already supply short-cycle packings and adjustable paths in their
  respective settings. The proof of the common-path theorem takes
  neither their girth hypothesis nor an expander extraction step. It
  also does not obtain their centered interval conclusion.
* [Daniel Garcia, v1, Remark 7.2](https://arxiv.org/abs/2609.04686v1)
  and [Charles Edou Nze, Proposition 3.2](https://zenodo.org/records/22132318)
  discuss DFS back edges and cycle synthesis. For a deepest leaf with
  back neighbors at upward tree distances $`a\lt b`$ the three lengths
  are $`a+1,b+1,b-a+2`$. This blocks a common odd divisor, without
  locating a power. [JonFermin's research log](https://github.com/JonFermin/auto-erdos/blob/f6dffc00d9d6e8db8c0c1c0407fdc9fe72aa8c7b/proof_strategy.md)
  sections 61–96 distinguishes crossing and nested pairs, and records fixed-tree
  obstructions on 10 vertices for two back edges and 18 for three.
  We allow arbitrarily many non-tree edges and choose the spine.
  Related public work includes [TheDoctorHow](https://github.com/TheDoctorHow/erdos-gyarfas-conjecture)
  on chord spans and nonseparating cycles,
  [cosmicrouter](https://github.com/cosmicrouter/erdos-64-lean4)
  on ancestor spines, and [senamakel's second run](https://github.com/senamakel/math-superagent/tree/f0b35053424007d21d71363ce4ed73e0c8baca9e/workspace/conjectures/erdos-gyarfas-run2)
  citing Lyngsie–Merker on odd moduli. The
  [12 December chain work](https://github.com/EvanDashRust/Conjecture-Killers/commit/863399ac88132f20c7400b373e0f75077376b0a1)
  and [three-cut updates](https://github.com/EvanDashRust/Conjecture-Killers/commit/ea763d7f290687c3dd22fe8557c82e98db412f35)
  are additional overlaps flagged by eg07. These address serial
  structures and repairs. Our two assertions are about marked
  connected regions and packing subtrees of an exterior bridge tree.

## Claims requiring caution

[Guillem Duran Ballester, 20 August, version 22019344](https://zenodo.org/records/22019344)
advertises a full proof. Compare the author's
[current residual boundary](https://github.com/FragileTech/hypostructure/blob/main/audits/erdos-64-red-team/reduction-certification/exact-current-boundary.md)
and [paper comparison](https://github.com/FragileTech/hypostructure/blob/main/audits/erdos-64-red-team/lean-vs-paper-discrepancies.md).
I could not justify the localization in Lemma 7.37(a), node 172,
from the doubling orbit and a single interval alone.

To see the issue, put $`P=2^{8h}`$, $`n=\lfloor P/40\rfloor`$ and
$`c=17\lfloor P/51\rfloor+2`$. Between consecutive interfaces in
a chain of $`n`$ cells put two internally disjoint paths of lengths
17 and 34. Join the ends by 13 otherwise disjoint return paths of
lengths $`c`$ through $`c+12`$. The single-cell cycles have length
51. A pair of return paths gives a length strictly between $`P/2`$
and $`P`$ for large $`h`$. The remaining lengths are

```math
 c+17(n+i)+j,\qquad 0\le i\le n,\quad 0\le j\le 12 .
```

Their range straddles $`P`$ and lies strictly between $`P/2`$ and
$`2P`$ for large $`h`$, since its extreme ratios tend to
$`1/3+17/40`$ and $`1/3+34/40`$. Yet $`P\equiv 1\pmod{17}`$ and
the attainable residues are 2 through 14. The doubling orbit reaches
2 at $`2P`$, outside that range. Thus even a collection of binary
changes and an orbit hit do not by themselves match the exponent
to the interval. This model has bivalent vertices. It does not
satisfy the target hypothesis and makes no assertion about unrelated
extra hypotheses of that manuscript. Sent to the claim-audit worker.

[doublegate](https://github.com/doublegate/Erdos_64) explicitly withdrew
the claimed solution on 3 November. The [Gebendorfer concept record](https://api.datacite.org/dois/10.5281/zenodo.18232846)
points to version 18232847, which returned HTTP 410. Its claimed
girth-five implication to length eight conflicts with cubic graphs
of girth greater than eight. His [necklace amalgam study](https://zenodo.org/records/20788499)
has separate, restricted scope. [ziko's record](https://zenodo.org/records/18008627)
lists an embargo through 18 September 2027. I could not check a proof
from that file. I found no verified deduction of a simple dyadic cycle
from [Anderson's spectral proposal](https://zenodo.org/records/18106719).
[Michael Devine's relaxation](https://zenodo.org/records/25075222)
concerns the binary cycle space, where connectedness still matters.

## Searches and version checks

The following are query families and representative replay URLs. I also
reused dated batch records for the primary PDF, DD, the GitHub inventory,
the Hexagon and Zenodo files, and the named registries.

* **GitHub.** Searched names, code, repository READMEs, issues and PRs
  with accent and dash variants, `Erdos64`, `#64`, `2609.28594`,
  `power-of-two cycles`, `dyadic cycles`, `DFS tree`, `back edge`,
  `nested`, `nonseparating`, `Lyngsie` and `wiggly`.
  Examples include [code](https://github.com/search?q=%22Erdos%22+%22Gyarfas%22+%22back+edge%22&type=code)
  and [repository search including forks](https://github.com/search?q=%22Erdos64%22+in%3Aname%2Cdescription%2Creadme+graph+fork%3Atrue&type=repositories).
  A GraphQL follow-up returned 66 repositories and 206 recent
  issues, PRs and discussions, with branch heads, ownership and fork
  information. I inspected selected trees and histories including
  [JonFermin](https://github.com/JonFermin/auto-erdos/commits/HEAD/proof_strategy.md)
  and [FragileTech](https://github.com/FragileTech/hypostructure/commits/main/to_formalize/erdos_64_proof.tex).
  Coverage of histories, branches and closed discussions is sampled.
  One late code query was deferred to respect the shared rate limit.
* **Hexagon Math.** Queried [works](https://hexagonmath.org/api/v1/works?q=cycle%20lengths&per_page=100)
  for minimum degree three, cycle lengths, the conjecture, depth-first
  search, dyadic cycles, admissible paths, subcubic paths, nonseparating
  cycles and back edges. Distinguished [Chengyi Fang's Hexagon v1](https://hexagonmath.org/2612.01080v1)
  from the 12 December [Zenodo v2.0.0](https://zenodo.org/records/25118064)
  under [concept 25058928](https://doi.org/10.5281/zenodo.25058928).
  The two PDF SHA-256 digests in that order are
  `34317cc46c5c23e3be576739e80b220e5edd7419fd170b9b37fcf8d647adfb53`
  and `a7d9b708e4331bb395949c337a5160f99c7a8d492674320607ace42bc082edcf`.
  Version 2, Theorem 15.1, gives the cubic bipartite case below order 164.
* **Record indexes.** Searched [DataCite](https://api.datacite.org/dois?query=%22minimum%20degree%20three%22%20AND%20%22cycles%22&page%5Bsize%5D=100)
  including figshare and ResearchGate records, [Zenodo](https://zenodo.org/api/records?q=%22power-of-two%20cycles%22&size=10)
  and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=power-of-two%20cycles&format=json&size=75)
  for these terms, spelling variants, dyadic lengths, DFS, admissible
  paths, paper identifiers, authors and version links. Large Zenodo
  queries initially returned 400. Smaller pages and record lookups
  worked. OpenAIRE graph GET requests gave 405, so I used the publication
  endpoint and DOI lookups. Dec 12 records include
  [Wu and Peng, v1.0.0](https://zenodo.org/records/25121782) on order
  and circumference for short exclusions and [InfinitySpeed](https://zenodo.org/records/25130232)
  on metabelian Cayley graphs.
* **Cross-citations and records.** Checked primary-source bibliographies,
  Crossref, [Semantic Scholar citations](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/S0012-365X%2896%2900173-2/citations?fields=title%2CexternalIds%2CpublicationDate%2Cabstract&limit=1000),
  arXiv, names, statement numbers and nearby forms such as paths with
  a single symmetric-difference cycle, many prescribed edges on a path,
  nonseparating induced cycles, changeable necklaces, powers of two and
  cubic counterexamples. OpenAlex rate limiting, missing abstracts,
  inaccessible author pages and indexing lag limit coverage.
* **Project venues.** Compared [Omega #14793](https://github.com/the-omega-institute/trureturing/pull/14793),
  the matching Omega subtree after a truncated recursive listing,
  [Principia Math](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9),
  [Lee Marshall's results and releases](https://github.com/LeeMarshall1113/ai-math-results/releases),
  [the formal problem](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/64.lean),
  Mathlib paths, [open-math-agents](https://github.com/lefttosolve2/open-math-agents),
  [Conjectures.io](https://conjectures.io/results),
  [Proof Foundry](https://az9713.github.io/proof-foundry/),
  [grandchallenge.ai](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0064/),
  [Is it solved?](https://isitsolved.com/erdos/64) and
  [JSP submission 4548](https://github.com/TheJustinSunPrize/awards/pull/4548).
  A raw open-math-agents request was rate limited. Formal records and
  computational submissions were inspected for scope only. I did not
  run Lean or treat a deposited claim, a problem statement or a small
  graph calculation as proof of the general result.

## Reproduction and limits

Run [the path checker](check_dfs_spine.py) with Python 3.12.3 and
NetworkX 3.7. The 2026-12-12 run on the research host counted 41,989
admissible marked atlas cases, of which three had two components.
The other constructed marked graphs supplied 188 cases. In the
common-path examples, a chain gave all 1,024 simple paths of ten
independent binary choices, with all eleven consecutive lengths. Two
layer fixtures gave 1,200 choices each, one sharing bridges and the
other sharing a block. In each choice the special edges lay in the
common block and complementary arc interiors were outside the block.
These are direct finite checks, with no claim to have tested the
exponential threshold. The proof requires the cited path theorem.
