# Source and overlap screen, 12 December 2026 UTC

This is a bounded screen for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)
and the [distance arguments](README.md). The search target is a **simple**
cycle of length 4, 8, 16, 32, … in a nonempty finite simple graph of
minimum degree at least three. Diameter five places no bound on the
maximum degree. A solution of the general problem would also settle this
case. A claim about walks, exact degree three or fixed order alone would
not. I found no checked general resolution in this screen.

## Earlier statement and correction

**29 November 2026.** [Prixkuri's English summary, line 102](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md#L102)
and [Chinese summary, line 102](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.zh.md#L102)
already state the exact diameter-four conclusion, attributing it to
finite-state or neighbourhood analysis. The branch creation at
`8d41cb4ca7a4570541980f94cfcc91fdd58533c6` appears in the
[activity record](https://api.github.com/repos/Prixkuri/Erdos-64/activity)
as event 52320639282 at 06:29:29 UTC. I missed this sentence in my first
screen. eg08 flagged it, I rechecked both versions, and
[corrected the issue](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7659270009).
I have not found the detailed diameter-four proof in that tree.
The already completed proof tree here supplies a reproducible check of
a previously stated result. It should not be counted as a new discovery.

The [written argument](PATHS.md) uses the two-exit idea from
[§1 in the same source](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md#L7-L25).
There every path of length half the girth, rounded down, lies on a
shortest cycle. I have not assumed that covering property. At girth
twice the diameter an arc of half the girth may be the unique shortest
path between its ends. I exclude successive cycle lengths by extending
a path at a different end when needed. The quantitative statement
counts both ends of a random nonbacktracking path. Compare
[A. Gewirtz (1969)](https://doi.org/10.4153/cjm-1969-101-9), whose graph
class requires a constant number greater than one of geodesics between
each pair at maximum distance.

## Other close work

- [Paul Erdős (1995), p. 174](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0),
  [1997 reference](https://doi.org/10.1016/S0012-365X(96)00173-2),
  [T. F. Bloom's Problem 64 and forum](https://www.erdosproblems.com/64).
  I read the question attributed to Erdős and Gyárfás in the 1995 scan.
  The publisher blocked access to the later paper.
- [Avery Carr](https://arxiv.org/abs/2508.19302) treated diameter two.
  [Ali Uyar](https://doi.org/10.5281/zenodo.24765073), 3 December,
  [code and history](https://github.com/aliuyar1234/verified-combinatorics/tree/53f9cc7a50b6ce0a482190250e4e9317190caa9e/05-erdos-gyarfas-cycles),
  §2 supplied the forcing-tree framework and degree move. Uyar's §3
  gives diameter at most three and the bipartite, claw-free and girth
  at least seven cases at diameter four. Page 2 explicitly reports
  the unrestricted diameter-four search as unfinished. In place of
  enumerating all ways that a short walk can revisit named vertices,
  the present proof needs just one segment violating a labeling. This
  permits unrestricted degree profiles in the diameter-four check and
  carries over to diameter five without a girth restriction. The larger
  proof uses information from previously excluded paths when exploring
  later children.
- [Derek Blair's diameter-four work](https://github.com/derekblair/math-proofs/pull/140)
  covers one exceptional hub, two vertices of degree four, and a degree-four
  and degree-five pair, with all other vertices cubic. His stronger
  short-cycle conclusions on some of these profiles are separate.
- [Guillaume Ducoffe and Bogdan Dumitru, v1](https://arxiv.org/pdf/2609.28594v1),
  §§2, 3, 5, give structural restrictions on minimal counterexamples
  and order bounds of 40 for general graphs, 48 for cubic graphs and 66
  for bipartite graphs. These order bounds do not imply the diameter
  statement. See also [Carr](https://arxiv.org/abs/2605.22844),
  [Daniel Garcia](https://arxiv.org/abs/2609.04686),
  [Arjun Balaji](https://doi.org/10.5281/zenodo.20782739) and
  [later deposit](https://doi.org/10.5281/zenodo.21190438),
  [mcolsen's computational report](https://github.com/mcolsen/erdos-gyarfas),
  [EG Explorer](https://github.com/thebiggfamily-svg/eg-explorer)
  and [Peiwei Wu and Qian Peng, 12 December](https://doi.org/10.5281/zenodo.25121782).
  The last gives order and circumference constraints via longest ears.
  The present certificate starts from a shortest cycle and needs no
  circumference bound or fixed set of available vertices.
- [MathLab, sponsored by Chengyi Fang, Hexagon v1](https://hexagonmath.org/pdf/2612.01080v1),
  10 December. I checked the [record](https://hexagonmath.org/api/v1/works/2612.01080),
  [source](https://hexagonmath.org/api/v1/works/2612.01080v1/source),
  bibliography and 26-page PDF. The versioned and unversioned PDFs both
  had SHA-256 `34317cc46c5c23e3be576739e80b220e5edd7419fd170b9b37fcf8d647adfb53`.
  The v2 PDF URL there returned 404. Compare
  [Zenodo v1](https://doi.org/10.5281/zenodo.25058929) and
  [v2](https://doi.org/10.5281/zenodo.25118064), 12 December. In addition
  to Petersen covers, pathwidth at most three and other structural work,
  v2 treats cubic bipartite graphs of order below 164.
  [Michael Devine](https://doi.org/10.5281/zenodo.25075222) studies the
  even-subgraph relaxation. An even subgraph can have several components.
- [Liu and Montgomery](https://arxiv.org/abs/2010.15802) give a sufficiently
  large average-degree theorem. [Fixed-girth work](https://github.com/Prixkuri/fixed-girth-power-cycles)
  and [related results](https://github.com/Prixkuri/Erdos-64) require
  other hypotheses. The earlier diameter statement from Prixkuri is
  credited above. The project's [abelian covers](../../../results/erdos-gyarfas-abelian-covers/README.md)
  and [mixed-seam and boundary work](../) concern special constructions and
  restrictions. No cover, cut or connectivity beyond connectedness is used here.

## General claims checked

- [Guillem Duran Ballester, Zenodo record 22019344](https://zenodo.org/records/22019344).
  I checked the PDF and TeX against their MD5 values and the version relation
  to concept 22019343. In the deposited TeX, lines 10372–10389 and
  10429–10431 give a response quotient in alternative (b). Its realization
  by a smaller graph is conditional. Lines 11270–11275 exclude response-only
  compression from route 8 by definition. Lines 14953–14957 then need a
  contradiction to minimality. A smaller data structure alone need not
  give a smaller graph. See also the
  [author's audit](https://github.com/FragileTech/hypostructure/blob/main/audits/erdos-64-red-team/lean-vs-paper-discrepancies.md)
  at [348] and [187], and [claim history](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0064/claims/2026_08_19_duran_ballester).
  I found no formal retraction of the Zenodo record. I do not use this proof.
- [doublegate](https://github.com/doublegate/Erdos_64) explicitly withdrew
  the claim on 3 November. A closed nonbacktracking walk need not be a
  simple cycle. The proposed reduction to cubic graphs also has a gap.
- [Justin Sun Prize submission 4548](https://github.com/TheJustinSunPrize/awards/pull/4548)
  was closed unmerged. The checked examples and arithmetic do not imply
  the quantified statement. Related searches included submissions 3532
  and 667, formal statement registries, and
  [a new target dated 12 December](https://github.com/lean4human/L4H-20261212-171412-2C12-ErdosGyarfasPowerOfTwoCycle/tree/ab3567a0805d86aa8aa149b9812669d9745018f1).
  A registered conjecture does not constitute a proof.

## Additional checks on 12 December

From 20:13 through 20:29 UTC the follow-up searches included
`diameter five`, `diameter 5`, `Heawood`, `geodesic`, `girth twice the diameter`,
`maximal even girth`, `shortest cycles through prescribed paths`,
`distance-regular`, `Erdos64`, and `power-of-two cycles`. I checked selected
hits in GitHub code, discussions, issues, the notes of
[EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/tree/9395a3784e28/Research/Erdos64),
Hexagon, Crossref, DataCite and OpenAIRE. The
[formal statement discussion](https://github.com/zond/formal-conjectures/discussions/3590)
had no comments. This was a screen for the exact path hypotheses and
metric conclusion. It does not exclude other formulations of these results.

## Triangle-free diameter five and further sources

From 21:06 to 21:20 UTC I expanded the searches to include
`short cycles through a given path`, `prescribed path`, `diameter 5`,
`diameter five`, `16-cycle`, `C8`, `C16`, `pentagons`, `girth 5`,
`girth 6`, `nonbacktracking loss` and `triangle-free` in several
combinations. GitHub issue searches with an unqualified digit sometimes
matched millions of unrelated issue numbers. In particular the first
pages alone do not exclude overlap. Crossref, DataCite, OpenAIRE, Hexagon
and web queries turned up several related papers and notes. I did not
locate a complete earlier argument for diameter five under the
triangle-free hypothesis. The following are additional scope checks.

- [Reid Ryo Kawane v6](https://doi.org/10.5281/zenodo.25120781),
  12 December, p. 5, includes SAT certificates for small orders, gadgets,
  cuts and bounded-width classes, and cites an earlier bounded-genus
  result for triangle-free and pentagon-free graphs. The diameter-five
  proof here permits pentagons, unbounded genus and arbitrary order.
- [Jonas J. Gebendorfer, 30 May](https://doi.org/10.5281/zenodo.20453405),
  §3, discusses 14 extremal cubic bipartite vertex-transitive examples of
  girth six. The diameter five in §3 belongs to a **quotient**. See the
  [corrected tower bound](https://doi.org/10.5281/zenodo.20788356)
  and [8 September paper](https://doi.org/10.5281/zenodo.22666267),
  Theorem 1, for the cubic bipartite vertex-transitive case at girth six.
  That theorem has no diameter bound. It permits dyadic lengths above 16.
- [InfinitySpeed, v3.3, 12 December](https://doi.org/10.5281/zenodo.25130232),
  Theorem 1, gives a bound of 32 on metabelian Cayley graphs, improving
  to 16 at valence at least four. This is a different restriction.
  I checked all five preceding PDF downloads against the Zenodo MD5 values.
- [oaustegard's experimental notes](https://github.com/oaustegard/experiments/tree/df34bebcde4bab10c4939f7d1d57f332fb1b2fa1/erdos-gyarfas)
  concern, among other things, arithmetic and order restrictions.
  [The Proof Foundry](https://github.com/az9713/proof-foundry/blob/1f47b1103512ac3ab7af269820f625d81e98e24b/index.html)
  discusses consecutive-length mechanisms and adjustable arcs. Neither
  gives the triangle-free diameter-five result in the material examined.

I followed up two earlier general claims flagged by eg20.
[Gebendorfer's January abstract](https://api.datacite.org/dois/10.5281/zenodo.18232846)
claims that girth at least five forces an 8-cycle and a triangle forces
a 4- or 8-cycle. Graphs of girth at least nine and minimum degree three
contradict the first assertion. The explicit 28-vertex graph in the
[proof](README.md#why-the-diameter-four-conclusion-needs-16) contradicts the
second. The [version URL](https://zenodo.org/records/18232847) returned
HTTP 410. I do not infer a reason from that status.
[Forrest M. Anderson's Package C](https://doi.org/10.5281/zenodo.18106719)
matched the archive MD5. Section 2, Lemma C.2 and Theorem C.2 require an
overlap producing a prescribed length but do not prove its availability.
Having 2-adic valuation k alone would also permit three times the desired
length. A symmetric difference need not be a single simple cycle.

## Diameter five without a girth restriction

From 21:33 to 21:42 UTC I rechecked the unrestricted statement,
the triangle and pentagon or hexagon overlaps, and alternatives with
`minimum degree three`, `diameter at most`, `diameter five`, `diameter 5`,
`power-of-two cycle`, `dyadic cycle`, `16-cycle`, `pentagon`, `C16`,
`Gyárfás`, `Erdős 64`, `2609.28594` and the author names. The project
comparison used main `4480a4d4a64d`, research `400e1e215bdf` and the
[#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)
thread through its 232nd comment.

- The 22 Hexagon text queries and 11 graph MSC queries returned 229
  distinct work IDs. I screened titles and abstracts and inspected
  selected PDFs. The [Fang record](https://hexagonmath.org/api/v1/works/2612.01080)
  still returned v1 and the PDFs had the same hash as before. The v2
  record and PDF URLs on Hexagon returned 404. I found no second matching
  power-of-two graph result there. I also checked
  [Wu and Peng on pentagonal truncations](https://hexagonmath.org/pdf/2612.00209v1),
  [Pongrácz on odd girth](https://hexagonmath.org/pdf/2611.01315v1),
  [Davies on odd-cycle homomorphisms](https://hexagonmath.org/pdf/2611.00633v1)
  and [Graham on automorphism groups](https://hexagonmath.org/pdf/2612.01430v1).
  None of these four treats arbitrary graphs of diameter five with the
  present cycle conclusion.
- The Zenodo and DataCite queries including diameter gave Uyar and
  [the minimum-degree-four, diameter-three case](https://doi.org/10.5281/zenodo.24609658).
  The Internet search and OpenAIRE and GitHub issue screens supplied
  no closer resolution. In particular the
  [12 December disjoint pentagon argument](https://github.com/lefttosolve2/open-math-agents/pull/270165)
  uses linked pentagon ports. The proof here needs no edges between
  disjoint pentagons. GitHub throttled five code queries. I paused
  the affected search and stopped further code queries after retries.
- During coordination eg01 also studied geodesics from triangle exits,
  assuming all three triangle vertices cubic and the absence of those
  overlaps. The two root exclusions here use the diameter bound and
  hold without a degree upper bound. They are used even when only one
  triangle is known to occur.

I found no proof of the full conjecture or earlier checked diameter-five
resolution among the materials inspected. This is a bounded negative
search, with the coverage limits below.

## Equal-length path families and overlapping short cycles

**Follow-up on 12 December, 21:47–22:43 UTC.** For the
[weighted simple path argument](SHORT-OVERLAP.md) I searched in addition
for theta and cactus graphs, self-avoiding walks, endpoint multiplicity,
entropy, nonbacktracking paths, nilpotent adjacency, large even girth,
consecutive even lengths, prescribed lengths and multiplicative intervals.

- [Nostos](https://doi.org/10.5281/zenodo.24635956), published 29 November,
  [PDF](https://zenodo.org/records/24635956/files/fixed-girth.pdf)
  with MD5 `c7d4a6ff5535e9d82dd9d665fafbbd13`, was the latest version
  returned for concept 24635955. Theorems A and B give the absolute
  high-girth result and disjoint short-cycle packing. Proposition 5.1
  places a progression of multiples of four about a chosen target in
  one of the proof branches. Appendix A uses nonbacktracking traces,
  and B uses an entropy cost for missing marked distances.
- [EvanDashRust's earlier bounded-theta theorem](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/BoundedThetaPacking.md)
  is especially important. It states the dyadic implication with an
  absolute overlap bound even after sparse deletion, using the marked
  expander work. I found this in the recursive GitHub tree after the
  earlier searches missed it and [updated the issue](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7661315011).
  The dyadic overlap application here is therefore **not a new claim**.
  [Terminal path entropy](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/TerminalPathEntropy.md) tests forbidden
  distances between marks. [Joint even cycle intervals](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/JointEvenCycleIntervals.md)
  gives a fixed number of consecutive even lengths in the indicated
  three-connected setting. The [12 December continuation](https://github.com/EvanDashRust/Conjecture-Killers/blob/1cd5d0b229061b85ce11fa692c378a93ca324229/Research/Erdos64/ASTRA_6_3_RESTART.md)
  also gives packing at arbitrary fixed rank for sufficiently large
  minimal obstructions and distinguishes this from the remaining
  unrestricted question. I read selected source files on both branches.
  I did not reproduce the computational dependencies of that work.
- [eg20's tilted-turn result](https://github.com/1337isnot1337/solved-conjectures/blob/63f5b576d59fca2c53936891b5955276fdb70486/research/erdos-gyarfas-conjecture/TILTED-TURNS-EG20.md)
  gives prescribed even lengths and turn statistics under a girth
  or projection hypothesis growing with the order.
  [Neal Patel, 1 October, issue 71](https://github.com/thatnealpatel/proofs/issues/71)
  gives an interval from logarithmic to linear under fixed vertex
  expansion and girth growing at least as a constant times the
  iterated logarithm of the graph order. See also
  [eg05's expansion work](https://github.com/1337isnot1337/solved-conjectures/blob/543f69ec6363d8e6fbfeace9dc49bdf09dfc16c5/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-SOURCES.md)
  and [Theorem G](https://github.com/1337isnot1337/solved-conjectures/blob/543f69ec6363d8e6fbfeace9dc49bdf09dfc16c5/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-BOUNDARIES.md)
  for polynomial fragmentation of dyadic-free bounded-degree graphs.
  The present argument needs no expansion or projection and can have
  girth three. It seeks **all** even lengths over a fixed multiplicative
  range for some scale with a polylogarithmic upper bound. The graph
  need not avoid any power of two in its hypotheses.
- [Sudakov and Verstraëte, Theorems 1.1 and 1.3](https://arxiv.org/pdf/0707.2117v1),
  [Hou, Jin, Yang and Yang](https://arxiv.org/pdf/2407.01625v2),
  [Chen, Liu, Wang, Wei and Yang](https://arxiv.org/pdf/2608.27404v2),
  [Lyngsie and Merker](https://arxiv.org/pdf/1904.05076v2) and
  [Martinsson and Steiner](https://arxiv.org/pdf/2204.09107v1) treat
  counts, density or residue questions. A lower bound on an absolute
  number of consecutive lengths is insufficient without control of the
  location. [The Proof Foundry](https://az9713.github.io/proof-foundry/#erdos-gyarfas-deep)
  discusses this distinction and a mechanism using unit adjusters.
- [Staples](https://arxiv.org/pdf/2502.05678), [Schott and Staples](https://members.loria.fr/RSchott/staceyTOCmay10.pdf)
  and [Staples on Hamiltonian enumeration](https://arxiv.org/pdf/1408.1036) are
  background on the alternative nilpotent path encoding. The entropy
  proof uses ordinary nonnegative path weights. The
  [Hexagon work 2611.00979](https://hexagonmath.org/pdf/2611.00979v1)
  concerns mean distance in square-lattice walks, a different target.
  The search for works on power-of-two cycles returned the Petersen
  cover work discussed above.

I have not found the full interval assertion in this bounded screen.
The strongest overlap I found is the earlier absolute theta theorem on
the dyadic side. Failed requests and potentially incomplete indexing
remain material limitations. The statements attributed to other recent
research notes describe their contents, without an independent proof
audit.

## Metric detours and related interval results

The 12 December search through 23:05 UTC added `wide diameter`,
`fault diameter`, `replacement paths`, `geodesic strip`, `bypass`,
`consecutive cycle lengths`, `two monitors` and combinations with
the problem names and Lev. It covered GitHub, the EvanDashRust
research tree, Hexagon, DataCite, OpenAIRE and Crossref. The Hexagon
API rejected the long exact Lev title and returned the Petersen
cover work already checked for `minimum degree three`. The returned
`geodesic strip` and `bypass` items concerned other topics. The
DataCite search found [an exchanged-cube result](https://doi.org/10.48550/arXiv.2508.07174)
on fault and wide diameters. The open math agents'
[use of two bypasses](https://github.com/lefttosolve2/open-math-agents/pull/5859)
preserves connectivity under deletion of a marked edge. Neither
addresses a multiplicative interval of cycle lengths in the setting
of [the local distance test](SHORT-DETOURS.md).

- [EvanDashRust on a prepared geodesic](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/GeodesicBypassStrip.md)
  is the closest antecedent. It controls radii of repairs in bounded
  degree and uses a further adjacent-pair condition. It does not
  require short paths within the allowed ball. I use lengths of the
  repairs, including after a second deletion, to obtain polynomial
  size bounds independent of the maximum degree. These are different
  hypotheses. The [mean-volume version](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/MeanBypassStrip.md)
  concerns stationary geodesics. Its
  [renewal example](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/RenewalGeodesicBypass.md) is a warning against
  assuming integrability. The [local cycle-space argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/LocalCycleSpaceBypasses.md)
  uses radius and bounded degree to count sites near the basis cycles.
  My proof also adapts the [signed circulation argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/GuardedSeparatingRimCalibration.md).
  I used the versions linked here and checked the relevant notes
  against the [later research branch](https://github.com/EvanDashRust/Conjecture-Killers/tree/1cd5d0b229061b85ce11fa692c378a93ca324229/Research/Erdos64).
- [Vsevolod F. Lev, v1](https://arxiv.org/pdf/0806.4580v1),
  Theorem 4 on p. 3, supplies the sumset assertion. Its hypotheses
  concern the gcd of differences in **each** set separately.
- Related interval work includes [the corrected thatnealpatel issue 71](https://github.com/thatnealpatel/proofs/issues/71#issuecomment-7260314996)
  on high-girth expanders and
  [issue 73](https://github.com/thatnealpatel/proofs/issues/73#issuecomment-7260829652)
  on fixed-expansion 3-connected cubic graphs, with an even interval
  from a constant times $`(\log n)^4`$ to a constant times n. The
  latter correction by `notnealpatel` flags a gap in revision
  `2891c2de`. Its one-deletion witness union followed by Menger
  overlaps the two-deletion argument here. I checked the correction
  at 23:08 UTC.
  [Derek Blair's PR 169](https://github.com/derekblair/math-proofs/pull/169)
  includes the loglog-girth window with bounded degree, inverse
  polylogarithmic expansion and some degree defects. These variants
  have expansion hypotheses absent from both written interval
  arguments here. I did not independently verify them.

From 23:13 to 23:17 UTC the follow-up on tests only along the path
included `three rails`, `disjoint paths`, `bypass` and `geodesic`
with names of the problem and of cycle lengths. I compared the
[38f6ce94 branch update](https://github.com/EvanDashRust/Conjecture-Killers/blob/38f6ce9485aafb1012ba5abd09d5f89995ef3a4e/Research/Erdos64/ASTRA_6_3_RESTART.md),
including [geodesic contractions](https://github.com/EvanDashRust/Conjecture-Killers/blob/38f6ce9485aafb1012ba5abd09d5f89995ef3a4e/Research/Erdos64/work/astra63/geodesic_signatures.md)
in a minimum one-defect graph and
[universal turns](https://github.com/EvanDashRust/Conjecture-Killers/blob/38f6ce9485aafb1012ba5abd09d5f89995ef3a4e/Research/Erdos64/work/astra63/universal_turns.md)
for certain infinite random graphs. The [density examples](https://github.com/EvanDashRust/Conjecture-Killers/blob/38f6ce9485aafb1012ba5abd09d5f89995ef3a4e/Research/Erdos64/work/astra63/path_density.md)
show why a large number of switches in a graph need not suffice
along a single path. I also compared the distinct [corridor
question](https://github.com/thatnealpatel/proofs/issues/68) for
the auxiliary graph on higher-degree vertices and the local
project work on [ordered returns](https://github.com/1337isnot1337/solved-conjectures/pull/1970)
and [passage changes](https://github.com/1337isnot1337/solved-conjectures/pull/1988).
The present argument has neither a minimality hypothesis nor
a bound on vertex counts in short neighborhoods.

The searches do not rule out other quantitative versions of the
geodesic result. The full conjecture and the case of long local
detours in general remain unresolved in this work.

## Search record and limits

[Query ledger](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-gyarfas-conjecture/incremental-sat/queries.tsv) gives UTC times, public URLs with exact
parameters and response hashes for a reproducible subset of the screen.
For discussion searches the URL gives the equivalent web query. The
response hash is for GitHub GraphQL search, discussion type, first 50.
`http-200` and `gh-0` denote successful retrieval by HTTP and the GitHub
CLI respectively. Other codes record failed attempts. Responses include
metadata and search hits of varying relevance. A row does not certify
that every item was read. No credentials or response bodies are included.

I searched Erdős–Gyárfás with and without accents, Erdős 64, power-of-two
and dyadic cycles, minimum degree three, C4/C8/C16, diameter 4, diameter
four, bounded diameter, SAT, exceptional hubs, degree profiles and girth.
The dated searches include Hexagon works and combinatorics categories,
DataCite, Zenodo, OpenAIRE, Crossref, arXiv, Palomar, theorem registries,
authors' pages, GitHub repositories, code, issues, pull requests, histories,
branches and forks. I also checked the current project on main at
`4480a4d4` and research through `558ec97d`, the linked work in #296,
selected earlier and parallel research logs, Mathlib source names and
formal-conjecture statements. Searches included Omega, Principia Math,
Lee Marshall's catalogue, the OpenAI collection and personal proof
repositories. No formal checker was run.

Search indexes lag and do not expose all branches, discussions or PDFs.
Some code searches, OpenAlex and Semantic Scholar requests were throttled.
The Ulam PDF returned 404. Some Zenodo queries failed even when individual
records were readable. I could not exhaust unindexed manuscripts, social
posts, private work, all non-English sources or implications of theorems
with different names. This screen supports continuing the work. It does
not establish priority.
