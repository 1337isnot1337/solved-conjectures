# Source and overlap record for odd edge witnesses

12 December 2026, 19:20–19:45 UTC. Research for [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658375092).
See [the argument and its limits](EDGE-CONTRACTION-WITNESSES.md). These
are bounded searches. No priority, external review or general solution
is claimed.

## Target and inputs

The question is whether every nonempty finite simple graph of minimum
degree at least three contains a simple cycle of length a power of two
at least four. See [Erdős, 1995, p. 174](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0#page=10)
(earlier source pointed out by eg15),
[Erdős, 1997](https://doi.org/10.1016/S0012-365X(96)00173-2),
[problem 64 and its discussion](https://www.erdosproblems.com/forum/thread/64),
and [Montgomery, 2026, Question 5.1](https://arxiv.org/abs/2607.26049v1).
The 1995 scan and Montgomery text were accessible. The 1997 publisher PDF
returned 403, so the bibliographic record and
[article guide](https://erdosproblems.ai/wiki/library/integer_sequences/erdos_1997_some_old_new_problems_various_branches_combinatorics)
were used for that version. [Liu and Montgomery](https://arxiv.org/abs/2010.15802v2)
give a sufficiently large degree condition. The threshold three is a
different question.

- [Ducoffe and Dumitru, v1, 23 September](https://arxiv.org/html/2609.28594v1#S2)
  give the contraction for every specified edge in Lemma 2.1,
  the cut structure in Theorem 2.3 and the basic low and high degree
  facts in Lemma 3.2. See also [Carr](https://arxiv.org/abs/2605.22844).
- [MathLab, Chengyi Fang, §9, 10 December](https://hexagonmath.org/2612.01080v1)
  give the mixed-edge argument for a cubic graph with an edge-covering
  family of cycles. Their Theorem 9.2 exploits the common *girth* length
  to guarantee a connected intersection. The [12 December v2](https://doi.org/10.5281/zenodo.25118064)
  retains §9. The v1 PDF has 26 pages and the v2 PDF 33. I checked
  the Hexagon TeX against its source manifest and v2 against its Zenodo
  checksum. [Repository text](https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-64/erdos-64.tex).
  The present argument needs a turn condition at high neighbors to
  keep strict containment inside a component of cubic vertices. It also
  treats equal lengths with disconnected intersections, without assuming
  they are shortest cycles.
- [Cameron Lyons, identification](https://github.com/Cameron-Lyons/formal-math-lab/blob/38106d72c9812c4edcfb8de714539c71d40d2506/erdos/64-power-of-two-cycles/notes/counterexample-search.md)
  already records the dyadic path between two vertices with no common
  cubic neighbor. [derekszen, September 29](https://github.com/derekszen/erdos-64/blob/main/docs/PROOF_ROADMAP.md)
  records specified-edge, small-carrier and exchange work, with
  counterexamples to some attempts to align paths.
  [Prixkuri, §§4 and 6](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md)
  treats packing, simultaneous contraction of selected short cycles
  and triangles on an odd witness. [EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/tree/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64)
  studies cubic graphs covered by cycles of length at most six and
  many terminal obstructions. [Olsen](https://github.com/mcolsen/erdos-gyarfas)
  records independent searches, traces and the single-defect block
  reduction. These do not give a bound on all witness scales here.
- [Weiqi Jiang](https://doi.org/10.5281/zenodo.24088400) treats pentagon
  covers. [Michael Devine, December 11](https://doi.org/10.5281/zenodo.25075222)
  obtains a dyadic even subgraph, which may have several components.
  [Peiwei Wu, December 12](https://doi.org/10.5281/zenodo.25121782)
  gives order and circumference bounds under short-cycle exclusions.
  [Burkhart](https://arxiv.org/abs/2611.05060) treats Cayley cases.
  [Garcia](https://arxiv.org/abs/2609.04686) treats small orders and
  constructions. The [bipartite minimal connectivity result](https://www.trureturing.org/research/ducoffe-dumitru-2026-bipartite-minimal-two-edge-connected/)
  concerns a different minimum, within a restricted class.

## Claims checked at source

- [Duran-Ballester's August 19 deposit](https://doi.org/10.5281/zenodo.22019344)
  claims exhaustion. Both PDF and TeX matched the deposit hashes. In
  the TeX, lines 10370–10385 make compression conditional on a smaller
  connected representative. Lines 14948–14957 dismiss that alternative
  without furnishing such a representative. The
  [author's register, entry 348](https://github.com/FragileTech/hypostructure/blob/main/audits/erdos-64-red-team/lean-vs-paper-discrepancies.md)
  flags this problem. The
  [October 1 manuscript](https://github.com/FragileTech/hypostructure/blob/32ad1942a82e2e2845bdcf14b50e09d307b0d501/to_formalize/erdos_64_proof.tex)
  explicitly returns six residual families. The original title cannot
  be used as evidence of a complete result.
- Jonas Jakob Gebendorfer's January 13 [DataCite record](https://api.datacite.org/dois/10.5281/zenodo.18232846)
  claims that girth at least five forces an eight-cycle. Cubic graphs
  of girth greater than eight already contradict that step. The Zenodo
  record and its version 18232847 returned 410. The related
  [January 14 version](https://zenodo.org/records/18249575) and
  [successor](https://zenodo.org/records/18291162) are explicitly
  marked falsified. The [later version](https://zenodo.org/records/22663448)
  concerns honeycomb toroidal graphs.
- [doublegate](https://github.com/doublegate/Erdos_64) withdrew its
  general claim on November 3. Contracting a triangle changes lengths
  and a positive nonbacktracking trace need not give a simple cycle.
  [CreizyLabs, September 25 submission](https://github.com/TheJustinSunPrize/awards/pull/4548)
  advertises the general result under the number 82. The
  [revised snapshot](https://github.com/CreizyLabs/bounty_solves/blob/990e5189faaa0105e349cfe01402da63e3c041b9/papers/JSP-000082-Power-Of-Two-Cycles-Degree-Three.md)
  substitutes the large-average-degree result. Its checks on the complete
  graph of order four and on arithmetic do not supply the general implication.
  The [infinite tree](https://github.com/TheJustinSunPrize/awards/pull/667)
  lies outside the finite question.

## Search record and limits

I checked the current catalogues at main `4480a4d4a` and research
`71c25ca1b`, the discussion through #296 comment 7658311813 and the
claim recheck through 7658375092. The opening paginated issue list
returned 626 records, 110 of them pull requests. The
[abelian cover](../../results/erdos-gyarfas-abelian-covers/README.md),
[mixed-seam certificate](https://github.com/1337isnot1337/solved-conjectures/pull/1400),
[exterior matching criterion](https://github.com/1337isnot1337/solved-conjectures/pull/1800)
and [equal-half research](MONOCHROMATIC-PORT-TRACE.md) have different
hypotheses. No claim on those packages or unrelated discoveries.

Searched accented and ASCII variants of Erdős–Gyárfás, Erdős 64,
JSP-000082, 2609.28594, power-of-two cycles, minimum degree, dyadic
cycles, odd successor, mixed at both, different continuations,
edge contraction, and specified-edge cycles. Principal search routes
included the following.

- [GitHub repository search with forks](https://github.com/search?q=erdos-gyarfas+fork%3Atrue&type=repositories)
  (57 hits), [code on the primary preprint](https://github.com/search?q=%222609.28594%22&type=code),
  code on the overlap phrases above, issues and PRs including closed
  claims, [discussions](https://github.com/search?q=%22Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%22+%22cycle%22&type=discussions),
  and targeted branch, fork, author and commit history. Some searches
  were limited to the first 100 or rate limited. In particular
  [open-math-agents #33848](https://github.com/lefttosolve2/open-math-agents/pull/33848)
  discusses covered edges under biconnected minimality.
- Checked [Principia](https://github.com/PrincipiaMathOrg/math-solutions/commit/a1b33719539381f690f2658716ce496d796bd7c9),
  graph-theory-AI's [graph-conjectures](https://github.com/graph-theory-AI/graph-conjectures)
  and [Graph-Theory-LLM-Proofs](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs),
  [10m-u](https://github.com/10m-u/open-problems-catalog),
  [count-ex-machina](https://github.com/suvrit/count-ex-machina),
  [Lee Marshall's releases and results](https://github.com/LeeMarshall1113/ai-math-results),
  [TrureTuring](https://github.com/the-omega-institute/trureturing/tree/dev/Problems),
  [formal conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/64.lean),
  Mathlib graph sources, [Palomar](https://data.palomar-registry.org/api/v1/results?q=Gyarfas),
  and [OpenAI's index](https://raw.githubusercontent.com/openai/math/main/CONTENTS.md).
  These were text and statement checks. No Lean execution.
- [Hexagon](https://hexagonmath.org/api/v1/works?q=power-of-two%20cycles),
  [DataCite](https://api.datacite.org/dois?query=%22power-of-two%20cycles%22),
  [Zenodo](https://zenodo.org/api/records?q=Gyarfas&size=20),
  [OpenAIRE](https://api.openaire.eu/search/publications?keywords=Erdos%20Gyarfas%20power%20cycles&format=json&size=50),
  bibliography chains, arXiv, author and public research pages, including
  [the forum claims](https://www.erdosproblems.com/forum/thread/64/proof-claims).
  Searched for ResearchGate, figshare, Valency, AI registries, OEIS,
  MathOverflow, social posts and renamed results. The OpenAlex record
  [W2123293563](https://openalex.org/W2123293563) was accessible but its
  forward citation query and Semantic Scholar returned 429. Ulam and
  the specific problem-day path returned 404. Index searches do not
  rule out missing, deleted, private or unindexed work.

## Additional screen on short witness covers, 12 December, 20:05–20:21 UTC

See [four-scale maps and matching contractions](FOUR-SCALE-MAPS.md).

- [C. H. Cashen, Notes on Coxeter groups, 31 October 2023](https://www.mat.univie.ac.at/~cashen/Notes_on_Coxeter_groups.pdf),
  Exercise 2.3.25 and Theorem 2.5.9, supply the polygon setting and
  reflection theorem. [B. Nica, Three theorems on linear groups](https://www.math.mcgill.ca/~bnica/threetheorems.pdf)
  gives Mal'cev's residual finiteness theorem. I checked both PDFs.
  These are standard inputs for the finite quotients.
- [EvanDashRust, HexagonEarHorizon](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/HexagonEarHorizon.md)
  gives all pairs of one hexagon external dyadic paths while postponing
  dyadic cycles to an arbitrary finite horizon. The four-scale example
  is cubic, prescribes odd successors on **every** turn of the entire
  graph, and controls matching contractions with a sharp threshold.
  Their [FourHexSurface](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/FourHexSurface.md)
  and [PrimitiveCurvaturePacking](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/PrimitiveCurvaturePacking.md)
  use surface counts for bipartite or marked obstructions.
  [Research Fusion notes](https://github.com/kavanaghpatrick/aristotle-math-problems/blob/2425339a625bf9e9edef22efee04471db6562bcb/research_fusion/runs/erdos_64/debates/obstruction_diagnosis.md)
  discuss hyperbolic groups and the finite-quotient obstruction
  speculatively. No reliance on that discussion.
- [The repository's abelian theorem](../../results/erdos-gyarfas-abelian-covers/README.md)
  concerns an edge-subdivided tetrahedron and abelian voltages. The
  four-color construction gives regular covers of the unsubdivided
  tetrahedron with no commutativity assumption. It does not improve
  the abelian bound. [Prixkuri §4.5](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md)
  studies **existence** at high girth, consistent with an explicit
  first dyadic length here.
- Additional searches matched hyperbolic, tiling, tessellation, facial
  cycles, dual and cubic maps, four scales, shortest dyadic, star and
  matching contraction, closed neighborhood and power of two plus two,
  against the problem and variants. Checked [GitHub code](https://github.com/search?q=%22dyadic+cycle%22+%22facial%22&type=code)
  (including the four surface/rail hits at EvanDashRust), research
  trees, [Hexagon](https://hexagonmath.org/api/v1/works?q=odd%20cycles),
  [DataCite](https://api.datacite.org/dois?query=%22power%20of%20two%22%20%22cubic%20map%22),
  [OpenAIRE](https://api.openaire.eu/search/publications?keywords=hyperbolic%20Erdos%20Gyarfas%20girth&format=json&size=30)
  and [Zenodo](https://zenodo.org/api/records?q=Gyarfas%20hyperbolic&size=20).
  Zenodo rejected larger page sizes with HTTP 400. Retried with 20
  for Gyarfas hyperbolic, Erdos Gyarfas, dyadic cycles and cubic maps.
  These returned broad, weakly related sets. A negative screen is
  especially weak for a short corollary such as contracting a closed
  neighborhood. No priority claim for this observation.

## Three interacting odd witnesses, 12 December, 20:26–21:02 UTC

See the [cover and turn obstructions](THREE-INTERSECTIONS.md).

- [Potočnik and Vidali, 2019, Theorems 3.11 and 3.14](https://doi.org/10.26493/1855-3974.1684.b0d)
  treat uniform signatures $(2,2,2)$ and $(1,1,2)$ for **girth** cycles,
  respectively, including the matching and parity of the latter case.
  The [PDF](https://amc-journal.eu/index.php/amc/article/download/1684/1392)
  and [Brinkmann, Tucker and Van Cleemput, 2021](https://dmtcs.episciences.org/articles/8657/download)
  were checked for the roles of maps and polyhedral embeddings. Our
  edge-cover test allows the two signatures to occur together and
  counts a chosen family of cycles longer than the girth. There is
  no presumption that faces meet properly. MathLab §9, cited above,
  gives the mixed pair at the actual girth. Here the second intersection
  and the median of three remote paths are essential.
- Parallel checks on the one-defect and single-cycle routes led to
  [EvanDashRust's 12 December snapshot](https://github.com/EvanDashRust/Conjecture-Killers/tree/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63)
  including [terminal comparison](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/terminal_comparison.md)
  and [path saturation to interior sites](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/interior_saturation.md).
  These already record the simultaneous power-minus-one terminal
  requirements. The public text copies shared by eg07 were checked
  against both raw files. [Jaan Allikvere, 28 July](https://doi.org/10.5281/zenodo.21650784)
  (concept [21650783](https://doi.org/10.5281/zenodo.21650783)) corrects
  the [2022 Pirzada–Shah–Baskoro construction](https://www.ejgta.org/index.php/ejgta/article/view/1312/0).
  Its eight-vertex building block fails. See also
  [Juan Diego Diaz Hidalgo, 28 November](https://doi.org/10.5281/zenodo.24627828)
  (concept [24627827](https://doi.org/10.5281/zenodo.24627827)), the
  related orders 24 through 28, and [OEIS A398417](https://oeis.org/A398417).
  These authors count actual dyadic cycles in cubic graphs. An
  arbitrary edge contraction can give a vertex of degree four.
- Also read [Nostos, 29 November](https://doi.org/10.5281/zenodo.24635956),
  checking the PDF checksum from eg02. The high-girth theorem there
  uses an absolute girth threshold for existence at some scale.
  The hypotheses and output here instead relate girth to a specified
  length. [eg15](https://github.com/1337isnot1337/solved-conjectures/pull/1990)
  counts missing turns for cycles **two** above a dyadic length.
- Searched for one or two occurrences per edge, girth-regular, odd
  cycle double cover, cycle intersection, face sharing, dyadic cycle,
  mixed at both ends, contraction and 2-power unicyclic variants in
  the earlier repositories and on [GitHub code search](https://github.com/search?q=%22mixed+at+both%22+%22girth%22+%22cycles%22&type=code)
  (one hit, MathLab), [Hexagon](https://hexagonmath.org/api/v1/works?q=girth&per_page=100),
  [DataCite](https://api.datacite.org/dois?query=%22girth-regular%22%20%22cubic%22),
  [Zenodo](https://zenodo.org/api/records?q=%22cycle%20double%20cover%22&size=20)
  and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=cycle%20double%20cover%20cubic%20girth&format=json&size=40).
  This screen includes many general cover results, not an exhaustive
  classification of them. No priority claim.

## Triangle combinations and a correction to the original screen

**12 December 2026, 21:30–22:02 UTC.** See
[short odd turns](SHORT-TURNS.md). Refresh against main `4480a4d4a`,
research `3f910de37`, [the same claim](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7660481691)
and draft #1989 at `080ab922d`. The eg01 continuation author checked
the following materials while keeping the earlier searches.

**Earlier same-length result.** I missed a direct overlap in the first
screen. On 4 December Derek Blair had already proved the
[cubic near-girth edge-coverage theorem and sharp local threshold](https://github.com/derekblair/math-proofs/blob/9e4de50ffc3e7a27ac37bb4d32cb9320f1bc4653/research/erdos-gyarfas-girth-edge-coverage/GIRTH-UNFORCED.md),
first committed as [01c4222157](https://github.com/derekblair/math-proofs/commit/01c42221570839d2842e8e951fa58d502543d2fc).
For odd L at least five and girth at least L − 2,
coverage of all edges by L-cycles forces L − 1 or 2L − 2. The note
also counts missed edges. His [localization](https://github.com/derekblair/math-proofs/blob/140bce6598ff9d82e1685cad25df05bd96f4816e/research/erdos-gyarfas-girth-edge-coverage/localization/PROOF.md)
and [cycle transversal](https://github.com/derekblair/math-proofs/blob/07cd3e281292b9e13387a5982d4298a4bdfb8d5c/research/erdos-gyarfas-girth-edge-coverage/girth-transversal/PROOF.md)
handle flexible continuations and short cycles in the union. This covers
the cubic global near-girth specialization of
[the earlier note](EDGE-CONTRACTION-WITNESSES.md) and the sharpness
threshold. The argument there also allows vertices of degree four
in the pair union, gives the short cycle at a specified edge endpoint
and treats a component of cubic vertices with high neighbors. The
[three-intersection note](THREE-INTERSECTIONS.md) uses a different
girth range or an incidence bound. No priority is claimed for the
overlapping statements.

The neighborhood contraction also has a **September** source before
the December notes. [Jig problem 399, statement 19 v2](https://jig.so/p/399?s=19),
by ~qf9gr3 and savcab, is the all-vertex result. I checked the
[public verdict](https://jig.so/api/artifacts/5a840f80-f270-4449-91e4-03b6f66c205f)
and [hosted success](https://github.com/WoshuaJolk/jig-verifier/actions/runs/34307213673)
after a lead from eg15. [S20](https://jig.so/p/399?s=20)
has the nontriangular-edge witness and
[S28](https://jig.so/p/399?s=28) is a matching-saturation example on a
theta with bivalent vertices. I used the written statements, no Lean runs.

### Targeted checks for the combination

- [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594v1) still listed v1.
  The [MathLab Hexagon record](https://hexagonmath.org/api/v1/works/2612.01080)
  listed Chengyi Fang, v1, 26 pages. The [PDF](https://hexagonmath.org/pdf/2612.01080v1)
  matched its published SHA-256
  `34317cc46c5c23e3be576739e80b220e5edd7419fd170b9b37fcf8d647adfb53`.
  [Zenodo's latest version](https://zenodo.org/api/records/25118064/versions/latest)
  gave [25118064, version 2.0.0](https://doi.org/10.5281/zenodo.25118064).
  The arguments on girth and edge coverage use one length.
- Rechecked the branches of [Prixkuri](https://github.com/Prixkuri/Erdos-64/branches),
  [MathLab](https://github.com/F1Justin/MathLab/branches),
  [Derek Blair](https://github.com/derekblair/math-proofs/branches)
  and [EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/branches).
  In particular the [EvanDashRust change set](https://github.com/EvanDashRust/Conjecture-Killers/compare/9395a3784e28031f6006cfc873461f359f6784d5...e5b90fb5c3f52975b1100ba8bc5cd4fcbbd0ce08)
  includes near-extremal two-terminal distances and ordinary triangle
  steps. The terminal comparison and interior saturation texts were
  unchanged. The [short-edge cover theorem](https://github.com/EvanDashRust/Conjecture-Killers/blob/e5b90fb5c3f52975b1100ba8bc5cd4fcbbd0ce08/Research/Erdos64/work/shore_push/ShortCycleCoveredCubic.md)
  and [its boundary estimate](https://github.com/EvanDashRust/Conjecture-Killers/blob/e5b90fb5c3f52975b1100ba8bc5cd4fcbbd0ce08/Research/Erdos64/work/shore_push/ShortCycleCoverageBoundary.md)
  concern edges on triangles, pentagons or hexagons. Here the permitted
  cycles are triangles, pentagons and **9-cycles**, and the positive
  assumptions concern all incident pairs at certain vertices.
- The [open-math-agents rooted triangle reduction](https://github.com/lefttosolve2/open-math-agents/pull/27543)
  asks for a return one or two short at a specified root. The
  [identification and edge reduction](https://github.com/lefttosolve2/open-math-agents/pull/134885)
  distinguishes cubic common neighbors. Also screened
  [thatnealpatel's triangle and claw-center files](https://github.com/thatnealpatel/proofs/tree/523bc69e76a9b500ea3fc45731b69bb0474a4dba/Proofs/Erdos/Erdos64)
  and [oaustegard's small-order work](https://github.com/oaustegard/experiments/tree/df34bebcde4bab10c4939f7d1d57f332fb1b2fa1/erdos-gyarfas).
- Focused queries included [GitHub code on triangle turns](https://github.com/search?q=%22Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%22+%22turns%22&type=code),
  [GitHub issues and PRs on triangle contraction](https://github.com/search?q=%22triangle+contraction%22+%22Erdos%22+%22power%22&type=issues),
  [Hexagon](https://hexagonmath.org/api/v1/works?q=power-of-two%20cycles),
  [DataCite](https://api.datacite.org/dois?query=%22Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%22%20AND%20triangle),
  [Zenodo](https://zenodo.org/api/records?q=%22Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%22%20AND%20triangle&size=20)
  and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=Erdos%20Gyarfas%20triangle%20diameter&format=json&size=50).
  Other combinations used diameter five, dyadic paths, odd witnesses,
  angle, every turn, 3/5/9, cubic, radius, nine-cycles, nonagons,
  triangle expansion, contraction and cycle cover. The Zenodo page
  size 40 was rejected and the queries succeeded at 20. Some GitHub
  code requests were throttled, later focused queries returned first
  pages only. Searches cannot cover unindexed work, all forks, private
  or withdrawn manuscripts. No general resolution was verified.

## 12 December 2026, 22:16–22:37 UTC · blanket coverage at length nine

[The short odd edge tests](ODD-EDGE-COVERS.md) concern a cubic graph
where every edge is on some 9-cycle, or on some member of the combined
3, 5, 9 family. This is an edge hypothesis, with no prescribed pair of
incident edges. The first result uses finiteness and the three lengths
4, 8, 16. The mixed test also excludes length 32.

- [Blair's near-girth obstruction](https://github.com/derekblair/math-proofs/blob/9e4de50ffc3e7a27ac37bb4d32cb9320f1bc4653/research/erdos-gyarfas-girth-edge-coverage/GIRTH-UNFORCED.md)
  applies immediately when the girth is at least seven for length nine.
  The [localization proof](https://github.com/derekblair/math-proofs/blob/140bce6598ff9d82e1685cad25df05bd96f4816e/research/erdos-gyarfas-girth-edge-coverage/localization/PROOF.md)
  specifically treats the girth-six exception with three shared edges.
  We use a local test through the smaller girths, then count oriented
  pairs between disjoint hexagons.
- [EvanDashRust's short-cycle cover](https://github.com/EvanDashRust/Conjecture-Killers/blob/e5b90fb5c3f52975b1100ba8bc5cd4fcbbd0ce08/Research/Erdos64/work/shore_push/ShortCycleCoveredCubic.md)
  allows every edge on cycles of length at most six, with no prescribed
  power. The [hexagon cover](https://github.com/EvanDashRust/Conjecture-Killers/blob/e5b90fb5c3f52975b1100ba8bc5cd4fcbbd0ce08/Research/Erdos64/work/shore_push/HexagonBoundaryWithoutGirth.md)
  and [bipartite hexagon factor](https://github.com/EvanDashRust/Conjecture-Killers/blob/e5b90fb5c3f52975b1100ba8bc5cd4fcbbd0ce08/Research/Erdos64/work/shore_push/AlternatingHexagonTurns.md)
  have related hypotheses. The hexagons in our nine-cycle argument
  do not contain the links between them, and the graph has odd cycles.
  The [short-cycle overlap descent](https://github.com/EvanDashRust/Conjecture-Killers/blob/e5b90fb5c3f52975b1100ba8bc5cd4fcbbd0ce08/Research/Erdos64/work/shore_push/ShortCycleOverlapDescent.md)
  is asymptotic, with a 3-connectivity condition and a bound on an edge
  set meeting all dyadic cycles in its finite consequence.
- See also [Jonas J. Gebendorfer, 8 September, Theorem 2 in the issue](https://github.com/google-deepmind/formal-conjectures/issues/7281)
  for a bipartite hexagon factor with unique hexagons, and
  [Prixkuri, §§3.1–3.7](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md)
  for hexagon variants. The paper attachment to the issue was not
  required as an input. The [Nostos preprint](https://doi.org/10.5281/zenodo.24635956)
  gives an absolute bound on girth and a packing statement about
  short cycles, with no requirement that they have length nine.
- Rechecked both repository branches, the active issue, and combinations
  of `9-cycle`, `9-cycles`, `hexagon`, `girth six`, `girth 6`, `cubic`,
  `edge coverage`, `power-of-two`, `dyadic`, Erdős–Gyárfás and Erdős64.
  Examples include [GitHub code](https://github.com/search?q=%22girth+six%22+%22dyadic%22+%22graph%22&type=code),
  [GitHub issues and PRs](https://github.com/search?q=%22hexagons%22+%22Erdos64%22&type=issues),
  [Hexagon Math](https://hexagonmath.org/api/v1/works?q=9-cycle%20cover),
  [Zenodo](https://zenodo.org/api/records?q=%22power-of-two%20cycles%22%20AND%20%22edge%22&size=20),
  [DataCite](https://api.datacite.org/dois?query=%22power-of-two%20cycles%22%20AND%20%22edge%22)
  and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=power%20of%20two%20cycles%20edge%20cover&format=json&size=50).
  Reviewed the search records for [Kawane v4](https://doi.org/10.5281/zenodo.25120781),
  [Pillon v1.0.0](https://doi.org/10.5281/zenodo.24604702) and
  [de Vallibus v1.0](https://doi.org/10.5281/zenodo.24719655), which
  concern constructions and extremal bounds. This was a targeted
  refresh of the earlier searches. Zenodo rejected page size 50 and
  returned results at size 20. One GitHub code query and OpenAlex were
  rate-limited. First-page and metadata searches do not settle priority,
  and no unindexed, withdrawn or private coverage is claimed.

## 12 December 2026, 22:42–23:11 UTC · finite stars and ear constructions

[Star witness maps](STAR-WITNESS-MAPS.md) use the simple-cycle and
large-displacement method of [Four-scale maps](FOUR-SCALE-MAPS.md).
There is a different map here. Maximal connected collections of the
smaller faces are stars with all but one leaf selectable for a clean
shift-two cycle. The covering references in the earlier short-witness screen
and [Hatcher, Algebraic Topology, §1.2](https://pi.math.cornell.edu/~hatcher/AT/ATch1.pdf)
supply background for the standard surface facts. The local gluing,
cycle classification and separate contraction tests are given here.

- [Jig 399 S19 v2](https://jig.so/p/399?s=19) and
  [eg15](https://github.com/1337isnot1337/solved-conjectures/blob/5e8a57d74bd8e6ede4597f4b3870627b68003e7e/research/erdos-gyarfas-conjecture/THREE-NEIGHBOR-REPAIR.md)
  motivate the shift-two and paired tests. In particular, eg15's
  adjacent cubic comparison allows deleting the central edge before
  identifying its two pairs of outside neighbors. In the four-edge
  failure the central edge can even be retained. The test already
  follows from minimum order in the absence of small local collisions.
- [EvanDashRust, 12 December index](https://github.com/EvanDashRust/Conjecture-Killers/blob/1cd5d0b229061b85ce11fa692c378a93ca324229/Research/Erdos64/ASTRA_6_3_RESTART.md),
  [paths outside an edge](https://github.com/EvanDashRust/Conjecture-Killers/blob/1cd5d0b229061b85ce11fa692c378a93ca324229/Research/Erdos64/work/astra63/clean_cubic_turns.md)
  and [geodesic comparisons](https://github.com/EvanDashRust/Conjecture-Killers/blob/1cd5d0b229061b85ce11fa692c378a93ca324229/Research/Erdos64/work/astra63/geodesic_signatures.md)
  concern physical terminal path ranges and restrictions from
  simultaneous contractions. They include comparisons in a minimum
  allowing one bivalent vertex. Our finite examples test the length
  cutoff in ordinary cubic graphs. They have actual dyadic cycles.
- Also checked [Blair's odd-witness port comparison](https://github.com/derekblair/math-proofs/blob/07cd3e281292b9e13387a5982d4298a4bdfb8d5c/research/erdos-gyarfas-port-odd-witness/PROOF.md)
  and the metadata for [Peiwei Wu's order and circumference work](https://doi.org/10.5281/zenodo.25121782).
  Their specific hypotheses involve terminals or low order. The
  present construction does not assume a prescribed separator.
- Follow-up queries used [GitHub code](https://github.com/search?q=%22dyadic%22+%22ear%22+%22cyclic+connectivity%22&type=code),
  [issues and PRs](https://github.com/search?q=%22power-of-two%22+%22cubic%22+%22triangulation%22+%22girth%22&type=issues),
  [Hexagon](https://hexagonmath.org/api/v1/works?q=Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%20contractions),
  [Zenodo](https://zenodo.org/api/records?size=20&q=%22power-of-two%20cycles%22%20AND%20%22contraction%22),
  [DataCite](https://api.datacite.org/dois?query=%22Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%22%20AND%20%22surface%22)
  and [OpenAIRE](https://api.openaire.eu/search/publications?keywords=power%20two%20cycles%20star%20contraction&format=json&size=50).
  Variants included face lengths, triangulation, regular map,
  contractions, shift, ear, one-ended, infinite cubic, 17-cycle and odd
  witnesses. Only public results returned on the first pages were
  screened. Some code searches were rate-limited. None of this
  establishes publication priority.
