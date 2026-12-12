# Separating pairs in Erdős 64, evidence and overlap

12 December 2026 UTC, eg07. [Working proof](TWO-VERTEX-SEPARATORS.md)
and [scope reservation](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7658435954).
This is a bounded search in a changing literature. A date in a commit
is a locator, not a priority determination. Search hits and unreviewed
manuscripts do not establish the general conjecture.

## Statement, provenance and scope

* [Paul Erdős, 1995, p. 174, item 3](https://revistas.usp.br/resenhasimeusp/article/download/74798/78366/0)
  attributes the question to Erdős and András Gyárfás. Every nonempty
  finite simple graph with minimum degree at least three should have a
  simple cycle of length a power of two at least four. Also checked the
  [1997 bibliographic record](https://doi.org/10.1016/S0012-365X%2896%2900173-2),
  [problem 64](https://www.erdosproblems.com/64) and
  [discussion](https://www.erdosproblems.com/forum/thread/64). Publisher
  access to the 1997 paper was limited.
* [Hong Liu and Richard Montgomery](https://arxiv.org/abs/2010.15802)
  address sufficiently large average degree. The fixed degree and
  arbitrary order here require a different argument. See also
  [Avery Carr, v1, 13 May](https://arxiv.org/abs/2605.22844v1) on
  cubic vertices, [Daniel Garcia, v1, 4 September](https://arxiv.org/abs/2609.04686v1)
  on finite bounds and corrections, and [Michael C. Burkhart, v1,
  3 November](https://arxiv.org/abs/2611.05060v1) on odd-order Cayley graphs.
* [Guillaume Ducoffe and Bogdan Dumitru, v1, 23 September](https://arxiv.org/pdf/2609.28594v1)
  supply the edge contraction observation in Lemma 2.1, the
  articulation case of Theorem 2.3 and the single-defect equivalence
  of Theorem 4.2. Their equal-order lobes and the active project work
  on three-edge cuts within those lobes are separate from the
  two-vertex splits considered here. The central difficulty is that a
  dyadic in a smaller graph need not lift to one on the original
  scale. Varying how many contacts coincide allows an entire run of
  consecutive sums to be forced at the same scale. This addresses
  long series assemblies and leaves unrestricted single pieces.
* Entry and follow-up comparisons used main `4480a4d4a` and research
  `910bf015b`, `71c25ca1b` and `096a4ab96`, the [existing
  package](https://github.com/1337isnot1337/solved-conjectures/blob/4480a4d4a64d9e7940429b6200fd5cc80c02d958/results/erdos-gyarfas-abelian-covers/README.md), [the
  mixed-seam result](https://github.com/1337isnot1337/solved-conjectures/blob/4480a4d4a64d9e7940429b6200fd5cc80c02d958/results/erdos-gyarfas-abelian-covers/RING-WINDOW.md),
  [PR 1400](https://github.com/1337isnot1337/solved-conjectures/pull/1400),
  [PR 1800](https://github.com/1337isnot1337/solved-conjectures/pull/1800)
  on exterior matching, and the [issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296)
  discussion, including the December 12 claims. The cover theorem,
  narrow repeated-copy certificate, and bipartite return tests do
  not establish an arbitrary-order resolution. The shared entry
  inventories contained 626 open records including 110 PRs and
  1,332 closed records including 827 PRs. Titles and bodies were
  filtered by author variants, 64, paper identifier, degree, cycle
  and folder names, followed by examination of the relevant material.

## Closest parallel developments

* [EvanDashRust, Conjecture-Killers](https://github.com/EvanDashRust/Conjecture-Killers/tree/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64).
  Queried GitHub trees, branches, issues, forks, account repositories,
  path history and the active `research/erdos64-astra63` branch. Screened
  downloaded text against Git blob hashes at `becce34c9485` and
  `9395a3784e28`. Read the terminal comparison, interior saturation,
  both-shore unit steps, odd peripheral terminal lengths, seam
  contraction offsets and disjoint-scale shore model. The model
  permits dyadics inside extra modules. It explains why a finite
  list of offsets across a seam cannot establish the full claim.
* In that project [serial alignment](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/serial_alignment.md)
  aligns two powers by deleting a sum of critical blocks. The
  [detour margin](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/detour_margin.md)
  at 19:21 UTC reports a computer-assisted exclusion of the critical
  case at the order in question. Its large dependency tree was not
  independently audited here. At the 20:03 recheck I found
  [`863399ac8813`](https://github.com/EvanDashRust/Conjecture-Killers/commit/863399ac88132f20c7400b373e0f75077376b0a1)
  dated 19:33 UTC. It already contains cubic 3-connectivity under
  the tie rule, the one-shared-joint bound and a linear chain and
  width-jump theorem using the margin. These take precedence over
  the same initial reductions here. The distinction in the present
  note is simultaneous low and high intervals, a bound on aggregate
  nonzero excess without that input, and a gap in **successive**
  lengths for every remaining piece after extension. Also checked
  [`ea763d7f2906`](https://github.com/EvanDashRust/Conjecture-Killers/commit/ea763d7f290687c3dd22fe8557c82e98db412f35)
  at 19:51 UTC for one-defect forks, fusion rows and short three-terminal
  pieces. No resolution was asserted in the restart note at that revision.
* [Derek Blair](https://github.com/derekblair/math-proofs/tree/07cd3e281292b9e13387a5982d4298a4bdfb8d5c/research)
  has a two-separator odd-cycle dichotomy, bipartite boundary
  exclusions and planted shore spectra. Also compared
  [Cameron Lyons's separator note](https://github.com/Cameron-Lyons/formal-math-lab/blob/38106d72c9812c4edcfb8de714539c71d40d2506/erdos/64-power-of-two-cycles/notes/separators.md)
  with small-order deletion checks, [Prixkuri, sections 6.11–6.12](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md)
  on capped ring sizes, [FlareZ123](https://github.com/FlareZ123/sniper/blob/5e22e3020543fcdc15e34f575c836b0281afff4c/problems/erdos-gyarfas-pathwidth-four/im-results/two-terminal-ring-director.md)
  on repeated copies, and [M. Olsen's project](https://github.com/mcolsen/erdos-gyarfas/tree/9a6cf9b78a30671806d5a72b6849e2889852e3b2).

## Hexagon, Zenodo and other manuscripts

From 19:22 through 20:15 UTC I used shared fetches and targeted
additional queries. Duplicated versions were distinguished from
distinct proofs.

* [Hexagon Math](https://hexagonmath.org/api/v1/works?q=Gyarfas&per_page=100)
  queries included `Gyárfás`, `Gyarfas`, `Erdos-Gyarfas`, `Petersen
  covers`, `power-of-two cycle`, `power of 2`, `power of two cycle`,
  `2-connected`, `minimum degree three`, `two-defect`, `dyadic cycle`,
  `vertex separator`, `terminal path`, `SPQR` and `binary suppression`.
  The key item was [2612.01080v1](https://hexagonmath.org/pdf/2612.01080v1)
  published 10 December, sponsored by Chengyi Fang, marked as having
  no human author. I checked the 26-page PDF, [TeX source](https://hexagonmath.org/api/v1/works/2612.01080v1/source?path=erdos-64.tex),
  bibliography and [MathLab release](https://github.com/F1Justin/MathLab/releases/tag/erdos-64-v1.0.0).
  The PDF SHA-256 was `34317cc46c5c23e3be576739e80b220e5edd7419fd170b9b37fcf8d647adfb53`.
  The [metadata](https://hexagonmath.org/api/v1/works/2612.01080)
  still returned v1 at 20:04. The v2 identifier gave 404, while
  attempted citations, related and versions suffixes gave HTML shells.
  The source cites Ducoffe–Dumitru and Olsen. Its cover, pathwidth,
  binary suppression and finite two-defect results differ from
  a chain of arbitrary blocks.
* [Zenodo](https://zenodo.org/api/records?q=%22Erd%C5%91s%E2%80%93Gy%C3%A1rf%C3%A1s%22&size=20)
  returned 52 hits for the quoted accented name. Additional searches
  included `Gyarfas AND cycles`, `power-of-two cycles`, `Erdos Problem
  64`, `two terminals AND minimum degree`, `one-defect AND dyadic` and
  `2609.28594`. Retrying with 20 entries per page after errors at 50,
  I paginated through all of these query results and cross-checked
  version links. Also used [DataCite](https://api.datacite.org/dois?query=Gyarfas),
  creator and related records, and [OpenAIRE](https://api.openaire.eu/search/publications?format=json&keywords=Erdos%20Gyarfas).
  [Fang v1](https://doi.org/10.5281/zenodo.25058929) and [v2, 12 December](https://doi.org/10.5281/zenodo.25118064)
  share [concept 25058928](https://doi.org/10.5281/zenodo.25058928).
  The 33-page v2 PDF SHA-256 was `a7d9b708e4331bb395949c337a5160f99c7a8d492674320607ace42bc082edcf`.
  It adds cubic bipartite exclusions, including the order below 164
  bound. This version would have been missed by checking Hexagon alone.
* Compared records and available texts, including [de Vallibus](https://doi.org/10.5281/zenodo.24719655)
  on bridged versus 2-connected cubic finite thresholds,
  [Peiwei Wu](https://doi.org/10.5281/zenodo.25121782) on orders and
  circumferences with one defect, [Adrian Tušar](https://doi.org/10.5281/zenodo.24649874)
  on a finite length cutoff, [Ali Uyar](https://doi.org/10.5281/zenodo.24765073)
  on short diameters and forbidden induced paths,
  [Jonas Gebendorfer](https://doi.org/10.5281/zenodo.20788499) on a necklace
  amalgam, [Manuel Tröger](https://doi.org/10.5281/zenodo.24579634)
  on width thresholds, [Nostos](https://doi.org/10.5281/zenodo.24635956)
  on sufficiently large girth, [Michael Devine](https://doi.org/10.5281/zenodo.25075222)
  on the even-subgraph relaxation and [Jianming Wang](https://doi.org/10.5281/zenodo.21459884)
  on a graph-scheme reformulation. In particular a dyadic even
  subgraph can have more than one cycle.
* [Gulmohar, Theorem 5.2](https://doi.org/10.5281/zenodo.22697836)
  invokes a large grid minor to get a consecutive even interval of
  actual cycle lengths. Contractions do not preserve the length of
  a rerouting. Even subdivision of every edge of a grid into three
  edges retains the grid minor while making all cycle lengths multiples
  of three. That example has bivalent vertices, so it challenges only
  the cited lifting step. I found no use of the minimum-degree
  hypothesis to justify that step.

## General claims screened

* [Guillem Duran-Ballester, 20 August](https://doi.org/10.5281/zenodo.22019344)
  and the [author project's audit](https://github.com/FragileTech/hypostructure/blob/ce38eab15f90798d11e2455d7df769571e77e5fe/audits/erdos-64-red-team/lean-vs-paper-discrepancies.md)
  leave gaps in covering the residual cases and justifying descent.
  Audit nodes 82 and 348 concern independent payments and the smaller representative.
  The [eg20 audit](https://github.com/1337isnot1337/solved-conjectures/pull/1968)
  covers the [withdrawn Parobek proof](https://github.com/doublegate/Erdos_64/commit/afafdbbee229cf68bdb3f785bb6f02bfba6b1573)
  and other external claims. I use no asserted universal conclusion
  from those manuscripts.
* [Forrest Anderson, 31 December 2025](https://doi.org/10.5281/zenodo.18106719),
  Package C, pp. 7–8, does not justify the adjustments, termination
  and simple-cycle requirement. Knowing a 2-adic valuation does
  not determine that the odd factor is one. The similarly named
  [18169692](https://doi.org/10.5281/zenodo.18169692) concerns
  Erdős–Gyárfás–Pyber covering instead. [Songbin Wang, Corollary 5.2](https://doi.org/10.5281/zenodo.24247599)
  does not justify the claimed divergence control for the paths in the
  breadth-first search. [Charles Edou Nze, section 5](https://doi.org/10.5281/zenodo.22132318)
  explicitly leaves the question open.
* The [DataCite abstract of 18232846](https://api.datacite.org/dois/10.5281/zenodo.18232846)
  asserts that girth at least five forces an eight-cycle. Cubic graphs
  of girth greater than eight already disprove that assertion. The
  Zenodo record and latest-version check returned HTTP 410. For
  [ziko, 18008627](https://zenodo.org/records/18008627) the one public
  version returned no attached files, so its abstract could not be
  verified as a proof.

## Search scope and limits

The first 19:22–19:45 UTC sweep used the target name with and
without accents, minimum degree three, powers of two, two-pole,
two-defect, two-edge cut, two-terminal, separator, biconnected, and
`2609.28594`. The 19:45–20:18 extension included shifted dyadics,
`one-defect`, `block chain`, `seam`, `terminal`, `detour margin`,
`port path`, `SPQR` and searches on individual authors and projects.

* Compared the [arXiv literature](https://arxiv.org/search/?query=Gyarfas+power+cycles&searchtype=all),
  nearby statements such as [Lyngsie and Merker](https://arxiv.org/abs/1904.05076v2)
  on odd moduli for large 3-connected cubic graphs and [Narins,
  Pokrovskiy and Szabó](https://arxiv.org/abs/1408.5289v1) on
  degree-critical graphs with an edge-count assumption, and the
  bibliographies of the cited primary sources. Used Crossref,
  zbMATH and [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/S0012-365X%2896%2900173-2/citations?fields=title,externalIds,abstract&limit=1000).
  The 1997 citation feed returned 115 items, with 63 abstracts
  available. OpenAlex gave work IDs W2123293563 and W7214319329.
  Forward lookups were rate limited. New-paper indexing is incomplete.
* Queried GitHub [code](https://github.com/search?q=%22Gy%C3%A1rf%C3%A1s%22+%22two-terminal%22&type=code),
  [repositories including forks](https://github.com/search?q=%22Erdos64%22+in%3Areadme+fork%3Atrue&type=repositories),
  [issues and PRs](https://github.com/search?q=%22Gy%C3%A1rf%C3%A1s%22+%22block+chain%22&type=issues),
  histories, discussions, releases and active nondefault branches.
  Some large ranked responses were sampled. A later code search for
  `Erdos64 seam terminal` was rate limited. Searched 1,251 hash-checked
  Markdown, TeX and Lean sources from [Principia Math](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9)
  for the authors, identifier, 64 and cycle variants. This was text
  inspection only.
* Checked the [Omega preregistration](https://github.com/the-omega-institute/trureturing/issues/14778)
  on the bipartite bridge question, [formal-conjectures 8916](https://github.com/google-deepmind/formal-conjectures/pull/8916)
  and the [statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/64.lean),
  [lefttosolve 134885](https://github.com/lefttosolve2/open-math-agents/pull/134885),
  Mathlib name searches, [Lee Marshall](https://github.com/LeeMarshall1113/ai-math-results/releases),
  [Palomar](https://data.palomar-registry.org/api/v1/results?q=Gyarfas),
  [Justin Sun Prize](https://github.com/TheJustinSunPrize/awards/pulls),
  [OpenAI](https://github.com/openai/math/blob/main/CONTENTS.md),
  [mathdiscoveries](https://mathdiscoveries.org/), [aixiv](https://aixiv.online/),
  graph-theory-AI, 10m-u, count-ex-machina, and the DataCite prefix
  queries for ResearchGate, figshare and Valency Hub. The Ulam 64
  PDF and problem-a-day attempts returned 404. Public text and
  indexed records leave private work, unindexed revisions, some
  supplementary files and poorly indexed formulas outside this check.

The interval proof is written, with no independent review. As a
separate arithmetic cross-check, 890 synthetic charge families at
$p=2$ tested prefix selection and rounding. Of these, 315 triggered
the negative-excess contradiction, 213 the wide-case cost check,
and 356 passed both ring interval tests and full bitset coverage.
Six further families lacked a required ring interval, so the
implication did not apply to them. These are tests of integer
inequalities and sets, with no claim of graph realizability.

Run the [integer cross-check](check_two_vertex_intervals.py) with Python
3.14.6, using `python3 research/erdos-gyarfas-conjecture/check_two_vertex_intervals.py`
from the checkout root. The second parameter $p=3$ gave 311 negative
exclusions, 217 wide cost checks, 356 full interval checks and six missing
required intervals in 890 families.

## Short terminal unions, second screen

[Metric and parity arguments](SHORT-TERMINAL-UNION.md), checked
20:44–21:05 UTC on 12 December 2026. The relevant independent
literature includes the following.

* [David Eppstein, J. Michael McCarthy and Brian E. Parrish,
  1504.04931v1](https://arxiv.org/pdf/1504.04931v1), Section 4.
  Their greedy rooted cycle basis and consistent tie breaking already
  imply the short-path cycle-space and bipartition conclusions by a
  fresh two-edge return. The direct prefix argument in the note is
  included to keep that dependency transparent.
* [Petra M. Gleiss, Josef Leydold and Peter F. Stadler](https://statmath.wu.ac.at/papers/2001-05a.pmg-ley-pfs.pdf)
  on minimum path bases, [Yusuke Kobayashi and Sho Toyooka, METR 2015-19](https://www.keisu.t.u-tokyo.ac.jp/data/2015/METR15-19.pdf)
  on shortest nonzero paths, [Yutaro Yamaguchi, ISAAC 2016](https://doi.org/10.4230/LIPIcs.ISAAC.2016.63)
  on shortest disjoint paths and [Alpár Jüttner and coauthors,
  2308.12653v1](https://arxiv.org/pdf/2308.12653v1) on shortest odd
  paths with conservative weights. The present problem uses nonnegative
  unit weights, an unrestricted pairing of the two terminals with the
  feet, and a gap in the set of all simple terminal lengths.
* [EvanDashRust, short return core](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/short_return_core.md)
  is the closest direct overlap. Their gap hypothesis also rules out
  internal long paths. Here we drop that conclusion and bound outside
  ears at any gap, with a distance correction. I also compared
  [two fixed marks](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ShortestLinkageRigidity.md)
  and [derekszen's port spectra](https://github.com/derekszen/erdos-64/blob/cec563dd81a1c72563b47f01e3b460fa3d07da43/research/proof-attempts/structural.md).
  Further checks through [revision 44dac0cf67f6](https://github.com/EvanDashRust/Conjecture-Killers/commit/44dac0cf67f69934e433204d5091ca0e1f7219db)
  include the report on an [immediate predecessor at the detour
  margin](https://github.com/EvanDashRust/Conjecture-Killers/commit/53d3cd27a1f4).
  No reliance on the latter computer-assisted claim here.

Searches included [Hexagon Math](https://hexagonmath.org/api/v1/works?q=rooted%20cycle%20bases),
[Zenodo](https://zenodo.org/api/records?q=%22rooted%20cycle%20bases%22&size=20),
[DataCite](https://api.datacite.org/dois?query=%22rooted%20cycle%20bases%22),
OpenAIRE, Crossref, indexed full text and GitHub issues, commits and
code. Terms included `shortest odd path`, `shortest non-zero path`,
`bipartite union`, `parity paths`, `shortest cycle through an edge`,
`rooted cycle basis`, `length-bounded path`, `cycle space`, `terminal
gap` and combinations with `Gyárfás`, `dyadic` or `Erdos64`. Hexagon's
`shortest paths` hits concerned other algorithms. Zenodo's `Gyarfas`
and `parity` returned four records including the spectral-motivic
claim in the earlier audit. OpenAlex rate limited a further request.
Search results are incomplete. No novelty determination.

The [short-union checker](check_short_terminal_union.py) ran with
Python 3.14.6. From the repository root run
`python3 research/erdos-gyarfas-conjecture/check_short_terminal_union.py`.
For each order two through six it enumerates all labeled simple graphs
with two fixed distinct terminals, which suffices by relabeling. Of
33,866 graphs, 31,192 had connected terminals. It tested 205,103 edge
thresholds and 93,261 distinct length thresholds with a nonempty union.
At 34,661 thresholds the parity was constant. For 169,713 exterior
ears, the metric correction was positive in 151,381 cases and the
corrected bound was exact in 72,309 cases, including 10,352 at the
basic gap. All assertions passed. The checks are independent of the
minimum-obstruction hypotheses and do not certify the conjecture.

## Balanced cuts and branches

[Working argument](SEPARATOR-PASSAGES-EG07.md) and
[finite checks](check_separator_passages_eg07.py). This 12 December
2026 UTC extension reuses the screen above and focuses on combining
separators, ordered disjoint paths and the cost of sibling subtrees.

* [eg05, Theorem E](https://github.com/1337isnot1337/solved-conjectures/blob/752e579d5b3b8596d22ec48c1039d9f8285c4c50/research/erdos-gyarfas-conjecture/VARIABLE-EXPANSION-CUTS.md)
  charges edge losses, defects and leaves. [eg17 on rooting on a
  longest cycle](https://github.com/1337isnot1337/solved-conjectures/blob/96fc694bdbb93c5bdb7767a83d79ca1d08255c3c/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md)
  controls paths to deep vertices in terms of degree and treewidth.
  Neither bound chooses many cheap nested cuts.
  [eg10](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md)
  gives the sharper count for connected four-port chains.
  [eg16](https://github.com/1337isnot1337/solved-conjectures/blob/d72fba2a3687eac2480aabee94fadececed33c28/research/erdos-gyarfas-conjecture/EG16-DYADIC-ENTROPY.md)
  states the numerical conditions used here. Compare also
  [eg11](https://github.com/1337isnot1337/solved-conjectures/blob/3f12cbcbffbafcf009adab0e2199bb9d987f9591/research/erdos-gyarfas-conjecture/DFS-COMMON-CYCLE.md)
  on simultaneous changes through specified rims. The nested cuts
  here need no common rim structure. The branching proof places an
  exact length by crossing it on one fixed cyclic order of blocks.
* [Sandi Klavžar, Lemma 4.2 and Theorem 4.3](https://users.fmf.uni-lj.si/klavzar/preprints/ColorGasketFinal.pdf#page=10)
  gives Hamiltonian paths between extreme vertices and a unique
  Hamiltonian cycle of the three-peg Hanoi graph. For related metric
  work see [Dan Romik](https://doi.org/10.1137/050628660). The recursive
  graph, the corner distance and its Hamiltonian traversal are old.
  [Chiba, Ota and Yamashita, 2008.09783v1, Theorem 3](https://arxiv.org/pdf/2008.09783v1#page=3)
  supplies the path pair in each bottom piece, including when other
  vertices have large degree.
* EvanDashRust's [heterogeneous substitutions](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/HeterogeneousThreePoleGrowth.md)
  already settle full-depth substitutions by arbitrary bounded cubic
  templates, including an avoided edge. Their [irregular-depth note](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/IrregularThreePoleCost.md)
  compares extreme costs under nonuniform branching. See also the
  [two-passage switches](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/StripDifferenceBound.md),
  [arbitrary rails](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ArbitraryRailRungTheorem.md)
  and [weighted turns](https://github.com/EvanDashRust/Conjecture-Killers/blob/e155a5d33448fb81bd477a235b8a9efe9bbf1197/Research/Erdos64/work/astra63/menu_switches.md).
  The last assumes uniformly available bounded sets with doubling
  and difference gcd one at distinct sockets. The scope here is one
  triangular region, with a quantitative depth bound in terms of
  the **mean** bottom order. The bottom pieces can have unbounded
  orders and need only have high degrees off the marked ports.
  There is no avoided-edge conclusion. Checked the nondefault branch
  through [4d67fc7b1547](https://github.com/EvanDashRust/Conjecture-Killers/commit/4d67fc7b1547)
  including the three-bivalent detour claims below a minimum order.
  Those computer-assisted comparisons are not inputs.
* [rosharma719, PR 5](https://github.com/rosharma719/erdos64/pull/5)
  lists a conjectural classification of subcubic three-port graphs
  and a computed closure starting at single vertices. [gsidoine,
  PR 13](https://github.com/gsidoine/rewriting-graph-conjectures/pull/13)
  uses an exact three-edge cut identity and port permutations.
  Neither PR claims the mean-order statement for arbitrary bottom
  graphs. No exhaustive classification is assumed here.
* The [Hobbs proof receipt](https://github.com/isitsolved/lean-receipts/blob/1e9f657d38bb13e57b518c612401f2ee29326a87/receipts/e829de4b92e0-hobbs-lean-round2-claw-free-power-cycle/receipt.json),
  located by eg10, reports acceptance for claw-free graphs. I read
  its statement and did not run Lean. The edge-cost example has
  many triangles. The theorem allows all the bottom pieces to
  have claws. Neither the triangles alone nor the claw-free case
  is a new discovery here.

Between 21:30 and 22:06 UTC the [issue](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7660398211),
related draft PRs and both branches were revisited at main
`4480a4d4a` and research `3f910de37`. Searched within the cached
public work and refreshed the active GitHub branch, issues, PRs and
repository results including forks. Terms included `ordered rails`,
`disjoint passages`, `three-pole`, `separator chain`, `treewidth`,
`Hanoi`, `Sierpinski` and `Erdős–Gyárfás`. Some GitHub code searches
returned 429. [Hexagon metadata](https://hexagonmath.org/api/v1/works/2612.01080)
still listed 2612.01080v1 with the same 26 pages and PDF checksum.
Rechecked [Fang on Zenodo](https://zenodo.org/api/records/25118064/versions/latest),
version 2.0.0. Additional [Hexagon](https://hexagonmath.org/api/v1/works?per_page=100&q=balanced%20separator)
queries included `disjoint paths`, `cycle length`, `recursive substitution`,
`power of two cycles` and `independent detours`. Zero results even
for some name variants limit what can be inferred from the index.

The [DataCite](https://api.datacite.org/dois?query=%22Hanoi%20graph%22%20OR%20%22Sierpi%C5%84ski%20graph%22),
[Zenodo](https://zenodo.org/api/records?size=20&q=Gyarfas%20AND%20%28detours%20OR%20separator%20OR%20treewidth%20OR%20linkage%29),
[OpenAIRE](https://api.openaire.eu/search/publications?format=json&keywords=Sierpinski%20graphs%20cycles%20Hamiltonian)
and Crossref extensions combined the graph names with `treewidth`,
`separator`, `detour`, `Hamiltonian`, `3-cut`, `three-terminal`,
`vertex substitution` and `cycle length`. The Zenodo cut query
returned Gulmohar and Tröger, discussed above. The additional DataCite
search with the conjecture names and three-pole, Hanoi, Sierpinski,
3-cut or vertex substitution returned two Tait-uncolorable graph
records. The indexed Hanoi results and manuscripts checked did not
establish the mean-order implication in this screen. Coverage remains
incomplete. No priority inference is made.

The checker runs with standard Python 3. On CPython 3.14.6, an
independent cut-space test found 7, 25, 79, 241, 727 and 2,185 cuts
of order three at depths one through six, exactly the predicted sets.
It tested the distances in each descendant. In 120 smaller seeded
experiments with mixtures of triangles, complete graphs on four
or five vertices and complete bipartite graphs with three vertices
per class, the three reference parities always summed to zero
modulo two. The reserve needed 55 parity repairs. In 99 experiments
it could pay every possible forward jump in the chosen order.
The construction produced 109 simple cycles in all, with 5 of length
256, 56 of length 1024 and 48 of length 4096. The code checks the
edges and distinctness of each recovered cycle. Eleven short examples
had insufficient reserve for the selected crossing. These are tests
of the construction **below** the theorem's depth requirement, with
a small reserve in place of its sufficient size. They are neither
failed instances of the theorem nor tests of general dyadic exclusion.

## Fan packing and ordered exchanges

[Proof](FAN-COVERS-EG07.md) and [checker](check_fan_covers_eg07.py).
Focused update on 12 December 2026 UTC to the earlier screens.

* [eg17](https://github.com/1337isnot1337/solved-conjectures/blob/96fc694bdbb93c5bdb7767a83d79ca1d08255c3c/research/erdos-gyarfas-conjecture/EG17-CYCLE-ROOTS.md)
  gives the one- and two-tripod switches, the cuts of a decomposition
  and the original width-dependent deep-vertex separator. The bound
  here uses a different passage from disjoint fans to a path separator.
  [eg20](https://github.com/1337isnot1337/solved-conjectures/blob/8d6fcc317ba87e8021dcc66e7e7588b3faaea94a/research/erdos-gyarfas-conjecture/DETOUR-MATRIX-EG20.md)
  gives two simultaneous exchanges, the recurrence for pairs and the
  $`3/2`$ exponent. The elementary three-fan switch and Hall assignment
  here provide another input to that argument. The weaker $`5/3`$
  proof via a bipartite subgraph is included to isolate the effect
  of the simultaneous exchanges. Compare [eg09](https://github.com/1337isnot1337/solved-conjectures/pull/1973)
  on attachment gaps and [eg05](https://github.com/1337isnot1337/solved-conjectures/pull/1987)
  on the question allowing loss of old cycle edges.
* [Claus, Joret, Rambaud and Robinson, Theorem 1, v1](https://arxiv.org/pdf/2607.26638v1)
  pack or hit tree minor models with **every** branch set meeting
  a specified set. [Hodor, La, Micek and Rambaud, Theorem 7, v3](https://arxiv.org/pdf/2404.17306v3)
  control rooted pathwidth by an excluded rooted forest. Our centre
  must be the branching vertex itself in a second prescribed set,
  and the separator sought meets even single paths. Neither a
  connected branch set containing the centre nor a set meeting all
  fans automatically gives that conclusion.
  [Chasing Tripods to Obtain a Rooted Subdivision, section 2.2](https://doi.org/10.1137/23M157082X)
  uses “triad” for a three-fan and “tripod” for a different object.
  [Google DeepMind's fan augmentation](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SimpleGraph/GeneralizedConnectivity/FanAugmentation.lean)
  concerns a fixed centre. The rank used here is ordinary
  vertex-disjoint linkage rank. All closure facts used are proved in
  the note.
* [Wu and Peng, v1.0.0](https://doi.org/10.5281/zenodo.25121782)
  (both authors as on the PDF) give ear and circumference bounds for
  the four forbidden lengths through 32.
  [Gülebay, v1.0, English PDF, Theorem 4](https://doi.org/10.5281/zenodo.24839927)
  assumes a claw-free cubic graph with a sufficiently long cycle.
  [Wu and Peng, v1.22.0](https://doi.org/10.5281/zenodo.24640263)
  study Pósa rotations in cubic Cayley graphs.
  [EvanDashRust on bounded sites](https://github.com/EvanDashRust/Conjecture-Killers/blob/c9b85ce2d9d78f017f85e53903e155e201aa5384/Research/Erdos64/work/astra63/bounded_sites.md)
  uses a quotient girth condition and
  [the subsequent packing argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/3093e2eaaee76513d760d53d9d1f561a2c12a0f6/Research/Erdos64/work/astra63/rank_packing.md)
  uses cycle rank in bounded subgraphs. This differs from the
  path rank of a set of prescribed centres.
* Additional search terms included “packing disjoint fans”, “gammoid”,
  “rooted subdivision”, “vertex-disjoint tripods”, “longest cycle”,
  “ordered chords”, “cycle exchange” and “prescribed matching”.
  [Hexagon](https://hexagonmath.org/api/v1/works?per_page=100&q=disjoint%20paths)
  returned four records for “disjoint paths” and one unrelated record
  for “longest cycle”, none for “tripods”, “rooted minors”,
  “gammoid”, “ordered chords” or “cycle exchange”. [DataCite](https://api.datacite.org/dois?query=%22longest%20cycle%22%20AND%20%22Erd%C5%91s-Gy%C3%A1rf%C3%A1s%22),
  [Zenodo](https://zenodo.org/api/records?size=20&q=%22longest%20cycle%22%20AND%20%28tripod%20OR%20%22chords%22%20OR%20%223-connected%22%20OR%20distance%29),
  [OpenAIRE](https://api.openaire.eu/search/publications?format=json&keywords=graph%20packing%20disjoint%20fans%20terminals)
  and Crossref searches returned the above related works or results
  with different targets. The Zenodo queries needed a retry at size
  20. [GitHub code](https://github.com/search?q=%22disjoint+fans%22+%22paths%22&type=code)
  returned 12 hits, including the fixed-centre lemma above, Hadwiger
  work on plane torso faces and path vector counts for Erdős 571.
  “Tripods” with “longest cycle” returned five code hits including
  a cycle survey using tripods in a tree decomposition problem.
  The two issue hits with this conjunction were in this project.
  Also checked indexed discussions for “disjoint fans” with “graph”
  and repositories for “ordered chords” with “graph”. These are
  bounded keyword and citation checks. Search omissions, terminology
  differences and concurrent research preclude a priority claim.

With CPython 3.14.6, the checker considered all labelled graphs on
four through six vertices for a fixed terminal set of each possible
size from three to one below the order (other choices follow by
relabelling), 600 seeded graphs on eight through eleven vertices
and two constructed cases. Across 101,018 graph/terminal choices
it tested all 119,653 nonempty admissible centre sets, including
two uses of an arbitrary exit, four uses of the other exit rule
and 44 instances with multiple adjacent classes in the final
argument. For the ordered exchange test all local orders on three
rows were generated by inserting columns. Any exchange available on
a prefix still works after further columns. The numbers of surviving
extensions for one through five columns were 6 of 6, 51 of 288,
133 of 8,262, 37 of 51,072 and 0 of 27,750. The hand argument
does not rely on these enumerations.

## Ordered paths and two copies

[Proof](LAYERED-PATHS-EG07.md) and
[checker](check_layered_paths_eg07.py). Focused 12 December 2026
UTC extension of the fan screen. The target here is the family of
ordered graphs excluding connected exchanges on **two disjoint
cycles of the same bounded even length**. No global ordering of
edges or compatibility of local orders is assumed.

* The even-to-next-odd test and the idea of combining two exchanges
  come from [eg20](https://github.com/1337isnot1337/solved-conjectures/blob/8d6fcc317ba87e8021dcc66e7e7588b3faaea94a/research/erdos-gyarfas-conjecture/DETOUR-MATRIX-EG20.md),
  who treats pairs of two-edge paths and compares repeated symbols.
  See also [Nivasch, v3](https://arxiv.org/pdf/0807.0484v3) on
  Davenport–Schinzel sequences and formations. Here both the
  interleaving and the count change. The new argument uses two copies
  of a cycle on path layers, a parity correction and an exclusion of
  an ordered pair of interval tuples. No bound on formations is used.
* [Conlon, Janzer and Lee, v2, section 6](https://arxiv.org/pdf/1903.10631v2)
  use counts with fixed endpoints on every proper subpath to extract
  internally disjoint paths in subdivision problems. This is the
  multiplicity argument used above. [Conlon, v2](https://arxiv.org/pdf/1411.0856v2)
  concerns the size attainable when few paths of specified length
  link each pair, in the setting of ordinary theta graphs. A pair
  of internally disjoint paths alone need not give a connected
  exchange with the imposed orders.
* [Methuku and Tomon, v1](https://arxiv.org/pdf/1908.03189v1) study
  forbidden zero-one matrices and bipartite ordered graphs.
  [Janzer, Janzer, Methuku and Tardos, v1](https://arxiv.org/pdf/2411.07188v1)
  bound the total size of lists in which no triple occurs in the
  same order twice, with applications to a particular edge-ordered
  four-cycle. Our word test has different hypotheses. In particular
  the vertices themselves are ordered cyclically, each has its own
  order of incidents and the test uses general even subgraphs.
  [Edge-ordered forests](https://arxiv.org/abs/2206.12979) have
  a different containment condition. Forests themselves cannot
  contain a nonempty even selection.
* Searches included “ordered paths”, “ordered bipartite”, “ordered
  cycles”, “theta graphs”, “intersection-reverse”, “formation-free”,
  “prescribed edges”, “extremal”, “bounded endpoint multiplicity”,
  “proper subpaths” and “admissible paths”. [Hexagon](https://hexagonmath.org/api/v1/works?per_page=100&q=ordered%20graph)
  gave one work on non-nested matchings for “ordered graph” and no
  works for “ordered cycles” or “multi-dimensional permutation”.
  [DataCite](https://api.datacite.org/dois?query=%22intersection-reverse%22)
  identified the related Janzer et al. records above.
  [Zenodo](https://zenodo.org/api/records?size=20&q=%22ordered%20cycles%22%20OR%20%22ordered%20bipartite%22)
  returned no hits for this disjunction, and the ordered graph
  extremal query gave two records. Also queried OpenAIRE and Crossref.
  The [GitHub code search](https://github.com/search?q=%22connected+exchange%22+%22tripods%22&type=code)
  with “connected exchange” and “tripods” returned one physics digest
  after a rate-limit retry. The combination of “Erdős-Gyárfás” with
  “ordered paths” had no hits. Screened indexed issues and PRs for
  “ordered bipartite” with “extremal” and “cycle”, and repository
  results for “intersection-reverse”. These checks are incomplete,
  particularly for non-default branches, synonyms and ongoing work.
  No claim of priority.

On CPython 3.14.6 the checker fixed one circular order and varied the
other cycle up to direction, with every choice of ports. The numbers
of cases on three through seven sites were 8, 48, 384, 3,840 and
46,080. Of these 50,360 cases, 23,599 used the extra parity mark.
It checked the resulting graph on all ports directly. In a separate
test it used every within-layer comparison and relative order for
path lengths two through six with one seeded layer permutation
each, then 100 seeded cases at each length 10, 25, 64, 128.
All 5,856 cases produced one circuit in the expanded word, including
2,829 parity corrections. These checks concern the circuit construction.
They do not exhaust the counting argument or certify an unrestricted
solution.
