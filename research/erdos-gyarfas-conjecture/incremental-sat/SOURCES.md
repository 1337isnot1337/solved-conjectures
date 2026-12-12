# Source and overlap screen, 12 December 2026 UTC

This is a bounded screen for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)
and the [diameter-four proof](README.md). The search target is a **simple**
cycle of length 4, 8, 16, 32, … in a nonempty finite simple graph of
minimum degree at least three. Diameter four places no bound on the
maximum degree. A solution of the general problem would also settle this
case. A claim about walks, exact degree three or fixed order alone would
not. I found no checked general resolution in this screen.

## Closest work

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
  closes the cases with unrestricted degree profiles, including starting
  girths three, five and six.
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
  other hypotheses. The project's [abelian covers](../../../results/erdos-gyarfas-abelian-covers/README.md)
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

## Search record and limits

[Query ledger](queries.tsv) gives UTC times, public URLs with exact
parameters and response hashes for a reproducible subset of the screen.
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
`4480a4d4` and research through `7e56a264`, the linked work in #296,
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
