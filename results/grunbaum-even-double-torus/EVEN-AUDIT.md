# Source comparison and verification

11 December 2026 · [Review tracker #1598](https://github.com/1337isnot1337/solved-conjectures/issues/1598)

## What is being answered

The question is the double-torus entry at representativity two in [Kotrbčík, Matsumoto, Mohar, Nakamoto, Noguchi, Ozeki and Vodopivec, Table 1, p. 3](https://tgt.ynu.ac.jp/ozeki/2015KMMNNOV.pdf#page=3). The authors' manuscript is dated 4 May 2017. Its SHA-256 digest is `39b5af693f8beca3c22aa667d2d33a1ecdc29995152007104e72cf4a758165f4`. See the [journal version, JGT 87 (2018), 475–491](https://doi.org/10.1002/jgt.22169). Section 2 permits parallel edges. The example has width exactly two, so it answers both the fixed-width and at-least-two readings. The same authors' Proposition 20 gives existence on all the other surfaces with finite entries in our table.

The original simple triangulation problem is separate. [Ulrigg, §1](https://arxiv.org/abs/2612.12823v1) treats orientable genera three and four, and identifies genus two as outstanding. Our examples are outside that simple case, tracked separately in [#1342](https://github.com/1337isnot1337/solved-conjectures/issues/1342). The [width threshold for four vertex colors](https://github.com/1337isnot1337/solved-conjectures/issues/1494) is also a distinct question. A proper four-coloring suffices for a Grünbaum coloring, but failure of four-colorability alone does not prove failure of the edge-coloring.

## Earlier embeddings and search limits

The abstract graphs are classical. [Orbanić et al., pp. 92, 95–96](https://hrcak.srce.hr/file/1435#page=5) distinguish the 19- and 20-matching graphs. They exhibit a torus embedding of the former with pentagons and a double-torus embedding of the latter with odd faces. Neither is an even double-torus map. The weak-snark enumeration in [Brinkmann et al., Table 2](https://arxiv.org/pdf/1206.6690#page=8) counts abstract graphs. We use it as a published computer-assisted input. The [map classification](MAPS.md) imposes additional conditions on facial cycles, parity and surface.

I checked the original [source investigation](https://github.com/1337isnot1337/solved-conjectures/blob/953c23db6add81f639fb3349efc40930e293ebe5/research/grunbaum-double-torus/SOURCES.md) and repeated searches for the title, DOI, authors, Blanuša and Blanusa, snarks, even maps, strong embeddings, even cycle double covers, representativity two, minimum order, double torus and nonorientable triangulations. I checked the author's PDF, the 2004 face lists, citing records from Semantic Scholar and OpenCitations, arXiv, Crossref, DataCite including Zenodo and figshare, indexed web and project records, public theorem repositories, problem indexes and AI proof registries. Both project catalogues and the open and closed issue and PR searches led back to the original manuscript in #1342 and the handoff from #1494. Other Blanuša matches included domination results about the abstract graphs. I found no prior resolution of the cell or the surface-by-surface minima. This evidence is bounded. Some OpenAlex citations and a Crossref query were rate limited. The publisher and ResearchGate denied direct downloads, so the mathematical checks use the authors' and journal archive copies cited above.

## Attribution and review

Cinna Davis directed the research. An earlier OpenAI Codex session supplied the [seven oriented cycles, coloring obstruction and double-torus lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/953c23db6add81f639fb3349efc40930e293ebe5/research/grunbaum-double-torus/EVEN.md) and [first verifier](https://github.com/1337isnot1337/solved-conjectures/blob/953c23db6add81f639fb3349efc40930e293ebe5/research/grunbaum-double-torus/check_even.py). A second session reviewed the construction and reductions, replaced the last parity argument by counting discarded vertices, and developed the general minima and equality cases. The original audit was a self-review. The [Lean verification](FORMALIZATION.md) now covers the explicit combinatorial example and the obstruction to coloring it. The topological interpretation, minimality and classification remain outside Lean.

- The direct coloring obstruction uses both sides of the four-edge cut. The two possible equality patterns extend to one or the other Petersen graph. The dual triangle corners are distinct because each cubic facial walk is a simple cycle.
- One must allow odd degrees during reduction. At a digon the two edge identifications account for the full incidence correction. The parity argument for a single discarded vertex uses evenness at that vertex before the cut. A cut with no discarded vertices preserves parities without any evenness assumption.
- The two maps of the 19-matching graph on the orientable double torus are labeled differently and lie in the same automorphism orbit. Comparing only face lengths would not establish uniqueness. The new exact cover calculation checks every angle at each cubic vertex and then tests orientability by propagation across shared edges.
- For the projective-plane summand the contraction keeps parallel edges arising from common neighbors outside the two contracted faces. For the connected sums the colors on each separating triangle are forced to be distinct by the Klein-group sum. All seed digons used to witness width survive the gluings.

## Reproduction

Run these commands from the package directory with Python 3.12 or later. They use only the standard library.

```bash
python3 -I -B check_even.py
python3 -B check_minima.py
```

[The first verifier](check_even.py) checks the explicit surface and essential digon, the two Petersen completions, all 19 perfect matchings and all 512 Petersen rotation choices up to reversal. [The second](check_minima.py) checks both weak snarks, 52 Petersen cycle systems and 94 and 140 even cycle systems on the two larger graphs. It computes automorphism orbits and verifies the displayed examples. Neither checker regenerates the published list of all small abstract weak snarks.

I also cross-checked the orientable counts using a different enumeration. At each 18-vertex graph I fixed the cyclic order at vertex zero after relabeling and examined both choices at each of the 17 other vertices. Tracing the directed-edge orbits and rejecting odd or nonsimple facial walks gave 2 labeled maps of genus two and 16 of genus three on the 19-matching graph, none on the 20-matching graph. Rooting at every directed edge in each orientation and renumbering neighbors in cyclic discovery order gave the same one and four isomorphism classes. This was a second algorithm in the same session.
