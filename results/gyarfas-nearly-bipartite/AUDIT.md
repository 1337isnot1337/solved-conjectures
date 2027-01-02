# Source and verification record for the five-vertex bound

**12 December 2026.** The [written argument](PROOF.md) with two finite checks claims the full bound. This is the authors' own audit. It has not received independent mathematical review or refereeing. A partial [Lean formalization](FORMALIZATION.md) came later. The [owner's review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies at the time of this record.

## Target and credit

András Gyárfás, [*Fruit Salad*, Electronic Journal of Combinatorics 4 (1997), R8, p. 2, Conjecture 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v4i1r8/pdf#page=2), [DOI](https://doi.org/10.37236/1293). The property on sets of $2t$ vertices is equivalent to the floor-half condition on arbitrary sets by dropping one vertex of an odd set. The target is a set of **vertices** of size at most five meeting every odd cycle. Theorem 1 of the same paper characterizes the class. We only need the easy forbidden-subgraph direction, proved at the start of the argument.

Gyárfás restates this as [*Problems and memories*, Section 3.5, Conjecture 10](https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf#page=7), proposes a five-by-five example and reports an expectation of Molloy and Reed without a worked-out proof. [Reed's theorem](https://doi.org/10.1007/s004930050056) establishes bounded deletion for the more general Erdős–Hajnal question with an additive deficit. We address the sharp constant for zero deficit only. There is no claim here about optimal constants for positive deficits.

This is a continuation of [issue #808](https://github.com/1337isnot1337/solved-conjectures/issues/808) in Cinna Davis's collection. The projective reduction, finite bound and grid certificate are the earlier [partial publication](https://github.com/1337isnot1337/solved-conjectures/pull/863). The present argument adds [the disk proof for the minimal embeddings](https://github.com/1337isnot1337/solved-conjectures/commit/a9c64605e1a83acf622a4a1e9e2d4223baa95853), the analysis of nonconstant tree expansions and the exchange. The exploratory approach by six chords is unnecessary. The proof was developed with AI assistance.

The [sharpness section](PROOF.md#sharpness) distinguishes the grid idea from the literal horizontal-only subdivision in that later account. For each coordinate convention it gives a violating vertex set. Direct independent-set recursion, branching on exclusion of a vertex or selection of it with deletion of its closed neighborhood, also gave 19 on 40 vertices and 12 on 26 vertices. The repaired example subdivides every ordinary edge once. As an additional check, the 25 choices of a row and a column gave 21 distinct odd cycles (the middle one occurs five times), covering all 677,040 possible four-vertex deletion sets on its 65 vertices. The written lower-bound argument is independent of these calculations.

## Dependencies and checks of the deductions

* [Slilaty, Theorem 1.2](https://doi.org/10.1016/j.jctb.2006.10.002), [author manuscript](https://www.academia.edu/390665/Projective_Planar_Signed_Graphs_and_Tangled_Signed_Graphs). We checked the balanced-side thresholds 2, 3 and 5. The [reduction](core.md) produces a connected signed graph with neither disjoint negative cycles nor a balancing vertex. Replacing a balanced side by a tree preserves the transversal number even when one of the deleted vertices is internal to the tree. At most three attachment points allow a single extra boundary deletion after a common bit flip.
* [Randby's theorem](https://doi.org/10.1002/%28SICI%291097-0118%28199706%2925%3A2%3C153%3A%3AAID-JGT7%3E3.0.CO%3B2-L), as stated in [Mohar, Theorem 4.3](https://users.fmf.uni-lj.si/mohar/Reprints/1997/BM97_MS47_Mohar_FaceWidth.pdf#page=12). Both the number of edges and the star-triangle equivalence are used. The width calculation is justified for these signed embeddings in the [finite reduction](finite.md). The checkerboard argument uses the arrangement only after passing to a minimal embedded minor.
* [Lam, arXiv:1402.6261v4](https://arxiv.org/pdf/1402.6261v4), Section 2.5, Theorem 2.13, Proposition 4.4, Corollary 4.18, Theorem 5.28 and the proof of Theorem 5.32. The [disk criterion](eleven.md#a-disk-routing-fact) compares the medial matching to that of the desired partition. Replacing the number of internal pairs by the number of ends leaving the interval reverses the inequality. Unused nodes are singleton parts. The two diagonals used to make a tripod need only be routable one at a time.
* Sign checks matter at the ends of paths. Only a label-zero edge can be contracted in the minimality argument that lifts a signed subdivision. The second forest in the [exchange](PROOF.md#exchanging-a-split-with-a-crossing) is an unsigned minor model, with every label still read in the original graph. A gate fixes a bit by choosing an actual tree median. At an interior tripod the median bit is free and there is a path list for each value.
* The split enumeration admits an overestimate of the possible configurations. The two restrictions applied to pairs of sites are necessary on every retained subset, so accepting impossible configurations cannot omit a counterexample. At the end the two intervening edges appear in reverse order in the other model. This uses the uniqueness of the split on **both** partner lines.

## Reproduction

Run these commands from the repository root with ordinary Python assertions enabled. Only the standard library is required.

```sh
python3 results/gyarfas-nearly-bipartite/check_eleven.py
python3 results/gyarfas-nearly-bipartite/check_splits.py
python3 results/gyarfas-nearly-bipartite/check_grid.py
```

On homelab with Python 3.12.3 the [first check](check_eleven.py) verified four path lists. Of 2,048 words the first tests leave 22 with one odd edge and 22 with three, the latter excluded by the tripod. The [second check](check_splits.py) verified respectively 3,200, 4,224, 3,744, 1,888, 4,224 and 2,560 local cases for the six rows. It visited 200,446 normalized site sets including repetitions, using 1,024 bit assignments per set. It reproduced all seven words, checked the path witnesses and reflection and found odd crossing indices zero and two in the last word. The search for the tests used a Boolean solver. Reproduction uses direct enumeration and explicit paths. The geometry and the last contradiction are proved in writing.

The older [grid check](check_grid.py) verified 68 subdivisions, 408 paths, 136 forbidden patterns and a 247-node search. This check concerns the earlier special case only.

## Bounded earlier-resolution search

Before taking up the released target and again before publication we looked for Gyárfás or Gyarfas, *Fruit Salad*, the DOI, both statement numbers, vertex deletion to bipartiteness, independent sets of half the order, odd-cycle transversals, the two-disjoint-odd-cycles exclusion and totally odd subdivisions. In both permanent branches, issues and pull requests the matching entry was the partial result above. Other questions from the paper, including path coloring, have different conclusions. The near-bipartiteness in Rödl's work associated with [Erdős problem 1092](https://www.erdosproblems.com/1092) measures edge deletion on subgraphs.

We checked the author site and later accounts, indexed papers and arXiv, the 19 Semantic Scholar citing records returned for the DOI with available abstracts, DataCite including Zenodo, figshare, ResearchGate and Valency Hub, and targeted GitHub searches. We searched the Omega tracker and its development records, Principia Math, Lee Marshall's results and releases, Formal Conjectures, Mathlib, personal proof repositories, Open Math Agents and Justin Sun Prize submissions. Further checks covered Hexagon, Palomar, the OpenAI manuscript index, Math Discoveries, graph-theory-AI, the 10m-u catalogue, Count Ex Machina, Erdős Problem a Day, aixiv, Wikipedia and indexed forum and social posts.

No earlier full resolution was found. This is a bounded search. OpenAlex's forward-citation query was rate-limited. Some sources exposed only metadata or indexed excerpts. Direct forum searches were incomplete and repository searches used snapshots and search indexes. This is a named conjecture from the paper, with no identified numbered Erdős entry of its own. No priority claim is made about inaccessible manuscripts or private work.
