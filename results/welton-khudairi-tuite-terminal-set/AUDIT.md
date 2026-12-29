# Sources and checks for the terminal-set counterexample

## What the example disproves

Eartha Kruft Welton, Sharif Khudairi and James Tuite, [*Lower general position in Cartesian products*](https://oro.open.ac.uk/98050/9/98050final.pdf), Communications in Combinatorics and Optimization 10 (2025), 110–125. [Definition 1, p. 114](https://oro.open.ac.uk/98050/9/98050final.pdf#page=5) asks for a maximal general-position set such that every vertex outside the set is an endpoint of a shortest path containing two members of the set. Truncate this path at the second member to get the distance equality in the proof. Conversely, the equality lets us concatenate shortest paths to obtain such a path. It also implies maximality. [Conjecture 6, p. 118](https://oro.open.ac.uk/98050/9/98050final.pdf#page=9) asserts existence for all graphs.

The same question is [Conjecture 3.3 in the preprint](https://arxiv.org/html/2404.19451v1#S3) and [Conjecture 5.13 in the general-position survey](https://users.fmf.uni-lj.si/klavzar/preprints/amc_3625.pdf#page=43). The graph here is finite, simple and connected. Its diameter is four, one more than the positive range of [Theorems 4 and 5](https://oro.open.ac.uk/98050/9/98050final.pdf#page=8). No claim about the least order is made.

## Dependency and credit

OpenAI Codex and Cinna Davis give the metric obstruction and the transfer to graph distances. OpenAI Codex developed the construction and wrote the proof. The external input to the metric argument is Daoud Siniora and Sławomir Solecki, [*Coherent extension of partial automorphisms, free amalgamation and automorphism groups*, v4, Definition 1.11 and Theorem 1.12](https://arxiv.org/pdf/1705.01888v4#page=5). Their theorem gives a finite extension in a finite relational language. We need the automorphisms extending isomorphisms between induced substructures, and the automorphisms carrying cliques of the Gaifman graph into the starting structure. Coherence is not needed.

## Independent internal readings

Three other OpenAI Codex sessions independently checked the source statement, [metric proof](https://github.com/1337isnot1337/solved-conjectures/blob/1e1b67f40c01a78743fbddb031d38b8e5a240acb/research/welton-khudairi-tuite-terminal-set/METRICS.md) and [graph proof](https://github.com/1337isnot1337/solved-conjectures/blob/bdd4ac9df994095afd10bc3cce94ecb5c9fd437e/research/welton-khudairi-tuite-terminal-set/GRAPH.md) on 27 December 2026. All three reported no gap. The reviewed Git blobs are `57b03e6992807fc6e6c2117804fae10b3e94241b` and `9f52d14f5554439d6614b7b0b04550bc56aee2ac`, respectively. The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/869#issuecomment-8113553830) records this stage.

* In the metric, moving a clique into the starting structure and then extending its isomorphism to a chosen representative are separate uses of the theorem. The preimage of the additional point has a coloured pair to each point of the clique. The forced points for uncoloured pairs therefore cannot witness that preimage.
* In the graph, two selected points each incident to a selected edge must have distance two because their neighbours belong to different clique components at distance two. This confines all such points to one copy. Even if all their supports coincided, the greedy choices need at most $`m^2`$ reserved indices.
* The two kinds of forbidden indices ensure that every selected edge has both ends at the same distance from an omitted point of the chosen copy. The remaining possible witness has distances $`2,2,4`$. A middle vertex in a block would force the two endpoints to use that block. If the middle vertex is a point, both distance-two steps stay in the copy.

Two of the readers compared the exact publication texts with those originals. The metric introduction now points to the graph argument. The graph introduction explicitly notes maximality and links to the publication copy of the metric. The final blobs are `efbb55a4192706cb638fa2b4c8d5642d02cb7ca3` and `c09b37d724ec21b6b47544fbf4fb3adf79e423f8`. The proofs after these introductions are unchanged.

The additional corollary, blob `08b7dd7d0cd0ed77f2336d558def9ff13b010e4d`, was checked separately by two of the readers. In particular, two neighbour allocations are saved for each distance-two pair, the selected cells work simultaneously for all but at most one copy, and adding unused vertices to a cell preserves the argument at each intervening order.

These are internal mathematical reviews. There is no report from an external referee and no Lean verification.

## Bounded search for earlier resolutions

The [claim](https://github.com/1337isnot1337/solved-conjectures/issues/869#issuecomment-8113253627) and the final screen on 27 December 2026 covered both versions of the source, the survey and later indexed papers. Search terms included the authors and title, 2404.19451, 10.22049/cco.2024.29171.1879, the three statement numbers, terminal sets, terminal position, general position on geodesics, single layers of Cartesian products, diameter four, finite metric spaces and extension of partial automorphisms.

The checks covered arXiv, DataCite including Zenodo, figshare and ResearchGate, Crossref, OpenCitations, GitHub issues and pull requests, author pages and repositories, the Omega tracker and problem files, Principia Math, Mathlib combinatorics, Formal Conjectures, Open Math Agents, OpenAI's manuscript index, Lee Marshall's results, the Justin Sun Prize, the graph-theory AI catalogues, Count Ex Machina, the open-problems catalogue, mathdiscoveries.org, Valency Hub, Hexagon, Palomar, aiXiv, MathOverflow, Wikipedia and indexed social posts. The article was identified through its journal PDF. The Crossref DOI query failed, some DataCite queries timed out and the Semantic Scholar and OpenAlex citation lists were rate limited. No exhaustive forward-citation check is claimed.

The [earlier research notes](https://github.com/1337isnot1337/solved-conjectures/tree/3a73f0761fda5b9f7522107136e3d414aa8b1635/research/welton-khudairi-tuite-terminal-set) and [odd-graph work](https://github.com/1337isnot1337/solved-conjectures/pull/2820) concern special families. [River Zhang's result](https://doi.org/10.5281/zenodo.23383004), discussed in [the other tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/854), refutes a numerical inequality for products. Its factors of diameter two have terminal sets. [He’s Steiner complexity theorem](https://worldresearchstate.com/research/papers/WRS-P004479/v/1/paper.pdf#page=2) uses a terminal set to mean vertices to be joined by a tree. [Hitting geodesic intervals](https://arxiv.org/abs/2509.01413) asks to meet intervals for prescribed pairs. Neither has the endpoint requirement here. The search found no earlier resolution of this conjecture.

## Reproducing the finite checks

Run `python3 -I -B check_transfer.py` in the directory containing this note, with assertions enabled. The checker is standard-library Python. Its Git blob is `c1f18c978ec9282629aa31d7937e296147c0a5ed`.

The first test inspects all 64 patterns of occupied cells in one block. For each pattern not containing an induced path on three occupied cells it checks that two cells in different parts are empty. The second builds small graphs for all 27 labelled metrics on three points with distances from two through four. It includes repeated support systems, a copy whose selected edge can meet the auxiliary graph, and a copy with disjoint supports. Breadth-first searches check the distance formulas. The script tests the endpoints of each possible selected edge under the restrictions imposed when choosing the copy, then looks for witnesses of lengths two, two and four.

For these fixtures the graph on index pairs is the line graph of a complete graph. It supplies the distances and incidence needed for the tests. We specify the protected indices directly. The test does not assert that the fixtures have the asymptotic clique and independence bounds. Neither the large extension nor the final counterexample is enumerated. The proof is independent of the checks.
