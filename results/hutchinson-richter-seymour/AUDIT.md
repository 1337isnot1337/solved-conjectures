# Proof review and verification

11 December 2026 · [Tracking issue #1494](https://github.com/1337isnot1337/solved-conjectures/issues/1494)

Cinna Davis directed the research. OpenAI Codex developed the [original construction and transference argument](https://github.com/1337isnot1337/solved-conjectures/tree/71332ebe40351b7d8d4ccdd4814fc808ff1275f1/research/hutchinson-richter-seymour). A second Codex session reviewed those proofs and extended the construction down to five colors. The additions have self-review only. There has been no independent human review or external refereeing. A later [Lean proof](FORMALIZATION.md) covers the theorem on the lower bound and exact chromatic number, by a variant of this construction. The upper bound has no Lean verification. The tests do not enter the proofs.

## Lower bound and exact chromatic number

1. The [original question](https://web.math.princeton.edu/~pds/papers/coleul/paper.pdf#page=2) quantifies over orientable surfaces. The constant may depend on the surface in the established positive theorem. The [source comparison](SOURCES.md) explains why the cited nonorientable and locally bipartite examples need separate treatment.
2. For the random graph, the expected number of deletions is at most one third of the starting order. The two strict success conditions leave a positive joint probability. A minimal induced subgraph with chromatic number at least k has exactly that chromatic number. It is connected, so the choice of spanning tree is legitimate.
3. Pairing the duplicate tree edges works because their number is even. For each pair, alternating ends on the current boundary guarantee that the second band rejoins the circles split by the first. The attachments can be made orientation-preserving even when the two remote endpoints coincide. Added chains meet older parts at a single vertex, so every simple cycle still lies in one block.
4. For each grid excursion one must use its actual endpoint occurrences in the disk. A short replacement between those occurrences has a relative homotopy before gluing. This also covers different occurrences of the same vertex. In the other direction a simple cycle in the single-face graph cannot separate the surface, since a small neighborhood on each side contains points of the connected open face. The width argument concerns the embedding after the grid is added, on the same surface.
5. Each of the six corners removes just one would-be interior neighbor at the common vertex. The degree there drops by six. For the extension to five colors, the last step in the torus word returns on the first edge of the second cycle, in reverse. Thus the prescribed first-neighbor colors match at all six joins. Even a cycle of length three leaves a two-edge path to color. In the smaller hexagon the three old neighbors of a corner use only two colors. The hypotheses of the boundary list theorem hold.
6. The [growth estimate](GROWTH.md) uses the planar ball of a critical subgraph. The strict inequality between fundamental-cycle lengths and the width is needed for the lift. The five-list theorem takes the Euler genus, twice the orientable genus.

## Upper bound

- In the [lattice estimate](PERIODS.md), the explicit Gaussian tail is bounded by $`(\sqrt{2}e^{-\pi/2})^n<1/3`$. For the sharper variant, [Rothvoss, Theorem 4.39 and Lemma 4.41](https://sites.math.washington.edu/~rothvoss/archive/lecturenotes/lattices.pdf#page=93) control the norm and polar norm together and the tail on any shifted lattice. Poisson summation is used only to control dual vectors that detect the given class.
- Integral relative homology requires an integral representative at the real minimum. Orientability gives a difference of two face coefficients at an interior edge. Rounding all faces with the same shift preserves the expected absolute edge cost. Boundary edges are zero in the relative chain group. The resulting integral flow splits into closed walks and boundary-to-boundary paths, including paths on the same boundary component.
- On the sign cover, exchanging sheets negates the translation cocycle modulo three. Twice the anti-invariant difference has even periods and multiplier four modulo three. A single choice of additive constant handles all reversing transformations because the sign kernel has index two.
- A contractible interface bounds a disk on the positive-genus surface. Flattening maximal disks is equivariant. Inside such a disk the new value is constant and at its rim the old and new values agree. Thus the edge bound holds on the subdivision, including segments of old edges. The remaining complementary components have no disk component, which gives the claimed relative rank bound.
- A detecting arc in a band lifts with its endpoints on opposite sides of a single integer level. A detecting closed walk has negative sign and is essential. These are the two length estimates required for the relative period lemma. A phase increment of at most one eighth on either of the two pieces of an original edge gives total change at most one quarter. This is smaller than one palette interval.

The construction proves that a uniform threshold is impossible independently of the upper bound. The exact growth rate for the four-color threshold is unresolved here.

## Reproducible finite checks

Run `python3 -I -B check_width.py` from this directory with Python 3.12 or later. The [standard-library check](check_width.py) checks all perimeter distances shorter than a side, vertex links, incidences, degrees and genus after gluing. It also checks the marked neighbors and the lists along the inner perimeter on these examples. It does not search for optimal colorings or measure the systole of an arbitrary surface.

| Seed | Genus | Vertices | Triangles |
| --- | ---: | ---: | ---: |
| Complete graph on four vertices with one leaf | 11 | 13,852 | 27,744 |
| Pentagon | 9 | 19,184 | 38,400 |
| Complete graph on five vertices | 14 | 25,366 | 50,784 |

The replay passed on 11 December 2026, including the 72 cases of the local palette rule. The examples illustrate the embedding step independently of the large sufficient bound on genus.

The [separate double-torus example](https://github.com/1337isnot1337/solved-conjectures/blob/953c23db6add81f639fb3349efc40930e293ebe5/research/grunbaum-double-torus/EVEN.md) has parallel edges and concerns a different question. The simple genus-two edge-coloring problem is tracked in [#1342](https://github.com/1337isnot1337/solved-conjectures/issues/1342).
