# Sources and checks for the short-factor theorem

## Claim and attribution

[Henning, Joos, Löwenstein and Sasse, *Induced Cycles in Graphs*, Conjecture 1 and Figure 6](https://arxiv.org/pdf/1406.0606#page=15) ask whether every finite simple cubic graph has an induced union of cycles containing at least half the vertices. See also the [journal article](https://doi.org/10.1007/s00373-016-1713-z). The twelve-vertex equality example is theirs.

The [theorem proved here](SHORT-FACTORS.md) assumes a spanning 2-factor whose constituent cycles have length three or four. It proves the same lower bound under this assumption and classifies all equality cases in that class. The factor need not itself be induced. The statement applies regardless of bridges. A graph of girth at least five, for instance, is outside the theorem. The unrestricted [discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/933) remains open.

The work is from Cinna Davis's repository research campaign with Astra. It incorporates the earlier [ring argument](https://github.com/1337isnot1337/solved-conjectures/commit/49b5a51db2977fbcb54320f3b6191589f0d22886) and [joined examples](https://github.com/1337isnot1337/solved-conjectures/commit/6b626ce850a11ca4167e850ec0e278e00f354150). The original research commits for the new results are the [square proof](https://github.com/1337isnot1337/solved-conjectures/commit/1ea23f4612ce1374355653fddf85300a823d1a89) and the [extension to triangles and squares](https://github.com/1337isnot1337/solved-conjectures/commit/d7dae10dff8d7d0af3c430840237b09f12d34771).

## Bounded prior-resolution search, 12 December 2026

Search terms included the author names, arXiv and journal identifiers, induced cycles vertex number, induced 2-regular subgraphs, perfect domination, 1-limited domination, the half-order bound, square factors and factors of triangles and squares. The complement of a feasible union of cycles is a perfect dominating set, meaning that every vertex outside that set has exactly one neighbor in it.

* The source gives a stronger estimate for claw-free graphs. Vertices on squares may have three independent neighbors. [Henning, Joos, Löwenstein and Rautenbach](https://arxiv.org/abs/1406.2438) treat restrictions on lengths of **all induced cycles**. A spanning factor of short cycles imposes no such bound. In the rings of squares, for example, choosing one port on each side per block and following matched links gives induced cycles of unbounded length.
* [Erveš and Tepeh](https://www.sciencedirect.com/science/article/pii/S0096300325004266) relate this invariant to domination. The [subsequent counterexamples](https://arxiv.org/abs/2608.17851) address different domination inequalities. [Structural aspects of 1-limited domination](https://arxiv.org/pdf/2610.26259#page=14) addresses the decision problem, and [the Goldberg snark analysis](https://arxiv.org/abs/2610.01796) gives a family calculation.
* The [earlier screen](https://github.com/1337isnot1337/solved-conjectures/issues/933#issuecomment-7643890766) and [resumption screen](https://github.com/1337isnot1337/solved-conjectures/issues/933#issuecomment-7649788965) include citation searches, the project venue list, mathematical and formal libraries, both branch catalogues, issues and pull requests. Follow-up checks included the mixed-factor class, four-cycle factors and equality. The existing repository matches were the original research thread and its own research files.

These checks found no earlier resolution of the stated short-factor theorem. Some citation services rate limited requests, and some searches covered only indexes, abstracts or source trees. This is a bounded search.

## Mathematical checks

* **Lifting and inducedness.** Red ports have exactly one internal neighbor. A middle port has two. Every red edge is present and every blue edge has an unselected end. A blue loop is oriented as a loop with two distinct ports. Off a bridge, an orientation requested at one end of a blue path cannot impose two different directions on it.
* **Color support.** The split proof for a specified coloring pairs different visible end colors, even on an edge formed by several splits. The sum of the shifts is even. The remaining bridgeless graph permits a cycle toggle through any edge. Both marginal balance and inclusion of any prescribed admissible coloring are needed in the equality argument.
* **Bridge endpoints.** The two child options contribute the same lower bound once the top endpoint is counted. A single bridge cannot occur on an induced cycle. The leaf argument checks both possible locations of its parent port. This is what excludes equality for connected graphs with bridges.
* **Equality.** The cut arguments distinguish the minimum cut of three available in mixed parts from the minimum cut of four in square-only parts. The latter argument applies [Tutte's factor criterion for multigraphs](https://dwest.web.illinois.edu/pubs/btutgen.pdf#page=2) after deleting one vertex. The parity of the deficiency and the contribution of every residual component are essential. For the sharpness direction both boundary states of a joined three-square piece are checked in the [examples proof](TIGHT-FAMILY.md).

## Reproduction

Run from this directory with Python 3.10 or later, standard library only, assertions enabled.

```sh
python3 -B check_squares.py
python3 -B check_short_factors.py
```

On 12 December 2026 the first script verified 1,822 connected square patterns through four blocks and the second 1,119 further patterns with triangles, of which 63 had a bridge. These counts include isomorphic repetitions. Both compute optima from a spanning-tree cycle basis of the original cubic graph. The mixed script also checks bridge sides by direct subset enumeration. Larger tests include joined examples, two different multiple-cut configurations, and branching bridge trees. See the last sections of the [square proof](SQUARES.md) and [mixed proof](SHORT-FACTORS.md).

This is a written proof with finite cross-checks. It has no independent mathematical review or Lean verification.
