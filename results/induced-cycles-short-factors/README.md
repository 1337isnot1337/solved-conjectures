# Induced cycles in cubic graphs with a factor of triangles and squares

**Partial theorem.** Suppose the vertices of a finite simple cubic graph can be partitioned into triangles and squares, allowing chords. Then some set containing at least half the vertices induces a union of cycles. For connected graphs the bound is strict if the partition contains any triangle.

The connected equality graphs are precisely the [joined three-square examples](TIGHT-FAMILY.md). They include the [twelve-vertex graph of Henning, Joos, Löwenstein and Sasse](https://arxiv.org/pdf/1406.0606#page=15) and occur at every positive multiple of twelve. Their unrestricted conjecture, which makes no assumption about a spanning factor, remains open.

## Proof

The [main argument](SHORT-FACTORS.md) contracts the factor cycles. The remaining matching admits a distribution of edge colors in each component after removing bridges. Every edge has probability one half of being red, with enough control at each square to lift a coloring to an induced union of cycles. Two endpoint bounds allow the selections to be joined across bridges.

The [square-factor proof](SQUARES.md) gives a direct construction for squares alone and completes the equality classification using [rings](RINGS.md) and the [sharp examples](TIGHT-FAMILY.md). The [source and verification record](AUDIT.md) gives the earlier work, scope, mathematical checks and attribution.

## Reproduction

Run these commands from this directory with Python 3.10 or later and assertions enabled.

```sh
python3 -B check_squares.py
python3 -B check_short_factors.py
```

The [square checker](check_squares.py) and [mixed checker](check_short_factors.py) compute exact optima for small graphs, including bridge attachments. These are finite checks of a written proof. No independent review is claimed.

**Lean status:** partial. [`InducedCyclesShortFactors.lean`](../../lean/Conjectures/InducedCyclesShortFactors.lean) proves the square-factor bound for every finite simple cubic graph and the equality and connectivity of the joined examples on $`12t`$ vertices. The mixed theorem with triangles, its strictness and the necessity half of the equality classification are not formalized. See the [formalization scope](FORMALIZATION.md).
