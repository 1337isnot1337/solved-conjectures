# Billey–Konvalinka–Swanson on rectangular tableaux

**Proposed computer-assisted proof of [Conjecture 8.3(1)](https://arxiv.org/pdf/1905.00975#page=25).** Take a rectangle with at least two rows, at least two columns and more than 30 cells. Count its standard Young tableaux by major index, beginning at the smallest possible value. The counts are symmetric and start $`1,0,1`$. From the zero they rise weakly to the middle. This gives the single dip and recovery required for near unimodality.

For two rows this is the conjecture of [Chen, Wang and Wang](https://arxiv.org/pdf/0708.2574#page=11) on MacMahon’s $`q`$-Catalan numbers, for every index from 16 on. [Veronica Phan](https://hexagonmath.org/2610.00579v1) proved that case first, in October 2026. The proof here does not use Phan’s paper and works with any number of rows.

1. [The theorem and main proof](RECTANGLES.md) give the exact finite reduction and the integral for an adjacent difference.
2. [The central estimate](CENTRAL-ARCS.md) and [bounds away from the center of the integral](OUTER-ARCS.md) cover small tilts.
3. [The tails](TAILS.md) use two estimates according to the scaled width of the diagram, [at most four](SHORT-ROWS.md) or [at least four](LONG-ROWS.md).

[Source, audit and reproduction commands](RECTANGLE-AUDIT.md) · [Original research](https://github.com/1337isnot1337/solved-conjectures/blob/a2aa348f625dd813c24f220f86513367881ae1e8/research/bks-tableau-unimodality/RECTANGLES.md) · [Issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709)

The argument requires two exact computations and two interval certificates. Author checks only. No independent mathematical review.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the algebraic part, the initial comparisons, the reduction to the integral and the full statement for every rectangle of area 31 to 150. The remaining comparisons use five claims of the note as explicit hypotheses. The full classification for general shapes in 8.1 remains separate.
