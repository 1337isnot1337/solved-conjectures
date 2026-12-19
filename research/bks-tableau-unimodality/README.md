# Which tableau major-index polynomials are unimodal?

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [Proposed theorem](PROOF.md) · [Thin cases and finite checks](THIN.md)

**[Proposed proof of 8.3(1)](RECTANGLES.md).** Every rectangle of area greater than 30 with at least two rows and columns has exactly the prescribed one-step dip and recovery before weak increase to the middle. The proof uses explicit bounds on all sizes. See the [computer-assisted verification and source audit](RECTANGLE-AUDIT.md).

**Partial result on 8.1.** The [uniform theorem](PROOF.md) gives the classification for all sufficiently large sizes. Its bound is ineffective. Completeness of the forty sporadic exceptions remains open.

**[An explicit initial interval](EARLY.md).** For every nonrectangle of size $`n\ge7`$ the first $`\lfloor n/2\rfloor`$ consecutive comparisons hold, starting at the shifted minimum. The proof uses the Wronski map and regular sequences of specified degrees. [Optional checks](check_early.py) cover the hook inequality through size 30 and the initial comparisons through size 44. The argument is independent of computation.

**[An explicit middle interval](MIDDLE.md).** For $`n\ge79`$ and at least 27 cells off a longest line, we propose a computer-assisted proof of strict increase whenever $`(D+1)/2-k\le0.83 V_0/n`$ on the lower side of the middle. Here $`V_0`$ is the variance. The [Fourier bounds](FREQUENCIES.md), [width estimates](WIDTHS.md) and [interval checker](check_middle.py) are uniform in size. There is still a gap between the known initial and middle ranges.

**[Extended middle interval](BAND.md).** The new proof increases the displacement factor from 0.83 to 60/17 under the same hypotheses. The [outer calculation](BAND-OUTER.md), [end ranges for the width](BAND-WIDTHS.md) and [interval checker](check_band.py) give strict increase through a scaled tilt of five. Larger tilts still require attention.

**[All coefficients for a long row or column](LONG-LINE.md).** When at least 27 cells lie off a longest line and the line contains at least four fifths of the cells, the [integral estimate](LONG-LINE-ARCS.md) and a growth lemma for restricted partitions give the entire sequence. The number of cells off the line can grow without bound.

[Additional hook estimates](COMPARISON.md) give a convex comparison with the filled rows of a square, an explicit bound for each harmonic and a gap bound for the modulus at every angle. The middle-interval proof uses these estimates.

The uniform theorem asserts strict log-concavity after removing an **absolute** number of coefficients at both ends, for every shape with at least five cells off a longest row or column. It also implies that only polynomially many shapes of each size can fail log-concavity. The key combinatorial estimates are [subadditivity of hook counts and dispersion of their phases](HOOKS.md). Even a staircase, which skips every even hook length, is covered.

## Argument for the uniform theorem

1. [The proof and consequences](PROOF.md) give the absolute bound by contradiction and reduce the conjectures to finitely many unknown sizes.
2. [A fixed diagram below the first row](FIXED.md) gives a continuous spline with enough control of second differences to settle the case of bounded aft at least five.
3. [The central estimate](CENTER.md) strengthens the displaced contour bound used in [the local limit argument for 8.5](https://github.com/1337isnot1337/solved-conjectures/blob/4c73dca64b8c596456217a779c5ec05a4c0a077b/research/bks-tableau-local-limit/PROOF.md) by retaining two powers of the frequency.
4. [The short-hook argument](HOOKS.md) handles the remaining tilts without assuming typical hook multiplicities. It uses only the first row cancellation and a binary encoding of cells.
5. [The small diagrams below the first row](THIN.md) give the stated infinite families. The exact sign certificate for three or four cells below the first row is computer-assisted. The main theorem is independent of computation.

## Source and status

See [Billey, Konvalinka and Swanson, arXiv:1905.00975v1, pp. 24–25](https://arxiv.org/pdf/1905.00975#page=24), [authors’ copy p. 23](https://users.fmf.uni-lj.si/konvalinka/syt_maj.pdf#page=23) and [journal metadata](https://doi.org/10.1016/j.aam.2019.101972). The four-corner assertion also appears as [Conjecture 4.1 of the conference account](https://arxiv.org/pdf/2005.10341#page=8). [The issue](https://github.com/1337isnot1337/solved-conjectures/issues/1709) records the search for prior resolutions and related work on support, fixed descents and parity subsequences. The authors’ prior results on the thin families are credited in [the small cases](THIN.md).

Run the following from this directory with Python 3.12.

```sh
python3 check_thin.py
```

The certificate checked all eight shapes below a long first row at aft three or four. The separate direct calculation found 242 non-unimodal polynomials among 28,628 nonempty shapes through size 30 and checked 118 rectangles of area 31 through 100 up to transposition. These computations agree with the conjectures. The source already reports larger checks for 8.1. For the separate rectangle theorem see the [larger calculations](RECTANGLE-AUDIT.md).

OpenAI Codex developed the argument and performed the checks for Cinna Davis’s project. Author checks only. No independent review or Lean verification.
