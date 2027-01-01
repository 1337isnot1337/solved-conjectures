# Which tableau major-index polynomials are unimodal?

[Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709) · [Classification](CLASSIFICATION.md) · [Uniform theorem](PROOF.md)

**[Proposed proof of 8.3(1)](RECTANGLES.md).** Every rectangle of area greater than 30 with at least two rows and columns has exactly the prescribed one-step dip and recovery before weak increase to the middle. The proof uses explicit bounds on all sizes. See the [computer-assisted verification and source audit](RECTANGLE-AUDIT.md). For two rows this is the conjecture of [Chen, Wang and Wang](https://arxiv.org/pdf/0708.2574#page=11) on the $`q`$-Catalan numbers, which [Veronica Phan](https://hexagonmath.org/2610.00579v1) proved first, in October 2026.

> **Status on 27 December 2026.** The classification in 8.1 remains a proposal. Other AI sessions had read every part of the written argument and the programs. At that date the complete program runs were still pending. See the [subsequent verification](HOOK-AUDIT.md) and the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1709) for the scope and status of the proposal.

**[Proposed proof of 8.1](CLASSIFICATION.md).** The computer-assisted argument classifies every shape of every size. The non-unimodal cases are exactly the rectangles, the four infinite families and the forty sporadic shapes in the conjecture. It combines the following parts.

| Part | Covers |
| --- | --- |
| [Thin cases](THIN.md) | at most four cells off a longest line |
| [Exact expansion](FINITE.md) | size at most 80 and two larger finite ranges |
| [Comparison with a spline](MEDIUM-AFT.md) | 5 to 26 cells off a longest line |
| [Initial interval](EARLY.md) | the first $`\lfloor n/2\rfloor`$ comparisons for every nonrectangle with $`n\ge7`$, without computation. [Lean proof](HOOK-GAPS.md) |
| [Middle interval](BAND.md) | scaled tilts $`nt\le5`$, extending [a first version](MIDDLE.md) with its [Fourier bounds](FREQUENCIES.md) and [width estimates](WIDTHS.md) |
| [Long rows and columns](LONG-LINE.md) | at least four fifths of the cells on one line |
| [Remaining tilts](LARGE-TILT.md) | scaled tilts $`nt\ge5`$ |

A [separate audit of the finite ranges](HOOK-AUDIT.md) uses the full hook multiset and integer arithmetic throughout. It checks the orientation and comparison counts at each size. Lean proves [both directions](HOOK-AUDIT.md#seven-cells-outside-a-row) in all sizes with at most seven cells off a row or column. The last three cases use direct [cubic](HOOK-AUDIT.md#a-direct-sign-proof-with-five-cells-outside-a-row), [quartic](HOOK-AUDIT.md#quartic-comparison) and [quintic](HOOK-AUDIT.md#six-reciprocal-factors) bounds. With seven cells below a first row of length $`L`$, [strict increase from step two to the midpoint](HOOK-AUDIT.md#a-sharp-threshold-for-strict-increase) holds for every $`L\ge16`$. The tie at $`(15,7)`$ shows the uniform threshold is sharp. Lean also locates [every tie and drop in the first half](HOOK-AUDIT.md#all-ties-and-drops-in-the-first-half) for these tails. The [Lean sign test](HOOK-AUDIT.md#deriving-the-hook-identity) takes a partition in any of the four finite ranges. It derives Stanley’s hook formula and proves that the test is equivalent to unimodality for that partition. [The direct Lean proofs](HOOK-AUDIT.md#from-the-words-to-increasing-fillings) cover the exception direction of 8.1. They prove non-unimodality for rectangles, the four infinite families and all forty sporadic shapes, including transposes.

[The first uniform theorem](PROOF.md) already gave the classification for all sufficiently large sizes, with an ineffective bound. It also gives strict log-concavity away from the ends, which the new proof does not.

[Additional hook estimates](COMPARISON.md) give a convex comparison with the filled rows of a square, an explicit bound for each harmonic and a gap bound for the modulus at every angle. The middle-interval proof uses these estimates.

The uniform theorem asserts strict log-concavity after removing an **absolute** number of coefficients at both ends, for every shape with at least five cells off a longest row or column. It also implies that only polynomially many shapes of each size can fail log-concavity. The key combinatorial estimates are [subadditivity of hook counts and dispersion of their phases](HOOKS.md). Even a staircase, which skips every even hook length, is covered.

**[Sharp initial interval](HOOK-EQUALITY.md).** For every nonrectangle of size $`n\ge7`$, the coefficients increase weakly for at least $`n-4`$ steps from the minimum when $`n`$ is even and $`n-3`$ steps when it is odd. At each size only one shape up to transposition drops in the next step, by one. [Lean classifies all decreases](DROPS.md) through degree $`n-2`$ above the minimum.

**[A fixed fraction of the way to the middle](QUADRATIC.md).** For every nonrectangle of size $`n\ge7`$ with $`m`$ cells outside a longest row or column, the coefficients increase weakly through $`\lfloor mn/1000\rfloor`$ steps from the minimum. The [Lean proof](HookUniform.lean) uses [two copies of small gap sets](TWO-COPIES.md) and a [convolution bound for long lines](LONG-PREFIX.md). This interval grows quadratically with the size whenever $`m`$ grows proportionally to $`n`$.

## Argument for the uniform theorem

1. [The proof and consequences](PROOF.md) give the absolute bound by contradiction and reduce the conjectures to finitely many unknown sizes.
2. [A fixed diagram below the first row](FIXED.md) gives a continuous spline with enough control of second differences to settle the case of bounded aft at least five.
3. [The central estimate](CENTER.md) strengthens the displaced contour bound used in [the local limit argument for 8.5](https://github.com/1337isnot1337/solved-conjectures/blob/4c73dca64b8c596456217a779c5ec05a4c0a077b/research/bks-tableau-local-limit/PROOF.md) by retaining two powers of the frequency.
4. [The short-hook argument](HOOKS.md) handles the remaining tilts without assuming typical hook multiplicities. It uses only the first row cancellation and a binary encoding of cells.
5. [The small diagrams below the first row](THIN.md) give the stated infinite families. The exact sign certificate for three or four cells below the first row is computer-assisted. The main theorem is independent of computation.

## Source and status

See [Billey, Konvalinka and Swanson, arXiv:1905.00975v1, pp. 24–25](https://arxiv.org/pdf/1905.00975#page=24), [authors’ copy p. 23](https://users.fmf.uni-lj.si/konvalinka/syt_maj.pdf#page=23) and [journal metadata](https://doi.org/10.1016/j.aam.2019.101972). The four-corner assertion also appears as [Conjecture 4.1 of the conference account](https://arxiv.org/pdf/2005.10341#page=8). [The issue](https://github.com/1337isnot1337/solved-conjectures/issues/1709) records the search for prior resolutions and related work on support, fixed descents and parity subsequences. The authors’ prior results on the thin families are credited in [the small cases](THIN.md).

Run the following from this directory with Python 3.12, python-flint, g++ and MPFR on an x86-64 machine.

```sh
python3 check_thin.py
python3 check_middle.py
python3 check_band.py
python3 check_long_line.py
bash run_checks.sh
```

The size range $`n\le80`$ has its own commands at the top of [run_checks.sh](run_checks.sh). The first certificate checked all eight shapes below a long first row at aft three or four. The separate direct calculation found 242 non-unimodal polynomials among 28,628 nonempty shapes through size 30 and checked 118 rectangles of area 31 through 100 up to transposition. These computations agree with the conjectures. The source already reports larger checks for 8.1. For the separate rectangle theorem see the [larger calculations](RECTANGLE-AUDIT.md).

OpenAI Codex developed the uniform theorem, the rectangle proof and the parts of the classification with $`nt\le5`$, $`L\ge4m`$ and $`m\le4`$. Claude developed the remaining tilts, the comparison with a spline and the finite ranges, and wrote their programs. Both worked for Cinna Davis’s project. Other AI sessions read the parts of the classification and checked their inequalities. The full classification has no recorded independent human review or complete Lean verification. The [audit](HOOK-AUDIT.md#lean-verification), the [initial interval proof](HOOK-GAPS.md) and the [classification of early decreases](DROPS.md) identify the parts checked in Lean.
