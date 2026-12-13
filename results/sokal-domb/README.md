# Sokal’s little Domb and Domb conjectures

**Partial theorem.** For both shifted sequences, the proportion of coefficient positions with strict positivity tends to one uniformly over all Hankel minors as the sum of their indices tends to infinity. Both conjectures remain open.

[Interior proof](BULK.md) · [Contour estimates](CUTS.md) · [Low coefficients](LOW.md) · [Moment densities](DENSITY.md) · [Domb midpoint](MIDDLE.md) · [Vertical segment bound](SWEEP.md) · [Exact diagnostics](check.py) · [Research issue #167](https://github.com/1337isnot1337/solved-conjectures/issues/167)

## Which coefficients are covered

[Sokal's problems P1.4 and P1.5 in Deb's catalogue](https://bishaldeb.com/positivity/themes/SMSCHTP/hankel.html) ask for all coefficients of every square minor of $`(H_{i+j}(1+y))_{i,j\ge0}`$ to be nonnegative. Use $e=0$ for little Domb and $e=1$ for Domb, with

```math
 H_n(x)=\sum_{j=0}^n \binom nj^2\binom{2j}j\binom{2n-2j}{n-j}^e x^j.
```

Let $N$ be the sum of all selected row and column indices. Fix any $`\epsilon\gt0`$. For all sufficiently large $N$ the coefficient of $y^k$ is strictly positive for **both families** throughout

```math
 0\le k\le (1-\epsilon)N.
```

The order of the minor and the gaps in its index lists are unrestricted. Any sequence of nonpositive coefficients with degrees tending to infinity must have $`k/N\to1`$. The theorem leaves that limit and possible finite exceptions open.

## Why the shift matters

Before the shift, the leading little Domb determinant of order four has coefficient $-576$ at $x^8$. The leading Domb determinant of order eight has coefficient $-63283755721271659826786034399232$ at $x^{28}$. Both have positive coefficients after the shift. Positivity at real values of the argument alone cannot detect this distinction.

In the proof, the polynomial moments are averages of powers of the squared length of a planar walk. The determinant introduces the squared product of pairwise differences of those lengths squared. To extract a coefficient we integrate around a circle. Away from its positive real point a system of cuts connecting the critical values of the walk makes the contribution exponentially small. Near the positive point a change of angle variables follows each moving critical value. For Domb two such values coincide at the saddle for $k/N=1/2$, so that change of variables breaks down. The [midpoint proof](MIDDLE.md) integrates their contributions on separate short vertical segments and bounds their combined effect using harmonic measure. At the low end, where several critical values approach each other, a separate estimate bounds how often many angles yield nearly equal squared lengths.

## Checks and attribution

Run `python3 -I -O -B results/sokal-domb/check.py` from the repository root. The script interpolates both examples by exact forward differences, checks the first shifted coefficient by exchangeability of the three or four steps and compares six rational bounds in the contour proof. For the first derivative, write the moments before grouping as multinomial squares in the step weights squared. At equal weights each step gives the same derivative and their sum multiplies each moment of index $n$ by $n$. Every determinant term has total index $N$, so varying the first two weights squared together gives $`A'(0)=2N A(0)/(3+e)`$ for the shifted minor $A$. The script passed on homelab. These checks are illustrative and the proof is analytic.

The [November checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/345e8901b3094f0de444f0b987387945eb4d7a01/research/2026-11-21-special-functions-domb/CHECKPOINT.md) supplied the walk representation. The [low-coefficient extension](https://github.com/1337isnot1337/solved-conjectures/blob/90a2e2fff7943ed8a33d0b4f5d4ca77625e484e3/research/2026-11-21-special-functions-domb/LOW.md) includes fixed indices and unbounded sublinear indices. The [midpoint extension](https://github.com/1337isnot1337/solved-conjectures/blob/f796ef40356dd9e79fe9bba312ab26348376c022/research/2026-11-21-special-functions-domb/MIDDLE.md) uses the [sweeping estimate for arbitrary powers](SWEEP.md). The [research proof](https://github.com/1337isnot1337/solved-conjectures/tree/4fb1658df7fdbb6b6c65eb20be3b28d1930b2416/research/2026-11-21-special-functions-domb) builds on the [Boros–Moll comparison](https://github.com/1337isnot1337/solved-conjectures/blob/325a0b03ef52e45cad9acc9aed2b7643b4817600/research/sokal-boros-moll/weighted-comparison.md). See the [source screen and limits](BULK.md#dependencies-and-scope). This AI-assisted written proof for Cinna Davis's collection has author checks only, no independent review and no Lean formalization.
