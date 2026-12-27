# Rectangular tableaux, sources and verification

[Theorem and proof](RECTANGLES.md) · [Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709)

## Exact scope

S. C. Billey, M. Konvalinka and J. P. Swanson, *Asymptotic normality of the major index on standard tableaux*, [arXiv:1905.00975v1, pp. 24–25](https://arxiv.org/pdf/1905.00975#page=24), posted 2 May 2019. I checked the definition, preceding discussion and part (1) of [Conjecture 8.3](https://arxiv.org/pdf/1905.00975#page=25) against the [author copy, p. 23](https://users.fmf.uni-lj.si/konvalinka/syt_maj.pdf#page=23). The [journal record](https://doi.org/10.1016/j.aam.2019.101972) is *Advances in Applied Mathematics* 113 (2020), 101972. Direct publisher PDF access was unavailable.

Coefficients are taken from the least through the greatest attained degree. This convention is essential for symmetry. The source uses the version with constant coefficient one on p. 23 and places the exceptional step for rectangles at index one on p. 24. See also the discussion following Conjecture 6.7.1 in [Swanson’s thesis](https://www.jpswanson.org/papers/swanson_thesis_final.pdf#page=181). Thus a symmetric sequence beginning $`1,0,1`$ and then weakly increasing to the center meets the definition with $`j=0`$. The theorem includes all rectangles required by 8.3(1), including both orientations. We use the strict area threshold in the statement. The authors report finite checks through 100 and proofs for the other infinite families in 8.3(2–4). Their work on those families is prior. The classification in 8.1 and the claims on log-concavity and local limits are separate questions.

## Audit of the argument

1. In (R1) cancel the hooks at $`i=1`$ and $`j=L`$ in the displayed indexing, using their intersection once. The new denominator has multiplicities given by the sums on a $`(d-1)\times(L-1)`$ grid. The number of uncanceled factors on each side is the same. The elementary injection works through degree $`L`$, where the color counts have not started to decrease.
2. For $`k`$ up through the integer midpoint the mean $`k-1/2`$ is strictly below the unweighted mean, even when $`k=D/2`$. The resulting tilt is positive. In (R2) the same factor $`r^k`$ multiplies both extracted coefficients. The two half-integral phases give a periodic integrand. In the nearly untilted case the translated contour includes the two short vertical segments. The normalization cost uses a variance bound all the way to the displaced height.
3. In the [central estimate](CENTRAL-ARCS.md) the odd terms retain an extra factor of the tilt. This is needed because the coefficient of the sine in $`M`$ can be arbitrarily large. The [outer estimates](OUTER-ARCS.md) bound the modulus directly on the displaced circle. The interval starting at $`s=2`$ supplies the stronger bound used on that circle.
4. The [tail reduction](TAILS.md) has three alternatives. Degrees through $`L`$ were treated directly. A tilt above $`\tau_d`$ puts every other degree in a finite prefix, using both a one-dimensional and a two-dimensional bound on the mean. At smaller tilts the argument proves a positive integral with explicit errors. The small-angle estimate uses the difference of two sine remainders of the same sign. For the remaining angles the [bounded range of the scaled width](SHORT-ROWS.md) $`Lt`$ uses a finite cover, and the [unbounded range](LONG-ROWS.md) uses a geometric sum compared to its infinite version. They overlap at 4.
5. The four computations below enter the proof. The integer recurrences are exact at every step. In the area calculation, reflecting a coefficient uses only the previous left half, and the sum check uses ordinary hook lengths at one. In the prefix calculation the cutoff never increases. Thus neither algorithm discards an input needed at the next step. Array bounds, exponent products and comparison counters fit their declared integer types. Coefficients and the mass use GMP. The interval programs compare strict ball enclosures, including every point of the indicated boxes. The files explain the monotone substitutions used in making these enclosures.

## Reproduction

Run in this directory with a C++17 compiler, the GMP development libraries, Python 3.12 and python-flint. Keep Python assertions enabled. I used GCC 13.3, GMP 6.3.0, Python 3.12.3 and python-flint 0.9.0.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror -ftrapv check_rectangles.cpp -lgmpxx -lgmp -o check_rectangles
g++ -std=c++17 -O3 -Wall -Wextra -Werror -ftrapv check_prefix.cpp -lgmpxx -lgmp -o check_prefix
./check_rectangles
./check_prefix
python3 -m pip install python-flint==0.9.0
python3 check_center.py
python3 check_tail.py
```

| Program | Successful author run |
| --- | --- |
| [check_rectangles.cpp](check_rectangles.cpp) | 2,590 rectangles of area 31 to 1,023, up to transposition. All 200,505,153 comparisons and mass checks passed. |
| [check_prefix.cpp](check_prefix.cpp) | 363,349 larger rectangles up to transposition. All 168,061,622 prefix comparisons past the initial injection passed. |
| [check_center.py](check_center.py) | 16 variance and central enclosures, 120 tilt intervals and 346,200 compact outer boxes passed. |
| [check_tail.py](check_tail.py) | 800 scalar intervals and 8,015 two-dimensional boxes passed. |

The last two use 80-bit real and complex balls. As additional author checks I repeated the interval bounds with 160-bit precision, doubled the variance subdivision count and halved the grid spacings. This passed with 1,383,360 compact outer boxes and 31,903 tail boxes. I also recomputed the two exact comparison counts from their index sets, and checked 54 sample prefixes by expanding the product with hook multiplicities directly in Python. These extra checks are unnecessary for the proof.

## Related work and search limits

I searched before the claim and refreshed the search on 12 December 2026 UTC. The [claim record](https://github.com/1337isnot1337/solved-conjectures/issues/1709) includes the venue search and coordination checks. I used the authors’ names, both paper identifiers, the conjecture number, near unimodality, fake degrees, rectangular tableaux, major index, $`q`$-hook formulas and variants of Catalan polynomials. I checked the primary texts, 14 citation records for the article and three for the conference account, available abstracts, recent preprints, the repository’s [listed prior-art sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), and the current catalogue and claims. Some abstracts, further citation requests including OpenAlex, and some optional search endpoints were unavailable. I found no previous proof or counterexample to this exact statement. This is a bounded search.

* [Tableau posets](https://arxiv.org/abs/1809.07386) describes the support. [Keith](https://arxiv.org/abs/1808.01362) considers a fixed descent number. Control of each such summand with its own center does not give the adjacent comparisons after summation.
* [Phan](https://hexagonmath.org/2610.00579v1), posted in October 2026, proves the two-row case for all $`q`$-Catalan numbers of index at least 16, as conjectured by [Chen, Wang and Wang](https://arxiv.org/pdf/0708.2574#page=11). The search on 12 December missed this paper. It was found on 27 December 2026. It does not treat rectangles with more than two rows.
* [Stucky](https://arxiv.org/abs/1812.04578) and [Xin–Zhong](https://arxiv.org/abs/1912.01829) consider rational $`q`$-Catalan questions involving parity subsequences. Also distinguish the [Carlitz–Riordan area statistic](https://doi.org/10.5281/zenodo.24626604).
* [Qin’s work on q-super Catalan polynomials](https://arxiv.org/abs/2611.38062) is a technical precedent for combining tilted Fourier estimates with interval and exact checks. I consulted it in developing this proof. Its specialization with one parameter 1 contains an extra factor $`1+q`$ multiplying the MacMahon polynomial. Taking adjacent differences after that multiplication compares coefficients two apart. Here the half-step saddle and the bounds from the rectangular hook grid control consecutive coefficients of the original polynomial for arbitrary height.

OpenAI Codex developed the proof and performed the checks for Cinna Davis’s project. This is a proposed computer-assisted proof. No independent review or Lean verification has taken place.
