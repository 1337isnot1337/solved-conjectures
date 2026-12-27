# Which tableau major-index polynomials are unimodal

**Proposed computer-assisted theorem.** [Conjecture 8.1 of Billey, Konvalinka and Swanson](https://arxiv.org/pdf/1905.00975#page=24) holds. Let $`\lambda`$ be a partition of $`n`$ and let $`f^\lambda(q)`$ be the generating function of the major index on standard tableaux of shape $`\lambda`$. Its coefficients, from the minimum to the maximum, are unimodal except precisely when $`\lambda`$ or its transpose is

1. a rectangle with at least two rows and two columns,
2. $`(k,2)`$ with $`k\ge4`$ even,
3. $`(k,4)`$ with $`k\ge6`$ even,
4. $`(k,2,1,1)`$ with $`k\ge2`$ even,
5. $`(k,2,2)`$ with $`k\ge6`$, or
6. one of the forty shapes listed in the conjecture, which have at most 28 cells.

This removes the restriction to large sizes in [the earlier uniform theorem](PROOF.md), whose bound was not effective.

## Proof

Let $`f_0,\ldots,f_D`$ be the coefficients starting from the minimum. They are symmetric, so unimodality means $`f_{k-1}\le f_k`$ for $`1\le k\le\lfloor D/2\rfloor`$. A rectangle with at least two rows and columns has $`f_0=1`$, $`f_1=0`$ and is not unimodal, as $`D\ge2`$ and $`f_2=1`$. Assume now that $`\lambda`$ is not a rectangle. Let $`L`$ be the longer of its first row and first column and $`m=n-L`$.

| Sizes | $`m`$ | Comparisons | Reference |
| --- | --- | --- | --- |
| $`n\le80`$ | all | all | [exact expansion](FINITE.md) |
| $`n\ge81`$ | at most 4 | all | [thin cases](THIN.md) |
| $`81\le n\le299`$, or $`n\le599`$ if $`m\le6`$ | 5 to 26 | all | [exact expansion](FINITE.md) |
| larger | 5 to 26 | all | [comparison with a spline](MEDIUM-AFT.md) |
| $`n\ge81`$ | at least 27 | $`k\le n/2`$ | [initial interval](EARLY.md) |
| $`n\ge81`$ | at least 27 | $`nt\le5`$ | [middle interval](BAND.md) |
| $`n\ge81`$ | at least 27, $`L\ge4m`$ | all | [long lines](LONG-LINE.md) |
| $`n\ge81`$ | at least 27, $`L\lt4m`$ | $`k\gt n/2`$, $`nt\ge5`$ | [remaining tilts](LARGE-TILT.md) |

Here $`t\gt0`$ is the tilt for which the distribution proportional to $`f_je^{-jt}`$ has mean $`k-1/2`$. The rows of the table cover every case. The only descents occur for $`n\le80`$ and for $`m\le4`$, and they are the listed ones.

## Verification

| Program | Purpose |
| --- | --- |
| [check_thin.py](check_thin.py) | infinite families with $`m\le4`$, the forty shapes |
| [check_middle.py](check_middle.py), [check_band.py](check_band.py) | interval arithmetic for $`nt\le5`$ |
| [two_copies.cpp](two_copies.cpp), [check_transfer.py](check_transfer.py) | gap sets with maximum at most 24, first 177 comparisons |
| [tilt.cpp](tilt.cpp), [tilt0.cpp](tilt0.cpp), [lpdual.h](lpdual.h), [cells.py](cells.py), [check_kernels.cpp](check_kernels.cpp) | remaining tilts |
| [ivl.h](ivl.h), [ivl_test.cpp](ivl_test.cpp) | interval arithmetic for the C++ programs |
| [medium_aft.cpp](medium_aft.cpp) | $`5\le m\le26`$ and large $`n`$ |
| [exact_signs.cpp](exact_signs.cpp), [check_exceptions.py](check_exceptions.py) | finite ranges |

[run_checks.sh](run_checks.sh) runs all new programs except the range $`n\le80`$.
