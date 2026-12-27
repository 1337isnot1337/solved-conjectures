# Exact expansion in finite ranges

This page describes the integer calculations for three ranges in [the classification](CLASSIFICATION.md) of [Billey–Konvalinka–Swanson 8.1](https://arxiv.org/pdf/1905.00975#page=24).

| Range | Shapes | Descents expected |
| --- | ---: | ---: |
| $`1\le n\le80`$ | run pending | those of the conjecture |
| $`5\le m\le6`$, $`81\le n\le599`$ and $`7\le m\le26`$, $`81\le n\le299`$ | run pending | 0 |
| at most four cells outside the two longest rows, $`m\ge27`$, $`81\le n\le339`$ | run pending | 129 |

**The full runs are queued. So far the program has covered all 113,696 shapes with at most 40 cells and samples of the other two ranges, and found exactly the expected descents.**

Here $`m`$ is the number of cells off a longest line. The 129 descents in the last row are those of the rectangles $`(M,M)`$ with $`41\le M\le169`$. The shapes in that row are the thin shapes of [the remaining tilts](LARGE-TILT.md) and these rectangles. Up to transposition we may take the first row at least as long as the first column. When both lengths agree, a shape and its transpose are both counted.

For $`\lambda=(L,\nu)`$ with $`m=|\nu|`$ and $`a_i=L+i-\nu_i`$, [first-row cancellation](PROOF.md) gives

```math
 (1-q)F(q)=(1-q)\frac{\prod_{i=1}^m(1-q^{a_i})}{\prod_{h\in\nu}(1-q^h)} .
```

After removing common factors [the program](exact_signs.cpp) multiplies out this product through degree $`\lfloor D/2\rfloor`$ and determines the sign of every coefficient from degree one on. It uses three stages.

1. Binary floating point numbers with a running error bound. If $`x,y`$ have errors at most $`e_x,e_y`$, the rounded sum or difference $`z`$ has error at most $`e_x+e_y+u|z|`$, where $`u=2^{-52}`$. A coefficient is accepted as positive if it exceeds $`1.001`$ times its bound, and as zero if its bound is zero. The factor covers rounding in the bound itself. That bound is built from nonnegative numbers by at most $`2m+1`$ passes with at most $`K+1`$ successive updates each, where $`K=\lfloor D/2\rfloor\lt600^2`$. Every update has at most four roundings, so the relative loss is below $`4\cdot601\cdot600^2\cdot2^{-52}\lt10^{-6}`$.
2. The same in the x87 extended format, with 64-bit significands and $`u=2^{-63}`$.
3. For the shapes that remain, arithmetic modulo $`2^{256}`$, or $`2^{384}`$ for thin shapes. The coefficients of $`F`$ are nonnegative integers with sum $`f^\lambda`$. Thus the differences have absolute value at most $`f^\lambda`$, and their signs can be read from the leading bit if $`f^\lambda\lt2^{255}`$ or $`2^{383}`$ respectively.

The last condition holds. For $`n\le80`$ we have $`f^\lambda\le\sqrt{80!}\lt2^{198}`$. For $`m\le26`$, $`n\le599`$ we have $`f^\lambda\le\binom nm\sqrt{m!}\lt2^{197}`$. For a thin shape with $`n\le339`$ we have $`f^\lambda\le2^n n^4\lt2^{373}`$, by choosing the entries outside the two lines and then the entries of one line.

[A second program](check_exceptions.py) recomputes the number of shapes in each range by a recurrence, checks that no part of the output is missing, and compares the descents with the families and the forty sporadic shapes in the conjecture. It has to be run again on the full output.

For the 77,631 shapes through size 38 the integer calculation alone, without the floating point stages, gave the same result.
