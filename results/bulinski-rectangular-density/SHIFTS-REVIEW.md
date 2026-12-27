# Review of the shifted-row theorem

The [shifted-row theorem](SHIFTS.md) proves the proposed inequality in [Bulinski’s Question 7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=29) at orders $`r,2r`$ when the upper starting row is a nonnegative translate of the lower one, clipped to the box. The bottom gaps and the density ratio are unrestricted.

## An example with a long terminal gap

Let $`M\ge164`$ be divisible by four. Put $`N=2M^2`$, $`a=N/4`$, $`d=a/2-1`$ and take
```math
 \begin{aligned}
 A_0&=\{0,a/2,3a/2,5a/2\}, & A_1&=d+A_0,
 \\ B_0&=\{2i:0\le i\lt M\}\cup\{2Mi:0\le i\lt M\},
 & B_1&=\{1+2Mi:0\le i\lt M\}.
 \end{aligned}
```
Use $`r=1`$, $`k=2`$. The starts of index $`j`$ counting from zero, in order on the bottom alone or on the two rows combined, occur by columns $`ja`$ and $`ja/2`$, respectively. Both tests attain density $`1/a`$ at full width. Thus $`\alpha=1/a`$. The last bottom gap has length $`3a/2`$, exceeding $`1/\alpha`$. The starts on top reach column $`3a-1`$.

Division with remainder by $`M`$ shows that the columns of $`2B`$ in the box are the evens on the bottom and the odds on top. Hence $`\beta=1/2`$, with ratio $`\beta/\alpha=M^2/4`$ and geometric mean $`1/M`$. The separate row minima are $`1/2`$ and zero. Also $`\sigma(B)\le3M/(2N)\lt 1/M`$, so containment of $`B`$ alone is insufficient.

For the lower-set criterion in [the earlier path proof](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md), use the set of bottom and top widths $`N,d`$. It contains just the four bottom starts. Its density of $`A`$ divided by $`\alpha`$ is $`N/(N+d)`$. The density of $`A+B`$ there divided by $`\beta`$ is at most $`40M/(N+d)`$ since $`|A+B|`$ inside the box is at most $`4(2|B_0|+|B_1|)\le20M`$. The sum of these two ratios is less than one since $`d=M^2/4-1`$ exceeds $`40M`$ for $`M\ge 164`$.

## Inputs

The high-ratio argument uses only [the directed midpoint estimate and its single-row consequence](MIDPOINTS.md) plus the two density tests. The low-ratio case is covered by the earlier theorem in [LAYERS.md](https://github.com/1337isnot1337/solved-conjectures/blob/bef289244efc7a2cc443c2aa503d7c76398fab1f/research/bulinski-rectangular-density/LAYERS.md), where $`q=1/2`$ and $`(\beta/\alpha)^{1-q}\le2`$. See also the [source comparisons for the midpoint estimate](MIDPOINTS-REVIEW.md#source-comparisons) and [the finite question](ENDPOINT-COUNTS-REVIEW.md#sources-and-bounded-priority-check). We did not identify this fixed-shift criterion in the sources checked. The current result is partial and the two-order argument alone does not cover arbitrary pairs of orders.

If $`\alpha=0`$ the assertion follows from nonnegativity. The origin hypothesis guarantees $`\beta\gt 0`$. The proof works prefix by prefix, including widths at which every shifted start has left the test rectangle.

## Independent readings

On 27 December 2026 UTC two other sessions checked the complete written argument at SHA-256 `2c0a50377a2dfbc150a1a9066323d5bfaec335c3a241c6256a12497a3bedc876`. These are internal mathematical reviews.

* A Claude Opus 5.6 reader also checked the directed midpoint proof at SHA-256 `29b9185e79b9bbfeedb8e81288fc7c5a43841a5af8b46a1c1a226f8e2f382297` from its quadratic polynomial, including the boundary exponents and the parity test. For the application the reader verified the translated upper set, the choice of both directions for a horizontal end, the mixed witnesses at the two cutoffs, the equal-pair correction and the ceiling and final quadratic bounds.
* A Codex reader took the midpoint estimate, the single-row bound and the earlier low-ratio theorem as inputs. The reader checked the two indicators at each start and total, doubling for half-integer centers, clipping after a negative shift, the equal-pair count across all totals, the exact ceiling remainder and both prefix conclusions. The same reader separately checked the displayed example, including the strict inequality at $`M=164`$.

Neither reader found a gap. The readings did not assess priority and the theorem has no machine proof here.

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
