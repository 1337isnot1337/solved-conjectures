# The F576 ray closes the order-384 quotient

**Partial theorem for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three branch with quotient 2-part 128, global index 96 present, and odd-radical quotient of order 384, all cases are excluded. This does not address the remaining order-1152 quotient or the pure-two branch, and does not resolve the full Herzog–Schönheim conjecture.

The [192-absent case](a5-seventh-factor-of-two-with96-order384-no192-closure.md) is already closed. With 192 present, use the [mandatory-384 checkpoint](a5-seventh-factor-of-two-with96-order384-no384-closure.md), the [F243 checkpoint](a5-seventh-factor-of-two-with96-order384-with192-f243-f486.md), and the [single-point exterior argument](a5-seventh-factor-of-two-with96-order384-reference-ray-bounds.md). Thus the exterior left by the universal rows has exactly one finite projected point $`p`$. Any part visiting $`p`$ projects on a singleton of index 384 or on an edge of index 192 with one endpoint inside $`X`$. A normalized pure-three row at $`p`$ has already been forced, so every part visiting $`p`$ has odd-quotient factor divisible by three, by coprimality against that universal pure-three slice. Every part meeting $`X`$ also has that odd divisor, by the universal 9 row (other than that row itself).

The projected set $`X`$ has 128 points. Let $`R`$ denote the first-opposite coverage by universal odd thirds. The inside rows 18, 36, 72, 144 and 288 contribute 124 points. The mandatory 576 row is not an exterior singleton; it meets $`X`$ and adds at least one point. Thus $`|R|\ge125`$. At each point of $`R`$, the 9 slice and the opposite slice fill two first-layer thirds, leaving only the first reference arm of the full 27 row.

## A two-point capacity bound

Suppose $`d_0=576\cdot 5^j`$, $`j\ge1`$, is used. It cannot be an exterior singleton (384 does not divide it). If it is wholly inside $`X`$ and projects at index at most 96, its mask has at least four points and must meet $`R`$. At that meeting point the two universal thirds force it onto the reference arm, and disjointness from 27 then requires a second odd factor of three. That is impossible, since the finite projected index already takes one of the two global factors of three. Hence it projects at index 192, either wholly inside or as an exterior bridge.

Let $`O_1`$ be the normal index-three subgroup of the odd radical $`O`$ supplied by the universal index-three odd slice of 9. The odd right subgroup of the candidate is contained in $`O_1`$ because one of its inside slices avoids 9: a subgroup surjecting onto $`O/O_1`$ would intersect the universal 9 third there. The same right subgroup occurs in both fibers of the candidate, including $`p`$ in the bridge case. In the two projected points choose the respective $`O_1`$ thirds occupied by the candidate. In $`X`$ these thirds are not the first reference thirds of 27, because after the first odd normalization the candidate factors are powers of five, whereas the normalized 27 slice is universal of odd index three. The union of the two chosen thirds has global mass $`1/576`$.

Any visitor to either chosen third must have global index divisible by five. Indeed its nonempty restriction to the third has the same simple factor as before and an odd factor dividing its original odd factor (the index is unchanged or divided by three on restriction to $`O_1`$). The candidate has only powers of five in its two relative factors there; two-level coprimality would otherwise force an intersection. This argument does not require that the exterior visitor's odd subgroup be contained in $`O_1`$.

We bound the visitors' total mass, normalized by $`1/576`$:

- No visitor of projected index at most 48 can reach the region. Such a row is wholly inside, and its mask has at least eight points. Set aside the universal 9 and first-opposite anchor rows: any overlap of their filled thirds with the candidate's chosen thirds would force an intersection with the candidate. For any other row the first-arm graph must agree with the graph of 27 over its intersection with $`R`$. This is a strict majority, because at most three points lie outside $`R`$. The [first-arm equalizer argument](a5-seventh-factor-of-two-with96-order384-second-graph-f162.md#comparing-graphs-at-the-second-odd-layer) gives agreement on the entire mask. The chosen inside thirds are opposite to that graph. 
- A visitor at projected index 96 is wholly inside, and its four-point mask hits $`R`$. Apart from the first-opposite anchor 288, which avoids the region as a universal part, it needs two odd factors of three there to avoid 27. Its global index therefore belongs to $`864D_0`$. At most two of its four points lie in the chosen region, so its normalized contribution is at most $`288/d`$. Summing over the five-divisible indices costs at most $`W_5(D_0)/3`$.
- A visitor at projected index 192 or 384 has odd factor divisible by three. Its global index lies in $`576D_1`$, so the full normalized contribution is bounded above by $`W_5(D_1)`$. Counting the possible overlaps of the two index pools twice only increases the bound.

Here $`D_s=\{2^u3^v5^w:u,v,w\ge0,\ u\le s+2(v+w)\}`$ and $`W_5`$ is reciprocal mass restricted to multiples of five. As $`W_5(D_0)=579/836`$ and $`W_5(D_1)=3/8+579/1672`$, the upper bound is
```math
W_5(D_1)+W_5(D_0)/3=199/209<1.
```
This contradicts coverage and excludes the entire positive ray F576. The argument treats inside and bridging candidates at once.

## Exact ledger

Before F576, the residual common budget after F243 is
```math
B=\frac{821}{5016}-\frac{135}{13376\cdot8}
-\sum_{d\in L}\frac1{4d}=\frac{4075}{3250368},
\quad L=\{6,9,12,18,24,27,36,48,54,72,81,96,108,144,162,192,216,243,288,324,384\}.
```
If 864 is absent, its point omission leaves $`313/3250368`$. If it is present, F486 and F648 leave $`383/1083456`$. The new ray costs $`1/2304`$ and is disjoint from all these omissions: no listed ray has base 576, and the high exterior families debited together have all base indices divisible by 384, unlike $`576\cdot5^j`$. Thus the two final residuals are respectively $`-4391/13001472`$ and $`-349/4333824`$. This closes the order-384 quotient in the specified pure-three branch.
