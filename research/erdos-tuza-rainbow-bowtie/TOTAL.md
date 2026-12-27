# A total bound on cut errors suffices for rainbow bowties

OpenAI Codex and Cinna Davis, 27 December 2026

In the [bowtie case of Erdős 811](https://www.erdosproblems.com/811), a complete graph has $`d`$ edges at every vertex in each of six colors. A rainbow bowtie is a pair of triangles with exactly one common vertex using all six colors. Split the colors into families $`R`$ and $`B`$ of size three each. A cut of the vertices prescribes $`R`$ inside the parts and $`B`$ across them. An error is an edge in the wrong family.

**Theorem.** If some cut has $`o(d^2)`$ errors in total, then there are $`\Omega(d^3)`$ rainbow bowties. This order is best possible.

There is no prescribed table of individual colors. A vertex may be incident to a positive fraction of all its edges in error. The proof is computer assisted. It reduces to the [uniform cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7ace17ddca23b25721c44da09acd87c281e87def/research/erdos-tuza-rainbow-bowtie/NEARCUT.md), where the maximum number of errors at a vertex was required to be $`o(d)`$. Sharpness follows from the [twelve-part construction](https://github.com/1337isnot1337/solved-conjectures/blob/ace22284880e081a7144d639c091ae85a6a9dfaf/research/erdos-tuza-rainbow-bowtie/TWELVE.md). The unrestricted [bowtie question](https://github.com/1337isnot1337/solved-conjectures/issues/1809) remains open.

## A marked point

Suppose a sequence has $`o(d^3)`$ bowties. Choose a cut minimizing total errors, retaining the split of the colors. Both sides $`U,V`$ have size $`3d+o(d)`$. Indeed a point of the larger side needs $`3d`$ edges in $`B`$, and any linear deficit in the size of the smaller side would force quadratically many errors. Moving a single point cannot decrease the total. Hence at most $`3d`$ of the $`6d`$ edges at any point are errors.

It suffices to prove that the maximum error degree is $`o(d)`$. Otherwise pass to a subsequence, choosing a point $`y`$ in $`V`$ with a linear number of errors. The number of its edges in $`R`$ to $`U`$, divided by $`d`$, tends along a subsequence to $`q`$. The number of its edges in $`B`$ to $`V`$ has the same normalized limit by balance. Thus $`0\lt q\le3/2`$.

Remove $`y`$ and mark all other points by their side and the color of their edge to $`y`$. Use the finite-color compactness argument in [Marking one error at a time](https://github.com/1337isnot1337/solved-conjectures/blob/7ace17ddca23b25721c44da09acd87c281e87def/research/erdos-tuza-rainbow-bowtie/NEARCUT.md#marking-one-error-at-a-time), here with just vertex marks. The limit has two intervals $`U,V`$ of mass three each, with a distribution of colors on each pair. Call their points ordinary. Conditional on the points, different unordered pairs are colored independently. All assertions concerning the limit hold up to null sets. A possible color has positive conditional probability.

The ordinary edges obey the cut exactly. At almost every point each of the six colors has degree one, with three colors available on each side of its row. The six marks from $`y`$ also have mass one each across the two sides together. In the limit we retain $`y`$ as a fixed additional point with incident colors given by these marks.

If a triangle through $`y`$ has a rainbow palette, its complementary palette has zero density at each of its three vertices. Here and below this assertion concerns almost every sampled triangle, and a density at a vertex uses two fresh ordinary points. Indeed the two triangles would use four free ordinary points, and the finite count of such configurations is at most a constant times the number of bowties. Complementary triangles cannot share an edge. The marked density thus vanishes, and conditional independence proves the assertion.

## Restrictions at ordinary points

Almost every ordinary point $`x`$ belongs to a positive density of rainbow triangles in $`R`$ alone. To see this, count equal-color pairs of edges in triangles through $`x`$ on its side, using unordered pairs of other vertices. The contribution at $`x`$ is $`3/2`$ by the degrees. The other vertices contribute three in total, since for each edge out of $`x`$ the mass continuing in the same color is one. This sums to $`9/2`$, the total triangle mass. Thus the rainbow mass is twice the monochromatic mass. If a positive-measure set on a side had zero monochromatic mass at every point, a sufficiently large random sample within it would almost surely have no monochromatic triangle. This contradicts finite Ramsey theory. In particular **no rainbow triangle in $`B`$ through $`y`$ has positive density**.

Index the colors of each family by $`0,1,2`$. A position $`(i,j)`$ encodes two complementary palettes
```math
  + (i,j) = \{ R_k : k\ne i\}\cup\{B_j\},\qquad
  - (i,j) = \{R_i\}\cup\{ B_h:h\ne j\}.
```
We use the column bound in [A comparison of two rows](https://github.com/1337isnot1337/solved-conjectures/blob/7ace17ddca23b25721c44da09acd87c281e87def/research/erdos-tuza-rainbow-bowtie/NEARCUT.md#a-comparison-of-two-rows). It uses only the ordinary cut and its row degrees. For each $`j`$, at least two of the three negative palettes $`-(i,j)`$ have positive ordinary density through almost every ordinary point.

Let $`M`$ be the set of all positions with positive density of the positive palette through $`y`$. For ordinary $`x`$, let $`T_x`$ be the set of positions with positive mass of the positive palette in $`yxz`$ as $`z`$ varies. Then

* $`T_x\subseteq M`$, and the union of the $`T_x`$ occurring on sets of positive mass equals $`M`$.
* Each entry of $`T_x`$ forbids its negative palette in ordinary triangles through $`x`$. In particular $`T_x`$ has at most one entry per column.
* A positive palette in $`yxz`$ belongs to $`T_x`$ and $`T_z`$. A negative one has position outside $`M`$.

These are consequences of the marked triangle restriction and integration. No condition on a rainbow triangle in $`R`$ through $`y`$ is needed.

## Finite reduction

The [verifier](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-tuza-rainbow-bowtie/check_mixed.py) uses only integers and finite sets. We give its tests and explain why the data of any such marked point pass them.

Number $`R_0,R_1,R_2,B_0,B_1,B_2`$ in that order from 0 to 5. A cell consists of all ordinary points on a specified side with a specified color from $`y`$. Use the color number for a cell on $`U`$ and add six on $`V`$. Only cells of positive mass are retained. A **profile** consists of $`M`$ and six symbols $`s_a`$ recording whether the mass of color $`a`$ from $`y`$ on $`U`$ is zero, strictly between zero and one, or one, coded by $`0,1,2`$ respectively. The mask for a position $`(i,j)`$ is $`2^{3i+j}`$.

The function `profiles` enumerates the $`2^9`$ masks and $`3^6`$ words up to permutations within the two color families. Some $`R`$ color occurs on $`U`$, but at most one is wholly on $`U`$, and at most one $`B`$ color is wholly on $`V`$, by the bound on $`q`$. If any color splits, there must be fewer than three whole colors on either side. Otherwise there are exactly three whole colors on each side. If $`R_i`$ occurs on $`U`$ and $`R_j`$ on $`V`$ with $`i\ne j`$, joining such points forces some position in the row of $`M`$ indexed by the remaining internal color.

A **role** consists of the cell of $`x`$ and the exact set $`T_x`$. In `tags` each position must use the color of $`yx`$ on its positive palette, and there can be at most one per column. We need keep only roles occurring with positive mass.

### Two rows at a time

For almost every pair of ordinary points $`u,v`$, the joint distribution of the colors of $`uz,vz`$ as $`z`$ varies, using mass six in total, is a doubly stochastic matrix of order six. The same holds for $`y,u`$. Every positive entry belongs to a perfect matching in the support. Indeed a doubly stochastic matrix is a convex combination of permutation matrices, by repeatedly applying Hall's theorem and subtracting the smallest entry of a supported permutation. For a proposed support `matched` keeps exactly the union of its perfect matchings. It processes rows in order, storing for each set of used columns the union of all matching edges reaching that state. All extensions use only the used-column set, so unions suffice.

For a point $`u`$ of a given role keep options $`(Z,a)`$ meaning that $`uz`$ can have color $`a`$ to a point of cell $`Z`$. The actual options at a point are those with positive mass there. The test `trim` projects to the pair of colors from $`y,u`$ by replacing $`Z`$ by its color from $`y`$. It discards options outside the union of perfect matchings and then requires coverage of every cell. It also requires the positive palettes with $`y`$ to give exactly the set in the role. The available options are always restricted to positives in this set, so this last test checks only that none are lost.

In `initial` allow the colors of the cut, forbidding rainbow triangles in $`B`$ with $`y`$, positive positions outside the role and negative positions in $`M`$. Apply `trim` and enforce reciprocity between cells, repeating until stable. An option to a cell must be returned in that color by some role in the cell. This follows by symmetry and integration. More precisely, almost every edge of a given color gives an actual option at both ends. The edges failing this at one end have mass zero by integration over the sections of zero mass there.

### An ordinary edge and a third point

Retain a set of colors for every pair of roles. Initially a color must be allowed by the cut and by the one-point options at both ends. Repeatedly filter the options obtained from these pairs by `trim` and remove empty roles. For a proposed edge $`uv`$ of color $`c`$ test it as follows, where $`u,v`$ now stand also for their roles.

1. In `pair_test` form all possible outcomes $`(Z,a,b)`$ with $`z`$ of cell $`Z`$, $`uz`$ of color $`a`$ and $`vz`$ of color $`b`$. Some remaining role of $`z`$ must allow both these edges. If $`c,a,b`$ give a negative palette, its position must be outside all three role sets.
2. Project to $`(Z,a)`$ and $`(Z,b)`$ and use `trim` on each. Require the observed edge itself as an option at both ends. Project to $`(a,b)`$ and use `matched`. Delete every outcome failing any projection and repeat until stable or impossible.
3. Remove a color failing this test. Repeat the role and edge deletions until the checker stops. The function `complete` requires every cell and every position in $`M`$ to be represented.

Indeed for almost every realized edge $`uv`$ of color $`c`$ the actual outcomes as $`z`$ varies with independent edge draws pass all three projections. The joint distribution of the other two colors is unaffected by the draw of $`uv`$. Both one-point projections retain the respective actual options, including the observed edge by the section argument. Thus these deletions never remove a positive-mass role or a color occurring with positive mass between such roles. This proves the reduction.

## A check by hand on one profile

For illustration, take $`M=\{(0,1),(0,2),(1,0)\}`$ and $`s=001122`$, a profile surviving several of the weaker tests. Subscripts on a side name the cell specified by the mark. Fix a typical $`x\in U_{R_2}`$. It must send $`B_0`$ to all of $`V_{R_0}`$ and $`B_1`$ or $`B_2`$ to $`V_{R_1}`$, by the positive positions allowed at $`y`$. Both target cells have mass one.

The cell $`V_{B_0}`$ has positive mass and $`x`$ has exhausted $`B_0`$. For some $`j=1,2`$ it sends $`B_j`$ to positive mass there. Write $`h`$ for the other index in $`\{1,2\}`$. Then $`x`$ sends $`B_h`$ to positive mass of $`V_{R_1}`$ by the degree bound on $`B_j`$. So $`(0,h)`$ and $`(1,0)`$ belong to $`T_x`$.

For almost every $`v\in V_{B_0}`$ with $`xv`$ of color $`B_j`$, the edges from $`v`$ to $`V_{R_0}`$ cannot use $`R_0`$, which would complete $`-(0,h)`$ through $`x`$. They cannot use $`R_1`$ either, which would complete $`+(2,0)`$ through $`y`$. Thus they exhaust $`R_2`$ at $`v`$. From $`v`$ to $`V_{R_1}`$ the color $`R_0`$ would again give $`+(2,0)`$, leaving only $`R_1`$. Together with the $`B_h`$ neighbors of $`x`$ there this gives $`-(1,0)`$ through $`x`$, impossible.

## Reproduction and conclusion

Run `python3 check_mixed.py` from the directory containing this note, using Python 3.10 or later. There are no third-party dependencies. The output is

```text
profiles 2853 after initial test 56
remaining []
```

The first count is the number of representatives after the profile filters. The second counts those with complete initial role sets. The last line means none pass the pair test and subsequent pruning. The outer loop can stop when no color is deleted among surviving pairs even if some roles just disappeared. This only weakens the test and leaves no survivors here.

Thus a mixed point is impossible. In fact this step uses only $`o(d^4)`$ bowties, since the marked configurations have four free ordinary vertices. Returning to the assumed $`o(d^3)`$ bowties, the maximum error degree is now $`o(d)`$, contradicting the uniform cut theorem.

## Review

Two independent internal AI readers checked the reduction at SHA-256 `461d02e856eafb452f378292bfc13b4a6338f7dae2cd17abc40a3054f010fca6` and the verifier at SHA-256 `1ddbcc443bc66d7616ed881460da1c8d7bc18e9e861c34e0aff651adf9491439` on 27 December 2026. Their static readings covered the marked configurations, ordinary column restriction as an input, hand calculation, section argument, profile filters, matching recurrence and eliminations. Neither found a false rejection. Both noted the early stopping detail above. We executed this exact verifier and obtained the displayed counts. The reproduction, conclusion and review sections and math formatting followed the readings. No external refereeing or Lean verification is claimed.
