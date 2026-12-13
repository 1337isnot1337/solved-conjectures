# Bollobás–Eldridge–Catlin: undersized grids with below-grid pieces

**Status:** Proved structured exact-product packing when both axes are undersized and some pieces on both sides are smaller than even their grid counts. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Use the [mixed undersized framework](https://github.com/1337isnot1337/solved-conjectures/blob/db46a230fe0f655b194a89477aaa6ce7d4a3bc02/research/bec-mixed-undersized-grid-quotas.md): caps plus one A,B, order AB−1, counts $`P=B-p`$ and $`Q=A-q`$, and piece sizes $`A+s_i`$ and $`B+t_j`$. Assume $`A,B\ge64`$, $`1\le p\le B/4`$ and $`1\le q\le A/4`$. Now allow $`|s_i|\le A/4`$ and $`|t_j|\le B/4`$; in particular $`q+s_i`$ and $`p+t_j`$ may be negative.

Write $`u^+=\max(u,0)`$ and $`u^-=\max(-u,0)`$ and put $`D_H=\sum_i s_i^-`$ and $`D_F=\sum_j t_j^-`$. Assume the two below-grid deficit totals agree:

~~~math
R=\sum_i(q+s_i)^-=\sum_j(p+t_j)^-.
~~~

Assume also that these below-grid deficits have a simple bipartite degree realization (with negative rows and columns as the only nonzero degrees). An automatic sufficient test, when R is nonzero, is that R is at least the product of the two maximum below-grid deficit degrees, by Gale–Ryser. Another case is that all positive below-grid deficits equal one. The case R=0 recovers the earlier no-deletion setup.

## Delete the jointly deficient cells before assigning the doubles

Make the specified R deletions. Define the nonnegative excesses relative to the reduced baseline by $`a_i=(q+s_i)^+`$ and $`b_j=(p+t_j)^+`$. Observe that $`a_i-s_i^+\ge0`$ and $`b_j-t_j^+\ge0`$. Choose integers $`0\le z_i\le s_i^+`$ totaling $`pq-1+D_H+D_F-R`$. This total is nonnegative because $`pq\ge1`$ and $`R\le D_H,D_F`$. It is at most $`\sum_i s_i^+`$ because their difference is $`pQ-D_F+R=\sum_j(b_j-t_j^+)\ge0`$.

Take H-oriented row and column degrees $`h_i=s_i^+-z_i`$ and $`h'_j=b_j-t_j^+`$, and F-oriented row and column degrees $`f_i=a_i-s_i^++z_i`$ and $`f'_j=t_j^+`$. Both H sums equal $`M_H=pQ-D_F+R`$. Both F sums equal $`M_F=Bq-1+D_F`$. If a row is below its grid count then $`a_i=s_i^+=0`$, so it needs no doubles. The same applies to every below-grid column. Hence **no** double can overlap an initial deletion, and the exact counts follow by adding $`a_i`$ or $`b_j`$ to the reduced baseline position totals.

## Apply the swap-coloring criterion

Let $`H_*=\max_i h_i`$, $`T_*=\max_j t_j^+`$, $`k=\max_i f_i`$ and $`K=\max(p,k)`$. If e_H and e_F are the exterior maximum degrees, define $`d_H=H_*+2e_H`$ and $`d_F=T_*+2e_F`$. The following conditions suffice:

~~~math
M_H=0\quad\text{or}\quad (2d_H+1)p\lt M_H,\qquad
(p+2d_F+1)k+H_*T_*\lt M_F,
\qquad e_H\le\delta A/K,\quad e_F\le\delta B/K.
~~~

Here δ is a sufficiently small absolute constant. Indeed every H-column quota $`h'_j\le p`$: it is p in a positive nominal deviation, $`p-t_j^-`$ for a nonpositive deviation above the grid threshold, and zero below it. The [swap lemma](https://github.com/1337isnot1337/solved-conjectures/blob/a6ecce08dfb100f7d5687d012482a7aec6871879/research/bec-undersized-grid-capacitated-pairs.md) therefore assigns the H pairs with those column sizes, then the F pairs with row sizes $`f_i`$ and at most p forbidden rows per object. The count of objects forbidding row i is at most $`H_* T_*`$. As before, chosen internal complement pairs exist from the caps, carrier pins are independent, and no cell carries both orientations. Free pools are at least 3A/4 and 3B/4; a below-grid piece has its whole remaining/actual order as a free pool and has no pins. The [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) finishes the packing.

For a checkable growing family, let A=B=N and p=q=1. On each side take an integer m with $`1\le m\le (N-1)/4`$; among the N−1 parts let m have deviation −2 from N, 3m have deviation +2, and the rest have deviation +1. Each deviation sum is N−1 as required. The m below-grid rows and columns each require one deletion, so choose a matching as the common deletion layer. Put $`z_i=1`$ in the 3m positive source pieces of deviation +2, zero elsewhere. Then $`M_H=N-1-m`$, $`M_F=N-1+2m`$, $`H_*=1`$, $`T_*=2`$ and k=2. The two swap margins hold for large N and sufficiently small fixed exterior degree fractions. A linear fraction of pieces can thus lie below even the grid counts.

This does not cover unbalanced below-grid deficit totals. Original conjecture attribution: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The permutation-conflict argument uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for general asymptotic and exact bounded-cap cases. The searched primary literature did not establish priority or verify the unrestricted exact case.
