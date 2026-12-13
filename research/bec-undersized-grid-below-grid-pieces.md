# Bollobás–Eldridge–Catlin: undersized grids with below-grid pieces

**Status:** Proved structured exact-product packing when both axes are undersized and some pieces on both sides are smaller than even their grid counts. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Use the [mixed undersized framework](https://github.com/1337isnot1337/solved-conjectures/blob/db46a230fe0f655b194a89477aaa6ce7d4a3bc02/research/bec-mixed-undersized-grid-quotas.md): caps plus one A,B, order AB−1, counts $`P=B-p`$ and $`Q=A-q`$, and piece sizes $`A+s_i`$ and $`B+t_j`$. Assume $`A,B\ge64`$, $`1\le p\le B/4`$ and $`1\le q\le A/4`$. Now allow $`|s_i|\le A/4`$ and $`|t_j|\le B/4`$; in particular $`q+s_i`$ and $`p+t_j`$ may be negative.

Write $`u^+=\max(u,0)`$ and $`u^-=\max(-u,0)`$ and put $`D_H=\sum_i s_i^-`$ and $`D_F=\sum_j t_j^-`$. Let

~~~math
R_H=\sum_i(q+s_i)^-,\qquad R_F=\sum_j(p+t_j)^-,\qquad R=\max(R_H,R_F).
~~~

Assume there is a simple common deletion graph of mass R with row degrees $`r_i\ge(q+s_i)^-`$ and column degrees $`c_j\ge(p+t_j)^-`$. On any side attaining R the degree requirements are exact, by the total. Thus every deletion touches a piece that will have zero double quota, even when the two deficit totals are unequal.

The criterion has useful automatic sufficient tests. For example if $`R=R_H>0`$, let $`\rho_H=\max_i(q+s_i)^-`$ and $`C=\max\{\max_j(p+t_j)^-,\lceil R/Q\rceil\}`$. Choose column degrees between their lower demands and C summing to R; this is possible because $`R_F\le R\le QC`$. The sufficient condition $`R\ge\rho_H C`$ realizes these degrees by Gale–Ryser: for at most C rows use the lower bound kR/C on the truncated column capacity, and for more than C rows use the total R. The transposed test holds when $`R=R_F`$. Other explicit simple realizations can be supplied directly; in particular when the totals agree and each positive deficit is one, a matching suffices.

## Delete the deficient cells before assigning the doubles

Make the specified R deletions. Define nonnegative excesses relative to the reduced baseline by $`a_i=q+s_i+r_i`$ and $`b_j=p+t_j+c_j`$. These satisfy $`a_i\ge s_i^+`$ and $`b_j\ge t_j^+`$. Choose integers $`0\le z_i\le s_i^+`$ totaling $`pq-1+D_H+D_F-R`$. This total is nonnegative because $`pq\ge1`$ and $`R\le\max(D_H,D_F)`$. It is at most $`\sum_i s_i^+`$ because their difference is $`pQ-D_F+R=\sum_j(b_j-t_j^+)\ge0`$.

Take the following orientation quotas:

~~~math
h_i=s_i^+-z_i,\quad h'_j=b_j-t_j^+,\quad f_i=a_i-s_i^++z_i,\quad f'_j=t_j^+.
~~~

Pairs h,h' are H row-column demands; f,f' are F row-column demands. Both H sums equal $`M_H=pQ-D_F+R`$. Both F sums equal $`M_F=Bq-1+D_F`$. Suppose $`R=R_H`$. Every deletion is in a below-grid row and its exact deficit degree restores that row to $`a_i=0`$, so $`h_i=f_i=0`$ there. Thus no double can touch any deleted cell regardless of which F columns receive additional deletions. The transposed argument works for $`R=R_F`$. Exact orders follow by adding $`a_i`$ or $`b_j`$ to the reduced baseline counts.

## Apply the swap-coloring criterion

Let $`H_*=\max_i h_i`$, $`T_*=\max_j t_j^+`$, $`b_*=\max_j h'_j`$, $`k=\max_i f_i`$, and $`K=\max(1,b_*,k)`$. Let $`e_H,e_F`$ be exterior maximum degrees and define $`d_H=H_*+2e_H`$, $`d_F=T_*+2e_F`$. A sufficient test is

~~~math
M_H=0\quad\text{or}\quad (2d_H+1)b_*\lt M_H,\qquad
(b_*+2d_F+1)k+H_*T_*\lt M_F,
\qquad e_H\le\delta A/K,\quad e_F\le\delta B/K.
~~~

Here δ is a sufficiently small absolute constant. Apply the [swap lemma](https://github.com/1337isnot1337/solved-conjectures/blob/a6ecce08dfb100f7d5687d012482a7aec6871879/research/bec-undersized-grid-capacitated-pairs.md) first to H with exact color sizes $`h'_j\le b_*`$ (omit if $`M_H=0`$); then to F with exact sizes $`f_i\le k`$ and at most $`b_*`$ forbidden rows per object. A row is forbidden by at most $`H_*T_*`$ F objects. Mandatory complement pairs exist from the caps and the conflict graph construction makes each carrier's pins independent in its own graph. The free pools are at least 3A/4 and 3B/4; only above-cap pieces offer pins. The [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) establishes packing. The equal-deficit case satisfies $`b_*\le p`$ as in the earlier argument.

For a checkable growing family, let A=B=N and p=q=1. On each side take an integer m with $`1\le m\le (N-1)/4`$; among the N−1 parts let m have deviation −2 from N, 3m have deviation +2, and the rest have deviation +1. Each deviation sum is N−1 as required. The m below-grid rows and columns each require one deletion, so choose a matching as the common deletion layer. Put $`z_i=1`$ in the 3m positive source pieces of deviation +2, zero elsewhere. Then $`M_H=N-1-m`$, $`M_F=N-1+2m`$, $`H_*=1`$, $`T_*=2`$ and k=2. The two swap margins hold for large N and sufficiently small fixed exterior degree fractions. A linear fraction of pieces can thus lie below even the grid counts.

For unequal totals, the common-deletion capacity test and larger color quota are indispensable to this proof. Original conjecture attribution: [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The permutation-conflict argument uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for general asymptotic and exact bounded-cap cases. The searched primary literature did not establish priority or verify the unrestricted exact case.
