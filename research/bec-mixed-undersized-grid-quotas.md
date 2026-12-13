# Bollobás–Eldridge–Catlin: mixed undersized grids below nominal cap sizes

**Status:** Proved exact-product structured packing with both partition counts below the opposite degree caps plus one. Some pieces may be smaller than their graph's nominal cap plus one. The proof gives a checkable capacity criterion, not a characterization. Direct written self-audit only; no independent mathematical review, Lean, priority claim, or unrestricted resolution.

Let $`A,B\ge64`$ be the degree caps plus one, and both graphs have order AB−1. The source H has $`P=B-p`$ parts of sizes $`A+s_i`$ and the target F has $`Q=A-q`$ parts of sizes $`B+t_j`$. Take

~~~math
1\le p\le B/4,\quad 1\le q\le A/4,\quad
-q\le s_i\le A/4,\quad -p\le t_j\le B/4 .
~~~

Thus no piece is smaller than the opposite grid count, but pieces can be under the nominal cap. Use $`u^+=\max(u,0)`$ and $`u^-=\max(-u,0)`$ for signed u, and define $`D_H=\sum_i s_i^-`$ and $`D_F=\sum_j t_j^-`$.

## Feasible quotas

Choose integers $`0\le z_i\le s_i^+`$ totaling $`pq-1+D_H+D_F`$. Such a choice always exists: the difference between $`\sum_i s_i^+=Ap-1+D_H`$ and the desired z-total is $`pQ-D_F\ge0`$, since each $`t_j^-\le p`$. The distribution of z can be chosen to help the quantitative test below.

Use four orientation quotas:

~~~math
h_i=s_i^+-z_i,\quad h'_j=p-t_j^-,\quad f_i=q-s_i^-+z_i,\quad f'_j=t_j^+.
~~~

Here h and h' give row and column degrees of H-oriented doubles; f and f' do the same for F. They are nonnegative. The two H totals equal $`M_H=pQ-D_F`$; the two F totals equal $`M_F=Bq-1+D_F`$. Row occupancies will be $`Q+h_i+f_i=A+s_i`$, and column occupancies $`P+h'_j+f'_j=B+t_j`$. These identities show exactly how the shorter pieces are accommodated without a negative number of cells.

Write $`H_*=\max_i h_i`$, $`T_*=\max_j t_j^+`$, $`k=\max_i f_i`$ and $`K=\max(p,k)`$. Let $`e_H,e_F`$ denote maximum exterior degrees, and put $`d_H=H_*+2e_H`$, $`d_F=T_*+2e_F`$. A sufficient capacity test is

~~~math
M_H=0\quad\text{or}\quad (2d_H+1)p\lt M_H,\qquad
(p+2d_F+1)k+H_*T_*\lt M_F.
~~~

Assume also $`e_H\le\delta A/K`$ and $`e_F\le\delta B/K`$ for sufficiently small absolute δ. Then the graphs pack.

## Proof of the capacity test

In each positive H part choose h_i disjoint internal nonedges. The complement has minimum degree at least $`s_i^+`$ there and, by the usual augmenting-path argument, a matching of that size. The F-positive parts similarly supply $`t_j^+`$ pairs. No pair is required **from** a negative part.

Use the [prescribed-size swap-coloring lemma](https://github.com/1337isnot1337/solved-conjectures/blob/a6ecce08dfb100f7d5687d012482a7aec6871879/research/bec-undersized-grid-capacitated-pairs.md). For the H objects, prohibit same-source-part or adjacent endpoints inside a carrier; the conflict degree is at most $`d_H`$. Assign exact color sizes $`h'_j\le p`$, by the first test. If $`M_H=0`$ skip this step. For the F objects use conflict degree bound $`d_F`$ and exact color sizes $`f_i\le k`$. An F object forbids the rows with an already selected H double in its own column, at most p. Any one row is forbidden by at most $`H_*T_*`$ F objects, since it has at most $`H_*`$ occupied cells and each contributing column has at most $`T_*`$ objects. The second inequality gives the disjoint F orientation.

Pin the selected pairs. All other cells are occupied once. No position pins both sides and carrier pin loads are at most 2K. In a positive source part the free pool has size $`A+s_i-2h_i\ge A-s_i\ge3A/4`$; in a nonpositive source part it has the full size $`A+s_i\ge3A/4`$. The F calculation is the same with B. All the hypotheses of the [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) hold under the exterior bounds, so the graphs pack.

## A mixed family

Take equal growing caps plus one N and $`p=q=1`$. In each graph, among the N−1 pieces let k₀ have natural deviation −1, let 2k₀ have deviation +2, and all remaining pieces have deviation +1, where $`1\le k_0\le(N-1)/3`$ is an integer. Their sum is N−1, as required. Choose $`z_i=1`$ on the 2k₀ source pieces of deviation +2 and zero elsewhere. Then $`H_*=1`$, $`T_*=2`$, the largest F quota is two, $`M_H=N-1-k_0`$, and $`M_F=N-1+k_0`$. Both swap inequalities hold for sufficiently small fixed exterior degree fractions and large N. Thus a linear fraction of the parts may be smaller than nominal cap size even with both grid axes undersized relative to the degree caps.

This extends the preceding all-above-cap undersized theorem. It does not yet handle pieces smaller than the opposite grid count, which would require deletions as well as the common double orientations. Original attribution is to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin; the conflict audit uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). Compare [Kim–Liu](https://arxiv.org/abs/2612.10346) for general asymptotic and exact bounded-cap results. No priority claim is made.
