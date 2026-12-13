# Bollobás–Eldridge–Catlin: signed incidence grids with concentrated surpluses

**Status:** Proved exact-product structured case; not a resolution of unrestricted BEC. Direct written self-audit. No independent mathematical review, Lean, or priority claim.

The [large-surplus theorem](https://github.com/1337isnot1337/solved-conjectures/blob/b6a9e264aba3b8dd0e8f7e22c9bf24d14eb352f4/research/bec-mixed-grids-without-neutral-parts.md) uses a square in the maximum deviation. That square can overestimate the slot demand when only a few parts account for the maximum. The following profile test and family cover a regime that fails that bound and has no neutral parts.

## Row-profile cut test

Consider bipartite cell demands with row demands $`r_i`$, column demands $`c_j`$, and total demand R on each side. Suppose the forbidden cells occupy at most $`p_i`$ entries in row i. Write $`C(k)`$ for the sum of the k largest column demands and $`z_+=\max(z,0)`$. A sufficient condition for realization outside the forbidden cells is

~~~math
\sum_i \bigl(r_i-(k-p_i)_+\bigr)_+ + C(k)\le R
\quad\text{for every integer }0\le k\le \text{the number of columns}.
~~~

For any row set S and column set T of size k, the allowed cells in the rectangle number at least $`\sum_{i\in S}(k-p_i)_+`$. The largest possible sum over S of row demands minus this bound is the first sum in the test. The column demand inside T is at most $`C(k)`$. Therefore the test implies all unit-capacity flow cuts. Integrality gives the desired cells; no assumption about where within each row the forbidden cells occur is used.

## Exact packing with no neutral parts and two large deviations

Let $`N=2m+3`$ and $`2\le D\le m/3`$. Both graphs have degree cap N−1 and order $`N^2-1`$. Partition each into N parts with the following deviations from N:

- One part each of deviations +D and −D.
- m parts of deviation +1, and m+1 of deviation −1.

Orders sum to $`N^2-1`$, and no part is neutral. Assume the same weighted exterior test as the [neutral-part packing proof](https://github.com/1337isnot1337/solved-conjectures/blob/8625f3b7a0d59511694b2bc52f2b954837fafbe5/research/bec-automatic-mixed-signed-grids.md): choose d disjoint internal nonedge pairs in each part of positive deviation d; the paired labels have weight 1/d, the other labels have reciprocal singleton-pool size; every vertex has total exterior neighbor weight at most an absolute sufficiently small δ. The matching requirement is feasible from the degree caps as in that proof. Then the graphs pack.

Write $`x_i,y_j`$ for the deviations. Put $`U=D+m`$, so both positive sums equal U and both deficit sums equal U+1. First assign the F-oriented double cells: column j needs $`y_j^+`$ slots, and each used row gets exactly one. There are U slots, so this is an injection into rows, with all m+1 positive rows used before any negative row. The remaining D−1 slots use negative rows. Let $`f_i\in\{0,1\}`$ record the used rows.

Next assign the H-oriented double cells: row i needs $`x_i^+`$ slots, and each used column gets exactly one. Each individual slot has at least N−1 candidate columns because the first orientation forbids at most one cell in its row. The total number of slots U is at most N−1; hence any nonempty subset of slots has at least as many permitted columns as slots. Hall assigns distinct columns. Let $`h_j\in\{0,1\}`$ record the used columns. The two double sets are disjoint.

For deletions set

~~~math
r_i=x_i^-+f_i,\qquad c_j=y_j^-+h_j,\qquad p_i=x_i^++f_i.
~~~

Here $`x_i^-=\max(-x_i,0)`$ and similarly for y. The mass is $`R=2U+1`$, and $`p_i`$ is the exact forbidden degree in row i from both double orientations. The tests are as follows.

- At k=0 the row-profile inequality is equality.
- At k=1 or 2 at least m+3−D negative rows have $`f_i=0`$. Each of those rows has no forbidden cells and positive demand, so reduces the first sum from R by at least one. The two largest column demands sum to at most D+3, since every ordinary column has demand at most 2. The available reduction is at least D+3 by $`m\ge 3D`$.
- For $`3\le k\le D+1`$, an ordinary row contributes zero because $`r_i+p_i\le 3`$. The two exceptional rows have combined demand at most D+2. The top k column demands sum to at most $`D+1+2(k-1)\le 3D+1`$. Their combined bound $`4D+3`$ is at most $`2(D+m)+1`$ by $`m\ge 3D`$ and $`D\ge 2`$.
- For $`k\ge D+2`$ every row contributes zero, since $`r_i+p_i\le D+2`$; the remaining bound is $`C(k)\le R`$.

Therefore the deletion set is realizable disjointly from both double sets. Starting with one slot per cell, these edits leave the exact part orders on both sides. Each double uses the nonedge on its own designated side. Apply the weighted permutation local lemma from the neutral-part proof; it depends on the orientation and the pool weights, not on the presence of neutral parts.

This permits D linear in N, while the sum of surplus masses is linear in N. In particular the earlier sufficient condition $`U_H+U_F+1\ge4(D_H+f)(D_F+h)`$ fails for this family when D grows linearly: there $`D_H=D_F=D`$ and $`f=h=1`$. The weighted exterior condition can still allow nonzero cross edges between the two large-deviation parts, whose pools all have size at least D. It does not permit arbitrary interfaces at the numerous d=1 pair pools.

**Prior art and attribution.** The general graph packing conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and independently Catlin. The cut test uses the classical integral transportation criterion; see [Gale](https://msp.org/pjm/1957/7-2/pjm-v7-n2-p04-p.pdf). The random step uses [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). [Kim–Liu](https://arxiv.org/abs/2612.10346) prove the asymptotic theorem and discuss exact bounded-cap cases. This pass did not identify a primary source giving this concentrated signed-grid family or verify an unrestricted resolution; no novelty claim is made.
