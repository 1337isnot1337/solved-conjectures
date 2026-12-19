# Bollobás–Eldridge–Catlin: a common grid criterion for opposite count offsets

**Status:** Proved structured exact-product packing, including a family with one base-grid axis oversized and the other undersized. This does not give an unconditional partition theorem or resolve BEC. Direct written self-audit only; no independent mathematical review, Lean, or priority claim.

Let cap-plus-one parameters be A,B and both graph orders be $`n=AB-1`$. The source H has P parts of orders $`m_i`$, the target F has Q parts of orders $`n_j`$. Start from one position in each grid cell. Select any simple deletion layer with row degrees $`d_i`$ and column degrees $`d'_j`$. Define residual demands

~~~math
r_i=m_i-Q+d_i,\qquad c_j=n_j-P+d'_j.
~~~

Require them nonnegative. Their common sum is M. Write $`u_i=\min(r_i,(m_i-A)_+)`$ and $`v_j=\min(c_j,(n_j-B)_+)`$. A necessary and sufficient **aggregate quota test** for splitting the residual demands, before enforcing distinct cells, is

~~~math
\sum_i u_i+\sum_j v_j\ge M.
~~~

To see this, choose an integer H orientation total between $`\max(0,M-\sum_j v_j)`$ and $`\min(M,\sum_i u_i)`$. Select source-pair row quotas $`h_i\le u_i`$ of that total and target-pair column quotas $`f_j\le v_j`$ of the complementary total. The other orientation quotas are then $`h'_j=c_j-f_j`$ and $`f'_i=r_i-h_i`$. Conversely summing the two supplying capacities gives the displayed necessary inequality. This is a test for these quotas, not a necessity claim about graph packing.

## A sufficient distinct-cell and conflict margin

Put $`p=\max_j h'_j`$, $`k=\max_i f'_i`$, $`H_*=\max_i h_i`$, $`F_*=\max_j f_j`$, $`R_*=\max_i d_i`$ and $`C_*=\max_j d'_j`$. Let $`M_H=\sum_i h_i`$ and $`M_F=\sum_j f_j`$. Assume the unpinned pool sizes satisfy $`m_i-2h_i\ge Q/2`$ and $`n_j-2f_j\ge P/2`$. Let $`e_H,e_F`$ be exterior maximum degrees, $`D_H=H_*+2e_H`$ and $`D_F=F_*+2e_F`$. The following are sufficient for the two oriented additions to fit with independent carrier pins:

~~~math
\begin{aligned}
M_H=0&\ \text{or}\ (R_*+2D_H+1)p+H_*C_*\lt M_H,
\\ M_F=0&\ \text{or}\ (C_*+p+2D_F+1)k+F_*(R_*+H_*)\lt M_F .
\end{aligned}
~~~

Choose h_i disjoint nonedges in H part i. The internal complement minimum degree is at least $`h_i`$ by the nominal cap, and the unpinned-pool hypothesis guarantees enough vertices for the augmenting-path matching argument. The F choice is analogous. The [prescribed-size swap lemma](https://github.com/1337isnot1337/solved-conjectures/blob/a6ecce08dfb100f7d5687d012482a7aec6871879/research/bec-undersized-grid-capacitated-pairs.md) gives the first orientation with maximum class size p. Its conflict graph joins same-part objects and adjacent endpoints. A source object forbids at most $`R_*`$ deletion columns, and each color is forbidden to at most $`H_* C_*`$ objects. For the second orientation each object additionally forbids rows of H doubles in its own column, giving at most $`C_*+p`$ forbidden colors. A row is forbidden to at most $`F_*(R_*+H_*)`$ objects. Apply the same swap test with class sizes at most k. This realizes both addition sets, disjointly from each other and all deletions.

Set $`K=\max(1,p,k)`$. The theorem follows under exterior caps $`e_H\le\delta Q/K`$ and $`e_F\le\delta P/K`$ for sufficiently small δ: the [two-sided pin audit](https://github.com/1337isnot1337/solved-conjectures/blob/1c3c0c1f3536603b79491b04e9d721e9c299aa28/research/bec-two-sided-forced-pair-carriers.md) uses precisely the unpinned pool sizes, carrier independence, and the bound 2K on pins per opposite part. One can instead use the [bounded exposure audit](https://github.com/1337isnot1337/solved-conjectures/blob/bc5562381acd9742039da7af82f68e32a415451b/research/bec-linear-exterior-forced-carriers.md) with Q and P in place of A and B in its six ratios. Its proof uses those pool scales only. Pins occupy at most one side at each position in either audit.

## A mixed-axis family with automatic quotas

Suppose $`P\ge B`$, $`Q\le A`$, $`P,Q\ge64`$ and $`\max(P,Q)\le M=n-PQ\le PQ/64`$. Make no deletions. Suppose the parts are at least their grid counts and their excesses satisfy $`r_i\le2M/P`$ and $`c_j\le2M/Q`$. Assign **all** double orientations to F: its natural complement capacity in column j is at least $`n_j-B\ge c_j`$. The H orientation is empty. The F margin follows from $`k\le2M/P`$, $`F_*\le2M/Q`$ and $`e_F\le\delta P`$:

~~~math
(2D_F+1)k\le \bigl(8M/(PQ)+8\delta+2/P\bigr)M\lt M .
~~~

The unpinned-pool bounds follow from the same excess caps. This proves the mixed-axis class under the stated exterior test, with no matching reservoir beyond the forced pairs. The geometry is nonempty at scale: for equal A=B=N, choose P approximately $`(1+\tau)N`$ and Q approximately $`(1-2\tau)N`$ with small fixed positive τ, and distribute the excesses almost uniformly. Both caps can be attained without changing those balance inequalities by reserving one H part of size N and allowing a full N-clique inside an F part. The hypotheses remain structural; a general BEC instance need not admit such partitions.

**Attribution.** The original problem is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. The orientation arguments use elementary capacity swaps and the injection lemma of [Lu–Székely](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). The [Kim–Liu result](https://arxiv.org/abs/2612.10346) reaches the unrestricted asymptotic threshold. No priority claim is made for this structured theorem.
