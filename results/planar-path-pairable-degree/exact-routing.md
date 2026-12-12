# Exact routing for disjoint supports on five hubs

This is a partial result toward [Problem 16 of Girão, Mészáros, Popielarz and Snyder](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=13), [preprint Problem 4.2](https://arxiv.org/pdf/1705.06068v1#page=13).
The [separator argument](LOWER.md) singles out five hubs below the half-order threshold. For pairings between disjoint supports, each path has to reach two distinct hubs. Here the total number of edges at the hubs is exactly the minimum needed by those pairings.

## The graph and the theorem

Take a plane triangular bipyramid with apices $A,B$ and triangle vertices $1,2,3$. Use the [two-vertex cells](README.md) on each edge. A cell on $uv$ consists of adjacent vertices $x,y$, each joined to both $u$ and $v$. Its support is the pair of hubs $u,v$. After insertion, delete all nine original edges. The graph stays simple and planar.

Write $X_i$ for the support $Xi$ with $X$ an apex and call these cells spokes. Write $R_i$ for the support formed by the two numerical vertices other than $i$. Take $m_i$ cells of each of the types $A_i,B_i$, and $r$ cells of each type $R_i$, with $r$ positive and even. Assume the $m_i$ are nonnegative integers.

**Theorem.** Every pairing of the nonhubs can be routed by edge-disjoint paths if each demand has one of the following forms.

* One endpoint is in an $A_i$ cell and the other in a $B_j$ cell, allowing $i=j$.
* One endpoint is in an $R_i$ cell and the other in an $A_i$ or $B_i$ cell.

These include all perfect matchings of the nonhubs with disjoint supports at every pair. For $m_1=m_2=m_3=2r$ there are $30r+5$ vertices and every hub has degree $12r$. The theorem is about the nonhubs only. Full path-pairability at even order would have to handle the hub terminals and all other pair types too.

In each cell send one terminal to each hub, using one incident edge apiece. If $x$ goes to $u$ and $y$ to $v$, reserve $uyxv$ as a path from $u$ to $v$. Swapping the terminals gives the other choice. We will arrange that the resulting demands between hubs have precisely one demand for each reserved path of each type. This suffices by concatenation and cycle erasure.

## Orienting the spoke cells

Regard cells as vertices and demands as edges. The resulting multigraph is a union of cycles, including possible double edges. Every triangle cell $R_i$ has two spoke neighbours. Mark it if their apex labels differ. At an unmarked triangle cell they are either both $A_i$ or both $B_i$.

Orient every cycle with no marks cyclically. On the remaining cycles orient the runs from one marked cell to the next, with a whole cycle as one run if it has exactly one mark. At each spoke send the terminal on its outgoing demand to its apex, and the incoming terminal to its numerical hub. Thus an oriented spoke-to-spoke demand from $A_i$ to $B_j$ needs a transfer on $A_j$, and conversely with the labels interchanged.

Here is how to choose the run directions. Let $c_i$ be the number of marked $R_i$ cells. Make a multigraph on the six labels $A_i,B_i$. Each run joins its two end labels, meaning the spoke types next to its marked ends. Each of $A_i,B_i$ has degree $c_i$. When $c_i$ is odd add a temporary edge between them. Orient Euler tours in the resulting even graph, then discard the temporary edges. These orientations give directions for the runs, with a loop directed by either traversal. Among the ends at the marked cells of index $i$, exactly $c_i$ point into those cells. At each individual label, the incoming and outgoing counts differ by at most one. In particular there are equally many marked $R_i$ cells with two incoming demands as with two outgoing demands. Call this common number $b_i$.

## What the triangle cells have to supply

Let $r+s_i$ count the $A_i$ terminals paired to triangle cells. Thus $r-s_i$ counts their $B_i$ counterparts. The total number paired to triangle cells is the same for the two apex labels, since all other demands pair one of each. Consequently
```math
\sum_i s_i=0,\qquad |s_i|\le r,\qquad c_i\le r-|s_i|,\qquad c_i\equiv s_i\pmod 2 .
```

At triangle cells of index $i$, let $p_i$ count incoming demands from $A_i$ and let $q_i$ count outgoing demands to $B_i$. Each unmarked cell has one incoming and one outgoing demand. Together with the mark balance, this gives $r$ of each direction. In particular $p_i-q_i=s_i$. At the $A_i$ ends the incoming count minus the outgoing count is a number $\delta_i$ of absolute value at most one by the Euler orientation. Since unmarked cells have zero imbalance,
```math
p_i=(r+\delta_i+s_i)/2,\qquad
q_i=(r+\delta_i-s_i)/2,\qquad
\delta_i\in\{-1,0,1\},\qquad \delta_i\equiv s_i\pmod 2.
```
There are either zero or two nonzero $\delta_i$.

Of the $m_i$ incoming terminals at spokes $B_i$, exactly $m_i-q_i$ have come from other spokes and already require that many transfers of type $A_i$. This leaves $q_i$ transfers of type $A_i$ to be produced by demands involving triangle cells. Similarly we need $r-q_i$ transfers of type $B_i$ and all $r$ transfers of type $R_i$.

Take a triangle cell $R_i$ with one incoming demand from a spoke $X_i$ and one outgoing demand to a spoke. Choose $j\ne i$ as its destination. Assign the incoming terminal to hub $j$ and the outgoing terminal to the remaining numerical hub $k$. The two demands now need precisely $X_j$ and $R_j$, the latter joining $k$ to $i$.

Pair off the $b_i$ double-incoming cells with the $b_i$ double-outgoing cells. Each such pair can supply two destinations, one for $A$ and one for $B$, provided they are distinct. Indeed the two incoming demands have different apex labels, so send their terminals to the two selected destinations. The two outgoing demands from the other cell need $R_j$ and $R_k$ in either assignment.

We seek two nonnegative integral tables $U,V$ with zero diagonal, listing the numbers of destinations from $i$ to $j$ for $A,B$ respectively. The row sums of $U,V$ must be $p_i,r-p_i$, and the column sums $q_i,r-q_i$. This also gives column sum $r$ in their sum $T$, accounting for every triangle transfer.

It suffices that $T_{ij}\ge b_i$ for both $j\ne i$. Indeed $p_i,r-p_i\ge b_i$ because each double-incoming cell contributes one of each label. In row $i$ we can then make $b_i$ pairs of opposite labels with different destinations, since
```math
\min(U_{ij},V_{ik})+\min(U_{ik},V_{ij})
=\min(p_i,r-p_i,T_{ij},T_{ik})\ge b_i.
```
Use the remaining entries singly.

## The table with a one-unit correction

Put $h=r/2$. Begin with $T_{ij}=h$ off the diagonal. We may increase the entries on a directed three-cycle by one and decrease the reverse entries by one. In either case all row and column sums are $r$. To take $0\le U\le T$ with the prescribed margins and then $V=T-U$, integral max-flow gives exactly the following nontrivial requirements, with $P=\sum p_i=\sum q_i$.
```math
p_i+q_i\le P,\qquad
2r-p_i-q_i\le 3r-P,\qquad
|p_i-q_j|\le T_{ik}\quad(i,j,k\ \text{distinct}).
```

For clarity, the source sends $p_i$ to row $i$, the row-to-column capacities are $T$, and the columns send $q_j$ to the sink. For a single row on the source side with column $i$ alone there, the inequality is $p_i\le q_i+r$, automatic. With a different single column $j$ it is $p_i-q_j\le T_{ik}$. With two columns the only possible restriction comes from excluding column $i$, giving $p_i+q_i\le P$. Reversing the network and exchanging sides gives the opposite bound $q_j-p_i\le T_{kj}=T_{ik}$ and covers all cuts with two columns.

It remains to take two rows and one column on the source side. If the omitted row and the included column have the same index $k$, the condition is $P-p_k\le q_k+r$, the second displayed inequality. For rows $i,j$ and column $i$, it is $p_i+p_j\le q_i+r+T_{jk}$, which follows by adding $p_i\le r$ and $p_j-q_i\le T_{jk}$. Cuts with all or none of either class give only the margin bounds.

The first two inequalities follow from
```math
|2\delta_i-\sum_j\delta_j|\le 2\le r .
```
For the last one write
```math
2(p_i-q_j)=\delta_i-\delta_j-s_k.
```
The initial table works unless the absolute value exceeds $r$. It is even, so in that event it must equal $r+2$. After relabelling indices and interchanging $A,B$ if necessary, we have
```math
\delta_i=1,\quad \delta_j=-1,\quad \delta_k=0,\quad
s_k=-r,\quad s_i+s_j=r.
```
Here $s_i,s_j$ are odd integers between $1$ and $r-1$. Increase $T_{ik},T_{kj},T_{ji}$ to $h+1$ and decrease the other off-diagonal entries to $h-1$. On the three decreased entries the required doubled bounds are $r-2,s_i-1,s_j-1$ in some order. All fit. On the increased entries the doubled requirements are at most $r+2$. Since every $s_\ell$ is now nonzero, $2b_\ell\le c_\ell\le r-1$ gives $b_\ell\le h-1$. In the initial case the bound $b_\ell\le h$ was enough.

This constructs the tables, and therefore the desired paths.

## Checks and scope

[Verification script](exact-routing.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1655) · [Earlier upper and lower bounds](README.md).

The script enumerated all 60,400 choices of the margin and imbalance vectors above for even $r$ from 2 through 32. For each it checked feasibility with the largest double-pair counts allowed by the label counts. In 1,632 cases a one-unit correction was needed. It also routed 600 deterministic test pairings for six even values between 2 and 32, including 163 cases using a correction. It expanded the walks and checked that they cover the actual edges once each. These checks support the written proof.

Cinna Davis directed the research. Codex developed and checked the argument on 12 December 2026. No independent review or Lean verification is claimed. The [earlier source review](REVIEW.md) and [issue search update](https://github.com/1337isnot1337/solved-conjectures/issues/1655#issuecomment-7646795728) concern the original question.
