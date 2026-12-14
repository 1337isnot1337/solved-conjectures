# A local obstruction to augmenting a partial transversal

This is a separate reduction toward [the all-orders question](README.md). Unlike the block argument it starts in an arbitrary array. The pivot is closely related to the fixed-row swaps in [Best, Pula and Wanless, Algorithm 1](https://arxiv.org/pdf/1911.05936#page=9). Their Figure 2 illustrates why one cannot simply assume that a swap walk terminates. For a related invariant on additive pairs see [Hou, Hu and Wang, Lemma 3.1](https://arxiv.org/pdf/2612.18393#page=3).

Fix a partial transversal of size $k$ and symbol set $S$. Restrict to its rows and columns together with one extra row and two extra columns. All rows and columns below are in this rectangle. Start with the free row $r_0$ and either ordering $c_0,c_1$ of the free columns.

At step $i$, probe $s_i=L(r_i,c_i)$. If $s_i$ is new, add this cell and stop. Otherwise replace the unique selected cell of that symbol, say $`(r_{i+1},c_{i+2})`$, by the probed cell. The ordered free columns are now $c_{i+1},c_{i+2}$. Thus a successful run gives a transversal of size $k+1$ covering all these rows and retaining all of $S$, though the selected positions may change.

## What a cycle forces

In an infinite run, pass to a periodic part, which exists since the matching, free row and ordered free columns have only finitely many states. Read its indices cyclically. Let $T$ be the set of probed symbols on the period and $h=|T|$. The selected positions of the other symbols stay fixed. The active rows and columns, obtained by deleting those fixed positions' rows and columns, number $h+1$ and $h+2$. Every active column occurs as a spare $c_{i+1}$ because each active selected position is eventually released. The same argument gives every active row.

Form a bipartite graph $B$ on the active symbols and columns with edges $`(s_i,c_{i+1})`$. Each vertex occurs, so it has at most $h$ components.

**If the rows have no repeated symbols, $B$ has at most $h-1$ components.** Otherwise every component has just one symbol, so a function $g$ satisfies $s_i=g(c_{i+1})$. Let $j$ be the next occurrence of $s_i$ after $i$, allowing wraparound. Its release gives

```math
r_{j+1}=r_i,\qquad c_{j+2}=c_i,\qquad
s_{j+1}=g(c_i)=s_{i-1}.
```

But $L(r_i,c_{i+1})=s_{i-1}$ by the preceding release, and $L(r_i,c_{j+1})=s_{j+1}$ by the new probe. Row uniqueness forces $c_{j+1}=c_{i+1}$. Hence every symbol has just one spare, impossible with $h+2$ columns. In particular there must be both a symbol seen with two different spares and a spare seen with two different symbols.

## Three independent column differences

One can impose additive relations **only on the probed cells of a period**. Take any labels $a_r,b_c,d_s$ in an abelian group such that $a_r+b_c=d_s$ on these cells. All released cells on the period are also probed cells, since each was previously inserted. The quantity

```math
H=a_{r_i}+b_{c_i}+b_{c_{i+1}}=d_{s_i}+b_{c_{i+1}}
```

is constant. Indeed the release gives $a_{r_i}+b_{c_i}=a_{r_{i+1}}+b_{c_{i+2}}$. Thus within each component of $B$ all column labels coincide, and all symbol labels coincide. In a row-Latin array the $h+2$ active columns lose at least three distinct values and the $h$ active symbols lose at least one.

In particular take the free abelian group on the row, column and symbol names, modulo the integer span of the cell vectors $a_r+b_c-d_s$ on the period. The integer span then contains at least three independent pure column differences and one nonzero pure symbol difference. To see independence choose a representative column in each component and subtract its basis vector from each other column vector of that component. This gives at least $h+2-(h-1)=3$ independent vectors before taking the quotient. This conclusion concerns the local support of a failed walk, even if no group structure was given.

Here is a sufficient test before running the walk. Take relations on all cells of the rectangle with symbols in $S$. If there exist abelian labels separating the symbols in $S$, or losing at most two distinct column labels in the whole rectangle, the walk must augment. The period would inherit these relations and cannot have more label losses on a subset. Without row uniqueness at most one column loss still suffices by the weaker bound of $h$ components.

The [equality case](THREE.md) requires at least eleven active symbols and a graph of rows with three cycles. There is a sharp 30-step example.

## A test without additive labels

Construct a graph on pairs $`(s,c)\in S\times C`$, with $C$ the columns of the rectangle. For distinct columns $a,b$ in a row $r$, join

```math
(L(r,b),a)\quad\text{and}\quad(L(r,a),b)
```

when both symbols are in $S$. Consecutive pairs $`(s_{i-1},c_i)`$ and $`(s_i,c_{i+1})`$ are adjacent via row $r_i$. In a Latin array this walk never immediately reverses. Indeed $c_i,c_{i+1},c_{i+2}$ are distinct. One may first iteratively delete vertices of degree at most one, since no periodic walk of this kind can use them.

For each remaining connected component, view its pairs as edges between symbols and columns, keeping only incident vertices. A failed period would put all edges of $B$ in one such component. Thus in at least one component the number of incident columns minus the number of bipartite components must be at least three, and some column must be paired with two symbols. These conditions persist on adding edges, including edges with previously absent endpoints. Failure of this necessary test guarantees augmentation.

In a counterexample to the near-transversal conjecture, take a maximum partial transversal. Every choice of a free row and two free columns must pass both obstruction tests, including after permuting the three coordinate roles. Ruling out this simultaneous behavior is still open here.

## A short additive corollary

Let $k+1$ arbitrary row elements of an abelian group be given, with repetitions allowed, and $k+2$ distinct column elements. In their sum array **any** partial transversal of size $k$ augments by the walk in at most $k+1$ probes. Indeed up to and including the first repeated probe symbol all spare columns are distinct. Each earlier release was of a different original selected cell, so it supplied a fresh column. The invariant $H$ rules out that first repetition. This proves the probe bound by pigeonhole.

Starting with an empty selection and adjoining rows one at a time, one can therefore pair any $m$ elements with $m$ out of any $m+1$ distinct group elements to make all sums different, in at most $m(m+1)/2$ probes. This corollary permits choosing which column to leave out. It does not prescribe a full matching on two equal-sized lists.
