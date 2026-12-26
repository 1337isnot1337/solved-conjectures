# Terminal matrices for fixed integer divergences of a five-flow

Let $`H`$ have $`p\ge1`$ labeled ports, realized as distinct degree-one terminal leaves. Fix edge orientations and a feasible nowhere-zero $`\mathbb F_5`$ flow $`f`$ at the internal vertices. Lift each value to the integer in $`[1,4]`$ and freeze its exact integer divergence at every internal vertex. Divergence means outgoing minus incoming. Write $`b^f`$ for the signed divergences at the terminal leaves. Other integer flows with edge values in $`[1,4]`$ and these same internal divergences form the section considered here.

There is a $`3p`$ by $`3p`$ matrix $`M_f`$ over a finite extension of $`\mathbb F_5`$ whose minors test every assignment in this section. The extension degree is $`O(p)`$, so the matrix and its marked boundary $`b^f`$ have an $`O(p^3)`$-bit description, independent of the order of $`H`$. For two specified sections on opposite shores, the ranks of their terminal submatrices give an exact gluing test. The reduction applies in particular to the sections supplied by the [one-vertex caps at an eleven-edge cut](A-SYNCHRONIZED-RESIDUAL-CUT-ON-BOTH-ELEVEN-PORT-SHORES.md).

## From a boundary change to vertex-disjoint paths

For each edge of lifted value $`x`$, give its forward residual arc capacity $`4-x`$ and its backward arc capacity $`x-1`$. An integral residual flow with terminal divergences $`\delta_i=b_i-b^f_i`$ and zero internal divergence gives exactly the required change. Subtract uses in opposite directions on an edge when reconstructing its new value. Conversely any lift realizing $`b`$ yields such a residual routing by taking the signed edge differences. Require $`\sum_i\delta_i=0`$ and check the proposed signed port values against their original orientations. Each $`|\delta_i|\le3`$.

Replace each residual capacity by that many parallel unit arcs, including the physical terminal edges. Make a directed line graph with a vertex for each unit arc, drawing an arc between distinct such vertices when the head of the first coincides with the tail of the second. For each terminal $`i`$ add three source slots pointing to the unit arcs leaving it and three sink slots reached from the unit arcs entering it. The slots are all distinct. Let $`A(\delta)`$ select the first $`\delta_i`$ source slots at positive entries, and $`B(\delta)`$ the first $`-\delta_i`$ sink slots at negative entries. By integral flow decomposition, the change is possible exactly when there are $`|A(\delta)|`$ vertex-disjoint directed paths from these chosen sources to these chosen sinks, in any bijection. Disjointness here consumes unit arcs in the physical network and allows different routes through the same ordinary vertex. Removing directed cycles does not change a terminal divergence.

## Simultaneous nonvanishing of the feasible minors

Give every arc of this auxiliary digraph a separate variable over $`\mathbb F_5`$. Let $`X`$ be its weighted adjacency matrix, summing parallel-arc variables in their common entry and discarding loops. The determinant of $`I-X`$ has constant term one. Invert $`I-X`$ over the rational function field and restrict its rows to the source slots and columns to the sink slots. For equal-sized sets $`A,B`$ of such slots, Jacobi's complementary-minor identity writes the corresponding minor as
```math
 \det (I-X)^{-1}[A,B]
       =\pm\frac{\det (I-X)[B^c,A^c]}{\det(I-X)}.                    \tag{TM1}
```
A nonzero term of the complementary determinant must send each selected source along a directed path to a selected sink. Each interior vertex used by a term has one incoming and one outgoing arc, so the term consists of vertex-disjoint paths, optional disjoint cycles and diagonal ones. Conversely a family of disjoint paths yields a term by taking diagonal ones on its complement. The monomial of its chosen arcs determines the term: unused rows and columns must be matched by their diagonal ones. Thus a witness has coefficient $`1`$ or $`-1`$ in characteristic five. In particular TM1 detects linkage even when the residual digraph has directed cycles.

Choose once for each $`p`$ a field $`\mathbb F_{5^k}`$ of size greater than $`1+2^{6p}`$, taking the smallest such $`k`$. The product of the denominator and the numerators for **all feasible** square minors is a nonzero polynomial over $`\mathbb F_5`$. Each variable has degree at most one in any one factor, since its arc occurs in just one matrix entry. There are at most $`2^{6p}`$ pairs of slot subsets. The degree in each variable separately is therefore less than the field size, independent of the number of variables. A nonzero polynomial of individual degree less than the field size cannot vanish on the entire field grid, by the univariate root bound and induction on the variables. Choose one specialization at which this product is nonzero. Every impossible numerator vanishes identically and every feasible numerator survives. The specialized terminal matrix $`M_f`$ has
```math
 b\text{ extends with the fixed internal divergences}
 \quad\Longleftrightarrow\quad
 \det M_f[A(\delta),B(\delta)]\ne0                                    \tag{TM2}
```
for the admissible equal-total requests above, with the empty determinant equal to one. A common representation of the chosen field may be fixed for all fragments of the same arity. Each entry takes $`O(p)`$ bits in a polynomial basis. For testing only the changes from $`b^f`$ to the $`4^p`$ possible signed port assignments, one may instead take field size greater than $`1+4^p`$. The larger field in TM1–TM2 also preserves the ranks used next.

## A rank test for gluing two specified sections

For a terminal subset $`S`$, let $`I_S`$ denote all three source slots of each terminal in $`S`$ and $`J_{S^c}`$ all three sink slots in its complement. The residual network's minimum outgoing capacity separating $`S`$ from $`S^c`$ is
```math
                  \lambda_f(S)=\mathop{\rm rank} M_f[I_S,J_{S^c}].    \tag{TM3}
```
Integer max-flow equals the maximum number of disjoint slot paths between these two sets. Each terminal can send or receive at most three units through its physical edge, so the three slots impose no further restriction. The maximum number of paths equals the largest size of a nonzero square minor of this submatrix by TM1 and the simultaneous specialization.

For two shores orient the two halves of each common edge consistently across its midpoint. Let $`b^A,b^B`$ be the signed leaf divergences of the two chosen baselines. Put $`d_i=-(b^A_i+b^B_i)`$. The sections glue if and only if $`\sum_i d_i=0`$ and for every $`S`$,
```math
 \sum_{i\in S}d_i
 \le \mathop{\rm rank} M_A[I_S,J_{S^c}]
     +\mathop{\rm rank} M_B[I_S,J_{S^c}].                             \tag{TM4}
```
Indeed after identifying the terminals the residual network must route the indicated divergences at the midpoints. For specified midpoint side $`S`$ the minimum outgoing cut capacity is the sum of the two independent shore minima, since their ordinary vertices are disjoint. Integral max-flow with supply and demand gives the equivalence. A successful correction enforces exact equality of the two integer lifts on every joined edge. Reducing modulo five produces a nowhere-zero flow. At eleven ports this takes two $`33`$ by $`33`$ matrices and at most $`2^{11}`$ subset tests regardless of shore order.

For variable port count, the same decision needs only polynomially many rank queries once the two matrices are supplied. The outgoing capacity of a directed cut is submodular. Given two minimizing shores for two terminal sets, their union and intersection are candidate shores for the corresponding terminal union and intersection. This proves submodularity of each terminal cut function. The slack in TM4 is their sum minus a modular function, hence submodular. Minimize it with rank evaluations as the value oracle and test whether its minimum is nonnegative. [Schrijver's strongly polynomial oracle algorithm](https://doi.org/10.1006/jctb.2000.1989).

Different baseline sections can genuinely occur at the same boundary total. For example take two cubic vertices joined by an edge oriented from the first to the second, each with two outward ports. The port values $`(1,2;3,4)`$ require internal value two, while $`(3,4;1,2)`$ require internal value three. Both have outward total ten, but the first vertex has lifted divergence five in the first case and ten in the second. One fixed-divergence section cannot contain both.

The full support is the union of at most $`4^p`$ marked sections: choose one feasible baseline for each realizable ordered boundary trace. The description proves existence of bounded terminal data for a fixed section and provides a check from that data. Selecting baselines that pass TM4 for every pair of shores of a putative minimum counterexample remains open.
