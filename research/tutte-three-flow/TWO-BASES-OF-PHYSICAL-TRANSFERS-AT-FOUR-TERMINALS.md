# Two bases of physical transfers at four terminals

Consider the [isolated ordered quartet](FOUR-EDGE-DISJOINT-OBSTRUCTIONS-AT-AN-ISOLATED-ORDERED-QUARTET.md). There are four ternary circulations $U_i$ with four marked edges. On the marks their columns $v_i$ represent the four directions in a ternary plane. The column $v_i$ vanishes exactly at mark $i$. A fifth circulation $Z$ vanishes on every mark. Outside the marks exactly one of the five currents is nonzero on each edge.

A physical exchange can traverse several of these exclusive supports. The following criterion constructs a nowhere-zero three-flow on the original graph. The paths and edge sets in it can traverse arbitrarily many sites.

## Removing two marked currents

Choose distinct indices $i,t$. In $U_i$ keep the current at $t$ and erase its two other nonzero marked currents. Let $X$ be the set of endpoints of the erased edges, and $b$ the divergence of the two erased currents on $X$, using outgoing minus incoming current. The remaining divergence is $-b$. Sign the three other columns so their sum on the marks is $v_t$. This is possible because the signed sums of three different directions of a ternary plane give zero and both nonzero vectors on each of those three directions: for example write the directions as $u,v,u+v$ and use their eight signed sums. Give $Z$ either sign. Reversal of all these donor signs changes $v_t$ to $-v_t$. Both choices fill the other three marks and leave the retained mark $t$ nonzero.

Orient the unmarked exclusive donor edges by their signed unit currents. A **transfer** is a subset of these oriented physical edges with zero ternary divergence off $X$. Its boundary is its divergence on $X$, in the vector space
```math
 W=\{x\in\mathbb F_3^X:\textstyle\sum_{p\in X}x_p=0\}.
```
If transfers are edge-disjoint, any subfamily can be added to the baseline current. On each selected edge the current changes from one to two in its oriented coordinates. Thus if the subset sums of the boundaries contain $b$, this gives the required nowhere-zero flow. If they contain $-b$, reverse all donor signs and use the same physical edge sets. In particular $b=0$ already gives a flow.

**Two-base criterion.** Suppose the transfer boundaries of an edge-disjoint family include two disjoint bases of $W$. When $|X|\le3$ this suffices. When $|X|=4$, one additional edge-disjoint transfer with any nonzero boundary suffices. Without that additional transfer, failure requires the six basis boundaries to sum to zero and their subset sums to omit exactly $b,-b$.

## Subset sums of two ternary bases

Let $r=\dim W$. Take one basis as the standard coordinate vectors $e_i$ and write the other as columns of an invertible matrix $M$. In the ternary group algebra of $W$ put $x_i=[e_i]-[0]$. It is the truncated polynomial algebra with $x_i^3=0$: the substitutions $[e_i]=1+x_i$ give inverse maps, with $[0]=1$. The lowest-degree term of $[v]-1$ is $\sum v_i x_i$. A product of factors $[v]-1$ is supported, in group coordinates, on the binary subset sums of the selected vectors. A target missed by the complete list therefore has coefficient zero in the product from any sublist.

For $r=3$ the product using both complete bases equals $\mathrm{per}(M)x_1^2x_2^2x_3^2$. Indeed the first basis supplies $x_1x_2x_3$, and all monomials of degree above six vanish. Since $x_i^2=[0]+[e_i]+[2e_i]$, a nonzero permanent gives every target. If the permanent is zero, omit column $j$ of the second basis. The degree-five coefficients of the resulting product at $x_i\prod_{k\ne i}x_k^2$ are the permanents of the submatrices omitting row $i$ and column $j$. Its degree-six term contributes a constant to the group coefficient. The coefficient function of $x_i\prod_{k\ne i}x_k^2$ at target $w$ is $-1-w_i$. Thus every missed target is a common zero of three affine forms with normals given up to sign by the columns of the permanental cofactor matrix.

These normals have rank at least two. If the cofactor matrix had rank one, write it as $uv^{\mathsf T}$. Expansion of the zero permanent along each row gives $u_i(Mv)_i=0$, so some $u_i=0$ since $M$ is invertible. In rank zero there is also a zero cofactor row. The other two rows of $M$ are independent with all two-column permanents zero. They have the same support, since a coordinate occupied in just one row would force the other row to vanish. Ratios of their entries are opposite on every pair of support coordinates. Thus their common support has exactly two coordinates. After permutations the lower two rows are $(0,a,b),(0,c,d)$ and the first entry of the first row is $x\ne0$. The lower right cofactor block is $`x\left(\begin{smallmatrix}d&c\\b&a\end{smallmatrix}\right)`$, invertible by independence. This contradicts rank at most one.

The missed targets lie on an affine line. If $b\ne0$ and both $b,-b$ are missed, that line is $`\{0,b,-b\}`$, whose zero is an empty subset sum. Complementing subsets preserves the missed pair by $w\mapsto s-w$, where $s$ is the total of the six vectors. This forces $s=0$. An extra vector $a\ne0$ parallel to $b$ directly gives one sign. If it is not parallel, $b-a$ lies outside the line and is a subset sum, giving $b$ with the extra transfer.

In rank two the analogous products omitting one column of the second basis have degree three leading coefficients given by its one-entry permanental minors. Their two normals are independent, as is seen by reversing the rows and columns of the matrix. Thus at most one target is missed. In rank one two nonzero entries give all residues. These observations prove the criterion in every possible rank.

Consequently, for any family of at least seven edge-disjoint transfers with nonzero boundary in a failing instance, some subspace of codimension $c\ge1$ contains all but at most $2c-1$ of its boundary vectors. Indeed the family has no two disjoint bases. The two-base packing theorem gives a sublist of rank $r-c$ with fewer than $2c$ elements outside it; take its span. [Matroid union and the base packing formula](https://dwest.web.illinois.edu/pubs/matrunc.pdf).

## Directed paths suffice with two spanning trees

Suppose the transfers are directed paths with distinct endpoints in $X$. Regard each as a link between those two endpoints. If the terminal multigraph contains two edge-disjoint spanning trees, the paths already suffice without an extra transfer. Paths may share physical vertices but must be edge-disjoint.

Contract two parallel terminal links, saving them for the lift. In each spanning tree the contraction leaves a connected spanning graph, so the two remaining link sets still contain disjoint spanning trees after deleting loops. Any binary choice realizing the projected demand lifts: the two parallel links, with arbitrary orientations, realize all three residues along their common direction. For up to three remaining terminals a simple graph cannot contain two disjoint spanning trees unless only one vertex remains.

With four terminals and no parallel links the two trees form $K_4$. The binary subset sums are a translate of the boundaries from nowhere-zero ternary link currents, because $`\{0,v\}=-v+\{-v,v\}`$. Every nonzero balanced boundary on $K_4$ is the boundary of an orientation. With two zeros, take the transitive tournament with scores $0,1,2,3$. With one zero the other three entries coincide; take a source or a sink joined to an oriented triangle. With no zeros there are two of each sign; orient a four-cycle cyclically and orient each diagonal to obtain scores $1,1,2,2$. Thus the subset sums omit at most one target. Since either sign of the nonzero demand suffices, this proves the path criterion.

The [exact verifier](verify_four_terminal_ternary_transfers.py) checks all oriented second bases through dimension three and a mixed exchange in the previously constructed five-edge-connected quintic graph with rigid individual regions. For an arbitrary minimum counterexample it remains to force enough compatible transfers in one donor orientation. Undirected connectivity alone prescribes currents on the four marks without controlling the signs on the donor edges.
