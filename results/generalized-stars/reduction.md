# From branching numbers to conditional support sizes

We use the [notation of the question](README.md). In $`St_r(d_1,\ldots,d_{r-1})`$ the root has level one. An edge has one vertex at each level. Put
```math
 I=\{i:d_i>1\},\qquad
 D_{ij}=\prod_{k=i}^{j-1}d_k \qquad(1\le i\le j\le r).
```
The empty product is one. Assume I is nonempty. All comparisons are uniform in the degrees for fixed r.

## A finite reduction

On a set V of r coordinates, take a relation $`R\subseteq [n]^V`$. For $`y\notin S`$ write
```math
 \Delta_R(y\mid S)
 =\max_{a\in[n]^S}|\{x_y:x\in R,\ x_S=a\}|.
```
This number cannot increase on restricting R or enlarging S. Call R **obstructing** if for every ordering $`y_1,\ldots,y_r`$ of V there is a pair $`i\in I`$, $`i\lt j\le r`$ such that
```math
 \Delta_R(y_j\mid S_i)\le D_{ij},
 \qquad S_i=\{y_1,\ldots,y_i\}.
 \tag{1}
```
Thus we may enumerate a finite list depending only on r and I. Each list item picks one test per permutation, imposing all the picked inequalities simultaneously. There are no forbidden subhypergraphs in these tests.

Let $`M_r(n,d)`$ be the largest cardinality of an obstructing relation. We prove
```math
 \mathop{\mathrm{ex}}(n,St_r(d))\asymp_r M_r(n,d).
 \tag{2}
```
In general this leaves an optimization over relations. We use it to obtain an [exponent formula](entropy.md), a [stabilization theorem](stability.md) and [explicit constant-factor answers](small.md) in low uniformities.

**Thinning rule.** If one inequality on the conditional support holds with bound L and we want an integral bound K between one and L, keep at most K possible values of y for each fixed value on S. Keeping those with the largest multiplicities preserves at least a fraction $`K/L`$ of the tuples. Do this successively for finitely many inequalities. Earlier bounds persist.

## Lower bound

Fix an obstructing R with one choice in (1) per permutation. Thin to the bounds
```math
 \max\{1,\lfloor D_{ij}/(2r!)\rfloor\}.
```
This costs at most a constant factor for each of the $`r!`$ inequalities. Shrink each alphabet to at most $`\lfloor n/r\rfloor`$ by another application of the rule with empty conditioning set. For $`n\ge2r`$ only a further constant factor is lost. Make each alphabet a separate vertex class and the retained tuples the edges of a host, padding to n vertices.

Suppose we have a copy of the star. Every path gives an ordering of the vertex classes according to the levels along it. Fix *one* such ordering and its test. For any fixed path prefix through level i, every continuation uses a vertex in class $`y_j`$ somewhere, since each host edge is transversal and this class has not occurred in the prefix. If the thinned bound is one and this prefix occurs with the fixed ordering, every continuation has to use the same vertex of that class. But $`d_i\ge2`$ and the subtrees below distinct children are vertex-disjoint.

For a larger thinned bound we count just the continuations that use this ordering. Their vertices at level j have at most $`D_{ij}/(2r!)`$ possible labels. Each distinct vertex at this level corresponds to just one tree node by injectivity, accounting for at most $`D_{jr}`$ leaves. Thus these paths occupy at most $`1/(2r!)`$ of the $`D_{ir}`$ continuations of the prefix. Sum over the possible prefixes and then over all orders. At most half the leaves have been accounted for, a contradiction.

This explains the use of small *positive* bounds in (1). A factor of two at a branching level cannot be ignored, even when its logarithm is negligible.

## Upper bound

Take a star-free r-graph with e edges and keep an r-partite subgraph with $`m\ge (r!/r^r)e`$ edges, by independent random colouring. We may suppose m positive. Sample a uniform edge X of this subgraph as a tuple ordered by its parts.

Fix a large constant C depending only on r. Say that an order works at an outcome x if for every $`i\in I`$ and $`j>i`$,
```math
 \Pr(X_{y_j}=x_{y_j}\mid X_{S_i}=x_{S_i})
 \le\frac{1}{C D_{ij}} .
 \tag{3}
```
The probability always refers to the original m-edge sample. If at least half the edges have a working order, some one order works on a set A of size at least $`m/(2r!)`$. We show this would embed the star, adapting the [sampling argument for the unavoidable pattern](https://github.com/1337isnot1337/solved-conjectures/blob/80a62cecf1eb93480ab620aeabe184eb179686bb/research/unavoidable-hypergraphs/embedding.md).

Write $`\eta=1/(4r\cdot r!)`$. Repeatedly delete from A all remaining extensions of any prefix of length zero through $`r-1`$ with positive remaining count below $`\eta`$ times its original count. Each prefix is used at most once, so at most $`r\eta m`$ tuples are lost. For the uniform distribution on the nonempty remainder, (3) holds at every realized prefix with bound $`1/(\eta C D_{ij})`$. The numerator of the conditional probability can only shrink, and its denominator retains the stated fraction.

Double each branching degree in I, leaving all ones unchanged. Sample a label for the root according to the first coordinate of the remaining distribution. Given a node and its labelled path through level i, sample its children's labels independently from the next coordinate given the path, continuing independently down the child subtrees. Thus every path is an edge. Distinct levels have disjoint alphabets.

For a fixed leaf path and a level j, another node at level j whose path diverges just after i is possible only for $`i\in I`$. There are at most $`2^r D_{ij}`$ such nodes for each i. Given the labels on the fixed path, each has the conditional distribution at j given the common prefix only. Hence the probability of any collision anywhere on the path is at most $`r^2 2^r/(\eta C)`$. Choose C so this is below $`2^{-r}`$.

Some labelling has fewer than a $`2^{-r}`$ fraction of leaves whose paths have a collision. Discard those leaves and prune upwards, discarding a node at level i if it has fewer than $`d_i`$ remaining children. A discarded internal node lost at least half its children. By induction at least a $`2^{-(r-i)}`$ fraction of the leaves below any discarded node were initially discarded. The root survives. Keeping exactly the original branching degrees now gives an injective copy, as every node retained is on a collision-free path.

Therefore more than half the edges have no working order. Choose one violating interval for each permutation at each such edge. Some fixed list of choices works on at least
```math
 \frac{m}{2\binom r2^{\,r!}}
```
edges. For each chosen test and fixed prefix every possible value of the tested coordinate has conditional probability strictly above $`1/(C D_{ij})`$ in the original distribution. Consequently the conditional support size on this set of edges is strictly below $`C D_{ij}`$. Apply the thinning rule to obtain (1), at a further bounded cost. This proves (2).
