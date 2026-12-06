# Nine uncut edges force terminal matchings or a cyclic cut of size at most nine

Assume a smallest five-flow counterexample $`G`$ has a maximum cut leaving nine uncut edges. Write $`F`$ for those edges and $`H`$ for the bipartite graph of the cross edges. The [oddness and maximum-cut theorem](MATCHING-ODDNESS-AND-MAXIMUM-CUT-TERMINAL-PATHS.md) puts all of $`F`$ in the same shore $`U`$, gives $`|U|-|W|=6`$, and makes $`F`$ a matching. Write $`P`$ for its eighteen ends. Every perfect matching uses exactly three edges of $`F`$. In its complementary 2-factor, each of the six remaining edges of $`F`$ lies on its own odd circuit, and every even circuit avoids $`F`$.

Call a three-element subset $`S\subset F`$ feasible if it is the intersection of $`F`$ with a perfect matching. Then either **all 84 triples are feasible**, or a rejected triple exhibits a cyclic cut of size **six, seven or nine** in $`G`$. All three prescribed edges lie wholly on one side of this cut and at least two other uncut edges lie wholly on the other. In the all-triples case at least **5,376 different deletions of six terminals** have perfect matchings in $`H`$, besides the 84 deletions of three complete pairs.

## Maximum-cut ties exclude the local obstruction

No vertex $`w\in W`$ has three neighbors in $`P`$. If it did, its three neighbors would lie on distinct edges of $`F`$ since $`G`$ has no triangle. Flip $`w`$ and those neighbors together. Exactly the three defect edges at the neighbors become cross edges. Each neighbor has exactly one further cross edge, and these three edges become uncut in $`W`$. The six other old uncut edges remain in $`U`$. This gives a second maximum cut with uncut edges in both shores, contradicting the one-sided conclusion for every maximum cut at nine. Hence $`H[P\cup W]`$ has maximum degree two. In particular all eighteen terminals can be matched simultaneously to different neighbors in $`W`$, since each has degree two and every vertex of $`W`$ has at most two terminal neighbors.

## A failed Hall test gives a physical separator

For a triple $`S`$, delete its six ends from $`H`$. The resulting bipartite graph is balanced. A perfect matching extends by $`S`$ to the required matching of $`G`$, and every matching using $`S`$ arises this way. If the test fails, Hall's theorem supplies $`A\subset U\setminus V(S)`$ with $`B=N_H(A)`$ and $`t=|A|-|B|\ge1`$. Use the original shore $`X=A\cup B`$. Let $`p=|A\cap P|`$, let $`i`$ count the $`F`$ edges wholly inside $`A`$, and let $`j=p-i`$ count the distinct $`F`$ edges meeting $`A`$. Then

```math
 d_H(X)=p-3t,\qquad d_F(X)=p-2i,\qquad d_G(X)=2j-3t\le9.    \tag{NT1}
```

Indeed all $`3|A|-p`$ cross edges at $`A`$ end in $`B`$, and $`B`$ has total cross degree $`3|B|`$. Also $`j\le6`$ since $`A`$ meets no edge of $`S`$. Flipping $`X`$ gives $`d_H(X)\ge d_F(X)`$, so $`2i\ge3t`$. In particular $`X`$ contains at least two complete uncut edges and its complement contains $`S`$. Equality in $`2i\ge3t`$ would give another maximum cut with old uncut edges on both new shores, so $`2i>3t`$.

The interior $`H[X]`$ contains a cycle since all its $`A`$ vertices have cross degree at least two and $`2|A|>|A|+|B|-1`$. If $`G-X`$ were a forest with $`c\ge1`$ components, its order would equal $`d_G(X)-2c\le7`$. It contains all six endpoints of $`S`$. Moreover $`|U\setminus A|-|W\setminus B|=6-t<6`$, so it also contains a $`W`$ vertex. It must consist of those six endpoints and one $`W`$ vertex. That vertex has all three of its neighbors in $`U\setminus A`$ by the definition of $`B`$, contradicting the maximum-cut tie exclusion. Thus both shores contain cycles. Cyclic six-edge connectivity gives $`6\le2j-3t`$, leaving only $`(t,j)=(1,5),(1,6),(2,6)`$ in NT1. In the six-cut case $`i\ge4`$.

## All terminal choices on the six complementary paths

Fix any feasible $`S`$ and a corresponding perfect matching $`M`$. Let $`N=M\cap E(H)`$. Every vertex of $`H-N`$ has degree two except the twelve ends of $`F\setminus S`$, which have degree one. In the full 2-factor $`G-M`$, removing the six uncut edges opens six distinct odd circuits into paths and leaves the even circuits intact. Thus each path joins the two ends of one specified edge of $`F\setminus S`$. Its length is even and every circle of $`H-N`$ is even.

Choose one endpoint of each of the six specified edges, forming $`T`$. Alternating two colors along each path allows either endpoint to miss the first color. Choose exactly the endpoint in $`T`$ and alternate the colors around every circle as well. The first color is a perfect matching of $`H-T`$ and the second is a perfect matching of $`H-T'`$, where $`T'=V(F\setminus S)\setminus T`$. These two matchings and $`N`$ **partition all of $`E(H)`$**. This works for every compatible $`M`$ and each of the 64 choices of $`T`$. Distinct triples give disjoint families of six-terminal deletions, since the six chosen ends determine the three unused pairs. This proves the stated $`84\cdot64=5{,}376`$ if all triples are feasible. Conversely any one infeasible six-terminal transversal identifies a rejected complementary triple and hence the cyclic separator from NT1.

The paths also impose an exchange restriction. For this same $`M`$, let $`C\subset H`$ be a simple $`M`$-alternating circuit which uses at most one edge from each component of $`G-M`$. Then it meets at most one odd component. Indeed switching $`M`$ on $`C`$ opens each visited component at one edge. The old matching edges on $`C`$ join the opened paths into one circuit, in the cyclic order in which $`C`$ visited them. Two or more visited odd components would put two of the six unselected uncut edges on the same circuit, contrary to the equality case for the new matching. This holds for every feasible triple.

## The feasible triples span the full eight-dimensional affine space

The incidence vectors of the feasible triples contain at least nine affinely independent choices. More precisely their convex hull contains

```math
 \left\{\tfrac13\mathbf1_F+y:\ \sum_{f\in F}y_f=0,\quad
             \|y\|_1\le4/21\right\}.                              \tag{NT2}
```

Prescribe increments $`y_f`$ on $`F`$. Orient the cross edges from $`U`$ to $`W`$. Each endpoint of $`f`$ now requires divergence $`-y_f`$ on $`H`$, and all other vertices require zero. The total demand is zero. Route it on a spanning tree of the connected graph $`H`$. Any tree edge carries the demand of a shore, of magnitude at most the total positive demand $`2\sum_{y_f>0}y_f=\|y\|_1`$. Take these signed cross-edge increments and zero off the tree. Their unsigned sums cancel the $`F`$ increments on $`U`$ and are zero on $`W`$. Adding all increments to the constant edge vector $`1/3`$ leaves vertex sums one and every coordinate at least $`1/7`$. As in the [perfect matching perturbation](MATCHING-ODDNESS-AND-MAXIMUM-CUT-TERMINAL-PATHS.md#turning-the-perturbation-into-a-perfect-matching), every odd cut has weight at least one. This follows from the vertex sums on a bipartite shore, and an odd cut with two nonbipartite shores has at least seven edges. Edmonds' theorem places this point in the perfect matching polytope. Projection onto $`F`$ proves NT2. Even in the separator case this gives at least $`9\cdot64=576`$ different feasible transversal deletions. [Edmonds' matching polytope theorem](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf).

The all-triples alternative requires the prescribed path pairing for **every** matching that realizes any triple. These arguments give neither a contradiction in that alternative nor a size bound on the two shores when NT1 supplies a cut.
