# The width-eight shores of a two-edge path contraction

Let $`G`$ be a simple quintic graph of minimum order $`n`$ among loopless four-edge-connected multigraphs without a nowhere-zero three-flow. Fix a path $`u,v,w`$ on three distinct vertices and let $`Q`$ contract its two edges to a vertex $`z`$. Suppose $`Q`$ admits a circular $`r`$-flow with
```math
                         8/3\le r<11/4 .
```
For each rounded orientation described below, the resulting width-eight shores can be divided into at most two chains under inclusion by fixing membership of a single vertex set. If two shores are incomparable, the graph contains **disjoint shores of a four-edge bond and a six-edge bond**. Both lie between two of the width-eight shores. When $`G`$ has no nontrivial four-edge cut the entire family is a chain.

## The shore family for one orientation

Write $`H=G-\{uv,vw\}`$ and $`N=N_G(v)\setminus\{u,w\}`$, a set of three distinct vertices. By the [rounded orientation and nested-cut theorem](NESTED-CUTS-FROM-CONTRACTING-A-TWO-EDGE-PATH.md), rounding the circular flow on $`Q`$ gives a strongly connected modulo-three orientation in which every cut has at least $`(3/r-1)`$ times its width in each direction. These counts depend only on the integer outdegrees in $`Q`$. Reversing the whole orientation when necessary, one may therefore use an orientation of $`H`$ with the same prescribed quotient outdegrees, with $`v`$ a sink and residual outdegrees $`(2,0,2)`$ at $`u,v,w`$. The nested-cut theorem also supplies a set containing $`N`$, omitting $`z`$, and having exactly one entering arc in $`Q`$.

Let $`\mathcal F`$ consist of **all** sets with these three properties in this quotient orientation. Every $`S\in\mathcal F`$ has physical cut width $`m`$ congruent to two modulo three, since its quotient divergence is $`m-2`$. Adjoining $`v`$ removes the three edges from $`N`$ and adds $`uv,vw`$, so $`m-1\ge4`$. The opposite-direction lower bound gives $`m\le r/(3-r)<11`$. If $`m=5`$, the three spokes go from $`S`$ to $`v`$ while one of the other two edges enters $`S`$ and one leaves. Giving $`uv,vw`$ opposite signs extends the trace to the shore $`S\cup\{v\}`$ of a nontrivial four-cut. This is excluded in a global minimum by the [four-port and five-port replacement](ALL-TWO-EDGE-PATH-CONTRACTIONS-IN-A-MINIMUM.md#a-four-port-and-a-five-port-replacement). This argument applies to each candidate shore of each such sink orientation. Hence $`m=8`$ throughout, including when $`r=8/3`$. We make no comparison between the families of different orientations.

For any two members of $`\mathcal F`$, their intersection still contains the three neighbors and their union still omits $`z`$. Both therefore have at least one entering arc by strong connectivity. Submodularity of the entering-arc count, whose value is one at both original sets, forces it to equal one at both their intersection and union. Thus $`\mathcal F`$ is closed under both operations. Its smallest and largest members are denoted by $`S_-`$ and $`S_+`$.

## The only possible branching

Group the vertices of $`S_+\setminus S_-`$ according to identical membership in every shore of $`\mathcal F`$. For two such nonempty classes put $`A\preceq B`$ when every shore containing $`B`$ also contains $`A`$. This defines a partial order. The shores are exactly $`S_-`$ together with the unions of classes in its downward-closed subsets. Indeed the smallest shore containing $`B`$ is an intersection of members and consists of $`S_-`$ and the classes at or below $`B`$. Taking unions gives each desired downward-closed subset, with $`S_-`$ realizing the empty subset.

For any antichain $`C_1,\ldots,C_t`$, let $`S`$ be the shore corresponding to all their strict predecessors. Adding any subcollection of these classes gives another shore. In particular $`S`$ and $`S\cup C_i`$ both have width eight, so
```math
        |E_G(S,C_i)|=\tfrac12|\delta_G(C_i)| .
```
Adding two together shows that there is no edge between them: otherwise the width after both additions would decrease by twice their number of joining edges. Three of the eight edges leaving $`S`$ are the permanent spokes from $`N`$ to $`v`$. They meet none of the classes. Consequently
```math
                  \sum_{i=1}^{t}\tfrac12|\delta_G(C_i)|\le5 .
```
Each summand is an integer at least two. Thus an incomparable pair includes a class of width four, and an antichain of three is impossible.

A width-four class is a nontrivial four-cut shore: the graph is quintic and its complement contains the six distinct vertices of the path and $`N`$. The [two-copy four-port replacement](TWO-COPIES-OF-A-MISSING-FOUR-PORT-TYPE.md#every-original-four-cut-is-within-one-vertex-of-a-bisection) gives $`2|C_i|+2\ge n`$ for every such class. Two distinct width-four classes are disjoint and would leave at most two vertices outside their union, whereas all six named vertices stay outside. There is therefore at most one width-four class anywhere in this family. After deleting it all remaining classes are mutually comparable. With its membership fixed, the remaining part of any shore is an initial segment of one chain. This proves the assertion about the two chains.

For an incomparable pair, the other width must now be six. Their respective two and three edges into $`S`$ exhaust its five nonpermanent cut edges. The remaining two and three edges of the classes lead outside the shore formed by adjoining both, since the classes have no edges between them. Both classes are connected and each has connected complement: a disconnected side would have at least two components of boundary size at least four, exceeding either cut width. This gives the claimed two physical bonds. The statement leaves the lengths of the chains and the sizes of their layers unrestricted.
