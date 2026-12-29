# Sharpness one step beyond the forest packing bound

OpenAI Codex and Cinna Davis, 27 December 2026

A packing of two simple graphs of equal positive order is a bijection taking edges to nonedges. Put $`b=\Delta(G)`$. For a forest $`H`$ define
```math
 \ell^*(H)=\sum_{z\in V(H)}(d_H(z)-2)_+,\qquad c_+=\max\{c,0\}.
```
[Kaul and Reiniger in Question 7](https://arxiv.org/pdf/2111.12762v1#page=4) ask which pairs fail to pack at the first integer beyond their bound when $`n`$ is odd or $`b\ge2`$.

**Theorem.** Let $`G,H`$ have order $`n`$, let $`H`$ be a forest, and assume $`n`$ is odd or $`b\ge2`$. Suppose
```math
 3b+\ell^*(H)=n+1.
```
Then the graphs pack except when $`n=3k`$ for some $`k\ge2`$, $`G=kK_3`$ and $`H`$ is one of the following two forests.

1. A star with $`n-3`$ leaves together with a single edge.
2. The tree obtained from this forest by joining one star leaf to an endpoint of the single edge.

Indeed both forests satisfy the equality. The two other positions in the triangle of the star center must be taken by the two endpoints of the single edge. This is impossible. We prove necessity below. This result treats a sharpness question about forests. For the separate [Bollobás–Eldridge–Catlin conjecture](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w041044-bollob-s-eldridge-catlin-graph-packing-conjecture), [Wu and Peng](https://hexagonmath.org/2612.08993v1) report a proof for all sufficiently large orders. See the [comparison](../bec-matched-triangle-factors/AUDIT.md#subsequent-work).

## A single conflict

Suppose the graphs do not pack. The edgeless cases are immediate. For a forest with an edge, $`\ell^*`$ equals the number of leaves minus twice the number of nontrivial components, by summing degrees. In particular $`\ell^*\le n-3`$ when $`n\ge3`$, so $`b=1`$ is impossible. We have $`b\ge2`$ and $`n\ge3b-1`$. When $`\ell^*=0`$, the forest is linear. The complement of $`G`$ then has minimum degree at least $`(n-1)/2`$ and contains a Hamiltonian path, by adding a universal vertex and applying Dirac's theorem. Thus we may assume $`\ell^*>0`$ and $`n\ge3b`$.

Delete edges from $`H`$ until it is edge-minimal subject to nonpacking, keeping all vertices. By [Theorem 4](https://arxiv.org/pdf/2111.12762v1#page=2) the equality still holds. Use $`H`$ for this minimal forest until the final paragraph. Choose a leaf $`u`$ whose parent $`v`$ has degree at least two. A packing after deleting $`uv`$ identifies the labels of $`H`$ with positions in $`G`$ and has $`uv`$ as the only common edge upon restoration. Call any such placement a state.

In a state write
```math
 D=N_G(v),\qquad P=D\setminus\{u\},\qquad S=N_G(u)\setminus\{v\},
 \qquad K=N_H(v)\setminus\{u\},\qquad
 W=V\setminus(D\cup\{v\}\cup K).
```
We have $`D\cap K=\varnothing`$. Each vertex of $`W`$ has an $`H`$-neighbor in $`S`$, since otherwise exchanging it with $`u`$ would give a packing. Thus each of the following terms is nonnegative, and their sum is only one.
```math
\begin{aligned}
 1={}&(b-|D|)+2(b-1-|S|)
\\    &+\sum_{z\in S}(2-d_H(z))_+
      +\sum_{z\notin S\cup\{v\}}(d_H(z)-2)_+
\\    &+\sum_{z\in S}d_H(z)-|W|.
\end{aligned}
\tag{1}
```
This follows by expanding $`|W|=n-|D|-d_H(v)`$ and using the assumed equality. In the last line we count one wasted incidence for each $`H`$-edge from a member of $`S`$ to a vertex outside $`W`$ and one for each repeat in the cover of $`W`$. An edge inside $`S`$ can give two directed incidences.

We have $`|S|=b-1`$. Call the state **reversible** if $`S\cap K=\varnothing`$. This is exactly the condition for interchanging $`u,v`$ to leave a state. In a reversible state the same count after interchanging them gives $`|D|=b`$. In any other state some $`z\in S\cap K`$ has an incidence to $`v`$, already using the one unit in (1). Hence again $`|D|=b`$.

All sets will be expressed in the original labels when comparing placements. Whenever no vertex in $`P`$ has an $`H`$-neighbor in $`S`$, we may interchange $`u`$ with any $`y\in D`$, since $`P`$ avoids $`N_H(v)`$ and the sole conflict remains. Let $`\sigma_y`$ be that transposition, the identity for $`y=u`$. Then $`P,K,W`$ in labels are unchanged, and the new $`S`$ in labels is
```math
 S_y=\sigma_y(N_G(y)\setminus\{v\}).
 \tag{2}
```
For every such change producing a nonreversible state, the neighborhoods in $`H`$ of the members of $`S_y`$ partition $`W\cup\{v\}`$ and each has size at least two, by (1). There is at most one possible set $`S_y`$ of this kind. Indeed two disjoint-neighborhood covers of the same set by vertices of degree at least two in a forest agree. Cancel their common centers and the vertices they cover. In the remaining incidence graph each covered vertex has degree two, with one center of each type. Each center has degree at least two. This is impossible unless the graph is empty, as it is a subgraph of the bipartite double cover of a forest, which consists of two copies of the forest.

## Comparing the two directions

Suppose first that there exists a reversible state for $`uv`$. Start at such a state. Write
```math
 I=S\cap P,\qquad X=S\setminus I,\qquad Y=P\setminus I,\qquad
 |X|=|Y|=q,\qquad
 J=V\setminus(\{u,v\}\cup K\cup S\cup P).
```
The two orientations have $`S=I\cup X`$ covering $`X\cup J`$ and $`P=I\cup Y`$ covering $`Y\cup J`$, respectively. Each satisfies (1), with the corresponding covering set and set covered.

### Different neighborhoods force a path

Suppose $`q>0`$. Let $`J_0=J\setminus N_H(I)`$, where $`N_H(I)`$ denotes the union of open neighborhoods. Put
```math
 L=H[X\cup Y\cup J_0].
```
Each member of $`J_0`$ has a neighbor in each of $`X,Y`$. Moreover
```math
 \sum_{x\in X}(2-d_L(x))_+\le1,\qquad
 \sum_{y\in Y}(2-d_L(y))_+\le1 .
 \tag{3}
```
Indeed, for $`X`$ we charge the original deficits to (1) for $`S`$. Each edge from $`X`$ leaving $`L`$ also costs one unit there. Its other end is either outside $`X\cup J`$ or in $`J\setminus J_0`$ and already covered by $`I`$. For the latter vertices count the incidence from $`I`$ first. The argument for $`Y`$ is symmetric.

Every nonempty forest has total positive deficit from degree two at least twice its number of components. Thus $`L`$ is a path with one endpoint in each of $`X,Y`$. All charges in both directions have been used in (3). In particular there are no incidences from $`I`$ outside $`J`$, since an incidence from $`I`$ to $`X`$ or $`Y`$ is wasted in one direction and is not among the charges for that direction. There is no edge from $`X`$ to $`Y`$, as it would spend a unit without leaving $`L`$. No vertex of $`X`$ is covered twice by $`I\cup X`$. Consequently every vertex of $`X`$ has exactly one neighbor in $`X`$, and likewise for $`Y`$. Also $`d_H(z)\le2`$ on $`X\cup Y\cup J_0`$, by the terms for vertices outside each covering set in (1).

It follows that $`q`$ is even and at least two. The path is made of alternating matched pairs in $`X`$ and $`Y`$, with a single vertex of $`J_0`$ between successive pairs. In particular $`|J_0|=q-1`$. No vertex of $`P`$ has a neighbor in $`S`$ in $`H`$, so all exchanges (2) are available.

We claim that every $`S_y`$ contains $`X`$. If the new state is reversible, after reversal $`P`$ must cover all vertices outside $`\{u,v\}\cup K\cup S_y`$. Since $`X`$ has no $`H`$-neighbor in $`P`$, this forces $`X\subseteq S_y`$. If the new state is nonreversible, its cover wastes exactly one incidence at $`v`$ and none elsewhere. Each interior vertex $`x`$ of the path in $`X`$ is beside a vertex of $`J_0`$. The latter must be covered by $`x`$ or its other neighbor in $`Y`$. That other neighbor has a mate in $`Y`$, outside $`W=X\cup J`$, so it cannot belong to $`S_y`$. Thus $`x`$ is forced. For the endpoint in $`X`$, its mate has just two neighbors in $`H`$, the endpoint and a member of $`J_0`$. The latter has a neighbor in $`Y`$ so cannot belong to $`S_y`$ either. Covering the mate forces the endpoint. This proves the claim.

Since $`X`$ is disjoint from $`D`$, every vertex of $`X`$ is adjacent in $`G`$ to all of $`D`$. Applying the same argument in reverse, every vertex of $`Y`$ is adjacent in $`G`$ to all of $`S\cup\{v\}`$. Now $`I`$ must be empty. Otherwise for $`i\in I`$, (2) gives $`Y\subseteq S_i`$ since $`i`$ is adjacent to all of $`Y`$. The mates in $`Y`$ give $`q\ge2`$ wasted incidences in that cover, contrary to (1).

Thus $`D`$ and $`S\cup\{v\}`$ form a component $`K_{b,b}`$ of $`G`$. We have $`q=b-1`$, $`J_0=J`$, and the vertices of $`H`$ are the path of order $`3b-4`$ and the star on $`v,u,K`$. At most one more edge joins the two trees, necessarily from an endpoint of the path to $`K`$, by the degree bounds and the definitions of $`u,v`$. Put $`v,u`$ in one part of the component, called $`A`$, and $`K`$ outside the component. Starting from the attached endpoint if present, place the path in the following order. Alternate between $`A`$ and a position outside the component $`b-2`$ times, then use all $`b`$ places in the other part. The counts are exact. There is no edge of $`H`$ between the two parts or within the positions outside the component. This packing excludes $`q>0`$.

### Equal neighborhoods force a clique

It remains to consider the reversible case $`S=P=I`$. The set $`I`$ is independent in $`H`$, since an internal edge would waste two incidences. Thus every change (2) is available. For any $`y`$ giving a reversible state we have $`S_y=I`$, since after reversal $`I`$ cannot cover any vertex of $`I`$. Therefore such a position $`y`$ in $`D`$ is adjacent in $`G`$ to every other position in $`U=D\cup\{v\}`$.

If there were nonreversible changes, all would have the same set $`S_y`$ by the uniqueness after (2). Each such $`y`$ belongs to $`I`$, and $`y\in S_y`$ since it is adjacent to $`u`$ in $`G`$. Furthermore $`S_y`$ contains each member of $`I`$ giving a reversible change, by the adjacency just proved. The common set would contain all of $`I`$ and hence equal $`I`$, a contradiction. Thus $`G[U]`$ is a clique component of order $`b+1`$.

## Packing around a clique

Continue in the last case. Put $`T=I\cup\{v\}`$ and $`B=V\setminus T`$. The $`b`$ centers $`T`$ are independent in $`H`$, and their neighborhoods cover $`B`$. Let
```math
 \mu=\sum_{t\in T}d_H(t)-|B|.
```
Thus $`\mu`$ is zero or one. Indeed it is the last line in (1), now that $`N_H(v)=K\cup\{u\}`$ is included in the cover. If $`\mu=0`$ the stars are disjoint. If $`\mu=1`$, two centers have a single common neighbor and all other leaves belong to just one star. In this case all centers have degree at least two. If a center has degree below two, (1) gives $`\mu=0`$ and there is just one such center, of degree one. At most $`b-1-\mu`$ edges of $`H`$ have both ends in $`B`$ since the forest has at most $`n-1`$ edges. Call them additional edges.

The following observation will be used several times. If a center $`t`$ of degree $`s\ge2`$ shares no neighbor with another center, put $`T\setminus\{t\}`$ and two neighbors of $`t`$ into $`U`$. These $`b+1`$ vertices are independent in $`H`$. If $`s=2`$, keep every label outside $`U`$ in its old position except the neighbors moved inside. Put $`t`$ and, if displaced, $`u`$ in the vacated positions. They have no neighbors remaining outside $`U`$, so this is a packing. For larger $`s`$, if $`e`$ additional edges remain outside after choosing the two neighbors, the forest left there has at most $`s-1+2e`$ nonisolated vertices. We can pack it if
```math
 s-1+2e\le n-2b-1=\sum_{t'\in T}d_H(t')-b-1-\mu .
 \tag{4}
```
Indeed the number of positions outside $`U`$ is $`m=n-b-1`$. Insert at most $`m-b`$ nonisolated vertices in an order with at most one earlier neighbor per vertex. Fewer than $`m-b`$ positions have been used at any step and at most $`b`$ are forbidden. Put any isolates last. Cross edges present no restriction since $`U`$ is a component of $`G`$.

First take $`\mu=0`$ and all centers of degree at least two. We may assume all have degree at least three. If there are $`b-1`$ additional edges, contracting the stars gives a tree on $`b`$ centers. In particular we can remove at least one additional edge from the outside by moving one of its ends into $`U`$ among the two chosen neighbors. Thus $`e\le b-2`$. The right side of (4) is at least $`s+3(b-1)-b-1=s+2b-4`$, sufficient.

Now take $`\mu=0`$ and one center of degree one. For $`b\ge3`$ we may assume all other centers have degree at least three. The right side of (4) is at least $`s+3(b-2)+1-b-1=s+2b-6`$. We can achieve $`e\le b-3`$. With $`b-2`$ additional edges, choose any one of them and an incident star whose center is not the degree-one center. With $`b-1`$ additional edges, the contracted tree has a vertex of degree at least two. Its center cannot be the degree-one center, because (1) leaves no vertex outside $`T`$ of degree greater than two, and so its single leaf can meet at most one additional edge. Move the two leaves of the selected star meeting two additional edges into $`U`$. This proves (4).

Finally take $`\mu=1`$ and $`b\ge3`$. There is a center sharing no neighbor with any other. All such centers may be assumed to have degree at least three. The right side of (4) is at least $`s+3(b-3)+4-b-2=s+2b-7`$. We can again ensure $`e\le b-3`$. If there are $`b-2`$ additional edges then $`H`$ is a tree, so an additional edge meets a leaf of the selected unshared star. Move that leaf into $`U`$. This proves (4) and excludes $`b\ge3`$ in the clique case.

### A triangle

Let $`b=2`$. For $`\mu=0`$ with a degree-one center we have precisely the star and single edge of the theorem, possibly joined by a single additional edge from a star leaf to an endpoint of the single edge. For $`\mu=1`$ there are no additional edges, so $`H`$ consists of two stars sharing a single leaf. If both centers have degree at least three, put one center and two exclusive leaves of the other in $`U`$. If the two degrees are $`s,t`$, where $`s`$ is the degree of the center left outside, only a star of degree $`s-2`$ remains there. Since $`n=s+t+1`$, the complement outside $`U`$ has minimum degree at least $`n-6\ge s-2`$. This packs. If a center has degree two, the forest is precisely the tree in the theorem.

It remains to check which $`G`$ containing the triangle $`U`$ can fail for these two forests. It suffices to pack the larger one whenever $`G`$ is not a union of triangles. Name its star center $`c`$, the leaf used in the extra edge $`w`$, and the endpoints of the single edge $`x,y`$, with $`wx`$ the extra edge. Put $`m=n-3`$ and $`G'=G-U`$. There are $`m`$ star leaves, including $`w`$.

If $`G'`$ has a vertex of degree at most one, place $`c`$ there. In $`U`$ put $`y,w`$ and one more star leaf. Put the other $`m-2`$ star leaves at nonneighbors of $`c`$ in $`G'`$, and $`x`$ at the remaining position. This packs. Otherwise $`G'`$ is a union of cycles. If one has length at least four, put $`c`$ on it and $`x,y`$ on its two neighbors, which are nonadjacent. Put $`w`$ and two more star leaves into $`U`$, and all remaining leaves outside. Again this packs. Thus only a union of triangles can fail.

## When no state is reversible

Suppose now that no state for the chosen $`uv`$ is reversible. In any state, exactly one incidence is wasted, at $`v`$, so no member of $`P`$ has an $`H`$-neighbor in $`S`$. Hence all exchanges (2) are available and $`S_y=S`$ for every $`y\in D`$ by uniqueness. If $`i\in P\cap S`$ and $`j\in P\setminus S`$, formula (2) at $`j`$ makes $`j`$ adjacent to $`i`$ in $`G`$, while the same formula at $`i`$ makes them nonadjacent. Thus $`P=S`$ or $`P\cap S=\varnothing`$. The first is impossible since $`P`$ avoids $`K`$ but $`S`$ meets $`K`$. Consequently $`D`$ and $`T=S\cup\{v\}`$ form a component $`K_{b,b}`$ of $`G`$.

Let $`t`$ be the unique member of $`S\cap K`$. In $`H[T]`$ we have the edge $`vt`$. Every other vertex of $`S`$ belongs to $`W`$ and has exactly one neighbor in $`S`$, by the disjoint cover. No vertex of $`S`$ has $`t`$ as a neighbor since an incidence at $`t\in K`$ would also be wasted. Thus $`H[T]`$ is a perfect matching, and $`b`$ is even. The only edge between $`T`$ and $`D`$ in $`H`$ is $`uv`$. Every vertex outside $`D\cup T`$ has exactly one neighbor in $`T`$, by the cover and the definition of $`K`$. All vertices outside $`T`$ have degree at most two and all vertices in $`T`$ have degree at least two by (1).

### Even degree at least four

Suppose $`b\ge4`$. The forest on $`P`$ consists of paths, allowing singleton paths. Its order is $`b-1`$, so one path has odd order. If there is such a path of order $`r\le b-3`$, put it, the triple $`u,v,t`$, and $`(b-r-3)/2`$ other matching edges of $`T`$ together in one part of the component. Put the rest of $`D\cup T`$ in the other part, keeping each matched pair together. Leave all outside labels in place. This packs since no $`H`$-edge runs between the parts.

Otherwise $`P`$ is a single path of order $`b-1`$. We shall exchange one of its ends $`a`$ with an outside label $`z`$. Choose them so that $`a`$ has no neighbor outside the component other than possibly $`z`$, and $`z`$ has no neighbor in $`P`$ other than possibly $`a`$. In addition, when $`b=4`$, require the unique neighbor of $`z`$ in $`T`$ to be $`v`$ or $`t`$.

Here is why this is possible. Any outside neighbor of an end has exactly one neighbor in $`T`$ and degree at most two. If some end has an outside neighbor, we may use this pair whenever $`b\ge6`$. When neither end has such a neighbor take any outside vertex, available since $`n\ge3b`$. For $`b=4`$, if an outside neighbor of an end is joined to $`v`$ or $`t`$, take that pair. Otherwise at most one end has an outside neighbor. Indeed neighbors of both ends would be distinct and joined to the same matching component of $`H[T]`$ other than $`vt`$, giving a cycle in the forest. Use an end with no outside neighbor and take any outside neighbor of $`t`$, which exists since $`d_H(t)\ge2`$. It cannot be adjacent to an end under the present assumption, or to an internal path vertex by its degree.

After the exchange the outside labels still pack, since $`a`$ has no neighbor left outside. Within the component we have the path of order $`b-2`$, and there is still a matching edge of $`H[T]`$ disjoint from the components containing $`u`$ and $`z`$. For $`b=4`$ this is the edge other than $`vt`$, and for $`b\ge6`$ at most two matching edges were touched by $`u,z`$. Put this untouched edge and the path together in one part and all other labels of the component in the other. This packs.

### Degree two

It remains to consider $`b=2`$. We have $`T=\{v,t\}`$, $`P`$ a singleton. Each outside label has exactly one neighbor in $`T`$. Together with $`uv`$ and $`vt`$ these edges form a tree on all vertices except the singleton in $`P`$. The only possible further edge attaches that singleton to one of the leaves of this tree, by acyclicity and the exact cover. If necessary add such an edge, since packing the larger forest suffices.

Renaming the two centers if needed, write the resulting tree as adjacent centers $`v,t`$ with $`a\ge1`$ leaves at $`v`$ and $`c\ge1`$ at $`t`$, and one extra vertex $`z`$ attached to a leaf $`x`$ at $`v`$. There are $`a+c-1`$ positions outside the $`K_{2,2}`$ component.

If $`a=1`$, put $`x,z`$ in one part and $`t`$ with one of its leaves in the other. Put all remaining vertices outside. They are independent in the tree. If $`a\ge2`$ and $`c\ge2`$, put $`x,z`$ in one part and $`t`$ with a leaf of $`v`$ other than $`x`$ in the other. Outside, only a star with $`a-2`$ leaves remains, and the complement there has minimum degree at least $`a+c-4\ge a-2`$. Finally if $`a\ge2`$ and $`c=1`$, put $`v`$ and one of its leaves other than $`x`$ in one part, and $`z`$ and the leaf of $`t`$ in the other part. All vertices remaining outside are independent in the tree. These packings exclude the nonreversible case.

We have proved that the minimal forest must be one of the two stated exceptions, with $`G`$ a union of triangles. Restoring edges to reach the original forest must keep $`\ell^*`$ unchanged. A tree is already maximal, and the disconnected example admits only the indicated type of joining edge without increasing $`\ell^*`$. This completes the classification. $`\square`$
