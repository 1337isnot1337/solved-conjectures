# Counting independent triples by maximum matchings

OpenAI Codex and Cinna Davis · 27 December 2026

The case $`s=2`$ of Erdős problem 628 asks whether every finite simple graph of chromatic number $`k`$ larger than its clique number has an edge whose endpoints cost at most one color to delete. See <https://www.erdosproblems.com/628> and <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>. We give a necessary condition for a counterexample. The general problem remains open in <https://github.com/1337isnot1337/solved-conjectures/issues/546>.

**Theorem.** Let $`G`$ be a graph of order $`n\ge 2k-1`$ and chromatic number $`k\ge2`$, without isolated vertices. Suppose deleting the endpoints of any edge leaves chromatic number $`k-2`$. Then the total number $`r`$ of independent triples satisfies
```math
 r\ge n-2k+5.
```
No bound on the independence number is assumed. The order hypothesis holds in particular in a smallest counterexample, by Gallai's order theorem for vertex-critical graphs with connected complement, as in <https://doi.org/10.1016/S0095-8956(03)00069-8>. Indeed every vertex is critical by the edge condition, and a smallest counterexample has connected complement since otherwise a factor of the complete join would be a smaller counterexample.

## The only possible equality case of a direct count

Put $`F=\overline G`$ and $`P=n-2k`$. We count triangles in $`F`$. After deleting the endpoints of any edge of $`G`$, a coloring with $`k-2`$ colors gives at least $`P+2`$ surviving triangles. A class of size $`a`$ contributes $`\binom a3\ge a-2`$, and the lower bounds sum to $`n-2-2(k-2)`$. Equality requires that every class have size two or three.

Assume for a contradiction that $`r\le P+4`$. Deleting any edge's endpoints destroys at most two triangles. As there are no isolated vertices in $`G`$, no vertex is on three triangles, so $`F`$ is $`K_4`$-free. If a vertex $`x`$ belongs to two triangles, deleting it with any $`G`$-neighbor leaves at least $`P+2\ge1`$ triangles. Take one. It has a member $`y`$ adjacent to $`x`$ in $`G`$ by $`K_4`$-freeness. Deleting $`x,y`$ destroys at least three triangles, impossible.

Thus the triangles $`T_1,\ldots,T_r`$ are pairwise vertex-disjoint. There are at least two, since deleting a vertex of one with a neighbor in $`G`$ leaves at least one. Between any two there is an edge of $`G`$, so $`r=P+4`$ and every coloring realizing the edge condition for such an edge must use all remaining triangles and otherwise pairs.

Write $`W`$ for the vertices outside all triangles and $`D=F[W]`$. For an edge $`xy`$ of $`G`$ with $`x\in T_i,y\in T_j,i\ne j`$, take the coloring just described, with $`x,y`$ restored as singletons. The four vertices in $`T_i\setminus\{x\}`$ and $`T_j\setminus\{y\}`$ are paired to **four distinct vertices of** $`W`$. Indeed, if any two of the four are paired to each other, replace all classes touching these two triangles by the two whole triangles and singleton classes for their former partners in $`W`$. This saves at least one color.

The other members of $`W`$ are perfectly matched in $`D`$. No larger matching in $`D`$ is possible, since using all $`r`$ triangles and matching as many of the other vertices as possible would then save a color. Thus, writing $`\nu`$ for the matching number of $`D`$,
```math
 |W|=2\nu+4,\qquad k=r+\nu+4.
```

## The sets that a maximum matching can leave uncovered

For any finite graph the sets of vertices that can be left uncovered by some maximum matching are the independent sets of a matroid. For completeness, let $`A,B`$ be two such sets with $`|A|\lt|B|`$, and choose maximum matchings $`M,N`$ leaving them uncovered respectively. If $`M`$ already leaves some vertex of $`B\setminus A`$ uncovered, the augmentation axiom holds. Otherwise each such vertex begins a path in the symmetric difference, ending at a vertex uncovered by $`M`$ and covered by $`N`$. Neither matching has an augmenting path, so the two types of edges occur equally often on each path. The endpoints are distinct and cannot all lie in $`A\setminus B`$. Switching along a path ending outside $`A`$ proves augmentation. Heredity is immediate.

We use this matroid on $`D`$, of rank four, and later on an induced subgraph. We use Rado's independent transversal theorem, <https://doi.org/10.1093/qmath/os-13.1.83>. A family of sets admits distinct representatives forming an independent set if the union of every subfamily has rank at least the number of its sets.

For $`z\in T_i`$ put $`B_z=N_F(z)\cap W`$ and put $`L_i=\bigcup_{z\in T_i} B_z`$. Any two of the three sets $`B_z`$ for $`T_i`$ have independent representatives. To see this, delete the third vertex with a $`G`$-neighbor in another triangle, using the four partners found above. All three cannot have independent representatives. Otherwise, take a maximum matching leaving the three representatives uncovered. Use them as partners for the triangle vertices. Three pairs replace a triangle and three singletons, saving a color. By Rado's theorem,
```math
 \operatorname{rank}(L_i)=2 .
```
For $`i\ne j`$ we have $`\operatorname{rank}(L_i\cup L_j)=4`$ by the four-partner property. Consequently **any** independent pair from each of these two sets together form an independent four-set. Indeed, the chosen pairs span their respective sets, so their union still has rank four.

It follows that there is no $`F`$-edge $`zw`$ between distinct triangles $`T_i,T_j`$. Otherwise choose independent representatives for the two other vertices in each triangle. A maximum matching of $`D`$ leaves all four representatives uncovered. The four pairs with their representatives and the pair $`zw`$ replace two triangles and four singletons, again saving one color.

## Deleting one vertex of a triangle and one outside

Choose a vertex $`v\in L_i`$. It sees at most one member of $`T_i`$ in $`F`$ by disjointness of triangles. Choose $`x\in T_i`$ adjacent to $`v`$ in $`G`$. Color $`G-\{x,v\}`$ with $`k-2`$ colors and restore $`x,v`$ as singletons. Let $`a`$ be the number of whole triangles used. The total number of singleton classes is $`a-P`$ by counting vertices, so $`r-2\le a\le r-1`$.

If $`a=r-1`$, there are three singletons. The other two members of $`T_i`$ must be paired separately to vertices of $`W`$. They cannot share a class or be singletons, since that would allow merging classes with $`x`$. Thus the pairs within $`W`$ give a maximum matching of $`D`$ leaving the two partners and $`v`$ uncovered. All three lie in $`L_i`$, contradicting its rank.

Hence $`a=r-2`$, with exactly one further triangle $`T_j`$ broken. It cannot have an internal pair, since replacing that pair and the class of the third member by $`T_j`$ and a singleton would give the preceding case. As there are no $`F`$-edges between these triangles, all five remaining triangle vertices have distinct partners in $`W`$.

Let $`U_i\subseteq L_i`$ be the two partners for $`T_i`$ together with $`v`$, and $`U_j\subseteq L_j`$ the three partners for $`T_j`$. The pairs within $`W`$ give a matching of size $`\nu-1`$ leaving precisely $`U_i\cup U_j`$ uncovered. Augment it once in $`D`$. Each of the two sets has rank at most two, so the augmentation covers one vertex from each. In particular $`U_j`$ has rank two.

Now take $`D'=D-U_j`$. Its matching number is $`\nu-1`$, since a maximum matching of $`D`$ cannot leave all of $`U_j`$ uncovered. In the matroid for $`D'`$ the set $`L_i\setminus U_j`$ has rank at least three, as witnessed by $`U_i`$. Moreover every pair of the sets $`B_z\setminus U_j`$ for $`z\in T_i`$ still has independent representatives. Indeed take such a pair of representatives in the original matroid and an independent pair in $`U_j`$. The four vertices are independent together. Neither representative can belong to $`L_j`$, since an independent pair spanning $`L_i`$ together with a basis of $`L_j`$ must have rank four, and an element of $`L_j`$ adds no rank to that basis. In the maximum matching leaving the four vertices uncovered, delete the edge covering the third vertex of $`U_j`$. The resulting maximum matching of $`D'`$ still leaves the two representatives uncovered.

Rado's theorem now gives representatives in $`D'`$ for all three vertices of $`T_i`$, uncovered by a maximum matching of $`D'`$. Use that matching, the three pairs with these representatives, the three pairs from $`T_j`$ to $`U_j`$, and all other triangles. This colors the whole graph with
```math
 (\nu-1)+6+(r-2)=k-1
```
colors. The contradiction proves the theorem. $`\square`$
