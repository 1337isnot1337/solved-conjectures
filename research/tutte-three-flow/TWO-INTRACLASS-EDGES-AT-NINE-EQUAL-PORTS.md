# Two intraclass edges at nine equal ports

Let G be a simple graph with a degree-nine root z, nine distinct port owners and all ordinary vertices quintic. Every cut with two or more vertices on each shore has size at least eight. We prescribe all nine edges out of z. Partition the ordinary vertices into $`A,B`$ with $`|A|\ge|B|`$, and assume all ordinary edges go between the classes except for the two specified edges. [The nine-port reduction](NINE-EQUAL-PORTS-SUFFICE-FOR-THE-FOUR-PORT-PROBLEM.md). [The one-edge matching construction](BIPARTITE-INTERIORS-AT-NINE-EQUAL-PORTS.md).

**If both exceptional edges lie in the smaller class B, every such graph extends the prescription**, whether or not the edges meet. If they form a path in the larger class A, extension follows whenever at least two of the path's three vertices are port owners. More generally, failure in the latter case forces two disjoint shores of width nine or eleven, or three disjoint shores of widths nine, eight and eight as specified below. These shores are vertex sets of the actual graph G.

## Both edges in the smaller class

Degree counting gives $`5(|A|-|B|)=u_A-u_B-4`$ and $`u_A+u_B=9`$, where $`u_A,u_B`$ count the ports. The only possibility is $`|A|=|B|+1`$, $`u_B=0`$. Choose heads v and s for the two edges in B. Each vertex in A sends one edge to B. The numbers of such edges to receive in B are

```math
 q_b=1+2\,1_{b=v}-1_{b=s}.
```

The sum is $`|A|`$. With these quotas the ordinary outdegrees are one in A and at v, and four in the rest of B. For $`S\subseteq B`$ let N be its cross neighborhood, put $`a(S)=|N|-|S|`$ and let $`t(S)`$ count the exceptional edges with at least one endpoint in S. The total deficit in cross incidences on S is at most four, so $`5a(S)\ge-4`$ and $`a(S)\ge0`$. For nonempty proper S its neighborhood union has a nontrivial cut with

```math
                     |\partial_G(S\cup N)|=5a(S)+2t(S)\ge8.
```

When the edges meet, take their common vertex as $`v=s`$. Any proper S containing it has $`a(S)\ge1`$, as does all of B. These are precisely the extra Hall inequalities. If the edges are disjoint, fix an endpoint v as head of the first and vary the head s of the second. A Hall violation requires $`v\in S`$, $`s\notin S`$, $`a(S)=1`$, and the other endpoint of the second edge in S. Indeed if S meets only the first edge the cut forces $`a(S)\ge2`$, while a set containing both heads requires only $`a(S)\ge1`$. Failure for both choices of s would give two sets of $`a`$-value one. Their intersection contains v, meets only the first edge, and so has value at least two. Their union meets both and has value at least one, including if it is all of B. This contradicts submodularity of neighborhood size minus set size. A feasible matching of the quota slots completes the stated orientation.

## A two-edge path in the larger class

Let the exceptional edges have three distinct vertices $`X=\{x,y,w\}\subset A`$, with x their common endpoint. The degree identity now has $`+4`$ in place of $`-4`$, giving $`|A|=|B|+1`$ and four port owners in B. Write P for these four. Fix a proposed exceptional vertex $`v\in P`$: the desired outdegrees are one on A and at v, and four at all other B vertices. The two intraclass edges need different tails in A. **Any two of X can supply these tails**: if x is used, direct its edge towards the unused leaf, and otherwise both leaves direct their edges to x. Thus one may add two matching demand slots, both with neighborhood X. The ordinary B quotas from A are $`1-u_b+3\,1_{b=v}`$, where $`u_b=1_{b\in P}`$. Total demand including the two slots is $`|A|`$.

For $`S\subseteq B`$ let $`N(S)`$ be its cross neighborhood, $`N'(S)=N(S)\setminus X`$, $`u(S)=|S\cap P|`$, $`a(S)=|N(S)|-|S|`$, and put

```math
 f(S)=|N'(S)|-|S|+u(S).
```

The Hall inequalities without the extra slots are $`a(S)+u(S)\ge3\,1_{v\in S}`$. With both extra slots they become $`f(S)+1\ge3\,1_{v\in S}`$, and using just one extra slot is weaker. For a nonempty proper S its cut gives

```math
  5a(S)+2u(S)-2e_X(N(S))\ge8,
```

where $`e_X`$ counts the two intraclass edges with both endpoints in the indicated set. In particular $`a(S)\ge0`$ by degree counting, since $`5a(S)\ge-u(S)\ge-4`$. For $`u=1`$ the cut gives $`a\ge2`$, and for $`u=2`$ it gives $`a\ge1`$. Thus the first Hall inequality always holds. For clarity the lower bounds for f at port counts zero through four, respectively, are $`0,0,1,2,2`$. Indeed if $`k=|N(S)\cap X|`$ then $`f=a+u-k`$, and the least possible values of $`e_X`$ at $`k=0,1,2,3`$ are $`0,0,0,2`$. Substitute these in the cut inequality. The empty set has $`f=0`$ and all of B has $`f=2`$.

For $`I\subseteq P`$ define $`r(I)=\min_{S\supseteq I} f(S)`$, minimizing over subsets of B. This is monotone and submodular: intersect and unite two minimizing sets and use submodularity of neighborhood size. We have $`r(\varnothing)=0`$, $`r(P)=2`$, every pair has value at least one and every triple has value two. The preceding Hall test is exact: a chosen v gives this orientation precisely when $`r(\{v\})=2`$. Assume all four choices fail. All singleton values are zero or one.

### The disjoint physical shores

First suppose all singleton values are one. Group two port owners together if their pair has value one. This defines equivalence classes by submodularity on overlapping pairs, and no class has size three. For each class $`I_i`$ of size $`t_i`$ choose a minimizing set $`S_i`$ containing it with $`f(S_i)=1`$. It has exactly these ports, since any extra port gives a pair of value two. Two different such sets have a union of value at least two and an intersection of value at least zero. By submodularity equality holds in both bounds, including

```math
 N'(S_i)\cap N'(S_j)=N'(S_i\cap S_j).
```

An intersection of two or more of these sets has value zero and the analogous neighborhood equality for all its indices. Inductively intersect a previous intersection with a new $`S_k`$; their union contains $`S_k`$ and has value at least one. The same submodularity equality applies.

Classify each vertex of B by membership in the $`S_i`$, and each vertex of $`A\setminus X`$ by membership in their $`N'(S_i)`$. Let $`T_i`$ be the vertices on both sides belonging exclusively to the ith set, and M those with at least two memberships. Inclusion–exclusion and the preceding equalities give equal numbers from A and B in each cell with at least two memberships: every corresponding intersection has value zero and no port in B. In $`T_i`$ the B-side exceeds the A-side by $`t_i-1`$, since $`f(S_i)=1`$ and its B-side has $`t_i`$ ports. Let $`c_i`$ count cross edges from B inside $`T_i`$ to A outside $`T_i`$. All other edges at the B side, except the $`t_i`$ root ports, stay in $`T_i`$. Hence

```math
             |\partial_G T_i|=5(1-t_i)+2t_i+2c_i.
```

These cuts are nontrivial: each shore $`T_i`$ has a port owner and at least one vertex of A, and its exterior includes z and X. It follows that $`c_i\ge3`$ for a singleton class and $`c_i\ge5`$ for a class of size two.

A cross neighbor outside X inherits every membership of its B endpoint. In particular the only cross neighbors outside M of B vertices in M are in X. If $`b_M`$ edges join them to X, the available edges from B outside M to A inside M number $`b_M-u_A(M)`$ by degree sums, where $`u_A(M)`$ counts A ports in M. All $`c_i`$ edges end in X or in M. The three vertices of X together have precisely $`11-u_A(X)`$ edges to B, of which $`b_M`$ are spent on M. We conclude

```math
                     \sum_i c_i\le11-u_A(X).
```

The four-singleton partition would require twelve. For a $`2+1+1`$ partition equality is forced, $`u_A(X)=0`$, and the three disjoint shores have widths $`9,8,8`$. For a $`2+2`$ partition $`u_A(X)\le1`$ and the two disjoint shores have widths $`9,9`$ or $`9,11`$; if X has a port, both widths are nine. These are necessary conditions for failure of the original flow, since any successful Hall choice already gives the flow. The conditions do not assert that failure of these four matching choices prevents other orientations.

### A singleton of value zero cannot obstruct all four choices

There can be at most one such singleton o, by submodularity and the pair bound. If all four choices fail, the other three singleton values are one, and each pair of o with another owner j has value one by the same bounds. Choose three sets $`S_j`$ attaining these pair minima. Each contains precisely the ports o and j. Any two have an intersection of value zero, a union of value two, and equality of the intersected neighborhoods, by the triple bound. The intersection of all three again has value zero and neighborhood equality, since adjoining the third set to the previous intersection gives a union containing a port of value one.

For every intersection of at least two sets, the B-side exceeds its corresponding A-side by one, since o is its only port in B. Therefore only the triple-membership cell has imbalance one, while every cell of exactly two memberships is balanced. The whole $`S_j`$ has imbalance one as well, so each exclusive shore $`T_j`$ is balanced and contains exactly one B port. Its cut is $`2+2c_j`$ and hence $`c_j\ge3`$. The multiple-membership part M has one more vertex of B than of A, and one B port. Degree sums now give exactly $`b_M-4-u_A(M)`$ edges from B outside M to A in M. Consequently

```math
 9\le\sum_j c_j\le 11-u_A(X)-4-u_A(M)\le7,
```

a contradiction.

## If one vertex meets all odd cycles

When deleting an ordinary vertex x makes the interior bipartite, place x on a side where it has at most two neighbors of its own class. The one-edge theorem covers zero and one, and the smaller-class theorem above covers that placement whenever x lies on the smaller side. Therefore a failed prescription with this property forces x to be the center of a two-edge path in the larger class, and deletion of x leaves equally large classes. The disjoint shores above are necessary. If x itself owns a port, it has exactly two neighbors on each side. Moving x to the other class gives a second larger-class path with the other two neighbors, so in a failed prescription all four ordinary neighbors of x are free of root ports and both placements force a pair of disjoint width-nine shores.
