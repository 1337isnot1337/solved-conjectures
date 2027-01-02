# Nine equal ports when one edge deletion makes the interior bipartite

Let $`G`$ have a degree-nine root $`z`$ with distinct neighbors. Suppose every other vertex is quintic and every cut with at least two vertices on each side has size at least eight. If deleting at most one ordinary edge makes $`G-z`$ bipartite, all nine root edges can be directed outwards in a nowhere-zero modulo-three orientation. Reversal gives all nine edges inwards. Consequently every failing graph in the nine-port reduction has an interior whose odd cycles cannot all be hit by one edge. [Reduction to the pure-nine prescription](NINE-EQUAL-PORTS-SUFFICE-FOR-THE-FOUR-PORT-PROBLEM.md).

## Bipartite interior

Choose a bipartition $`A,B`$ of the ordinary vertices with $`|A|\ge |B|`$. Let $`u_A,u_B`$ count the root ports in those classes. Comparing the degrees on the two sides gives
```math
                 5(|A|-|B|)=u_A-u_B,\qquad u_A+u_B=9 .
```
The right-hand difference is odd with absolute value at most nine. Thus $`|A|=|B|+1`$, $`u_A=7`$ and $`u_B=2`$. Choose either of the two distinct port owners $`v`$ in $`B`$. Give each $`a\in A`$ exactly one outgoing internal edge. Require each $`b\in B`$ to receive from $`A`$ exactly
```math
                 q_b=1-u_b+3\,1_{\{b=v\}}
```
edges, where $`u_b`$ is one for a port owner and zero otherwise. These quotas are nonnegative and sum to $`|B|-2+3=|A|`$.

For $`S\subseteq B`$ put $`N=N_{G-z}(S)`$, $`u(S)=\sum_{b\in S}u_b`$ and $`a=|N|-|S|`$. The internal edges at $`S`$ number $`5|S|-u(S)`$, all ending in $`N`$, so $`5a\ge-u(S)\ge-2`$ and $`a\ge0`$. Thus $`|N|\ge\sum_{b\in S}q_b`$ whenever $`v\notin S`$. The full set $`S=B`$ has equality because every $`A`$ vertex has an internal neighbor.

If $`v\in S`$ and $`S`$ is proper, both shores of $`S\cup N`$ have at least two vertices. Its complement includes $`z`$ and a vertex of $`B\setminus S`$. Degree counting gives
```math
                  |\partial_G(S\cup N)|=5a+2u(S)\ge8 .
```
If $`u(S)=1`$, this implies $`a\ge2`$, and if $`u(S)=2`$ it implies $`a\ge1`$. In either case $`a+u(S)\ge3`$, the required Hall inequality $`|N|\ge |S|-u(S)+3`$. Replicate each $`b`$ into $`q_b`$ demand slots with its original neighbors. The proved inequalities imply Hall's condition for the slots, so they can be matched to distinct vertices of $`A`$. The equal totals match all of $`A`$.

Orient the matched edges from $`A`$ to $`B`$, the remaining ordinary edges from $`B`$ to $`A`$, and every root port away from $`z`$. The ordinary outdegrees are one on $`A`$ and at $`v`$, and four on $`B\setminus\{v\}`$. At a quintic vertex either value gives zero divergence modulo three. The root has divergence nine. Thus a failing pure-nine witness must have an odd cycle disjoint from the root. [Reduction to one root prescription](NINE-EQUAL-PORTS-SUFFICE-FOR-THE-FOUR-PORT-PROBLEM.md). [Matching arguments at four and five ports](FOUR-VERTICES-NEEDED-TO-HIT-ODD-CYCLES.md).

## One additional edge within the smaller class

Suppose instead that the ordinary vertices are partitioned into $`A,B`$ with $`|A|\ge|B|`$, and every ordinary edge joins the two classes except one edge $`xy`$ within $`B`$. Then the pure-nine prescription extends. The degree identity is $`5(|A|-|B|)=u_A-u_B-2`$, so $`u_A=8`$, $`u_B=1`$ and $`|A|=|B|+1`$. Let $`v`$ be the unique port owner in $`B`$. Give $`xy`$ one of its two directions, with head $`s`$. Assign each $`a\in A`$ one outgoing edge into $`B`$. The required numbers of these edges ending at $`b\in B`$ are
```math
                   q_b=1-u_b+3\,1_{\{b=v\}}-1_{\{b=s\}}.
```
These quotas are nonnegative even when $`s=v`$, and sum to $`|A|`$. The resulting outdegrees are one on $`A`$ and at $`v`$, and four at all other vertices in $`B`$.

For $`S\subseteq B`$ let $`N(S)`$ use only neighbors across the partition and put $`a(S)=|N(S)|-|S|`$. Counting incidences gives $`5a(S)\ge-u(S)-|\{x,y\}\cap S|\ge-3`$, hence $`a(S)\ge0`$. Sets omitting $`v`$ satisfy Hall for either head. The full set has $`a(B)=1`$ and satisfies Hall with equality. For $`v\in S\subsetneq B`$ the nontrivial cut bound gives
```math
       8\le|\partial_G(S\cup N(S))|
          =5a(S)+2+2\,1_{\{x,y\}\cap S\ne\varnothing}.
```
This follows by subtracting twice the number of internal edges from the degree sum on $`S\cup N(S)`$. Thus $`a(S)\ge2`$ when neither endpoint is in $`S`$ and $`a(S)\ge1`$ otherwise. A Hall violation can occur only if $`S`$ contains the tail, omits the head, and $`a(S)=1`$. If both orientations failed, there would be two such sets with opposite endpoint patterns. Their intersection contains $`v`$ and neither endpoint, so its $`a`$ is at least two. Their union contains both endpoints and has $`a\ge1`$, including when it equals $`B`$. But $`a`$ is submodular, since neighborhood size is submodular and set size is modular. This would give $`2\ge 2+1`$. Therefore one orientation satisfies Hall and extends to the required flow.

## One additional edge within the larger class

Suppose the only ordinary edge within a class is $`xy`$ in $`A`$, where $`|A|\ge|B|`$. The degree identity is $`5(|A|-|B|)=u_A-u_B+2`$, so $`|A|=|B|+1`$, $`u_A=6`$ and $`u_B=3`$. Denote the three port owners in $`B`$ by $`v_1,v_2,v_3`$. Give each $`A`$ vertex one outgoing edge, and use the quotas $`q_b=1-u_b+3\,1_{\{b=v\}}`$ for some $`v`$ among the three. Introduce one additional demand slot with neighbors $`x,y`$. The vertex matched to this slot supplies its outgoing edge along $`xy`$. All other matched edges are directed from $`A`$ to $`B`$, the remaining cross edges towards $`A`$, and the root edges away from $`z`$. The total slot demand is $`|B|-3+3+1=|A|`$. A matching covering the slots therefore gives outdegree one on $`A`$ and at $`v`$, and outdegree four on the rest of $`B`$.

For $`S\subseteq B`$ use its cross neighborhood $`N(S)\subseteq A`$ and put

```math
 N'(S)=N(S)\setminus\{x,y\},\qquad
 a(S)=|N(S)|-|S|,\qquad d(S)=|N'(S)|-|S|.
```

For nonempty proper $`S`$, the two shores of $`S\cup N(S)`$ are nontrivial. Subtracting twice its internal edges from its degree sum gives

```math
    5a(S)+2u(S)-2\,1_{\{x,y\}\subseteq N(S)}\ge8 .
```

In particular $`d(S)\ge0`$ whenever $`u(S)\le2`$. For zero or one port the cut forces $`a(S)\ge2`$. For two it forces $`a(S)\ge1`$, and at least two when both $`x,y`$ are neighbors. For three ports it forces $`a(S)\ge1`$ and hence $`d(S)\ge-1`$. The empty set has $`a=d=0`$, and $`S=B`$ has $`a=1`$, $`d=-1`$.

The two Hall inequalities, with and without the extra slot, are

```math
 a(S)+u(S)\ge 3\,1_{\{v\in S\}},\qquad
 d(S)+u(S)+1\ge 3\,1_{\{v\in S\}} .
```

It suffices to take all the demand slots of the vertices under consideration since their copies have identical neighborhoods. Adding zero-demand vertices gives redundant inequalities. The first bound always holds. The second can fail only on a set containing $`v`$, having exactly one port and $`d(S)=0`$. In this case $`a(S)=2`$ and $`x,y\in N(S)`$.

Suppose each $`v_i`$ fails and choose such a set $`S_i`$ for it. For any pair $`i,j`$ its union and intersection have at most two ports and therefore nonnegative $`d`$. Neighborhood submodularity gives

```math
 0=d(S_i)+d(S_j)\ge d(S_i\cup S_j)+d(S_i\cap S_j)\ge0 .
```

Equality implies $`d(S_i\cap S_j)=0`$ and $`N'(S_i)\cap N'(S_j)=N'(S_i\cap S_j)`$. Repeat with $`S_1\cap S_2`$ and $`S_3`$, whose union contains only the third port. Thus the corresponding triple intersection is also tight, with the same neighborhood equality. By inclusion–exclusion, for each nonempty membership pattern among the three sets, the number of $`B`$ vertices with that exact pattern in $`S_1,S_2,S_3`$ equals the number of $`A\setminus\{x,y\}`$ vertices with that pattern in $`N'(S_1),N'(S_2),N'(S_3)`$.

For each $`i`$ let $`T_i`$ consist of the vertices on both sides belonging exclusively to the $`i`$th set. Its two classes have equal sizes and its $`B`$ side contains precisely the port owner $`v_i`$. Let $`c_i`$ be the number of edges from its $`B`$ side to $`A`$ outside $`T_i`$. If each of its classes has $`n_i`$ vertices, the number of internal edges is $`5n_i-1-c_i`$. Consequently $`|\partial_G T_i|=10n_i-2(5n_i-1-c_i)=2+2c_i`$. Both shores contain at least two vertices, giving $`c_i\ge3`$.

Let $`M`$ consist of all vertices with two or three memberships on either side. It too is balanced in size and has no $`B`$ port. A cross neighbor outside $`\{x,y\}`$ has every membership of its $`B`$ endpoint. In particular the only neighbors outside $`M`$ of its $`B`$ vertices are $`x,y`$. Write $`r_M`$ for the number of their edges to $`x,y`$. The available edges from $`B`$ outside $`M`$ to $`A`$ inside $`M`$ number exactly $`r_M-u_A(M)\le r_M`$ by the degree sum on its two equally large classes, where $`u_A(M)`$ counts the $`A`$ ports there. Each edge in $`c_i`$ therefore ends either at $`x,y`$ or in the $`A`$ side of $`M`$. The latter edges consume at most $`r_M`$ in total, while at least $`r_M`$ of the incidences at $`x,y`$ into $`B`$ already go to $`M`$. There are at most eight such incidences, since each endpoint uses one edge on $`xy`$. This gives $`9\le\sum_i c_i\le8`$, a contradiction.

Thus one of the three choices of $`v`$ has a covering matching. Together the three cases prove that deleting at most one ordinary edge to make $`G-z`$ bipartite suffices to extend the pure-nine prescription. Every witness in the nine-port reduction has at least two ordinary edges in every set meeting all its interior odd cycles.
