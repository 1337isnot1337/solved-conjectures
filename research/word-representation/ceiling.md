# The half-order bound at every even order

**Theorem.** Every word-representable graph on $`n\ge4`$ vertices satisfies

```math
 R(G)\le\lceil n/2\rceil .
```

Thus [Kitaev's bound](README.md#primary-statements) holds for every even order. At odd orders this leaves at most one extra copy. Since the crown with a universal vertex on $`2m+1`$ vertices needs $`m`$ copies per letter, the leading coefficient is sharp.

We prove a reduction that works at both parities. Start with a set of independent letters to omit from the list of visits. An induced $`2+2`$ in the order on these letters can obstruct the [group argument](splice.md). We show that in this case one can move a set of vertices to the toured part at cost at most half its size, reducing the independent-set surplus by two, three or four. In the three-unit case we use a tree with the roles of vertices and edge labels reversed.

## Setup

Work first with a connected graph and any semi-transitive orientation. Use the [usual costs](tour.md) of the whole orientation. For distinct vertices, $`c(i,j)`$ is zero for reachability from $`i`$ to $`j`$, two for reverse reachability on a nonedge and one otherwise. The diagonal is zero. Write $`i\prec j`$ for strict reachability. Keep these costs throughout, even when handling only a subset of vertices.

A tour is a cyclic list of distinct vertices of length at least two. Its cost is the sum of the steps, including the closing step. Call a tour cheap if its cost is at most half its length. A graph edge is a cheap tour of length two. We shall use three facts.

* A tour through all the vertices yields a [word at its cost](fractional.md#costs-and-exchanges).
* On an even number of vertices a partition into cheap tours gives the half-order bound if the graph is connected. Pair the odd tours, joining each pair by one exchange at an extra cost of at most one, which their rounding permits. Join the resulting even tours one at a time to the current tour, choosing one linked to it by a graph edge. An exchange costs at most one extra, which is affordable if either tour has strict slack. When both costs are exactly half their lengths, the [exchange average](fractional.md#costs-and-exchanges) is strictly below one by the linking edge, giving an exchange without that extra unit.
* If $`T`$ has a partition into cheap tours and $`t=|T|`$ is odd, there is a single tour on $`T`$ at cost at most $`\lceil t/2\rceil`$. Combine the odd tours three at a time by the [triple rule](fractional.md#combining-odd-tours) until one remains. Add each even tour by an exchange. Whenever we are already strictly above half and the even tour meets its bound, the mean increase beyond their combined costs is strictly below one. At all other steps the rounding or a strict saving allows an extra unit. This needs no connectivity on $`T`$.

Use a partition of the vertices into $`X,S,T`$ with the following properties.

1. $`X`$ is independent and $`S=N(X)`$.
2. There is a matching of every member of $`S`$ to a different member of $`X`$.
3. $`T`$ has a partition into cheap tours.

Initially choose a smallest independent set maximizing $`d=|X|-|N(X)|`$. By the [surplus reduction](tree.md#reduction), the matching exists and $`T`$ has a partition into edges and odd graph cycles. Orient each odd cycle in the cheaper of its two directions. Its opposite costs sum to the length. If $`d=0`$ one can start with $`X=S=\varnothing`$.

Write $`s=|S|`$ and henceforth use $`d=|X|-s`$ for the **current** surplus. For $`U\subseteq S`$ write $`N_X(U)`$ for its neighbors in $`X`$. We can maintain

```math
 |N_X(U)|\gt |U|\qquad(\varnothing\ne U\subseteq S).
 \tag{1}
```

Indeed if equality holds, move $`U`$ and $`N_X(U)`$ to $`T`$ as matched edges. Every member of $`S\setminus U`$ retains a matched neighbor and no remaining member of $`X`$ has a neighbor in $`U`$. Repeat until (1) holds. This preserves $`d`$.

## Four letters

Suppose $`d\ge2`$. Let $`K=\{a,b,f,e\}\subseteq X`$ induce precisely two strict comparisons $`a\prec b`$ and $`f\prec e`$. In the indicated cyclic order it has cost two. Each triple in $`K`$ has exactly one strict comparison. Thus none of those triples is admissible, meaning that there are no integer potentials satisfying

```math
 c(x,y)=1+t_y-t_x\qquad (x\ne y)
 \tag{2}
```

throughout the triple. Indeed the two incomparable pairs would force all potentials equal.

Say that a matching as in property 2 exposes a subset of $`X`$ if the subset is entirely unmatched.

### Four exposed letters

If a matching exposes all of $`K`$, move the cost-two tour on $`K`$ to $`T`$. Every member of $`S`$ retains its match and $`d`$ drops by four.

### Every triple can be exposed but the four cannot

Hall's theorem gives a nonempty $`U\subseteq S`$ with $`|N_X(U)\setminus K|\lt |U|`$. Choose it inclusion-minimal. Since each triple can be exposed, $`K\subseteq Y=N_X(U)`$. Otherwise a triple containing $`K\cap Y`$ could not be exposed. Also

```math
 |Y|=|U|+3,\qquad |Y\setminus K|=|U|-1.
```

The lower bound follows by exposing a triple, and the upper bound by the strict inequality defining $`U`$. For each $`v\in U`$ there is a matching of $`U\setminus\{v\}`$ onto $`Y\setminus K`$, by minimality and Hall. Moreover $`S\setminus U`$ can be matched into $`X\setminus Y`$, since in any matching exposing a triple of $`K`$ all available members of $`Y`$ are needed by $`U`$.

**The reversed tree.** Form a tree on $`U`$ whose edges have distinct labels from $`Y\setminus K`$, each adjacent to its two endpoints. Start at $`v`$ using the first matching just described. From a reached vertex follow any adjacent label to its matched vertex if unreached, adding that tree edge. If this stops early, for the reached set $`W`$ every label adjacent to $`W`$ is matched into $`W\setminus\{v\}`$. Then $`W`$ cannot be matched into $`Y\setminus K`$, contradicting minimality of $`U`$. This includes the case of a one-vertex tree.

Give the tree integer potentials $`g`$ by setting on each edge with label $`z`$

```math
 g_w-g_v=c(v,z)+c(z,w)-1.
```

Reversal negates the right side since both graph edges have opposite sums one. Thus the expanded path from $`v`$ to $`w`$ through $`k`$ labels costs $`k+g_w-g_v`$. No independence condition is needed on $`U`$.

For each $`i\in K`$ put

```math
 L_i=\min_{v\in U}\big(c(i,v)-g_v\big),\qquad
 R_i=\min_{w\in U}\big(g_w+c(w,i)\big).
```

Each $`i`$ has a neighbor in $`U`$, so $`L_i+R_i\le1`$. Summing over the four steps of the cost-two tour gives

```math
 \sum_{i\to j}(L_i+R_j-c(i,j))\le4-2=2.
```

By integrality some step has summand at most zero. Insert the expanded path from a minimizer for $`L_i`$ to one for $`R_j`$ in this step. The path may consist of a single vertex. We added $`2k+1`$ vertices at additional cost at most $`k`$. The tour now has odd length $`2k+5`$ and costs at most $`k+2`$. Match every off-path tree vertex to the label of its first edge toward the path. These edges and the new tour partition $`U\cup Y`$. Move them to $`T`$ and keep the matching on the rest proved above. The surplus drops by three.

### Some triple cannot be exposed

Let $`J\subset K`$ be such a triple. Choose a matching exposing as many members of $`J`$ as possible. Of the $`d`$ unmatched letters, set aside two that include **all** the exposed members of $`J`$. Start from all $`d-2`$ other unmatched letters and grow a set $`A\subseteq X`$ by following each edge into $`S`$ and then the matching edge back into $`X`$. For $`d=2`$ take $`A=\varnothing`$.

No member of $`J`$ is reached. A set-aside vertex is never a matching target. Reaching a matched member of $`J`$ would give an alternating path from an unmatched letter outside $`J`$ to it. Flipping the matching on the path exposes one more member of $`J`$.

Put $`Y=X\setminus A`$ and $`U=S\setminus N(A)`$. Every member of $`N(A)`$ is matched into $`A`$, and every matched member of $`A`$ has its mate there. Thus $`U`$ is matched into $`Y`$ leaving exactly the two set-aside vertices free. Also $`J\subseteq Y`$, so $`Y`$ is not admissible.

Form two trees on $`Y`$, rooted at the two free vertices. From a reached $`x`$ follow an adjacent label in $`U`$ to an unreached matching target $`y`$, recording an edge $`xy`$ with that label. If vertices remain unreached, the labels matched to them have all their neighbors in $`X`$ among the unreached vertices, contradicting (1). Hence the trees span $`Y`$ and use all labels in $`U`$. We show that $`Y\cup U`$ has a partition into cheap tours.

* In each tree use the potential rule above, writing the potentials as $`t_x`$. A path from $`x`$ to $`y`$ with $`k`$ labels costs $`k+t_y-t_x`$. If (2) fails inside a tree, one direction of such a path closes at cost at most $`k`$, since the two closed costs sum to $`2k+2`$ and are unequal. This gives a cheap odd tour. Match away from the path in this tree and toward the root in the other tree. Insert that remaining root into the odd tour. The average cost increase over its steps is at most two minus the mean step cost, hence strictly below two. Some insertion therefore costs at most one, giving a cheap even tour.
* Otherwise let $`Y_1,Y_2`$ be the two tree vertex sets. The values $`t_x+c(x,y)-t_y`$ for $`x\in Y_1,y\in Y_2`$ are not constant. Constancy would give (2) on their union by adding a constant to one set of potentials, using independence for the reverse pairs. Thus the minimum in this direction plus the minimum in the reverse direction is at most one, since opposite values sum to two. Use both minimizing steps and in each tree join the incoming vertex to the outgoing one by its expanded path. The resulting tour has length $`2k+2`$ for $`k`$ labels in total and costs at most $`k+1`$ by cancellation. Match away from both paths. This is the [two-tree calculation](components.md#pairing-incompatible-parts) and does not require the absence of extra incidences.

Move this partition to $`T`$, retaining $`A`$ with its neighborhood and matching. The surplus drops by two.

## Finishing at even order

Assume $`n`$ even. Repeat the preceding reductions whenever $`d\ge2`$ and an induced $`2+2`$ is present, restoring (1) as needed. Every step preserves the three properties. In particular each removed label has no neighbor among the retained independent letters and the retained labels all have matched neighbors. The surplus decreases at each four-letter reduction.

If $`d=0`$, add the matched edges to the tours on $`T`$. These tours cover the graph and we are done. If $`d=1`$, then $`t`$ is odd. Combine the odd tours in $`T`$ to a single cheap odd tour and insert the one unmatched letter for at most one unit as above. Again we have a partition of the entire graph into cheap tours.

Otherwise $`d\ge2`$ and the order on $`X`$ has no induced $`2+2`$. Now $`s\ge1`$ by connectedness. The [group construction with several tours](splice.md) gives

```math
 R(G)\le s+1+\lceil t/2\rceil\le n/2.
```

Here is why that proof applies to the current partition. For odd $`t`$ use the single tour from the setup. For even $`t`$ pair the odd tours by exchanges and retain all the cheap even tours. These are precisely the inputs to the cutting and insertion argument there. It uses only the costs, lengths and disjointness of the tours. No step of an input tour has to be a graph edge. The group orders exist because a shortest directed cycle of requirements would induce a $`2+2`$. Maximality of the original surplus was only used to obtain the initial partition. The last inequality follows from $`n=2s+d+t`$ and $`d\ge2`$ with $`d,t`$ of equal parity.

## Parity and components

We can prove the ceiling estimate on a connected graph of **odd** order by the very same reduction. If we finish with $`d\ge2`$ the same bound $`s+1+\lceil t/2\rceil`$ is at most $`\lceil n/2\rceil`$. For $`d=0`$ we have cheap tours covering the graph, so use the odd-order single-tour bound in the setup. For $`d=1`$, add all matching edges to the tours on $`T`$. Pair any odd tours to leave only cheap even tours. Start with the unmatched letter as a singleton of cost one, or insert it for at most one into one even tour. Append the remaining even tours by exchanges as in the setup, keeping the ceiling bound.

For disconnected graphs of order at least four, apply the connected bound to each component, using at most two copies for components of order at most three. Pad to $`\lceil n/2\rceil`$ copies by prefixing permutations in first-occurrence order and concatenate component words. Between components this gives consecutive equal letters in the two-letter projection. Thus the theorem holds without connectedness.

## Scope

This continues [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451) and the [source audit](AUDIT.md). Additional searches for the general ceiling bound, even order, matchings, independent-set deficiency and transversal matroids with word-representability turned up no earlier proof of this bound. The remaining odd-order question asks to save one copy, which the reduction alone does not guarantee. The argument is written, without independent review or Lean verification.

## Direct checks

Run [check_ceiling.py](check_ceiling.py) under Python 3 with assertions. The checker builds fixed-seed connected inputs with a matching on the neighborhood, filters the forward orientations for semi-transitivity and follows the reduction to a word. It checks the partition, matching and costs after each step. On a reversed tree it tests every root and computes the four minima directly by enumerating paths. In the two-tree case it finds the expanded paths by their costs. Every final word is checked for its multiplicities and every two-letter projection.

On homelab 2,449 words passed, 1,270 at even order and 1,179 at odd order. There were 205 reductions by two, 31 by three and 544 by four. Sixty inputs used repeated four-letter reductions. Of 118 reversed trees tested with their various roots, 56 selected a path with at least one label. The last step used 288 whole tours and 2,161 words from the group construction. These finite tests supplement the written proof.
