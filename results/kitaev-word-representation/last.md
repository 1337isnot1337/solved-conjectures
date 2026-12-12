# The half-order bound within one copy for all three-colorable graphs

**Theorem.** If $`G`$ is a three-colorable graph of order $`n\ge3`$, then

```math
 R(G)\le\lfloor n/2\rfloor+1.
```

The bound is within one of the proposed maximum at each order and has the sharp linear coefficient even in this class. The [crown with a universal vertex](README.md#primary-statements) has order $`2m+1`$, is three-colorable and needs $`m`$ copies for $`m\ge2`$. The [subsequent three-color proof](slots.md) removes the extra copy in this case of [Kitaev's conjecture](README.md).

The main new ingredient is a way to omit **an arbitrary independent set** in this class. It combines a visit to each neighbor with a move immediately after the last predecessor. We also give a sufficient condition for the same construction in general semi-transitive orientations. In particular the independent vertices may have disjoint neighborhoods and may be comparable.

## The independent-set estimate

Take an independent set $`X`$ with $`S=N(X)`$ nonempty. Write $`s=|S|`$ and $`T=V\setminus(X\cup S)`$. Choose a proper three-coloring with colors $`1,2,3`$. If $`S`$ uses at most two colors, rename the colors so that $`S`$ avoids color 2. Orient every edge toward the higher color. This is semi-transitive because a directed path has at most two edges.

Use the [count construction](tour.md) for this orientation. Thus $`c(u,v)`$ is zero for $`u\preceq v`$ in reachability, two for $`v\prec u`$ on a nonedge, and one otherwise. Put

```math
 P_i(z)=c(i,z),\qquad M_i(z)=2-c(z,i).
```

Use any cyclic order of $`T`$ of cost $`r`$ in the **whole graph's** costs, taking zero for the empty order and one for a singleton. We will prove

```math
 R(G)\le s+1+r.
 \tag{1}
```

### Visits and groups

Order $`S`$ by increasing color, breaking ties arbitrarily. Let $`A`$ consist of the sources in $`X`$. For each $`x\in X\setminus A`$ take its last predecessor in $`S`$ and assign $`x`$ to the group $`G_i`$ of this predecessor $`i`$. It is adjacent to $`i`$ because the last edge of any path into $`x`$ starts in $`S`$. Each group is an antichain. A path from one member to another would put a later element of $`S`$ before the second member.

At one level per $`i\in S`$, make a full visit from $`P_i`$ to $`M_i`$. A level means adding that integer to all coordinates. The two moves of $`i`$ enclose precisely one move of each neighbor. Put the neighbors in $`T`$ before those in $`X`$. Within $`X`$ put the predecessors of $`i`$ before its successors. Within each of these two lists put later groups first, with $`A`$ considered earlier than every group. Ties may be arbitrary.

These orders are possible. Among the neighbors only a tight directed path of constraints at $`P_i`$ can enforce an order. Its endpoints must be adjacent by the [tight-path argument](independent.md#ordering-the-independent-set). There are no edges between $`T`$ and $`X`$ or within $`X`$. Hence no cycle can result from the extra instructions.

Now, in **reverse** order of the moves of $`G_i`$ during this visit, for each $`x\in G_i`$ replace the current vector by its coordinatewise maximum with $`M_x`$ at the same level. Maxima preserve the edge inequalities. Interpolate each step by legal unit increments. At the start of this procedure $`x`$ has count one above the level and it reaches two at its own step, since its group is an antichain.

The levels start at zero and increase by one between consecutive full visits, subject to inserting the order of $`T`$ below. The step from the end of a group at $`i`$ to the next visit at $`j`$ works because $`j`$ is at or below none of $`i`$ and $`G_i`$. Thus $`c(j,u)\ge1`$ for each such $`u`$, which implies $`M_u\le P_j+\mathbf1`$ by the triangle inequality.

### Inserting the tour

Use one vector $`Q_t`$ for each $`t\in T`$. On $`S\cup T`$ it agrees with $`P_t`$. On $`X`$ put

```math
 Q_t(x)=\min\big(\{2\}\cup\{c(t,a)+c(a,x):a\in N(x)\}\big).
```

Thus $`P_t\le Q_t\le2\mathbf1`$. Raising a coordinate in $`X`$ preserves legality up to this value, by the edge inequalities to its neighbors. The triangle inequality on the first term of each sum and the common cap give $`Q_t\le Q_u+c(t,u)\mathbf1`$. The cap also gives

```math
 Q_z\le P_j+\mathbf1 \qquad\text{if }j\in S,\ c(z,j)\le1.
```

Indeed we only have to check $`x\in X`$ with $`j\prec x`$. Take the last neighbor $`a`$ on a path from $`j`$ to $`x`$. Then $`c(z,a)\le c(z,j)`$ and $`c(a,x)=0`$.

If $`T`$ is nonempty, cut a largest-cost arc $`z\to y`$ of the chosen tour, of weight $`w`$ (one for a singleton). We have $`w\ge1`$ by acyclicity. Read the order from $`y`$ to $`z`$ with successive level increases given by the costs. The total internal increase is $`r-w`$.

- If $`w=2`$, place the list at the beginning, starting at level zero. It fits before the first full visit at level $`r`$ by the cap.
- If $`w=1`$, insert the list just before the first $`j\in S`$ with $`c(z,j)\le1`$, or at the end if none exists. If $`b`$ full visits precede the insertion, start the list at level $`b`$ and resume full visits at level $`b+r`$. The exit works by the preceding inequality. For entry, no earlier member $`i`$ of $`S`$ satisfies $`y\preceq i`$, since this would imply $`c(z,i)\le c(z,y)\le1`$. Nor can $`y`$ precede any member of an earlier group, by its last predecessor in $`S`$. So the preceding group fits below the translate of $`P_y`$, hence below that of $`Q_y`$.

The last level is at most $`k-2`$, where $`k=s+1+r`$.

### A cut that separates two color classes

Write $`C`$ for the members of $`X`$ of color 3 with a neighbor of color 2. They are sinks. Start the path at

```math
 h=\mathbf1_A-\mathbf1_C
```

and finish at $`h+k\mathbf1`$. Both are legal because $`X`$ is independent. The first vector fits above $`h`$ since every distinct vertex has cost at least one to any source. When $`C`$ is nonempty, the first and last members of $`S`$ have colors 1 and 3 respectively. The last full visit has empty group and puts each member of $`C`$ at most one above its level. If a tour vector finishes the route, it also puts each such member at most one above the level. Indeed for a color-2 neighbor $`a`$ preceding it, $`c(z,a)\le1`$ since any vertex above $`a`$ must be adjacent to it. Thus the route fits even below $`k\mathbf1-\mathbf1_C`$. Interpolate to that vector and make the final increments of $`A`$ in reverse order of their first moves. These increments are legal in any order, and each source has already moved since $`k\ge2`$.

We can also insist on **equality on $`X\cup T`$** somewhere. If $`C`$ is empty, take the ordinary path from zero, starting with a permutation of $`A`$ in reverse order of the last copies, and finishing at $`k\mathbf1`$. This is the same cyclic choice of source copies. Otherwise at the first full visit, with center $`i`$ of color 1, insert $`\mathbf1+e_i`$ just after $`M_i`$ at its level and take the subsequent group maxima starting there. This is legal and dominates $`M_i`$ since $`i`$ is a source. It fits before the next level, since any subsequent first vector has value at least one at $`i`$ before translation.

### Checking the nonedges

Edges alternate by legality. The full visits handle every nonedge touching $`S`$. Two members of $`T`$ use their two first vectors, as in the [tour proof](tour.md#the-vectors).

For $`t\in T,x\in X`$, a value $`Q_t(x)=2`$ suffices with the equality just proved. Otherwise take a minimizing neighbor $`a`$ in the formula for $`Q_t(x)`$. At $`P_a`$ the count of $`x`$ minus the count of $`t`$ is

```math
 c(a,x)-c(a,t)=Q_t(x)-2+[at\in E(G)].
```

If the last term is one, $`t`$ moves before $`x`$ inside the visit, giving the remaining unit. Thus the difference takes two values at distance two.

For pairs in $`X`$, the following checks complete the construction.

- Within $`A`$ the first and last orders are opposite. Across $`A,C`$ the starting difference is two and we also have equality. Every comparable pair within $`X`$ goes from $`A`$ to $`C`$, since a path between distinct members has two edges through a color-2 vertex of $`S`$.
- For each remaining incomparable pair we show each letter gets ahead. A source gets ahead of a nonsource initially. For $`x\in G_i`$ and the other letter $`u`$, at $`M_i`$ the count of $`u`$ is at most one above the level. Otherwise $`u\prec i\prec x`$. To lose this property before the step for $`x`$, some earlier member $`x'`$ of the same group must be $`u`$ or satisfy $`u\prec x'`$. The latter would give a two-edge path from $`u`$ through a color-2 predecessor to $`x'`$. Thus $`u\in A`$ and the last predecessor $`i`$ has color 2, forcing $`x\in C`$, a pair already handled. If $`u`$ itself went earlier in the group, $`x`$ moved first inside the visit to $`i`$, getting its lead there. Otherwise the step for $`x`$ gives the lead.

This proves (1).

## From the independent-set estimate to the theorem

Let $`d`$ be the maximum of $`|X|-|N(X)|`$ over independent sets, including the empty set. For an arbitrary subset $`Y`$ write $`N(Y)`$ for the union of its open neighborhoods, allowing points of $`Y`$ itself. Then $`Y\setminus N(Y)`$ is independent with all neighbors in $`N(Y)\setminus Y`$. Hence $`|Y|-|N(Y)|\le d`$ for every subset. When $`d=0`$, Hall's theorem applied between two copies of the vertex set gives a permutation along graph edges. Its cycles can be partitioned into edges and odd cycles by splitting the even cycles.

For $`d>0`$ take a maximizing independent set $`X`$ and the sets $`S,T`$ above. The induced graph on $`T`$ likewise has a partition into edges and odd cycles. Indeed any positive independent-set surplus there could be added to $`X`$, contradicting maximality. Also there is a matching of $`S`$ into $`X`$. A set $`Z\subseteq S`$ with fewer than $`|Z|`$ neighbors in $`X`$ would allow us to delete those neighbors from $`X`$, lose all of $`Z`$ from its neighborhood and increase the surplus.

For a partition into edges and odd cycles on $`t`$ vertices, the [tour bound](neighborhood.md#charging-only-the-neighbors-of-an-antichain) gives $`r\le\lfloor t/2\rfloor+1`$. This uses the cheaper direction on each odd cycle, the [two orders](blocks.md#a-bound-for-joining-blocks) to join all odd cycles, then the swap average to add edges. For $`d=0`$ this proves the theorem directly. For $`d\ge2`$ and $`s>0`$, (1) gives

```math
 R(G)\le s+2+\lfloor |T|/2\rfloor\le\lfloor n/2\rfloor+1
 \quad(n=2s+d+|T|).
```

If $`s=0`$, the omitted letters are isolated and can be appended in constant blocks, padding the representation to at least two copies as necessary.

It remains to handle $`d=1`$. The matching of $`S`$ and partition of $`T`$ give a partition of the graph into edges, odd cycles and a singleton. Join the odd cycles first. At total odd-cycle length $`b`$, the cost is at most $`\lceil b/2\rceil`$ by the same two-order bound, since each odd cycle saves at least half a unit. Insert the singleton at an increase of at most one by the [assignment average](assignment.md#joining-the-cycles), or start with its loop of cost one if there were no odd cycles. We are within $`\lfloor(b+1)/2\rfloor+1`$. Add one edge cycle at a time. At current length $`l`$ and cost $`p`$ the joining penalty beyond the edge cost of one is at most one, and at most zero if $`p/l>1/2`$ by the same average. This preserves $`p\le\lfloor l/2\rfloor+1`$ and proves the result.

## A criterion beyond three colors

Take any semi-transitive orientation and any linear extension on $`S`$. Use the same groups. In each $`G_i`$ impose $`x`$ before $`x'`$ in the **post-visit** group order if there is $`u\in X`$ incomparable with $`x`$ such that $`u\prec x'`$ and $`N(u)\cap N(x)=\varnothing`$. If all these directed requirements are acyclic, (1) still holds.

Indeed use the ordinary path starting from zero, with no negative sink coordinates or additional equality step. Use topological orders for the groups and their reverses inside the respective visits. Comparable $`u\prec x`$ in $`X`$ have a directed path with penultimate vertex $`a\in S`$. At $`P_a`$ we get a lead of two for $`u`$ if $`ua`$ is missing. If adjacent, $`u`$ moves before $`x`$ inside this visit, again giving a lead of two. Use initial equality. For incomparable pairs the only obstruction to $`x`$ getting ahead in its group is the earlier move of $`u`$ itself or a member $`x'`$ above $`u`$. The first is resolved by reversing the group. In the second, $`u`$ must be a source or belong to a strictly earlier group because of the path from $`u`$ to $`x'`$. The imposed order excludes this obstruction for disjoint neighborhoods. Otherwise at a common neighbor the incomparable letters lie on the same side and the later group moves first during the visit, as required. The other checks are unchanged.

This criterion can fail. Take arcs $`0\to3\to6`$, $`1\to4\to7`$, $`5\to6`$, $`5\to7`$, $`2\to6`$ and $`0\to8`$. With $`X=\{0,1,6,7\}`$ and numerical order, $`G_5=\{6,7\}`$ has both opposite requirements. The three-color construction works here. The criterion does not prove the unrestricted bound.

## Verification and scope

[Run the checker](check_last.py) using Python 3 with assertions enabled. It tests the specific obstruction above and the shifted word for it. The broader tests use all forward arc sets through five vertices and the first 100 fixed samples at each order six through nine, filtering for semi-transitivity. They also generate 170 three-color samples per order from two through nine and test colorings with the specified convention on $`S`$. For each tested orientation they try independent sets with a nonempty neighborhood and fixed-seed tour orders. There were 44,086 directly checked words, including 2,350 using the negative starting coordinates, 12,862 with disjoint nonempty neighborhoods and 962 with an interior tour insertion. The checks compare multiplicities and every two-letter projection. The upper bound uses the written proof.

Research for [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026. No independent review or Lean verification. The [primary conjecture and literature search](README.md#primary-statements) concern general graphs. A further search for three-colorable, three-colourable and tripartite representation numbers returned the [bipartite theorem](https://arxiv.org/abs/2609.35842) and the [orientation theorem](https://arxiv.org/abs/1501.07108). Neither of those theorems gives this bound for three colors.
