# A reduction to induced matchings in the reachability order

**Theorem.** Let $`G`$ be word-representable, of order $`n\ge4`$, and choose an independent set $`X`$ maximizing

```math
 d=|X|-|N(X)|.
```

Suppose that in some semi-transitive orientation the reachability order on $`X`$ contains no induced $`2+2`$ (two disjoint two-element chains with no other comparisons). Then $`R(G)\le\lfloor n/2\rfloor`$.

The same conclusion holds under a weaker local condition described below. In particular it suffices to rule out the indicated $`2+2`$ when the two upper endpoints have a common in-neighbor in the oriented graph. There is no bound on the surplus or on the chromatic number.

The new counting step is to insert several disjoint tours into the [last-predecessor construction](last.md) without an extra unit for joining them. This matters at odd orders and surplus three. A shortest obstruction then supplies an induced matching in the order and a tour costing one third of its length.

## Quantitative form

The [two-root theorem](forest.md) settles $`d\le2`$. Assume $`d\ge3`$. We can assume that no member of $`X`$ is isolated. Otherwise remove all isolated vertices. They all belong to $`X`$, and deleting them from $`X`$ preserves maximality of the surplus in the smaller graph. The order hypothesis is inherited. Use induction and restore isolates in constant blocks, padding to at least two copies. If there are fewer than four vertices left they need at most two copies.

Write $`S=N(X)`$, $`s=|S|`$, $`T=V\setminus(X\cup S)`$ and $`t=|T|`$. Write $`u\prec v`$ for strict reachability. Take a linear extension of the order on $`S`$. For every nonsource $`x\in X`$ let $`i`$ be its last strict predecessor in $`S`$ and put $`x`$ in $`G_i`$. This vertex $`i`$ is adjacent to $`x`$ since the penultimate vertex of a path to $`x`$ lies in $`S`$. Each $`G_i`$ is an antichain by the same observation.

Let $`K\subseteq X`$ be a union of $`h`$ chains, allowing the empty set and zero chains. On each group draw a requirement $`x\to x'`$ if some $`z\in X\setminus K`$ satisfies

```math
 z\parallel x,\qquad N(z)\cap N(x)=\varnothing,\qquad z\prec x'.
 \tag{1}
```

Here the parallel symbol means distinct and incomparable. If all these directed graphs are acyclic, then

```math
 R(G)\le s+1+\lceil t/2\rceil+h.
 \tag{2}
```

Thus it suffices to have $`2h\le d-2-(t\bmod 2)`$, by $`n=2s+d+t`$. More generally, (2) only needs the partition of $`T`$ into graph edges and odd graph cycles, which holds in the situation above by [the surplus reduction](tree.md#reduction).

## Several tours at once

Use the [usual costs](tour.md#cost-of-moving-between-vectors) of the whole orientation. The cost $`c(i,j)`$ is zero for weak reachability from $`i`$ to $`j`$, two for strict reverse reachability on a nonedge, and one otherwise. Use the levels, full visits and group moves of the [earlier proof](last.md#visits-and-groups). In particular a full visit at $`i\in S`$ uses the two rows

```math
 P_i(z)=c(i,z),\qquad M_i(z)=2-c(z,i)
```

at the same level. Immediately afterwards take coordinatewise maxima with $`M_x`$ for the members of $`G_i`$ in a topological order of (1). Give a vertex $`u\in T`$ a single row $`Q_u`$ as in [that proof](last.md#inserting-the-tour), with $`Q_u=P_u`$ outside $`X`$ and

```math
 Q_u(x)=\min\big(\{2\}\cup\{c(u,a)+c(a,x):a\in N(x)\}\big)
 \quad(x\in X).
```

These rows are legal for the graph edges, with entries between zero and two. They satisfy $`P_u\le Q_u`$ and $`Q_u\le Q_v+c(u,v)\mathbf1`$ for $`u,v\in T`$.

We first cover $`T`$ by tours. If $`t`$ is odd, use a single tour of cost at most $`\lceil t/2\rceil`$. To see this, orient each odd cycle in the cheaper direction and combine three good odd tours at a time by the [triple rule](fractional.md#combining-odd-tours). One good odd tour remains. Insert the matching edges. The [exchange average](fractional.md#costs-and-exchanges) allows an increase of at most two for the two new vertices, and at most one if the current cost is strictly above half the length. This preserves the ceiling bound without connectivity.

If $`t`$ is positive and even, join the odd cycles down to two if there are any, then join those by one exchange. Keep all matched edges as separate tours.

Start with the even tours just constructed, **each** of cost at most half its length. Join any two whenever their union can be toured at cost at most half its length. Stop when this is no longer possible. If two or more remain, every one costs exactly half its length, since a saving of one on either would pay for an exchange. Every exchange between two of them costs at least one, and the exchange average is at most one. Hence every such exchange costs exactly one.

Cut each final tour at a largest-cost step $`v\to u`$, writing $`r`$ for the tour cost and $`w`$ for the cut cost. Read the list from $`u`$ to $`v`$ with the prescribed internal shifts. It uses $`r-w`$ internal units. We start its next list or full visit $`r`$ levels after the start of this list. For $`w=2`$ put the list before all the others. Its exit always fits by the cap of two.

For $`w=1`$ place it immediately before the first $`i\in S`$ with $`c(v,i)\le1`$, or at the end if none exists. The exit fits below $`P_i+\mathbf1`$ relative to the last level. Indeed if $`i\prec x`$ then the penultimate vertex $`a`$ on a path to $`x`$ has $`c(v,a)\le c(v,i)`$ and $`c(a,x)=0`$. For entry, no earlier member $`j`$ of $`S`$ is above $`u`$ since then $`c(v,j)\le c(v,u)=1`$. Nor is a member of its group above $`u`$, by the last-predecessor property. Thus the earlier full visit and group moves fit below $`P_u+\mathbf1`$ and hence $`Q_u+\mathbf1`$.

For two unit cuts $`v\to u`$ and $`v'\to u'`$ in the same position the unit exchange property gives

```math
 c(v,u')+c(v',u)=3 .
```

In particular at least one direction fits. We can order any number of such lists in this position with every consecutive join fitting. Insert a new list before the first one it can precede, or last if there is none. Its new predecessor can precede it by the pair property. Lists cut at weight two come first even in the initial position.

This completes the insertion. With no tours use just the original full visits. The sum of the tour costs is at most $`\lceil t/2\rceil`$. Start at the zero vector, put the first row at level zero, and increase the level by one per full visit with its group and by $`r`$ per tour list. All final coordinates fit below the constant vector of value $`s+1+\sum r`$.

## The remaining comparisons

We give the details to specify where the exception set $`K`$ enters. Use [unit increments](tour.md#legal-moves) throughout. At each full visit put moving neighbors in $`T`$ before those in $`X`$. Among the latter put predecessors first, then successors. Within either list take later groups first, counting sources as the earliest group, and within the current group reverse its post-visit order. These orders are possible by the [tight-path argument](independent.md#ordering-the-independent-set), since no two distinct members of $`X`$ are adjacent and there are no edges between $`X`$ and $`T`$. Begin with a permutation of the sources in $`X`$ reversing the order of their final copies. The first row allows this permutation and all the remaining moves can be fixed before choosing its order. This is the ordinary equality start of the [group argument](last.md#a-criterion-beyond-three-colors).

The edge inequalities guarantee alternation on edges. Full visits give both extremes for nonedges meeting $`S`$. Each nonedge within $`T`$ has both first rows present. For $`u\in T`$ and $`x\in X`$, either $`Q_u(x)=2`$ and initial equality suffices, or some minimizing neighbor $`i`$ gives

```math
 c(i,x)-c(i,u)=Q_u(x)-2+[iu\in E(G)].
```

In the edge case the move of $`u`$ before $`x`$ during the visit supplies the extra unit. Each comparable pair $`z\prec x`$ in $`X`$ has equality initially and a lead of two for $`z`$ at the visit to the penultimate vertex on a path to $`x`$. Use the first row if this vertex misses $`z`$, and otherwise the predecessor-before-successor order.

For incomparable letters $`x,z`$ in $`X`$ we want $`x`$ ahead of $`z`$. The source orders work for two sources, and a source gets ahead of a nonsource initially. Suppose $`x\in G_i`$. At $`M_i`$ the count of $`z`$ is at most one above the level since $`z\prec i`$ would put it below $`x`$. At the post-visit step for $`x`$ its own count reaches two above the level. If the count of $`z`$ rose to two earlier in this group, then either $`z`$ itself went earlier or $`z\prec x'`$ for some earlier $`x'`$ of the group. In the first case $`x`$ already got ahead by the reversed order inside the visit. In the second case $`z`$ is a source or belongs to a strictly earlier group, since the penultimate vertex on its path to $`x'`$ precedes $`i`$ in the list. If $`z,x`$ have a common neighbor, the incomparable letters are on the same side there and the later group goes first. Otherwise (1) excludes this order unless $`z\in K`$.

For each of the $`h`$ chains in $`K`$, append one linear extension of the full reachability order in which every member of the chain comes after all vertices incomparable with it. To construct this, process the chain in increasing order. At each step take all as yet unused vertices that are neither the current member nor above it in a linear extension, then take the member itself. The added set is a downset on the unused vertices. Finish with a linear extension of the rest. This supplies every missing direction just identified. Each appended permutation starts and ends at equal counts and respects the edges. This proves (2).

## What failure forces

Take a shortest directed cycle $`x_1,\ldots,x_p`$ of requirements in a group $`G_i`$, with $`p\ge2`$ and cyclic indices. Choose a witness $`z_j`$ for $`x_j\to x_{j+1}`$ in (1). The only member of this cycle above $`z_j`$ is $`x_{j+1}`$. Any further one would give a shorter cycle, and $`x_j`$ is incomparable. So the witnesses are distinct and mutually incomparable. No member of the cycle lies at or below a witness, since the cycle lies in an antichain. Thus these $`2p`$ vertices induce precisely $`p`$ disjoint two-element chains in the reachability order. The upper endpoints all have the common in-neighbor $`i`$. Taking any two chains proves the stated theorem using $`K=\varnothing`$.

There is also a tour certificate. Let $`b_j`$ be the penultimate vertex on a path from $`z_j`$ to $`x_{j+1}`$. These vertices lie in $`S`$, are distinct by the absence of extra comparisons, and precede $`i`$ in the list since $`z_j\nprec i`$. Concatenate the triples

```math
 z_j,\ b_j,\ x_{j+1}
```

in cyclic order. Each triple costs zero internally, and each join costs one by incomparability. The resulting tour has cost $`p`$ on $`3p`$ vertices. This obstruction is necessary for failure of the construction. It does not imply that the graph violates the conjecture.

## Checks and scope

The [direct checker](check_splice.py) uses fixed-seed forward orientations with two to four full visits and remainders built from edges or an odd cycle. Further constructed instances force shortest requirement cycles of lengths two through ten. On homelab, 2,223 words passed the multiplicity and two-letter checks, including 1,401 from inputs of surplus at least three. Of the words, 82 used several remaining tours and 69 placed at least two unit cuts together. The eleven obstruction cases were checked for the induced matching and the one-third tour and then rerun with auxiliary orders. These extra-order checks used a convenient chain cover, without minimizing its size.

Written partial result for [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026. The [original statement](README.md#primary-statements) and [source audit](AUDIT.md) apply. Additional searches for the half-order question with interval orders, induced $`2+2`$, independent sets and perfect fractional matchings found no prior proof of this case. The [subsequent argument](sharp.md) proves the bound at every order from four on. No independent review or Lean verification.
