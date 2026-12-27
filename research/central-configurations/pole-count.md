# Counting poles on a possible exceptional mass quadric

Continue with the signed planar equations of https://github.com/1337isnot1337/solved-conjectures/issues/3048 . In the necessary graph description at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/quadrics.md there is a further restriction.

**Proposition.** Discard isolated vertices. A possible exceptional real mass quadric of rank at least three containing a positive point has **two or three connected components** in its coefficient graph. In the three-component case both components of the repeated sign are bipartite.

Here exceptional means that the normalized signed complex equations have an infinite geometric generic fibre on the quadric. We give necessary conditions only. There is no assertion that any such exceptional quadric exists.

## Applying the local argument at every pole

Work on the projective model of an integral solution curve over the algebraic closure of the mass function field. Use the weights $`U`$ from https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/three-prescribed.md . At a point $`P`$ put

```math
 g=\max\left(0,\max_{e: U_e\ne0}(-\mathop{\mathrm{ord}}_P U_e)\right).
```

Call $`P`$ active when $`g\gt0`$. There is a finite nonempty set of active points, since some distance is nonconstant. At every other point all distances have nonpositive order. At an active point all distance orders are at most $`g`$.

Choose any two edges $`ij,kl`$ of the coefficient graph in distinct components. The four-label argument at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/central-configurations/four-label-relations.md applies at every active point. Indeed the least outside coefficient consists of the two monomials on these edges. Its primitive direction is $`(1,1,-1,-1)`$. Use order at $`P`$ first, then the mass valuation there. The proof of the ordinary forest and the unique simple cycle only requires $`g\gt0`$. The four auxiliary edges on our labels all occur in the cycle, since the direction has four odd entries. No other auxiliary edge occurs. In particular, at each of the four labels,

```math
 a_i=\mathop{\mathrm{ord}}_P z_i,\qquad
 b_i=\mathop{\mathrm{ord}}_P w_i,\qquad
 a_i+b_i=-g.
```

We use lower-case $`a_i,b_i`$ only for these orders, apart from the secondary mass valuation.

Call two labels in the four a left contact if their $`z`$-coordinates have equal order and equal nonzero leading coefficient at $`P`$. Define right contact using $`w`$. These notions are independent of the secondary valuation. A contact makes the two auxiliary edges adjacent in the cycle at the corresponding depth vertex, since the ratio of the coordinates has leading coefficient 1 already at $`P`$. Two labels cannot be in contact on both sides, since their distinct mass values in the secondary valuation give different full auxiliary depth sums. A left or right contact therefore uses one of at most two available neighbours. At a pair without contact,

```math
 2\mathop{\mathrm{ord}}_P r_{ij}=-g-|a_i-a_j|.
```

In particular, any selected ordinary pair among the four labels is a contact, since its distance has order $`g`$.

Write the left height of a depth vertex as its first coordinate and the right height as $`2g`$ minus its first coordinate. An ordinary selected edge preserves height and an auxiliary edge increases it by $`3g`$ from left to right. In traversing the cycle there are two rises and two falls. The four $`a_i`$ are the lower heights of these steps. Thus they are all equal or else take two values differing by $`3g`$, each twice. If they are all equal, the four steps encountered round the cycle alternate in direction.

## Two contacts in one column

Suppose there are two contacts in the same column, say left contacts $`ij,kl`$. They are disjoint, by degree two. In this situation we show that the cycle consists of the four auxiliary edges alone.

Every ordinary edge lies on one of the two stretches between the right ends of these left-contact pairs. Each such stretch joins right vertices and has even length, possibly zero. No outside label can occur. To see this, project the valuation through the first outside label $`h`$ occurring in the cycle. Its mass is the only one of nonzero projected value among all the labels in the cycle. The ordinary signs at $`h`$ sum to zero, by the mass relation. Take two cyclically consecutive occurrences with opposite signs. The intervening path has even length. In it, every auxiliary pair at one of the two left contacts has equal projected depth sums and opposite signs. All the other intervening edges are ordinary and have the same projected depth sum. The two edges bearing $`h`$ therefore have identical projected depths in both columns. The pair between their other endpoints exceeds its projected ordinary upper bound, which is impossible.

Thus any ordinary edge is a contact among the four labels. Its two endpoints share the leading coordinate in the contact column. In the opposite column their full coordinate values are different because their mass values are distinct. The ordinary edge must meet the auxiliary edge of the endpoint with the smaller coordinate value in that column. Indeed their differences have that depth and belong to its class containing the origin. Since all left ends of auxiliary edges are occupied by the two contact pairs, a selected ordinary edge can only be $`ij`$ or $`kl`$. An ordinary edge count of one is impossible by sign balance. If both occur, their two left ends would have to meet, since both left auxiliary vertices are full. But the leading $`z`$-coordinates of the two contact pairs are different at $`P`$, or all four would meet one left vertex. The differences within each pair have strictly greater order than its coordinate order, so the two ordinary edges cannot have a common left depth class. This proves the claim.

In a four-auxiliary cycle, the ratios of paired coordinates at each vertex have residue 1, by the subclass balance with origin as one endpoint. The auxiliary weight residues alternate. Taking their alternating product gives residue 1 for the mass monomial with these alternating signs. Its exponent vector is the primitive direction or its negative, because it is a relation on the mass values. Thus the root of the two-term coefficient must be $`+1`$, and the two coefficient edges have **opposite** signs. Also, the two labels on either coefficient edge have the same cycle sign and cannot be in contact with one another.

These conclusions hold also with columns exchanged. In particular three or more contacts force the same conclusions. If two disjoint contacts occur and all four $`a_i`$ are equal, the contacts must be in the same column. Indeed in the cyclic order of the four auxiliary edges the steps alternate, and two disjoint adjacent pairs turn at the same height.

## Same-sign edges

If the two coefficient edges have the same sign, at most two contacts can occur. At every active point,

```math
 \sum_{\{u,v\}\subset\{i,j,k,l\}}\mathop{\mathrm{ord}}_P r_{uv}
 \le 2g-4g/2=0.
```

At other points the sum is also nonpositive. Summing over the whole projective curve gives zero, by the degree of a principal divisor. Equality is necessary everywhere. Thus there are exactly two contacts at every active point, both distances of order $`g`$, and the remaining four distances all have order $`-g/2`$. All four $`a_i`$ are equal, since in the two-height case all four cross-height distances have order $`-2g`$. The two contacts must form a path of length two, one left and one right. A fourth label is isolated in the contact graph.

Give the finite set of active points probability weights proportional to $`g`$. Each of these six pairs is a contact with probability exactly $`1/3`$, since its distance has order zero off the active set and the two possible orders on it are $`g`$ and $`-g/2`$.

For either component, fix an edge in the other one and an active point where that edge is a contact. For each edge of the first component exactly one of its endpoints is in contact with a label of the fixed edge. This follows from the path and isolated vertex just proved. Mark all vertices of the first component in contact with a label of the fixed edge. Every edge has one marked endpoint, giving a bipartition.

Among any selection of one coefficient edge in each of several components of the same sign, at most one selected edge is a contact at any given active point. Since each has contact probability $`1/3`$ when there are at least two such components, there can be at most three of a sign.

## Opposite signs

For any pair of edges in different components, if both are contacts, the four $`a_i`$ must have two different heights. Otherwise the two disjoint contacts are in the same column, forcing a four-auxiliary cycle in which neither coefficient edge can be a contact. Since each contact has equal coordinate orders within its pair, all four distances between the two coefficient edges then have order $`-2g`$.

Suppose first that each sign occurs in at least two components. Choose two edges in distinct components of each sign, making two groups of four labels. Within each group the four heights agree. In each group the probability that one of the two edges is a contact is $`2/3`$. With probability at least $`1/3`$ this happens in both groups, and then the heights of the two groups differ by $`3g`$.

Suppose instead that three components have one sign. Choose an edge in each of those three components and an edge of the opposite sign. The six labels of the first three edges have equal heights by the same-sign case. Exactly one of their three edges is a contact at each active point, by disjointness of the events and their probabilities. The opposite edge has contact probability at least $`1/3`$, since its distance has order at most $`g`$ at a contact, at most $`-g/2`$ without one and at most zero elsewhere. Whenever it is a contact its two labels have heights differing by $`3g`$ from the common height of the six.

In either situation fix a group of four labels from two same-sign edges and one label $`x`$ from the opposite sign in the selection. With probability at least $`1/3`$ all four distances to $`x`$ have order $`-2g`$. Everywhere else on the active set each has order at most $`g`$. These bounds force equality by the degree of each divisor. In particular there must be points at which $`x`$ is in contact with **all four** labels.

This is impossible. The four labels have one left contact $`uv`$ and one right contact $`vw`$ with the fourth label isolated. If $`x`$ shares the leading left coordinate of $`v`$, it shares that of $`u`$ as well. It cannot also share the right coordinate of $`v`$, by applying the four-label argument to the coefficient edges containing $`x`$ and $`v`$. To meet $`w`$ it would therefore have to share the left coordinate of $`w`$, contradicting the contact pattern. The argument with left and right exchanged excludes the other possibility for meeting $`v`$.

Both situations are excluded. As both signs occur, the graph has at most three components, proving the proposition.
