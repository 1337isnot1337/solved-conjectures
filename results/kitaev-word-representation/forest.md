# Two roots and the odd-tour obstruction

**Theorem.** Every word-representable graph $`G`$ on $`n\ge4`$ vertices with

```math
 d(G)=\max_{X\ {\rm independent}}\bigl(|X|-|N(X)|\bigr)\le2
```

satisfies $`R(G)\le\lfloor n/2\rfloor`$. In particular this holds if a matching covers all but at most two vertices. This extends the [one-root theorem](tree.md). The hypotheses still leave out part of [Kitaev's question](README.md#primary-statements).

The difficult case has two odd tours and a tree with one unmatched vertex. Either we combine them cheaply or the obstruction forces the neighbors of the tree on each tour into a single position.

## Two insertion facts

Use the [permitted costs and tour argument](fractional.md#costs-and-exchanges). In particular we start with the usual costs of a semi-transitive orientation. A good tour on $`2k+1`$ vertices costs at most $`k`$. A set of letters $`A`$ is called admissible if it satisfies the [source condition](assignment.md#what-the-assignment-counts) for some integer labels.

```math
 c(x,y)=1+t_y-t_x\qquad(x,y\in A,\ x\ne y).
```

Then $`A`$ can be made a set of sources by the [change of origin](assignment.md#moving-the-origin-of-each-count). All tour costs stay unchanged.

**First fact.** Let $`s=|N(A)|\ge2`$ for such a set. Suppose the remaining vertices outside $`A\cup N(A)`$ admit disjoint tours covering them, each of even length and cost at most half that length, except possibly for one further nonempty tour. Write $`b`$ for the total remaining order.

- If that further tour costs at most the ceiling of half its length, then $`s+\lceil b/2\rceil`$ copies suffice.
- If $`s\ge3`$ and the further tour costs at most the floor of half its length, then $`s+\lfloor b/2\rfloor`$ copies suffice.

Here the remainder is assumed nonempty. Either bound applies in its respective range of $`s`$ if all the tours are even and cost at most half their lengths.

Start the [open list](open.md#open-lists) on the further tour, or on one even tour if there is no exception. Use the normalization there and insert all full visits to the neighbors of $`A`$. With $`j`$ other vertices already included, the list length is $`l=s+j`$. Its internal cost $`B`$ is at most $`s+\lceil j/2\rceil-2`$, or $`s+\lfloor j/2\rfloor-2`$ in the second case.

Insert a remaining even tour of length $`m`$ and cost $`p\le m/2`$ at one of the $`l+1`$ positions, cutting at any of its $`m`$ steps. As in the [matched-edge calculation](open.md#adding-matching-edges), the mean increase in internal cost is at most

```math
 p-\frac{p}{m}+\frac{2l-B}{l+1}
 \le \frac m2-\frac12+\frac{2l-B}{l+1}.
```

Indeed each old and new vertex pair contributes both cross costs once, summing to at most two, and the old internal steps are subtracted once per cut. When $`B`$ meets its stated bound, $`2B\gt l-3`$ by the hypothesis on $`s`$, so the mean is strictly below $`m/2+1`$. With slack the mean is always strictly below $`m/2+2`$. Thus we can preserve the bound at every insertion. The word proof is unchanged.

**Second fact.** Suppose two disjoint good odd tours $`P,Q`$ and a disjoint [labeled tree](tree.md#a-tree-with-one-edge-through-each-neighbor) are given. Write $`A`$ for its tree vertices, assumed admissible with labels as above, and $`B`$ for its $`|A|-1`$ edge labels. All labels are distinct vertices outside $`A`$, each adjacent to the two ends of its tree edge. They are disjoint from both tours.

Then at least one of the following holds.

1. There is a good odd tour covering $`P,Q`$ and the expansion of a path in the tree, possibly just a single tree vertex. The rest of $`A\cup B`$ is covered by matching away from this path as in the [tree proof](tree.md#the-two-outcomes).
2. In each of $`P,Q`$ at most one vertex is adjacent to any member of $`A`$.

To prove this, assume the first outcome fails. The tour costs must both meet their respective bounds. Otherwise use an exchange and insert one tree vertex at an increase of at most one each. Change origin using the potentials

```math
 m_v=\min_{x\in A}\bigl(t_x+c(x,v)\bigr),\qquad
 D(v,w)=m_v+c(v,w)-m_w.
```

We have $`m_x=t_x`$ for $`x\in A`$. Each exterior vertex $`u`$ has $`D(x,u)=0`$ for some $`x\in A`$. Put $`w_u=\min_{x\in A}D(u,x)`$. This is at most two, and at most one if $`u`$ has a neighbor in $`A`$.

For a connection from an exterior vertex $`u`$ to an exterior vertex $`V`$ we can go via the tree with cost $`w_u+k`$ where the chosen path has $`k`$ tree edges. Simply choose an entering letter $`x`$ attaining the minimum and an exit letter $`y`$ with $`D(y,V)=0`$. The expanded path from $`x`$ to $`y`$ costs exactly $`k`$ in $`D`$ because the ends of each tree edge have mutual costs one and the two graph edges through its label have opposite sums one. The $`2k+1`$ new vertices give room for the $`k`$ in the cost bound.

Write $`k_u=D(u,U)`$ at each step $`u\to U`$ of either tour. We must have

```math
 w_u\ge k_u+1.
 \tag{1}
```

Otherwise insert a path there and join to the other tour for at most one further unit. This would give the first outcome. In particular all step costs are zero or one. Choose a positive step $`v\to V`$ of the opposite tour. By (1), $`w_v=2`$.

If $`w_u=k_u+1`$, join the two cut tours using the tree path from $`u`$ to $`V`$ and the direct connection $`v`$ to $`U`$. Beyond the $`k`$ units for the path the increase is

```math
 w_u+D(v,U)-k_u-k_v=D(v,U).
```

We can afford one. Thus $`D(v,U)=2`$. This forces the step starting at $`U`$ to have cost zero. Indeed if $`U\to W`$ had cost one, cutting there and at $`v\to V`$, connecting $`v`$ to $`W`$ via the tree and connecting $`U`$ directly to $`V`$, would likewise force $`D(U,V)=2`$. Then $`D(V,U)=0`$ and $`D(v,U)\le D(v,V)=1`$, impossible.

Consequently every one is followed by a zero. Each tour has just one position starting a pair of consecutive zeros. If $`u`$ has a neighbor in $`A`$, then $`w_u=1`$ and $`k_u=0`$ by (1), so the same reasoning forces that position to be $`u`$. This proves the second fact.

There is a stronger restriction in the second outcome when the first fails. At least one of the two tours must have length three and no neighbor of $`A`$. Indeed in a tour of length at least five choose a zero step $`U\to W`$ between two positive steps. If a tour has an attachment to $`A`$, the second of its consecutive zeros works as well. In either choice $`W`$ starts a positive step and the preceding step satisfies $`w_u=k_u+1`$. Hence $`D(U,v)=0`$ for every start $`v`$ of a positive step on the opposite tour, by the cost two just proved. If both tours allow such choices, exchange the two chosen zero steps for free. Insert one tree vertex for at most one more, giving the first outcome after all.


## The two trees

By the [one-root result](tree.md) and the component reduction we may assume $`G`$ connected and $`d(G)=2`$. Take a smallest maximizing independent set $`X`$, write $`S=N(X)`$, $`T=V\setminus(X\cup S)`$, and use a matching of $`S`$ into $`X`$. As in the [reduction there](tree.md#reduction), $`T`$ admits a partition into graph edges and odd graph cycles, and each nonempty subset of $`S`$ has strictly more neighbors in $`X`$ than its size. Thus the matching exists. Grow the labeled forest from both unmatched roots by the same search as before. Every vertex of $`X`$ is reached. There are two trees and all labels in $`S`$ are used.

For either tree we say a path succeeds if its expansion closed by the step between its ends is a good odd tour. The [potential calculation](tree.md#the-two-outcomes) says that, in a tree with no successful path, its vertex set is admissible. This includes singleton trees. Also, after deleting any one letter of $`X`$, the two trees can be matched toward the deleted letter and one vertex in the other tree, leaving just one uncovered vertex. Together with the partition of $`T`$ this gives surplus at most one in the induced graph after deletion. Indeed every independent set in a union of disjoint graph edges and odd graph cycles has at least as many neighbors as members.

Thus we may exclude leaves in $`X`$ and pairs in $`X`$ having identical neighborhoods. After deleting one such letter, apply the one-root theorem and restore a leaf as there, or replace each copy of the surviving twin by both letters in one order on the first copy and the other order thereafter. Pad to at least two copies if needed. Orders below four after deletion use at most two.

Suppose first that neither tree has a successful path.

* If neither has a label adjacent to a vertex of the other, take $`A`$ to be the vertices of one tree. Its only neighbors are its own $`s=|A|-1`$ labels, with $`s\ge2`$ by the exclusions. In the other tree match toward its root. The remaining partition outside $`A\cup N(A)`$ consists of one singleton, matched edges and odd graph cycles. Combine all the odd cycles by the [triple and pair rules](fractional.md#combining-odd-tours) to a tour costing at most the floor of half their total size, and insert the singleton for at most one more. Without odd cycles take the singleton tour of cost one. The first fact in its ceiling form proves the bound.
* Otherwise let a label $`s`$ in the first tree have a neighbor $`z`$ in the second. Align the additive constants of the tree potentials so the path equation holds from either end of the edge labeled $`s`$ to $`z`$ through $`s`$. This is consistent since the two original ends already satisfy the path equation and the two costs between $`s,z`$ sum to one. If the resulting labels give the admissibility identity on all of $`X`$, apply the [open bound](open.md) or, for empty $`T`$, the [one-copy bound](half.md). Otherwise some pair with one vertex in each tree fails the identity. Delete the original edge labeled $`s`$ and replace it by the edge joining its endpoint on the side of the failing first vertex to $`z`$, still using $`s`$. The failing pair now lies on a path in a single tree. Its potential equations are unchanged, so one direction of that path succeeds.

## Using a successful path

We now have a successful path, giving a good odd tour $`P`$ in $`X\cup S`$. Its steps alternate between the two sets except for the closing step within $`X`$. Match off the path toward it, and match the other tree toward its root. Exactly one vertex in $`X`$ remains unmatched outside $`P`$.

If $`|T|`$ is even, combine $`P`$ and all the odd cycles of $`T`$ to a single good tour by the triple rule. Insert the unmatched vertex for at most one more, giving an even tour costing at most half its length. Add the remaining graph edges using connectedness and the exchange average. This proves the bound at even orders.

If $`|T|`$ is odd, combine the odd cycles in $`T`$ into a single good tour $`Q`$. Outside $`P`$ start again from the unmatched letter in $`X`$. Follow all edges from reached members of $`X`$ to labels of $`S`$ outside $`P`$ and then follow the matching to unreached letters, building one tree on the reached set $`A`$ with label set $`B`$. All other vertices outside $`P,Q,A,B`$ are matched. Every neighbor of $`A`$ outside $`P`$ is in $`B`$. If this tree has a successful path, we have three good odd tours and a matching of the rest. Join the three, then use the [odd-tour theorem](fractional.md#an-odd-tour-with-no-cheap-insertion).

Otherwise $`A`$ is admissible. In the first outcome of the second fact we again have a good odd tour with a matched remainder and the theorem follows. In the other outcome at most one vertex of $`P`$ belongs to $`N(A)`$. Thus $`s=|N(A)|`$ is either $`|A|-1`$ or $`|A|`$. Here $`s\ge3`$ since $`s\le2`$ would give a leaf or identical neighborhoods, already excluded.

If there is no such vertex in $`P`$, the two tours $`P,Q`$ can be combined by one exchange into an even tour at half cost or less. With the matched remainder apply the first fact. Otherwise the one vertex is a label of $`S`$. Shortcut it out of $`P`$. The triangle inequality gives an even tour at half cost or less. We still have the good odd tour $`Q`$ and the remaining matched edges. Apply the first fact in its floor form to get

```math
 R(G)\le s+\left\lfloor\frac{n-s-|A|}{2}\right\rfloor
 =\lfloor n/2\rfloor.
```

This completes the proof.


## Checks and scope

[Run the checker](check_forest.py) with Python 3 and assertions. It tests the two-tour step using the orders themselves, including cuts following an insertion. On homelab it checked 1,113 fixed-seed forward orientations passing its filters, including 335 with nonconstant tree potentials. It also tested 72 layered cost matrices of tour lengths three, five and seven. Eleven of those exhibited the obstruction for the tested joins, six with a tour meeting the tree at a single attachment. The open-list and tree reductions have their own checks above. These finite checks cover the individual ingredients.

Written partial result on [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026. It continues the [source audit](AUDIT.md) and [matching argument](fractional.md#checks-and-scope). The [subsequent argument](sharp.md) proves the bound at every order from four on. No independent review or Lean verification.
