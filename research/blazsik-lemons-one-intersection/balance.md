# Forced balance for single minimal blockers

The full [Blázsik–Lemons conjecture](https://arxiv.org/pdf/2406.12118v1#page=5) asks for a weak proper vertex coloring with $k$ colors when $k$ is even and the one-intersection graph has chromatic number $k$. A type is a family of edges of size at least two in which no two meet in just one point. We prove the following sufficient condition toward [issue #842](https://github.com/1337isnot1337/solved-conjectures/issues/842).

**Theorem.** Suppose $k$ is even and positive, and the edges are covered by $k$ types. Suppose the inclusion-minimal edges of each type constitute the entire circuit family of a matroid. If **one** type has all its connected components of order at most $k+1$, a proper weak $k$-coloring exists. Components here use just the minimal edges and join points occurring in a common such edge.

More generally, the same proof works if that type satisfies
```math
|C| \lt 2 + k(|E|-2)
```
for every minimal edge $E$ of size at least three in its component $C$. There is no condition on the orders of components of the other types.

In particular one type may instead be an arbitrary family admitting a matching of pairs such that each of its edges contains a matched pair. Just replace that type by the matching, which is a matroid circuit family. The other $k-1$ types need no matching support. The [two unrestricted types theorem](two-unrestricted.md) is a different sufficient condition.

## Why single blockers matter

We only need the circuit elimination property. For distinct minimal edges $E,F$ of a given type and $v$ in their intersection, there is an edge of that type in $`(E\cup F)\setminus\{v\}`$. This condition passes to induced subhypergraphs. Throughout the proof by minimum counterexample, use these types directly, with **no saturation**.

Take an uncolorable example of minimum order subject to the hypotheses. Every vertex can be left as the hole in a proper coloring of all other vertices. We call such a coloring a state. At the hole $x$, for each color $i$ there is an edge through $x$ whose other vertices all have color $i$. Call it a blocker. Blockers of different colors meet only at $x$. Thus the colors and types correspond bijectively at the hole, and all blockers of a given color have the same type. Two different minimal blockers for that color would violate elimination at $x$ since their remaining vertices all have the same color. Hence **each color has a unique minimal blocker**. Every blocker of that color contains it.

One can move the hole to *any* other vertex of the minimal blocker, giving $x$ the corresponding color. Indeed this destroys every potential new monochromatic edge. The reverse move has the same blocker and type since that color class together with the hole is unchanged.

## The state graph is connected

For this step we use only vertex minimality of the obstruction to coloring and the single minimal blocker property. A move is an edge of the state graph.

First fix one component of this graph. Let $R$ be its set of possible holes. Every minimal blocker in the component lies entirely in $R$ by mobility. The subhypergraph on $R$ cannot be $k$-colorable. Otherwise choose a state of the component agreeing with a fixed proper target coloring of $R$ at the largest number of vertices of $R$. The hole's target color is blocked. Some other vertex of the minimal blocker must disagree with the target since the target is proper. Moving there gains an agreement and loses none. This proves the claim, so $R$ is the entire vertex set by minimality.

Now choose states $s,g$ in two specified components maximizing the number of vertices colored alike in both. If their holes differ, use the color which $g$ gives to the hole of $s$. Some vertex in its minimal blocker in $s$ is either the hole of $g$ or colored differently in $g$. Moving to that vertex again improves the number of agreements. The holes therefore coincide.

Suppose the remaining disagreement set $D$ is nonempty. In the component of $s$, take a path bringing the hole into $D$, which is possible by the preceding paragraph. Follow it up to the first move whose minimal blocker meets $D$. Each earlier move can be performed identically in both states, because on its blocker the two states coincide and the blocker is a minimal edge. Thus the holes still coincide and $D$ is unchanged. Now move in the first state alone to a point of $D$ on the indicated blocker. The number of agreements stays maximal, yet the holes differ, a contradiction.

Consequently all states are connected. A move preserves the number of occurrences of every color. Permuting colors gives other states, so all colors occur equally often. The number of vertices has the form $km+1$. In particular it is **odd** for even $k$.

## A sharp bound on partial colorings

In fact for each $1\le d\lt k$, **the largest number of vertices one can properly color with $d$ colors is exactly $dm$**. Taking $d$ classes of a state attains this. In particular the independence number is exactly $m$.

Fix a state $g$. Among the proper partial colorings using the first $d$ colors with maximum possible domain, choose one that maximizes the number of agreements with $g$. Write $U$ for its domain and $B$ for the remaining vertices. Every color in the first $d$ has a blocker at each point of $B$ with tail in $U$, by maximality.

Consider $v$ in $B$ to which $g$ gives one of these $d$ colors. At least two types block this particular color at $v$. Indeed, with only one such type there is a unique minimal blocker by circuit elimination. Its tail has a vertex which $g$ leaves uncolored or gives another color, since $g$ is proper. Exchanging that vertex for $v$ gains an agreement and loses none.

Thus at least $d+1$ distinct types block at each such $v$. None of them has an edge inside $B$ through $v$, by the one-intersection condition. To color $B$, first copy the colors of $g$ beyond the first $d$, and keep its hole uncolored if it belongs to $B$. Color the remaining vertices of $B$ greedily with the last $k-d$ colors. Each is a vertex $v$ as above, incident with at most $k-d-1$ types inside $B$, so at least one color works. The palettes are disjoint across the two sets. This would be a full coloring if the hole of $g$ were in $U$, which is impossible. It is therefore a state, and equal color sizes give $|U|=dm$ as claimed.

## Two colors give balance within a type

Start in any state and allow moves using only two distinct colors $i,j$. Let $W$ be the set of possible holes under these moves. All other positions are fixed. The minimal blockers for both colors lie inside $W$. As above the induced system on $W$ has no proper two-coloring, by the maximum-agreement argument. Deleting any vertex of $W$ leaves a proper two-coloring by putting the hole there.

At each $v$ of $W$ the $k-2$ unchanged colors block with fixed distinct types when the hole is at $v$. None of these types can occur on any edge through $v$ contained in $W$, as it would meet the corresponding blocker only in $v$. Exactly two types are therefore available locally at $v$ and both occur. Call these the active types there. In any proper two-coloring of $W$ with one hole, the two colors again have unique minimal blockers there, by this local bound and circuit elimination.

The connectivity argument on $W$ now applies verbatim. Every move inside this two-color system lifts to a move with the exterior fixed. Indeed at a reachable state the interior minimal blocker is also the unique global minimal blocker of its color. In particular one can interchange $i,j$ throughout $W$ by moves while leaving all other colors and all exterior positions unchanged.

Fix a type $t$. Look at the positions of $W$ where $t$ is active. We may even restrict to one connected component of the type-$`t`$ minimal edges in $W$. Keep the colors at these positions, giving a hole among them the color *opposite* to the one blocked by $t$. These local counts of $i,j$ are invariant under every move.

- In a move of type $t$ in that component, the endpoints exchange their local colors. Both are in the same component of the type.
- In a move of another type, any affected endpoint with $t$ active has the moving color as its local color both before and after. This follows from the two active types and the reversal rule.

Interchanging the colors throughout $W$ interchanges the counts. They must therefore be equal.

## A large component or a matching

Take a minimal blocker $E$ of type $t$ at a hole $x$, blocking color $i$. In the two-color argument for $i,j$, the type-$`t`$ component containing $E$ has at least $|E|-1$ positions of color $i$. It must have as many of color $j$, including the hole counted as $j$. Thus the original type-$`t`$ component containing $E$ has at least $|E|-2$ actual vertices of color $j$ outside $E$. Do this for every $`j\ne i`$ from the same starting state. These additional vertices are disjoint across the colors, so
```math
|C|\ge |E|+(k-1)(|E|-2)=2+k(|E|-2).
```

In the distinguished type of the theorem the size condition excludes every blocker of size at least three. Since every vertex can be the hole, the pairs of that type cover every vertex. They are disjoint by the type condition. This is impossible on an odd number of vertices, proving the theorem.

## Checks and limits

The [small-state check](check_balance.py) enumerates all states and their moves in complete graphs, odd cycles and two families with larger edges. It tests full connectivity, the bound on partial colorings, equal color sizes, the reachable two-color swaps and equality of the local counts. Some models use more types globally than colors, with the same local degree bound. These are tests of the proof mechanisms.

For the capacity examples a pair of vertices is required to split between the two colors. Adjoin the same $2r-1$ other vertices to each endpoint separately and forbid every monochromatic $(r+1)$-set within each resulting block. For the bundle example three disjoint pairs of leaves each have a center paired to both leaves, and the union of every two leaf pairs is also an edge. Each leaf pair would have one color and the three pairs would need distinct colors. Both constructions have only two available types at each vertex.

Circuit elimination is a genuine extra assumption. On five points take the edges `xya, xyb, xyc, xabc, yabc` and saturate. They form a type. No edge can be added inside `yab`, since a subset meeting `xyc` at `y` is excluded and `ab` meets `xya` just at `a`. No pair in `xyab` can be added either. In particular `xy` meets `xabc` just at `x`, and the pairs using one of `x,y` and one of `a,b` meet `xyc` once. Put one color on `yab`, another on `c`, and leave `x` uncolored. Both `xya` and `xyb` are minimal blockers for the first color. The [general exchange lemma](hole.md) gives some mobility in such cases, and the argument above needs more. The unrestricted conjecture remains open here. The proof has author checks only.
