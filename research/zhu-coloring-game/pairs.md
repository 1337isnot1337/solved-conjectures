# Restrictions that cannot arise during winning play

The starting board matters in [Zhu's problem](README.md). A proper partial coloring can be winning for Alice although **no winning strategy from the empty graph can reach it**. Here are two obstructions valid for every $k\ge 3$. For three colors the first implies a star forest condition that excludes the [fresh-color example](https://github.com/lefttosolve2/open-math-agents/issues/244564) independently of the size of the ambient graph.

Write $C$ for the palette of size $k$, and $L(v)$ for the colors still legal at a blank vertex. Follow any winning strategy for Alice from the empty board, allowing arbitrary Bob moves. We study positions on Bob's turn.

## Two facts about forced equality

At every such position **every** legal assignment of a single color to a blank vertex extends to a full coloring. Indeed Bob could make that move. In particular, two blank vertices required to have the same color in every proper $k$-coloring have identical lists. For if one has a choice missing at the other, that choice has no extension.

Suppose Bob colors one member of such a pair whose common list has at least three colors. Alice must immediately color the other member with the same color. The members are nonadjacent, as a full coloring exists. Playing elsewhere can delete at most one color at the mate. Bob could then choose a different color there, contradicting extendibility.

Consider several disjoint pairs, equal within each pair and distinct across pairs in every proper $k$-coloring. When Bob forces this reply, the other pairs lose exactly the color just played. They cannot retain it by extendibility and they cannot lose any other color in these two moves. The same applies to a blank vertex required to differ from the pair.

## A singleton next to large classes

**Theorem 1.** Take a vertex $t$ and $k-1$ disjoint pairs outside it. Suppose every proper $k$-coloring assigns one color to each pair, with all the pair colors and the color of $t$ distinct. There is no position as above in which all these vertices are blank and, for some $c\in C$,

```math
 L(t)=\{c\},\qquad L(v)=C\setminus\{c\}
 \quad\text{for every member of every pair.}
```

**Proof.** Suppose such a position occurs. At each earlier Bob turn all the indicated vertices are still blank. The list at $t$ contains $c$ and each pair has either its full list or the full list minus $c$. We claim that all these lists are full or else the displayed pattern already holds.

If every pair lacks $c$, then $t$ must take $c$ in every completion, proving the claim by extendibility. If any pair has its full list, then $t$ must have a choice besides $c$, since Bob can use $c$ in that pair.

Suppose a full pair $X$ and a pair $Y$ lacking $c$ coexist. Choose $a\in L(t)$ different from $c$ and a third color $b$ distinct from both. Let Bob use the $k-3$ colors outside $`\{a,b,c\}`$ on the other $k-3$ pairs, one per pair. Alice must copy each time by the forced equality argument. Indeed at each step at least four colors remain before accounting for the possible absence of $c$. This part is empty for $k=3$.

Now Bob uses $b$ on $X$ and Alice must copy again. The pair $Y$ can only take $a$, but $t$ still has $a$ available. Bob can assign it there, a contradiction.

It remains to consider all pairs full with some $b$ absent at $t$. Have Bob use the $k-2$ colors outside $`\{b,c\}`$ on distinct pairs, forcing the copy after each. At the last pair both $b$ and $c$ remain available, while $t$ is forced to $c$. The pair can take $c$ on Bob's turn, again a contradiction. This proves the claim.

At the first Bob turn only one color could have been removed from any of the lists. Between successive Bob turns only two colors can be removed, counting distinct color names across all lists. The transition from full lists to the displayed pattern requires deletions of all $k$ distinct colors. Since $k\ge 3$ this is impossible. $\square$

**Neighborhood form.** Suppose a blank vertex $t$ has a singleton list on Bob's turn. The blank neighbors of $t$ with $k-1$ choices cannot contain a uniquely $(k-1)$-colorable subgraph with at least two vertices in each class. Each of these lists omits the color of $t$ by extendibility. Every proper $k$-coloring of the full graph restricts to at most $k-1$ colors on the neighborhood. Hence we could choose two vertices per class to contradict Theorem 1.

For $k=3$ the blank neighbors with two choices consequently induce a **star forest**. A path on four distinct vertices, even as a noninduced subgraph, gives the two pairs of a connected bipartite graph. Triangles in the neighborhood are impossible by three-colorability. A connected triangle-free graph with no four-vertex path is a star or an isolated vertex. In the [seven-blank position](README.md#two-prescribed-vertices) after the prescribed edge and the play at 7, vertex 6 has a singleton list and sees the binary four-cycle on 0, 4, 1, 5. This rules out that position in winning play from the empty graph.

## When all colors have equal pairs

**Theorem 2.** Suppose $k$ disjoint vertex pairs are each monochromatic in every proper $k$-coloring and their $k$ colors are always distinct. If Alice wins from the empty board, there are no edges from the $2k$ chosen vertices to the rest of the graph. In particular a connected Alice-winning graph cannot contain such pairs.

First consider a winning Bob-turn position for Alice in which all pairs are blank and at most two color names are missing from any lists on them, counting the union of the missing sets. We show all pair lists are full.

Assume a particular pair lacks a color. Keep it until the end. With $r>3$ pairs still blank and $r$ unused pair colors, Bob can choose another pair having at least three options. For $r\ge 5$ every pair has that many. For $r=4$ the only issue is when two colors are missing somewhere. Some pair other than the one being kept must allow one of these two colors, since a completion uses both in distinct pairs. Together with the two universally available colors this suffices. Bob plays a universally available color on the chosen pair. Alice must copy, and all other pairs lose just that color. The selected missing entry is preserved.

At three pairs a universally available color $u$ remains. Each of the other two colors must occur on at least two lists. Otherwise some color is absent entirely, or its sole possible pair could be given $u$ by Bob. Thus there are at least seven entries in the three lists and one pair has all three. Let $a$ be a color missing on the pair kept throughout. Have Bob play the color different from $u$ and $a$ on a full pair, forcing the copy. The two remaining pairs must use $u$ and $a$. The pair other than the one kept can still take $u$, leaving no place for $a$. This proves the assertion.

Alice cannot open inside any pair since Bob can assign a different color to its mate. At her first move outside, the assertion above shows that she cannot be adjacent to the pairs either. If a blank outside vertex adjacent to a pair remains, Bob now plays there. Alice cannot answer inside the pairs, since the mate would still have at least $k-1\ge 2$ choices. An outside answer leaves at most two color names missing overall but at least one missing entry. This contradicts the assertion again. Thus there is no outside neighbor. A connected graph would have to consist entirely of the pairs, where Alice has no winning opening. $\square$

These are necessary conditions for a winning strategy. They use forced equalities on selected vertices, without requiring a unique partition on the whole graph. For a palette transfer under the latter hypothesis see the [unique-colorability result](https://github.com/Okidoki9903/unsolved-science/pull/3612). The general palette implication remains open here.
