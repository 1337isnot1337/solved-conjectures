# A reversal can survive an arbitrary opening

The [small-board calculation](finite.md) shows that, with at most ten blanks and three old colors, a winning first move for Bob in a reversal must use the new color. No fixed bound on the time until such a move is possible for general lists. This holds even on highly connected bipartite blank graphs.

**Theorem.** Given $k\ge3$, $t\ge1$ and $h\ge1$, there are a finite $h$-vertex-connected bipartite graph and nonempty lists drawn from $k$ colors with these properties.

1. Alice wins with Bob starting.
2. Add one common new color to every list. Every legal sequence of $2t$ moves, starting with Bob and leaving play unfinished, leaves Bob a winning strategy. He can use old colors for his first $t$ turns unless he has won sooner.

For $k=4$ every old list has size two. The graph here is the graph on the blank vertices. The conclusion does **not** assert that the lists arise in winning play from the empty board in [Zhu's question](README.md).

## A parity observation

Suppose an even number of vertices remain and it is Bob's turn. If one even-sized component wins for Bob in isolation with him starting, he can play there. Each time Alice moves outside it, Bob answers outside it. Indeed the number of outside blanks was even before her move. Unless he has won already there is a legal reply. Each such exchange uses two outside vertices, so Alice cannot prevent the local game from finishing.

Consequently, for any even-sized example where Alice wins with Bob starting on the old lists and Bob wins on the enlarged lists, $2t+1$ disjoint copies suffice without a connectivity requirement. Alice responds in the same copy on the old lists, which she can do since each copy has even order. In the enlarged game some copy is still untouched after any $2t$ moves. Bob can use an old color in an untouched copy at each of his first $t$ turns.

For example, the [six-blank example with four old colors](https://github.com/lefttosolve2/open-math-agents/issues/244564#issuecomment-7576726427) already gives a short failure of the old-color first-move property. Use two copies and two additional isolated vertices with all old colors. Bob spends his first move on an isolate. Whatever Alice does, one copy is untouched, and the number of outside blanks is even. On the old lists Alice pairs the two isolated moves and defends separately in each copy. This uses the earlier example as a lemma. For related results on adding two waiting moves see [the paired-wait argument](https://github.com/mohui666/open-math-agents/pull/19).

## Connecting the copies

Use $2t+1$ copies of the [bipartite construction](groups.md), each with three groups, one additional vertex of $Y$ and no isolates. In each copy take $X$ of odd size at least $\max(3,h)$ and each group of even size at least $\max(2,h)$. Thus $Y$ has odd size. Together with the four added vertices $s,t_1,t_2,t_3$ the copy has even order.

Add one independent set $Z$ of even size at least $h$. Join each of its members to every vertex of $X$ in every copy and to nothing else. The old lists on $X$ and $Y$ are $`\{0,1\}`$ and all remaining vertices, including $Z$, have the complementary list in the $k$-color palette.

The graph is bipartite, with $Z$ on the side of the sets $Y$. After deletion of fewer than $h$ vertices there is still a vertex of $Z$, a vertex of each $X$ and a vertex of each group. Each surviving $X$ connects through $Z$, every surviving vertex of $Y$ or $s$ sees its own $X$, and every surviving $t_i$ sees a vertex of its group. Thus the graph is $h$-vertex-connected.

On the old lists the new edges impose no restrictions. Alice answers within the same copy and pairs turns on $Z$.

In the enlarged game let $e$ be the new color. For $2t$ turns at most $2t$ copies can be touched, counting moves in $Z$ as touching none. In an untouched copy no old choice has changed. Only $X$ can have lost $e$, and this is immaterial. Bob plays $e$ at $s$, exactly the opening of the [winning attack](groups.md#bobs-attack-with-the-new-color). All of $X$ now lack $e$ in any case. No later outside move can affect the copy, and no inside move can affect the outside, since the lists on $X$ and $Z$ are disjoint from this point on. The parity observation applies after this opening with an even number of outside blanks. This proves the second assertion, including the option to play old colors in successive untouched copies.

## Why this does not settle the ordinary game

In the old game, the construction still has two disjoint old lists as long as one copy is untouched. In particular there is no old color available at every blank from the start. Realizing the lists with precolored vertices does not force either player to produce those colors. The old-color delay alone therefore cannot justify a transfer on an empty board.

This is a written argument, using the proof in [the earlier note](groups.md) for the local attack. It has an author check and no independent mathematical review or Lean verification.
