# How many opening moves can one fix in the coloring game?

[Zhu, Question 1, pp. 255–256](https://doi.org/10.1006/jctb.1998.1878) asks whether Alice can win with every palette larger than the game chromatic number. Equivalently, does winning with $k$ colors imply winning with $k+1$? See also [Hollom, Question 1.1](https://doi.org/10.1016/j.dam.2024.01.007). On a finite simple graph Alice moves first. The two players take turns assigning any legal color to any uncolored vertex. A vertex with no available color wins the game for Bob. A full coloring wins it for Alice.

**Full written counterexample, 12 December 2026.** [Arbitrarily long losing intervals](reversal.md) answers both of Zhu’s questions. Given any integers L > k ≥ 6, a connected finite graph has ordinary chromatic number and game chromatic number k but Bob wins with every palette size from k + 1 through L. This includes a 4,325-vertex example for six colors versus seven. The proof starts with an empty board. [Sources, scope and author checks](audit.md) · [Optional finite cross-check](check_reversal.py). No independent mathematical review or Lean verification.

## Earlier partial results

**Partial result, 11 December 2026.** On odd orders it is equivalent to ask for preservation of *each particular winning opening vertex*. Prescribing two opening vertices can already reverse the winner, even when the two vertices are adjacent, neither color is prescribed, and the rest of the order is entirely free. The two-move example alone does not settle the ordinary question. See [the tracker and source search](https://github.com/1337isnot1337/solved-conjectures/issues/1567).

**Partial theorem, 12 December 2026.** [Simulating play by color components](components.md) proves the implication for all palettes when no two independent triples share a vertex. It also preserves each winning opening whose deletion leaves no independent triple. The two-witness obstruction applies to arbitrary graphs.

**Finite result, 12 December 2026.** On at most eleven vertices every winning opening vertex with three colors remains winning with four. [The proof and complete enumeration](finite.md) also apply to list positions and give a second consequence for late moves on graphs of any order. [The C++ verifier](check_lists.cpp) generates all its inputs.

[Restrictions on winning play](pairs.md) exclude the seven-blank obstruction below from any winning strategy in the ordinary three-color game. The proof also gives a forbidden configuration for every palette of at least three colors.

[One shared color in short lists](binary.md) suffices for transfer in every Bob-turn position with at most two choices per blank. The proof classifies how connected groups of identical lists can interact and when Alice must wait for Bob to open one.

[A bipartite family of list positions](groups.md) shows a different obstruction. There is no forced equal pair in the blank graph, and the new common color still reverses the winner. [Three choices with a shared color](opening.md) gives the sharp bound on the list size in the two-choice theorem.

[Arbitrary openings in a list reversal](delay.md) show that Bob can delay the new color for as many moves as desired. This holds even on bipartite blank graphs of arbitrarily high vertex connectivity. The initial restrictions remain essential to the construction.

## One prescribed vertex

Fix $k\ge 1$. The following are equivalent.

1. On every odd-order graph where Alice can win with $k$ colors she can win with $k+1$.
2. On every odd-order graph, **every** vertex at which Alice can start a winning strategy with $k$ colors also starts a winning strategy with $k+1$.
3. On every even-order graph $F$ with any subset $X$ of its vertices, play with Bob starting. Color 0 is forbidden on $X$, and every other color is initially legal everywhere. If Alice wins with $k$ colors counting 0, she wins with $k+1$ counting 0.

For the equivalence of 2 and 3, add a single vertex $r$ adjacent exactly to $X$, then open at $r$ with color 0. Conversely delete the prescribed vertex and forbid its color on its neighborhood. Color names are immaterial. Statement 2 implies 1 by taking a winning first move.

**Proof that 1 implies 2.** Suppose a prescribed vertex $r$ of $H$ witnesses a failure of 2. Form $G$ from three copies of $H$ by identifying just their copies of $r$. Each copy has an even number $m$ of other vertices, so $G$ has odd order $3m+1$. The hypothesis implies $m>0$.

With $k$ colors Alice opens at $r$. From then on she answers each Bob move in its own copy, using the winning strategy for that copy. At the start of each Bob turn every copy has an even number of blank vertices. A move into a copy therefore leaves at least one blank vertex there. The strategy supplies a legal answer and prevents blocking. All interactions between copies go through the already colored root, so these are simultaneous valid defenses.

With $k+1$ colors Bob arranges that, at the start of his turn, the root is colored and some copy is untouched away from the root. If Alice opens at $r$ this holds immediately. Otherwise Bob colors $r$ legally since at most one color is forbidden there. After Alice's second move she has touched at most two copies away from $r$. A block at any earlier stage already wins for Bob.

Bob now plays his winning strategy inside an untouched copy, permuting colors to match the root. There are either $2m$ or $2m-2$ blank vertices outside that copy. Whenever Alice moves outside, Bob answers outside, so immediately before every such excursion the outside count is even. After her move an outside vertex remains and Bob can color it unless a block has already won the game for him. Each pair of outside moves leaves the local game unchanged. There are only finitely many such pairs. The local strategy therefore forces a block, contradicting 1.

The construction needs only one specified successful opening at the smaller palette and failure of that *same* opening at the larger palette. Its parity argument uses odd order.

## Two prescribed vertices

Start with a blank ten-vertex graph and prescribe just the first two vertex choices, Alice at 8 followed by Bob at 9. Both players still choose any legal color on their turns. All later moves are unrestricted. Take exactly the following edges, writing each pair of digits for its endpoints.

```text
04 05 14 15 25
60 61 63 64 65 68 69
70 71 72 73 74 75
38 89
```

Since 8 and 9 are adjacent, rename their colors 0 and 1. The resulting position is Alice to move with eight blank vertices. With three colors she wins, uniquely by putting color 2 at vertex 7. With four colors she loses after every legal move. This strengthens the obstruction from [Antamansid's review of the fresh-color step](https://github.com/lefttosolve2/open-math-agents/issues/244564), where three colors were already fixed and Bob was to move. The core, leaf and the position after Alice's winning third move come from that example. Here one of those three moves is left to Alice and the two other vertices form the opening edge.

For a direct view of the three-color strategy, after Alice plays 7 the vertices 3 and 6 have compatible forced colors 1 and 2. Neither can restrict the legal lists any further on the other five vertices. Alice pairs these two moves. Vertices 0 and 1 face 4 and 5 in a complete bipartite graph, with a leaf 2 on 5. All five lists are now $`\{0,1\}`$. On Bob's first move of color $c$ among these vertices, Alice answers as follows.

| Bob's vertex | Alice's vertex | Alice's color |
| --- | --- | --- |
| 0 or 1 | 5 | $1-c$ |
| 4 | 5 | $c$ |
| 5 | 4 | $c$ |
| 2 | 4 | $1-c$ |

In each row the remaining moves are forced or harmless. For example, after the last row both 0 and 1 can only take $c$, and 5 can only take $1-c$.

For a glimpse of the four-color obstruction, if Alice repeats the move at 7 with 2, Bob uses 3 at 6. The four core vertices again have just 0 and 1. If Alice opens the core, Bob gives the other vertex of her part the opposite color, blocking the other part. If Alice colors the leaf 2 with an old core color, Bob plays the opposite one on 0 to block 5. The two remaining ways to delay are the forced move on 3 and color 3 on the leaf. Bob can answer either with the other, leaving Alice to open the core.

The full check, including Alice's alternatives, is [check_pair.py](check_pair.py). Run `python3 research/zhu-coloring-game/check_pair.py` from the repository root. The checker uses literal color tuples and the displayed edge set. For each blank vertex it removes the colors on its colored neighbors. An empty list returns a Bob win before considering any move. No blank vertices returns an Alice win. Otherwise it takes the disjunction over legal moves for Alice and the conjunction for Bob. Each child has one fewer blank vertex, so induction gives the exact winner. It caches identical positions and uses no strategic pruning.

| Palette | Legal moves after 8 and 9 | Winning moves for Alice | Winning first vertices in ordinary play |
| --- | --- | --- | --- |
| 3 | 21 | Only color 2 at 7 | None |
| 4 | 29 | None | None |

The last column checks all ten possible opening vertices after renaming the first color 0. In particular Bob can defeat **every** opening in the ordinary three-color game. The obstacle to using the two-move example in the first theorem is that Alice cannot require Bob to play at 9.

This is a written reduction with a finite computation for the two-move example. Neither has been independently reviewed or formalized.
