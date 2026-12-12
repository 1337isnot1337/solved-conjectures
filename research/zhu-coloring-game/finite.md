# What a fourth color must do

This note studies the $3$ to $4$ case of [Zhu's question](README.md). It uses lists to account for earlier moves without having to enumerate earlier histories.

**Finite theorem.** Let $F$ be any graph with at most ten blank vertices. Initially each vertex has a list contained in $`\{0,1,2\}`$, and Bob is to move. Suppose Alice wins. Give every vertex an additional common color 3. If Bob can now force a win, **every winning first move for Bob uses 3**.

In particular, if an old color was available at every vertex, Bob cannot win the enlarged game. Swapping that color with 3 would otherwise give a winning old-color move.

**Consequence for ordinary play.** On at most eleven vertices, every winning first vertex for Alice with three colors is also winning with four. Open at that vertex with 0. At most ten blanks remain, and both 1 and 2 are available everywhere. The finite theorem applies. On twelve vertices there can be eleven blanks at Bob's first turn, outside the theorem.

**A second consequence for play on graphs of any size.** Consider any Bob turn reached along a winning Alice strategy with three colors from the blank graph. If at most eight vertices remain, giving every remaining vertex the extra color preserves the Alice win. Indeed the additional check below shows that every reversal on at most eight blanks contains the configuration excluded by [Theorem 1 on forced pairs](pairs.md).

## Working backward by two moves

Call a position a reversal if Alice wins on its old lists and Bob wins after 3 is added everywhere, with the same side to move. A legal old-color move updates both positions in parallel. In particular 3 is still available everywhere after such a move.

Suppose the finite theorem fails. Bob has a winning old-color move in the enlarged game. Make that same move in both games. The resulting Alice turn is a reversal, since in the old game she must survive every Bob move. Now make an old-color move winning for Alice in the old game. It is legal in the enlarged game and cannot win there. This leaves a reversal with Bob to move on at most eight blanks.

Neither step can end play. A legal sequence consistent with Alice's old strategy leaves no blank blocked, so the enlarged lists are nonempty too. A completed coloring would also win the enlarged game.

The computation enumerates these possible last positions first. For each it restores Alice's move and then Bob's. Thus it only needs graph generation through eight vertices. We keep all ways to restore the moves, without assuming the two moves used different colors or that a color they excluded had been available before the move.

## Reproducible check

Compile and run [check_lists.cpp](check_lists.cpp) with a C++17 compiler supporting the usual GCC bit counting builtins. The verifier generates all its inputs.

```sh
g++ -std=c++17 -O3 -Wall -Wextra -pedantic check_lists.cpp -o check_lists
./check_lists
```

The optional first and last orders allow a shorter check, for example `./check_lists 7 7`. Counts are for the program's representatives and undo operations. They need not count isomorphism classes of entire positions.

```text
blank graphs tested flips undo-one undo-two
1 1 3 0 0 0
2 2 21 0 0 0
3 4 159 0 0 0
4 11 1585 0 0 0
5 34 16982 0 0 0
6 156 245145 0 0 0
7 1044 5041802 93 11607 0
8 12346 191078507 598 389367 0
```

**Graphs.** Begin with the empty graph and extend each representative by one vertex with every possible neighborhood. Every graph occurs up to isomorphism by deleting a vertex and using induction. The canonical code orders vertices by degree and neighbor degree counts and maximizes the binary upper triangle over all permutations within equal labels. These labels are invariant and using the entire triangle prevents any two nonisomorphic graphs from sharing a code. Eight vertices use at most 28 bits.

**Lists.** The three forbidden sets are bit masks $x\le y\le z$ after renaming old colors. Write $U$ for the blank vertices and $N(S)$ for the union of their neighborhoods over $S$. Empty lists lose immediately. If only one color remains on a vertex and some neighbor can use it, Bob can win immediately as well. Thus

```math
 N(x\cap y)\subseteq z,\qquad
 z\cap\big((x\cap y)\cup (x\cap N(U\setminus y))\cup(y\cap N(U\setminus x))\big)
 =\varnothing.
```

The first condition protects vertices forced to use the third old color. The first excluded term prevents empty lists and the other two protect vertices forced to use either of the first two colors. For fixed $x,y$ the loop takes every subset of the optional bits of $z$ in decreasing mask order. The `tested` column counts positions after these exclusions.

**Winners.** The game evaluator represents a color by the set of blanks where it is available. A move erases its vertex from every set and its neighbors from the chosen set. A complete board wins for Alice, a blocked vertex wins for Bob, and otherwise Alice needs some winning child on her turn and every child on Bob's turn. This recursion terminates by decreasing the blank count. Colors with equal sets are interchangeable. The memo table checks the graph serial, full sorted masks, blank set and turn even on a hash collision.

A vertex with more choices than blank neighbors stays safe because losing a choice requires losing a blank neighbor. If at most one vertex is outside this safe set, Alice can color that vertex at her next turn unless Bob can block it in a single move. The code tests this immediate possibility first. Other move ordering only changes which branch is read first. The `flips` column counts Bob-turn reversals.

**Restoring a move.** For each distinct old forbidden set $P$ take its color as the last color used. Every possible former neighborhood $D$ of the restored vertex is a subset of $P$, since its neighbors now forbid that color. Restore availability at any subset of $D$. The rest of $D$ could have forbidden the color already. Outside $D$ there is no change. The restored vertex must allow the chosen color and can have either availability status for each of the two other old colors. Conversely all these choices reproduce the given position on making the indicated move.

The first undo already gives Alice a winning old move, so it suffices to test whether she loses the enlarged game. Each success contributes to `undo-one`. The second undo already gives Bob a winning move in the enlarged game. It suffices to test whether Alice can defend on the old lists. Each success contributes to `undo-two`. A previous Bob turn as in the proposed counterexample would have to reach this column. It is zero throughout, proving the theorem. An empty position is never a reversal.

**Forced pairs.** For each reversal the function `forced_pairs` searches for a vertex with sole old color $j$, adjacent to four blank vertices having exactly the other two colors in their lists. The four vertices must span disjoint edges $ab$ and $cd$. In every proper three-coloring of the graph, regardless of the lists, both edges use the two colors different from the center's color. The check requires either an edge $ac$ or two additional adjacent vertices $x,y$, with $x$ adjacent to $a,c$ and $y$ adjacent to $b,d$.

The first case forces $a,c$ different. In the second case, if $a,c$ differ, $x$ sees both endpoint colors, as does $y$, so both are forced to the center's color. This contradicts their adjacency. Thus the second case forces $a,c$ equal. In both cases two fixed monochromatic pairs result, with distinct colors and different from the center. As these restrictions hold even on the blank subgraph, they also hold in every proper three-coloring of the ambient graph. This proves the second consequence.

This is a finite computation with a written reduction. It has no independent review or formal verification. The bounds here do not cover all graph orders or other palette sizes.
