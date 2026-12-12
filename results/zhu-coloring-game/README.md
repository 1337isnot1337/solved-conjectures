# Zhu’s vertex coloring game questions

**An extra color can turn an Alice win into a Bob win.** More strongly, given any integers $26\le k\lt L$, there is one finite connected graph with ordinary chromatic number and game chromatic number $k$ on which Bob wins for every palette size from $k+1$ through $L$.

For example, take $k=26$ and $L=100$. Alice wins with 26 colors, while Bob wins with 27, with 100 and with every number in between. A graph is constructed for each requested interval. Every finite graph eventually admits enough colors for all plays to finish.

[Proof and construction](reversal.md) · [Sources and verification record](audit.md) · [Optional checks](check_reversal.py)

## What changes with the palette?

The board starts empty. Both players can choose any blank vertex and any legal color. With the smaller palette Alice can protect a few colors, then keep the others from being used on both a complete bipartite core and the vertices attached to it. The critical defense uses exactly as many reserve vertices on each side as there are colors left to handle.

Bob spends turns repeating colors with the larger palette. At least one color escapes the reservations. He then works down a binary tree. At each step he restricts the surviving palette and goes to a child Alice has not touched. In the final core that extra color lets him force Alice to make the first of two incompatible moves.

## Scope and credit

This gives negative answers to [Xuding Zhu's two questions on pp. 255–256](https://doi.org/10.1006/jctb.1998.1878) and [Lawrence Hollom's Questions 1.1 and 1.2](https://doi.org/10.1016/j.dam.2024.01.007). The theorem concerns the unrestricted vertex game on general graphs. It does not assert that 26 is the first possible reversal or settle the small palettes individually.

There is no Lean formalization. The argument is a written proof with optional finite cross-checks and has received no independent mathematical review. See [the source record](audit.md) for the earlier contributors and list constructions.

If you use this result, please credit its authors and cite [Cinna Davis's project](https://itsdavis.com/) and [the proof record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zhu-coloring-game/reversal.md). When author context helps, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
