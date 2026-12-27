# Rainbow connection number two just above Dirac's bound

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3410)

**This is a supplement to a conjecture that was already proved elsewhere. It is not a new solved conjecture and is not ranked or counted.**

[Barát, Boyadzhiyska and Freschi](https://arxiv.org/abs/2609.11437v1) conjectured (Conjecture 6.1) that there is a constant $`C`$ such that every graph $`G`$ on $`n`$ vertices with minimum degree at least $`n/2+C`$ has $`\mathrm{rc}(G)\le2`$. This means that the edges can be coloured with two colours so that every two non-adjacent vertices are joined by a path of two edges with different colours.

- **First proof.** [`wispiANt/lean-proofs`, `rainbow-connection-surplus`](https://github.com/wispiANt/lean-proofs/tree/main/rainbow-connection-surplus), commit [`3d0c15f`](https://github.com/wispiANt/lean-proofs/commit/3d0c15f455cd50509c81eb9db33e6760acd53a08) of 15 December 2026. It has $`C=512`$, a written proof and a Lean proof.
- **This supplement.** $`C=8`$ is enough. More generally, it is enough that $`\deg u+\deg v\ge n+15`$ for every two non-adjacent vertices $`u,v`$. For $`C=200`$ the proof uses no computation.

## The idea

Call a non-adjacent pair low if it has few common neighbours. The two neighbourhoods of a low pair are almost complementary. Walk around an odd cycle of low pairs and record for each vertex whether it is adjacent to the current vertex. After one round the alternating pattern has the wrong parity, so every vertex must break the pattern somewhere. Few vertices break it at any one step. This bounds the number of low pairs at every vertex.

So either the low pairs form a bipartite graph, or there are few of them at every vertex. Colour an edge by whether it crosses the bipartition. This satisfies the low pairs across it. Then change the colour of each edge independently with a small probability. The local lemma shows that some outcome satisfies all pairs.

## What stays open

The case of minimum degree exactly $`n/2`$ (Question 1.1 of the source, asked by Caro, Lev, Roditty, Tuza and Yuster in 2008) is not settled by either proof.

## Files

- [PROOF.md](PROOF.md): the full proof.
- [check.py](check.py) and [constants.tsv](constants.tsv): exact check of the 383 parameter choices used for $`15\le s<400`$. Run `python3 -I check.py`. It takes a few seconds.
- [REVIEW.md](REVIEW.md): readings and prior-art search.

**Lean status.** Not formalized.
