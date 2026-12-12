# Simulating play one color component at a time

**Partial theorem, 12 December 2026.** Let $G$ be a finite simple graph. If its independent sets of size three are pairwise vertex-disjoint, every winning Alice strategy in the ordinary $k$-color game transfers to every larger palette, preserving her opening vertex. In particular this proves [Zhu's implication](README.md) when the complement is triangle-free. There is no bound on the number of colors or vertices.

There is also a version for a specified opening vertex $r$. If deleting $r$ leaves a graph of independence number at most two, any Alice win starting at $r$ transfers, even if many independent triples contain $r$.

The proof gives a necessary configuration for failure on arbitrary graphs. It concerns the ordinary vertex coloring game of [Zhu, Question 1](https://doi.org/10.1006/jctb.1998.1878), equivalently [Hollom, Question 1.1](https://arxiv.org/abs/2308.03528). The players are free to choose any uncolored vertex and legal color. Unlike a strategy that merely renames colors, the simulation can forget a different part of a color at each move.

## A sufficient condition along the smaller strategy

Call the smaller game the reference game. For each color $c$ take the induced graph on all blank vertices where $c$ is still legal. Keep its connected components, each labeled by its color. A vertex in several such components has several choices. A move at $x$ deletes $x$ everywhere and also deletes all its neighbors from the chosen color. These deletions may split components but cannot join them.

Fix a winning Alice strategy. Suppose that at each Bob turn reachable under this strategy after every color has been used, each blank vertex $x$ has at least one legal color $c$ for which

```math
  V(C_c(x))\subseteq N_G[x],
```

where $C_c(x)$ is its component for $c$. That is, playing $c$ at $x$ removes that entire component. Then the strategy transfers to any larger palette.

**Proof.** Play the two games on the same blank vertices. Until every reference color has been used, match color names injectively as they first appear. When Bob uses a new name, give him an unused reference color. When Alice uses a new reference color, give her a new name. Each matched color has the same availability in both games. A completed board already wins.

Once all reference colors have been used, maintain an injection from reference components into real components with exactly the same vertex sets. At the switch it is supplied by the name matching. The injection need not respect color names between different components.

- For a prescribed reference move by Alice, use the image component at the same vertex.
- For a real move by Bob in an image component, use its preimage at the same vertex.
- For a real move by Bob in an unmatched component at $x$, use a reference color as in the hypothesis at $x$. Drop the match of the reference component erased by this move.

In the first two cases the chosen components undergo identical deletions. Every other matched pair only loses the played vertex if present. Indeed no neighbor of that vertex in the chosen color can be in a different component of that color. In the third case, after dropping the match, every remaining matched pair again only loses the played vertex if present. Match the pieces of each surviving pair by their identical vertex sets. Pieces from different components never coalesce, even if they have the same color. This proves the invariant.

Every reference Bob move is legal and the reference Alice moves follow her winning strategy. Thus every remaining blank has a reference choice after each move, hence a real choice. One vertex is colored per turn until all are colored. $\square$

## What a failure would require

If $x$ has only one legal reference color on Bob's turn, no blank neighbor can use it. Otherwise Bob could immediately block $x$. Thus the component condition holds there.

Now suppose the condition fails at $x$. There must be at least two different legal colors $c_1,c_2$. For each of them choose a previously colored vertex $w_i$ of that color. In the component for $c_i$ take a shortest path from $x$ to a vertex outside its closed neighborhood. Write $x,y_i,z_i$ for its first three vertices. All three are blank and allow $c_i$, so none is adjacent to $w_i$. Moreover $xz_i$ is a nonedge by shortestness. Hence for each $i$ the four vertices induce a three-vertex path and an isolated vertex.

In particular $x,z_i,w_i$ form an independent triple. The two triples contain $x$ and are distinct because $w_1,w_2$ are different colored vertices and both $z_i$ are blank. This proves the first assertion. In the specified-opening case the triples would both have to contain $r$. It is already colored, so this would require $w_1=w_2=r$, which is impossible.

The same argument works when the two paths have vertices in common. A counterexample must permit these two simultaneous witnesses, with the indicated blank and colored roles, along **every** smaller winning strategy. Finding the witnesses alone does not prove a reversal. The general problem [#1567](https://github.com/1337isnot1337/solved-conjectures/issues/1567) remains open in this work.

## Scope and checks

The argument allows an arbitrary surplus of colors. It also works from a winning list position with either side next when the injection exists at the start and the component condition holds on every subsequent reference Bob turn, including the initial turn if appropriate. The ordinary-game corollaries use the empty board to identify the previously colored vertices. That step is unavailable for arbitrary initial lists.

This is a written proof with an author check. It uses no finite calculation as a premise and has no independent review or Lean verification. Related work on prescribed openings and the distinct covering-matching obstruction is credited in the [discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1567). The [list obstructions](groups.md) do not satisfy the ordinary starting hypothesis.
