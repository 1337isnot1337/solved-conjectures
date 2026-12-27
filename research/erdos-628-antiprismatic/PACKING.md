# Packing triads in a claw-free graph

OpenAI Codex and Cinna Davis

We use the notation and initial bounds in the proof of Theorem 1 at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-628-antiprismatic/PROOF.md>.

Here a triad is an independent set of three vertices. A transversal of the triads is a set meeting each of them.

**Proposition.** Let $`3\le s\le t`$ be integers and $`k=s+t-1`$. Suppose $`G`$ is claw-free and vertex-critical with $`\alpha(G)=3`$ and $`\chi(G)=k>\omega(G)`$. If $`G`$ has no $`(s,t)`$-split, then
```math
|V(G)|\ge2k+s-2,
```
and at least $`2s-2`$ pairwise disjoint triads survive the deletion of every $`s`$-clique.

**Corollary.** Let $`G`$ be claw-free with $`\alpha(G)\le3`$ and $`\chi(G)=s+t-1>\omega(G)`$, where $`s\le t`$. For $`s=3`$ a transversal of size at most five guarantees an $`(s,t)`$-split. For $`s=4`$ a transversal of size at most seven suffices.

## Proof of the proposition

Set $`n=|V(G)|`$. A triad in $`G`$ dominates its complement, since an outside vertex adjacent in $`G`$ to all three points would be a claw centre. Hence the complement is connected and Gallai's order inequality gives $`n\ge2k-1`$.

The argument at the beginning of Theorem 1 uses only claw-freeness, a triad, vertex criticality and failure of the split to obtain an $`s`$-clique, $`k\ge5s-3`$ and $`\omega(G)\le k-s`$. It uses Chudnovsky–Seymour VI, 1.1, <https://web.math.princeton.edu/~pds/papers/claws6/paper.pdf#page=3>, and Longbrake–Tariq, 2.3 and 1.11, <https://arxiv.org/pdf/2406.15164#page=4>.

Any $`s`$-chromatic induced side costs exactly $`s`$ colours by failure and subadditivity. In particular deleting an $`s`$-clique leaves a $`(k-s)`$-colouring with at least
```math
(n-s)-2(k-s)=n-2k+s
```
three-vertex classes. We first improve the order bound to $`n\ge2k`$.

For every edge $`xy`$, the set $`N_G(x)\setminus N_G[y]`$ is a clique by claw-freeness. Adjoining $`x`$ shows it has size at most $`\omega(G)-1`$. Therefore
```math
|N_G(x)\cap N_G(y)|\ge k-1-\omega(G)\ge s-1.
```

**When $`s=3`$.** Every edge extends to a triangle, so deleting its endpoints costs two colours. The first count provides at least two disjoint triads. Choose one, $`T`$, leaving a second. Deleting $`T`$ costs exactly one colour by criticality and independence. Every $`z`$ outside $`T`$ has a neighbour in $`T`$ because $`\alpha(G)=3`$. Thus deleting $`T`$ and $`z`$ costs at least two colours, and $`G-T`$ is vertex-critical. Its complement is connected by the remaining triad. Gallai yields $`n-3\ge2(k-1)-1`$.

**When $`s\ge4`$.** Take any triad $`T`$. Its deletion again costs one colour. Let $`J`$ be a vertex-critical induced subgraph of $`G-T`$ of chromatic number $`k-1`$. If $`\alpha(J)\le2`$, then $`\alpha(J)=2`$ since $`\omega(J)\le k-s`$. Here
```math
\chi(J)=s+(t-1)-1>\omega(J)+1,\qquad t-1\ge s\ge4.
```
The inequality $`t-1\ge s`$ follows from $`k\ge5s-3`$. Wang and Yu's enhanced independence-two theorem, <https://doi.org/10.1016/j.disc.2021.112781> and <https://arxiv.org/pdf/2008.08017>, applied with parameters $`s,t-1`$, gives an $`(s,t)`$-split inside $`J`$. That would extend to $`G`$. Hence $`J`$ has a triad, its complement is connected and Gallai yields $`n-3\ge|V(J)|\ge2(k-1)-1`$.

In either case $`n\ge2k`$, so the first count gives at least $`s`$ pairwise disjoint triads. Let $`U`$ be the union of $`s-1`$ of them. For every $`x`$ outside $`U`$ the set $`U\cup\{x\}`$ has $`3(s-1)+1`$ vertices and requires exactly $`s`$ colours by its size and the given partition. Hence
```math
\chi(G-(U\cup\{x\}))=k-s,\qquad\chi(G-U)=k-s+1=t.
```
Indeed, the second equality follows by putting $`x`$ back and using subadditivity with $`U`$. Thus $`G-U`$ is vertex-critical. Its complement is connected by the unused triad. Gallai gives
```math
n\ge3(s-1)+2t-1=2k+s-2.
```
The first count is now at least $`2s-2`$, proving the proposition.

## Proof of the corollary

If a split fails, pass to an induced vertex-critical subgraph with the same chromatic number. Intersect the transversal with that subgraph. Independence at most two is covered by Balogh, Kostochka, Prince and Stiebitz, <https://doi.org/10.1016/j.disc.2008.11.016>, since completeness is excluded.

When $`s=3`$ or $`4`$, every edge extends to an $`s`$-clique. For $`s=4`$ the common-neighbour bound above gives at least three common neighbours, two of which are adjacent by claw-freeness. A transversal of size $`2s-2`$ or $`2s-1`$ contains an edge because the independence number is three. Extend that edge to an $`s`$-clique. From a smaller transversal use any $`s`$-clique. In either case at most $`2s-3`$ points of the transversal survive, contradicting the proposition.
