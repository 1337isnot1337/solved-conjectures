# Six colors after excluding four-cycles from the Phal–Gemini graphs

**Scope.** [Cameron–Clow Conjecture 7.5](https://arxiv.org/pdf/2506.19100v1#page=29) asks whether, for some fixed cyclic $H$, forbidding $H$ as an induced subgraph bounds the chromatic number by a function of the maximum chromatic number induced by a path. This note rules out a way to obtain counterexamples by taking subgraphs of one family. It leaves [the conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1780) open.

**Theorem.** Every subgraph of any of the [Phal–Gemini graphs](https://github.com/shubhamphal/erdos-640/blob/cb98b4011e3d76cce6ede393d3b137763625fe15/paper/erdos_640.tex#L716-L807) that contains no four-cycle is six-colorable.

More generally, take integers $`2\le s\le t`$ and any positive integer $d$ with

```math
2^d\ge s,\qquad 2^{2^d}\ge t-1.
```

Every subgraph containing no $`K_{s,t}`$ is colorable with $s+d+3$ colors. Here containment allows extra edges. The bound is independent of the host's chromatic number, dimension, path budget and odd girth. Taking $s=t=2$ and $d=1$ gives the first assertion. As the hosts are triangle-free, complete bipartite subgraphs of them are automatically induced on their vertices.

The hosts have unbounded chromatic number while unions of any prescribed bounded number of paths induce three-colorable subgraphs. Both the coloring bound on path unions and any odd-girth lower bound survive arbitrary edge and vertex deletions. Thus it matters whether deletions can also force high **ordinary** girth without destroying high chromatic number. The theorem rules this out already at girth five.

## The part of the construction used here

Use the [construction and parameters of Phal and Gemini](https://github.com/shubhamphal/erdos-640/blob/cb98b4011e3d76cce6ede393d3b137763625fe15/paper/erdos_640.tex#L753-L807). We need only the following data. Work with the maximum norm. Each vertex has a point $p(v)$ of norm one. A stage has a positive integer budget $R$ and scale $`0\lt\delta\lt1`$. Every edge $uv$ at this stage satisfies $`\lVert p(u)+p(v)\rVert_\infty\lt\delta`$.

The base is a matching with antipodal endpoints. In a recursive step let $P$ be the number of copy levels and put

```math
\varepsilon=\frac{\delta}{10(R+1)},\qquad R'=R(2PR+1).
```

Each node of a rooted tree at depth $0$ through $P-1$ carries a disjoint copy from the previous stage, with budget $R'$ and scale $`\varepsilon`$. Its outgoing branches each specify a vertex of its copy. At depth $P$ there are new vertices called caps, forming an independent set $W$. Each cap sees a subset of the specified vertices along its branch, at most one per copy. Its edges satisfy

```math
\lVert p(u)+p(w)\rVert_\infty \lt 3\varepsilon/2
\qquad (w\in W,\ u\in N(w)).
```

There are no other edges between parts. The argument works with arbitrary subsets of these edges throughout. One may put deleted vertices back as isolated vertices.

## Marking the neighbors beyond the first few

Fix a subgraph $G$ with no $`K_{s,t}`$. For each copy $J$ at depth $a$, mark the vertices of $J$ seen by a cap that also sees at least $s$ specified vertices strictly above $J$. Use only the edges retained in $G$ for this test. Write $D_J$ for the marked set.

The branch down to $J$ has already fixed the $a$ earlier vertices. Each $s$-subset of them is common to at most $t-1$ caps. Each of those caps sees at most one vertex of $J$. Consequently

```math
|D_J|\le (t-1)\binom{a}{s}\le (t-1)P^s.
```

Every cap has at most $s$ unmarked neighbors, since all neighbors after the first $s$ in branch order are marked in their own copies. For $s=t=2$ this is the [earlier pair count](README.md#what-a-four-cycle-forbids).

We will keep every marked vertex in the first $d+2$ colors of its copy. The key point is that this restriction can be passed through all levels with a fixed total palette.

## Nested color extension

Set $k_i=2^i$ for $`0\le i\le d`$. We prove by induction on the construction that for any nested sets

```math
A_0\subseteq A_1\subseteq\cdots\subseteq A_d\subseteq V(G),
\qquad |A_i|\le R^{k_i},
```

there is a set $F$ containing $A_0$ with these properties.

1. Every simple path $`u_0,\ldots,u_\ell`$ in $G[F]$ has
   $`\lVert p(u_\ell)-(-1)^\ell p(u_0)\rVert_\infty\lt\delta`$.
2. Every proper coloring of $G[F]$ with colors from $`\{1,2\}`$ extends to a proper coloring of $G$ with colors from $`\{1,\ldots,s+d+3\}`$ in which $A_i$ uses only the first $i+2$ colors for every $i$.

The first property ensures that a proper two-coloring of the core exists. An odd cycle in $G[F]$ would give an even path between the endpoints of an edge. Their points would be within $`\delta`$ both of each other and of each other's negatives, contradicting $`2\delta\lt2`$. This is the [signed distance argument](https://github.com/shubhamphal/erdos-640/blob/cb98b4011e3d76cce6ede393d3b137763625fe15/paper/erdos_640.tex#L686-L714) of Phal and Gemini. In the base matching take $F=V(G)$.

### Passing the sets to each copy

For $`0\le i\lt d`$ prescribe in $J$ the set

```math
B_i=(A_i\cap V(J))\cup (N_G(A_{i+1}\cap W)\cap V(J)).
```

For the last set take

```math
B_d=(A_d\cap V(J))\cup(N_G(A_d\cap W)\cap V(J))\cup D_J.
```

These sets are nested. Since a cap has at most one neighbor in $J$, for $`i\lt d`$ we have

```math
|B_i|\le |A_{i+1}|\le R^{2k_i}\le (R')^{k_i}.
```

Indeed the contribution inside $J$ and the contributing caps come from disjoint parts of $A_{i+1}$. Similarly, writing $k=2^d$,

```math
|B_d|\le R^k+(t-1)P^s
\le R^k+(2PR^2)^k\le (R+2PR^2)^k=(R')^k.
```

Here $`t-1\le2^k`$, $`s\le k`$ and $R,P$ are positive integers. Apply induction in every copy to these sets, obtaining cores $F_J$. Put

```math
F=(A_0\cap W)\cup\bigcup_J F_J.
```

This contains $A_0$. Moreover every neighbor of a cap in $A_0$ belongs to the corresponding $B_0$ and hence to $F$.

### Controlling the paths in the core

A simple path in $G[F]$ through $b$ caps uses at most $b+1$ pieces inside copies and at most $2b$ cap edges. The signed distances in property 1 add as upper bounds under concatenation by the triangle inequality, since negation is an isometry. By induction in the copies and the cap-edge estimate, the signed distance is bounded above by

```math
(b+1)\varepsilon+2b\cdot3\varepsilon/2
=(4b+1)\varepsilon\le(4R+1)\varepsilon\lt\delta,
```

where $`b\le |A_0|\le R`$. Thus property 1 holds. This use of the scale is the same as in [the original core argument](https://github.com/shubhamphal/erdos-640/blob/cb98b4011e3d76cce6ede393d3b137763625fe15/paper/erdos_640.tex#L890-L921).

### Extending the coloring

Take a proper two-coloring of the core. Extend its restriction in each copy by induction. Keep the colors of caps in $A_0$. All their neighbors lie in the core.

For $`1\le i\le d`$, give every cap in $`A_i\setminus A_{i-1}`$ color $i+2$. All its neighbors lie in the corresponding $B_{i-1}$ and therefore use only the first $i+1$ colors.

Finally each cap outside $A_d$ has at most $s$ neighbors outside the marked sets. Its marked neighbors use only the first $d+2$ colors by the prescription of $B_d$. Among the remaining $s+1$ colors there is a free one. Caps are independent, so every such choice works simultaneously. The copies respect the prescribed $A_i$ by construction. This proves property 2 and completes the induction.

Taking all $A_i$ empty proves the theorem. For four-cycles the two budgets passed into a copy are $R'$ and $(R')^2$. The former absorbs the neighbors of all prescribed caps, while the latter also absorbs every mark. No palette is spent again at the next depth.

## Replacing vertices by independent sets

The obstruction survives a second way to try to remove short cycles. An $m$-fold blow-up replaces each host vertex by an independent set of at most $m$ vertices, its *fiber*, with all possible edges between fibers of adjacent vertices. We allow arbitrary subsequent deletions. In an ordinary graph lift each host edge gives a matching between its fibers.

**Corollary.** For a host of budget $R$ and $`1\le m\le R^2`$, every four-cycle-free subgraph $L$ of such a blow-up has chromatic number at most 30. The bound is six if each host edge gives a matching between its fibers, in particular for subgraphs of lifts.

**Proof.** At each stage a cap vertex $w$ of the host has edges to specified vertices in distinct copies. For a clone $x$ of $w$ and such a specified vertex $u$, put all the edges from $x$ into the fiber of $u$ in the first part if there is at most one. Put all of them in the second part if there are at least two. Do this at every stage. Put all edges of the blown-up base matchings in the first part.

In the first part, view each blown-up copy as one recursive copy and each clone of a cap as one cap. Give clones their original points. Each cap still has at most one neighbor in each copy. Above a copy there are now at most $mP$ earlier candidate vertices, because each of the fixed positions offers at most $m$ choices. The number of marks is at most

```math
\binom{mP}{2}\le P^2 R^4\le (2PR^2)^2.
```

The pair count applies directly to clones. Two distinct caps using the same pair would form a four-cycle in $L$. This bound is enough in the estimate of $B_1$ above, since $`|B_1|\le R^2+(2PR^2)^2`$. The $B_0$ estimate is unchanged. The next budget $R'$ is at least $R$, so the width hypothesis persists down the recursion. At the base, each component is a subgraph of a complete bipartite graph between antipodal fibers, and again the whole base can serve as core. Thus the six-color proof applies to the first part. This proves the assertion for lifts.

For the second part, form a subgraph $Q$ of the **original** host. Keep $wu$ in $Q$ exactly when some clone of the cap $w$ has at least two neighbors in the fiber of $u$ at this stage. In a fixed fiber of $u$ each pair has at most one common neighbor in $L$, so at most $`\binom{m}{2}`$ distinct caps are kept at $u$.

Mark in $Q$ every neighbor of a cap after its **first** neighbor in branch order. A mark in a copy must be witnessed by a cap kept at one of at most $P$ earlier specified vertices. Thus each copy has at most

```math
P\binom{m}{2}\le PR^4\le (2PR^2)^2
```

marks. Apply the same nested extension proof with $d=1$ to $Q$. It used the forbidden subgraph only to bound the marks. The displayed estimate suffices for $B_1$, and the $B_0$ argument still holds. Each cap now has at most one unmarked neighbor, so two final colors beyond the first three suffice. This gives five colors on $Q$. Pull them back to the fibers to color the second part.

The ordered pairs of the two colorings give at most $`6\cdot5=30`$ colors on $L$. No assertion about arbitrarily large fibers for a fixed budget is needed or made.

## Evidence and limits

The [negative solution of the general high-girth extraction problem](https://arxiv.org/abs/2609.40192) gives a different host construction in which every four-cycle-free subgraph is three-colorable. That existence statement alone gives no bound for these specific path-union examples. Conversely the argument here uses their graded recursion. It gives no bound for arbitrary graphs merely from the path-union property.

The [target and venue screen](https://github.com/1337isnot1337/solved-conjectures/issues/1780#issuecomment-7650853160) was supplemented by a search for four-cycle-free and complete-bipartite-free subgraphs of the Phal–Gemini, Zykov and Burling constructions. No matching nested extension theorem was found in that bounded search. The displayed proof was checked by its author against the linked construction, including the base, the budget inequalities and the endpoint cases of the path estimate. No independent review or Lean verification. No claim that six is sharp.

OpenAI Codex under the direction of Cinna Davis, 12 December 2026.
