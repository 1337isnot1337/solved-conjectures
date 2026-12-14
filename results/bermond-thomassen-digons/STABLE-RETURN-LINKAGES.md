# Bermond–Thomassen: an exact stable-return formulation of sink-boundary surplus

**Status: structural reduction only.** The unrestricted conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Let $`D`$ be a finite strongly connected simple loopless digraph with at least two vertices. For a nonempty proper set $`S`$, write $`I(S)`$ and $`O(S)`$ for its exterior in- and out-neighbors, and $`K(S)`$ for the sinks of $`D[S]`$. For every nonempty independent set $`X`$, write $`\lambda(X)`$ for the maximum number of pairwise vertex-disjoint directed paths in $`D-X`$ from $`O(X)`$ to $`I(X)`$. A path may have length zero when its vertex belongs to both endpoint sets; these represent genuine directed two-edge returns through that vertex.

Let # Bermond–Thomassen: an exact stable-return formulation of sink-boundary surplus

**Status: structural reduction only.** The unrestricted conjecture remains open. Direct written self-audit; no independent review, formalization, or priority claim.

Let $`D`$ be a finite strongly connected simple loopless digraph with at least two vertices. For a nonempty proper set $`S`$, write $`I(S)`$ and $`O(S)`$ for its exterior in- and out-neighbors, and $`K(S)`$ for the sinks of $`D[S]`$. For every nonempty independent set $`X`$, write $`\lambda(X)`$ for the maximum number of pairwise vertex-disjoint directed paths in $`D-X`$ from $`O(X)`$ to $`I(X)`$. A path may have length zero when its vertex belongs to both endpoint sets; these represent genuine directed two-edge returns through that vertex.

\mathcal I`$ be the family of nonempty independent sets. Then
```math
\min_{S:\,K(S)\ne\varnothing}\bigl(|I(S)|-|K(S)|\bigr)
=
\min_{X:\,X\ {m independent},\ X\ne\varnothing}
\bigl(\lambda(X)-|X|\bigr).
```
The first minimum is over nonempty proper sets. In particular, by the [sink-boundary reduction](SINK-BOUNDARY.md), every minimum-order counterexample at the Bermond–Thomassen degree threshold has at least $`|X|+1`$ vertex-disjoint such outside paths for every nonempty independent $`X`$. It can also never have fewer than $`|K(S)|+1`$ exterior **out**-neighbors for a nonempty proper set $`S`$.

## Proof of both inequalities

For a set $`S`$ with nonempty sink set, take $`X=K(S)`$. Then $`X`$ is independent, and every exterior successor of $`X`$ is outside $`S`$. Every path in $`D-X`$ from $`O(X)`$ to $`I(X)`$ meets $`I(S)`$: if it ever enters $`S`$, just before its first entry it is at an exterior predecessor of $`S`$; if it never enters, its last vertex sends an arc into $`X\subseteq S`$. In a disjoint family these meeting vertices are distinct. Consequently $`\lambda(X)\le |I(S)|`$ and the right-hand minimum is at most the left-hand minimum.

Conversely take any nonempty independent $`X`$. By vertex Menger in $`D-X`$, choose a separator $`Z\subseteq V(D)\setminus X`$ of size $`\lambda(X)`$ that meets every path from $`O(X)`$ to $`I(X)`$, including zero-length paths. Let $`T`$ consist of the vertices of $`D-(X\cup Z)`$ from which there is a directed path to $`X`$ with all nonfinal vertices outside $`X\cup Z`$. Set $`S=X\cup T`$. Every vertex in $`X`$ is a sink of $`D[S]`$: there are no arcs within $`X`$, and an arc from $`X`$ into $`T`$ would give an $`O(X)`$–$`I(X)`$ path avoiding $`Z`$. Also $`I(S)\subseteq Z`$, since an arc into $`X`$ or $`T`$ from outside $`S\cup Z`$ would append to a path into $`X`$, making its starting vertex a member of $`T`$. The set $`S`$ is nonempty, and is proper if $`Z`$ is nonempty. If $`Z`$ is empty, strong connectivity and independence give an exterior successor of $`X`$, which cannot be in $`T`$ and hence lies outside $`S`$. Thus $`|I(S)|-|K(S)|\le |Z|-|X|`$, proving the reverse inequality.

If $`|I(S)|>|K(S)|`$ holds for every nonempty proper $`S`$, let $`S'=V(D)\setminus O(S)`$. The set $`S'`$ is proper by strong connectivity, contains $`S`$, and retains every original sink of $`S`$ as a sink: its outgoing neighbors outside $`S`$ were all removed. As $`I(S')\subseteq O(S)`$, the strict inequality at $`S'`$ gives $`|O(S)|>|K(S)|`$. A minimum-order counterexample is strongly connected because a terminal strong component retains the original minimum out-degree.

## What the extra paths do not yet give

Each outside path extends by one genuine arc at either end to a return excursion whose endpoints belong to $`X`$, possibly the same vertex. The excursions have disjoint interiors but their endpoints may repeat. Vertex-disjoint directed cycles in the resulting directed multigraph on $`X`$ lift to disjoint cycles in $`D`$, but a count of excursions is not by itself a packing of cycles with distinct endpoints.

Indeed, the cyclic tournament on five vertices with steps one and two has the stable-return surplus at least one. Each independent set is a singleton, and at vertex zero the directed cycles $`0,1,3,0`$ and $`0,2,4,0`$ give two internally disjoint returns; translate these cycles for the other vertices. The graph cannot contain two disjoint directed cycles since it has only five vertices and no digon. This example illustrates the missing degree-dependent step; its minimum out-degree is two, below the threshold for two cycles.

The use of Menger here is standard. The multi-terminal surplus equality refines the preceding sink-boundary reduction; it is not a claim about novelty of the singleton return-path argument, which also appears in work on openly disjoint cycles through a vertex. The exact unrestricted target remains the 1981 [Bermond–Thomassen conjecture](https://doi.org/10.1002/jgt.3190050102); the [2026 asymptotic theorem](https://arxiv.org/abs/2610.11517v1) allows an additive degree error rather than proving the exact threshold.
