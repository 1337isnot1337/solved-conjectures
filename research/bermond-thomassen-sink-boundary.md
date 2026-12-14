# Bermond–Thomassen: a strict sink-boundary condition for minimum counterexamples

**Status: structural reduction for hypothetical counterexamples.** Not a solution of the unrestricted conjecture. Direct written self-audit only; no independent review, formalization, or priority claim.

Let $`D`$ be a finite simple loopless digraph of minimum out-degree at least $`d\ge k\ge1`$. For a nonempty proper vertex set $`S`$, let $`I(S)`$ be its exterior in-neighborhood (all vertices outside $`S`$ with an arc into $`S`$), and let $`K(S)`$ be the set of sinks of the induced digraph $`D[S]`$. Its sinks have no outgoing arcs inside $`S`$; they need not be sinks of $`D`$.

**Claim.** Every minimum-order counterexample to the degree-$`d`$, $`k`$-cycle assertion satisfies
```math
|I(S)|\gt |K(S)|\qquad\text{for every nonempty proper }S.
```
More generally, if any nonempty proper $`S`$ violates this strict inequality, it contains a nonempty set $`T`$ that can be removed by [private-gate suppression](bermond-thomassen-private-gate-suppression.md), with distinct private paths from every vertex of $`I(T)`$ to sinks of $`D[T]`$. In fact, the nonnegative excess $`|K(S)|-|I(S)|`$ need not decrease in finding $`T`$.

## Shrinking a deficient linkage

Start with such an $`S`$. In an auxiliary directed graph on $`S\cup I(S)`$ keep the internal arcs of $`S`$ and the arcs from $`I(S)`$ to $`S`$, and omit all others. Thus an $`I(S)`$–$`K(S)`$ path starts on the exterior boundary and then stays inside $`S`$. Try to find $`|I(S)|`$ pairwise vertex-disjoint paths from $`I(S)`$ to $`K(S)`$. If possible, every start is used and all terminal sinks are distinct. Each terminal has at least $`d`$ successors outside $`S`$, so the private-gate lemma removes $`S`$ and preserves minimum degree and lifting of disjoint cycles, up to its checked loop conversion. If the exterior boundary is empty the condition is vacuous and simply deleting $`S`$ preserves the degree bound.

Otherwise the vertex form of Menger, allowing the separator to meet the start and terminal sets, yields a vertex set $`Q`$ of size strictly less than $`|I(S)|`$ meeting every such path. Let $`T`$ consist of the vertices of $`S\setminus Q`$ not reachable from $`I(S)\setminus Q`$ in the auxiliary graph after deleting $`Q`$. Let $`h=|K(S)\cap Q|`$. Every sink of $`S`$ not in $`Q`$ belongs to $`T`$ and is still a sink there; hence
```math
|K(T)|\ge |K(S)|-h.
```
No exterior predecessor of $`T`$ can avoid $`Q`$. Any such vertex outside $`S`$ is in $`I(S)`$, so if it avoids $`Q`$ it makes its out-neighbor in $`T`$ reachable. Any such vertex inside $`S`$ avoiding $`Q`$ is reachable by definition unless it belongs to $`T`$, which is excluded. Finally, none of the $`h`$ original sinks in $`Q`$ sends an arc into $`T\subseteq S`$. Therefore
```math
|I(T)|\le |Q|-h\lt |I(S)|-h.
```
These two inequalities increase the sink-minus-boundary excess by at least one. The new set is nonempty because $`|Q|\lt |I(S)|\le |K(S)|`$, leaving an original sink. It is a proper subset of $`S`$: if $`Q`$ meets $`S`$ this is immediate; otherwise some exterior start remains and has an arc into $`S`$ by the definition of the boundary. Iterating terminates at a nonempty removable set and proves the claim. The proof gives a polynomial search for a removable subset when the initial violating set is supplied: one unit-vertex-capacity flow per shrinking step. It does not supply an algorithm for finding a violating set in arbitrary input.

## Why this is stronger than checking independent sets

Take disjoint bidirected cliques $`C,W`$ of order three, independent vertices $`x,y`$, and a chosen vertex $`w_0\in W`$. Add every arc from $`C`$ to $`\{x,y\}`$, from $`\{x,y\}`$ to $`W`$, and from $`w_0`$ to $`C`$, with no other arcs. The graph is strongly connected. Every singleton has at least two predecessors; every larger independent set is either $`\{x,y\}`$, with its three predecessors in $`C`$, or a pair comprising a vertex of $`C`$ and a vertex of $`W\setminus\{w_0\}`$, with at least the two other vertices of each clique as predecessors. Thus the earlier independent-set inequalities all hold. But $`S=C\cup\{x,y\}`$ has two sinks and only the one exterior predecessor $`w_0`$, so the broader criterion applies. This example distinguishes necessary tests; it is not a hypothetical counterexample to the conjecture.

## Attribution and scope

The [previous private-gate theorem](bermond-thomassen-private-gate-suppression.md) credits Thomassen and Alon's one-arc contraction and the loop conversion restated in [Bang-Jensen, Wang and Wang, Lemmas 4.1–4.2](https://arxiv.org/html/2610.11517v1#S4). Menger's theorem is standard. The new shrinking step discounts separator vertices that were already sinks, since those cannot contribute to the new exterior boundary. A bounded source search did not establish priority for the exact criterion. It does not show that every possible counterexample has a violating set.
