# Prescribed arcs in spanning cycle factors

**Status:** completed scoped matching theorem and a necessary condition for a smallest Bermond–Thomassen counterexample. Direct written self-audit; no independent review, formal certification, unrestricted resolution, or priority claim.

Let $`D`$ be a finite simple loopless strongly connected digraph of order $`n \ge  2`$. For a nonempty proper vertex set $`S`$, let $`X(S)`$ be the vertices of $`S`$ with no out-neighbor in $`S`$, and let $`P(S)`$ be the vertices outside $`S`$ having an out-neighbor in $`S`$. Put
```math
\eta=\min_{S:\,X(S)\ne\varnothing}(|P(S)|-|X(S)|).
```
Write $`N(A)`$ for the union of the out-neighbors of $`A`$, without excluding $`A`$. Let $`\kappa`$ be the least size of a vertex set whose deletion leaves at least two vertices and a digraph that is not strongly connected. Use $`\kappa =n-1`$ if no such deletion exists.

## Exact margin for independent tail and head deletions

In the bipartite incidence graph, an arc corresponds to an edge from its tail copy to its head copy. Define the proper-neighborhood Hall margin
```math
h=\min_{\varnothing\ne A,\ N(A)\ne V(D)} (|N(A)|-|A|).
```
**Theorem.** $`h=\min(\eta ,\kappa )`$. If $`h\ge 0`$, deleting any $`q\le h`$ tail copies and any $`q`$ head copies leaves a perfect matching. At $`q=h+1`$ there are deletion sets that do not. When $`h\lt 0`$, the undeleted graph already has no perfect matching.

**Proof.** Fix $`A`$ in the minimum and put $`B=N(A)`$. If $`A\subseteq B`$, deletion of $`B\setminus A`$ leaves nonempty sets $`A`$ and $`V(D)\setminus B`$ with no arc from the former to the latter. Hence $`|B|-|A|\ge \kappa`$. Otherwise let $`S=V(D)\setminus B`$. Strong connectivity gives $`B\ne \varnothing`$. Each vertex of $`A\setminus B`$ is an induced sink in $`S`$, while $`P(S)\subseteq B\setminus A`$. It follows that $`|B|-|A|\ge \eta`$.

For the reverse bound, take any sink-bearing $`S`$ and set $`A=X(S)\cup (V(D)\setminus (S\cup P(S)))`$. This set is nonempty and has no arcs into $`S`$. Thus $`|N(A)|-|A|\le |P(S)|-|X(S)|`$. If a minimum strong cut $`W`$ exists, take the vertex set $`A`$ of a sink strongly connected component of $`D-W`$. Its out-neighbors lie in $`A\cup W`$, a proper set, so $`h\le |W|`$. If no such cut exists then every distinct ordered pair gives an arc: otherwise deleting all other vertices leaves a digraph that is not strong. In this case a singleton gives $`h\le n-2\lt \kappa`$. These bounds prove the identity.

After deletion of $`q`$ copies on each side, a remaining tail set with full original neighborhood still satisfies Hall because its size is at most $`n-q`$. Every other nonempty remaining tail set loses at most $`q`$ neighbors, so satisfies Hall when $`q\le h`$. For sharpness, take a minimizing $`A`$. Since $`A\ne \varnothing`$ and $`B\ne V(D)`$, one can delete $`h+1`$ tails outside $`A`$ and $`h+1`$ heads in $`B`$. This leaves $`A`$ with at most $`|A|-1`$ neighbors. If $`h\lt 0`$, use $`A`$ in the original graph. □

## Prescribed arcs and the two obstructions

Let $`W`$ be a set of actual deleted vertices, and let $`F`$ be a prescribed arc set in $`D-W`$ with pairwise distinct tails and pairwise distinct heads. Let $`R`$ consist of $`W`$ and the tails of $`F`$, and let $`T`$ consist of $`W`$ and the heads of $`F`$. Thus $`q=|R|=|T|=|W|+|F|`$. A spanning cycle factor of $`D-W`$ containing $`F`$ exists exactly when the residual copies have a perfect matching. In particular, $`q\le \min(\eta ,\kappa )`$ suffices. For $`W=V(D)`$ the empty factor is understood.

When $`h\ge 0`$ and $`q=h+1`$, each failing residual Hall set $`A`$ is disjoint from $`R`$ and satisfies $`T\subseteq B=N(A)\ne V(D)`$ and $`|B|-|A|=h`$. Indeed, otherwise the deficiency could not exceed the smallest original proper-neighborhood margin after at most $`q`$ head deletions. If $`A\subseteq B`$, then $`B\setminus A`$ is a minimum strong cut and $`h=\kappa`$. If $`A\setminus B\ne \varnothing`$, set $`S=V(D)\setminus B`$. The proof of the theorem shows that $`h=\eta`$ and both inclusions must be equalities: $`X(S)=A\setminus B`$ and $`P(S)=B\setminus A`$.

**Closing-arc rule.** If each directed path component of $`F`$ has an arc in $`D`$ from its last vertex to its first, then $`q\le \eta`$ suffices without a hypothesis on $`\kappa`$. For any candidate Hall set $`A`$ with $`A\subseteq B=N(A)`$, each head in $`T\cap A`$ is an endpoint of one of those paths. It cannot be in $`W`$ or be a tail of $`F`$, since $`A\cap R=\varnothing`$. The first vertex of its path is outside $`A`$, belongs to $`B`$ by the closing arc, and is not in $`T`$. Different paths give distinct first vertices. Consequently $`|T\cap B|\le |B\setminus A|`$: use the unused vertices of $`B\setminus A`$ to account for the heads in $`A`$. There is no deficient Hall set of this type. If $`A\setminus B\ne \varnothing`$, the earlier sink argument gives $`|B|-|A|\ge \eta`$. Full neighborhoods are again harmless. □

This includes symmetric deletion alone, but also gives room for an open path lacking its final arc in the prescribed set. It does not assert that the resulting factor uses that closing arc.

For sets of prescribed arcs satisfying the closing-arc rule, there is also an exact test in terms of the original sinks. For each sink-bearing $`S`$, put $`A_*(S)=X(S)\cup(V(D)\setminus(S\cup P(S)))`$. The prescription fails if and only if some such $`S`$ satisfies
```math
|T\setminus S|-|R\cap A_*(S)| \gt |P(S)|-|X(S)|.
```
Indeed, the inequality says that there are more remaining tails in $`A_*(S)\setminus R`$ than remaining heads outside $`S`$. No such tail has any arc into $`S`$. Conversely, a deficient Hall set $`A`$ under the closing-arc condition must have $`A\setminus B\ne\varnothing`$, with $`B=N(A)`$ proper. Take $`S=V(D)\setminus B`$. The set $`A`$ is contained in $`A_*(S)\setminus R`$: its members inside $`S`$ are sinks, and its members outside $`S`$ have no arc into $`S`$. Thus the required strict inequality follows from # Prescribed arcs in spanning cycle factors

**Status:** completed scoped matching theorem and a necessary condition for a smallest Bermond–Thomassen counterexample. Direct written self-audit; no independent review, formal certification, unrestricted resolution, or priority claim.

Let $`D`$ be a finite simple loopless strongly connected digraph of order $`n \ge  2`$. For a nonempty proper vertex set $`S`$, let $`X(S)`$ be the vertices of $`S`$ with no out-neighbor in $`S`$, and let $`P(S)`$ be the vertices outside $`S`$ having an out-neighbor in $`S`$. Put
```math
\eta=\min_{S:\,X(S)\ne\varnothing}(|P(S)|-|X(S)|).
```
Write $`N(A)`$ for the union of the out-neighbors of $`A`$, without excluding $`A`$. Let $`\kappa`$ be the least size of a vertex set whose deletion leaves at least two vertices and a digraph that is not strongly connected. Use $`\kappa =n-1`$ if no such deletion exists.

## Exact margin for independent tail and head deletions

In the bipartite incidence graph, an arc corresponds to an edge from its tail copy to its head copy. Define the proper-neighborhood Hall margin
```math
h=\min_{\varnothing\ne A,\ N(A)\ne V(D)} (|N(A)|-|A|).
```
**Theorem.** $`h=\min(\eta ,\kappa )`$. If $`h\ge 0`$, deleting any $`q\le h`$ tail copies and any $`q`$ head copies leaves a perfect matching. At $`q=h+1`$ there are deletion sets that do not. When $`h\lt 0`$, the undeleted graph already has no perfect matching.

**Proof.** Fix $`A`$ in the minimum and put $`B=N(A)`$. If $`A\subseteq B`$, deletion of $`B\setminus A`$ leaves nonempty sets $`A`$ and $`V(D)\setminus B`$ with no arc from the former to the latter. Hence $`|B|-|A|\ge \kappa`$. Otherwise let $`S=V(D)\setminus B`$. Strong connectivity gives $`B\ne \varnothing`$. Each vertex of $`A\setminus B`$ is an induced sink in $`S`$, while $`P(S)\subseteq B\setminus A`$. It follows that $`|B|-|A|\ge \eta`$.

For the reverse bound, take any sink-bearing $`S`$ and set $`A=X(S)\cup (V(D)\setminus (S\cup P(S)))`$. This set is nonempty and has no arcs into $`S`$. Thus $`|N(A)|-|A|\le |P(S)|-|X(S)|`$. If a minimum strong cut $`W`$ exists, take the vertex set $`A`$ of a sink strongly connected component of $`D-W`$. Its out-neighbors lie in $`A\cup W`$, a proper set, so $`h\le |W|`$. If no such cut exists then every distinct ordered pair gives an arc: otherwise deleting all other vertices leaves a digraph that is not strong. In this case a singleton gives $`h\le n-2\lt \kappa`$. These bounds prove the identity.

After deletion of $`q`$ copies on each side, a remaining tail set with full original neighborhood still satisfies Hall because its size is at most $`n-q`$. Every other nonempty remaining tail set loses at most $`q`$ neighbors, so satisfies Hall when $`q\le h`$. For sharpness, take a minimizing $`A`$. Since $`A\ne \varnothing`$ and $`B\ne V(D)`$, one can delete $`h+1`$ tails outside $`A`$ and $`h+1`$ heads in $`B`$. This leaves $`A`$ with at most $`|A|-1`$ neighbors. If $`h\lt 0`$, use $`A`$ in the original graph. □

## Prescribed arcs and the two obstructions

Let $`W`$ be a set of actual deleted vertices, and let $`F`$ be a prescribed arc set in $`D-W`$ with pairwise distinct tails and pairwise distinct heads. Let $`R`$ consist of $`W`$ and the tails of $`F`$, and let $`T`$ consist of $`W`$ and the heads of $`F`$. Thus $`q=|R|=|T|=|W|+|F|`$. A spanning cycle factor of $`D-W`$ containing $`F`$ exists exactly when the residual copies have a perfect matching. In particular, $`q\le \min(\eta ,\kappa )`$ suffices. For $`W=V(D)`$ the empty factor is understood.

When $`h\ge 0`$ and $`q=h+1`$, each failing residual Hall set $`A`$ is disjoint from $`R`$ and satisfies $`T\subseteq B=N(A)\ne V(D)`$ and $`|B|-|A|=h`$. Indeed, otherwise the deficiency could not exceed the smallest original proper-neighborhood margin after at most $`q`$ head deletions. If $`A\subseteq B`$, then $`B\setminus A`$ is a minimum strong cut and $`h=\kappa`$. If $`A\setminus B\ne \varnothing`$, set $`S=V(D)\setminus B`$. The proof of the theorem shows that $`h=\eta`$ and both inclusions must be equalities: $`X(S)=A\setminus B`$ and $`P(S)=B\setminus A`$.

**Closing-arc rule.** If each directed path component of $`F`$ has an arc in $`D`$ from its last vertex to its first, then $`q\le \eta`$ suffices without a hypothesis on $`\kappa`$. For any candidate Hall set $`A`$ with $`A\subseteq B=N(A)`$, each head in $`T\cap A`$ is an endpoint of one of those paths. It cannot be in $`W`$ or be a tail of $`F`$, since $`A\cap R=\varnothing`$. The first vertex of its path is outside $`A`$, belongs to $`B`$ by the closing arc, and is not in $`T`$. Different paths give distinct first vertices. Consequently $`|T\cap B|\le |B\setminus A|`$: use the unused vertices of $`B\setminus A`$ to account for the heads in $`A`$. There is no deficient Hall set of this type. If $`A\setminus B\ne \varnothing`$, the earlier sink argument gives $`|B|-|A|\ge \eta`$. Full neighborhoods are again harmless. □

This includes symmetric deletion alone, but also gives room for an open path lacking its final arc in the prescribed set. It does not assert that the resulting factor uses that closing arc.

For sets of prescribed arcs satisfying the closing-arc rule, there is also an exact test in terms of the original sinks. For each sink-bearing $`S`$, put $`A_*(S)=X(S)\cup(V(D)\setminus(S\cup P(S)))`$. The prescription fails if and only if some such $`S`$ satisfies
```math
|T\setminus S|-|R\cap A_*(S)| \gt |P(S)|-|X(S)|.
```
Indeed, the inequality says that there are more remaining tails in $`A_*(S)\setminus R`$ than remaining heads outside $`S`$. No such tail has any arc into $`S`$. Conversely, a deficient Hall set $`A`$ under the closing-arc condition must have $`A\setminus B\ne\varnothing`$, with $`B=N(A)`$ proper. Take $`S=V(D)\setminus B`$. The set $`A`$ is contained in $`A_*(S)\setminus R`$: its members inside $`S`$ are sinks, and its members outside $`S`$ have no arc into $`S`$. Thus the required strict inequality follows from |A|\gt |B\setminus T|`$.

## Both obstructions are needed

- Join two bidirected cliques of order $`m+1`$, $`m\ge 3`$, at their sole shared vertex $`g`$. Then $`\kappa =1`$ and $`\eta =m-1`$. To check the latter, a sink-containing set with $`g`$ in it must be the singleton $`g`$; otherwise each side contributing a sink contributes exactly one selected vertex, all $`m-1`$ other vertices of that side to $`P(S)`$, and $`g`$ to $`P(S)`$. The singleton away from $`g`$ attains the stated minimum. Prescribing $`a\to g\to b`$ from one side to the other cannot extend: there is no path from $`b`$ back to $`a`$ avoiding $`g`$.
- Start with a balanced complete bidirected bipartite digraph with parts of size $`m\ge 3`$. Add precisely one directed arc within each part. Then $`\kappa =m`$: keeping vertices in both parts ensures strong connectivity, whereas deleting either part leaves a digraph that is not strong. The whole digraph has a digon factor. After deleting any vertex, use the added arc in the larger part in a directed triangle with one vertex from the smaller part, and pair the remaining equal parts into digons. Deleting two vertices of the same part destroys every factor: counting transitions between the parts in any spanning factor requires two more internal arcs in the larger part than in the smaller one, and the larger part has only one. The exact symmetric-deletion theorem in the [symmetric-deletion checkpoint](CYCLE-FACTOR-ROBUSTNESS.md) gives $`\eta =1`$.

## Bermond–Thomassen application and limits

The [smallest-counterexample sink-expansion theorem](SINK-BOUNDARY.md) gives $`\eta \ge 1`$. A smallest counterexample is strong because a sink strongly connected component inherits the minimum outdegree. It follows that **every arc belongs to some spanning cycle factor**. If it is also 2-strong and two permissible prescribed arcs cannot extend, the obstruction must be a tight sink cut with surplus 1, not simply a strong cut. This does not guarantee that a factor has $`k`$ cycles. In particular, prescribing a path may force its arcs into the same cycle.

## Attribution and audit

- Hall's criterion and the theory of bipartite matching extension are classical; see [Plummer (1980)](https://doi.org/10.1016/0012-365X(80)90037-0). [Zhang and Lou](https://arxiv.org/abs/1011.4359) connect matching extension with connectivity of the digraph obtained by contracting a fixed perfect matching. The identity here separates connectivity of the **original** digraph from its induced-sink surplus. No claim is made that the classical matching equivalence or this formulation is new.
- Spanning-factor background: [Bang-Jensen and Gutin, *Digraphs*, Proposition 3.11.6](https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/0/72768/files/2020/02/DIGRAPHS-2.pdf). Also see the original [Bermond and Thomassen survey](https://doi.org/10.1002/jgt.3190050102) and [Bang-Jensen, Wang and Wang (2026)](https://arxiv.org/abs/2610.11517v1) for the asymptotic result, not the exact conjecture. A focused source search on incidence cuts, matching extension and cycle-factor switchings is not a priority determination.
- Direct audit: checked proper versus full neighborhoods, the convention for the complete bidirected digraph, the two possible relationships between $`A`$ and $`N(A)`$, and the sharp deletion witness. For prescribed arcs the copies of deleted vertices are removed on both sides, while prescribed tails and heads need not coincide. The closing-arc injection uses vertices outside all prescribed or deleted head copies. Checked the two examples by explicit cut or factor arguments. No independent review or Lean proof.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/920c211b3aee98c8a8e101a44ce9df179e401715/research/bermond-thomassen-factor-pinning.md), blob `3699738a0fc033d955651038f3b0cb93ad214848`.
