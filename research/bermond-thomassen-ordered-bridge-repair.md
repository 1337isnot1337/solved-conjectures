# Bermond–Thomassen: ordered completion and exact two-request repair

**Status: structural partial only.** The unrestricted conjecture remains open. Direct written self-audit; no independent review, Lean formalization, or priority claim.

Let $`D`$ be an oriented graph. Set aside a vertex reservoir $`Z`$ and complete the core to a tournament by orienting all missing pairs consistently with a chosen total order. Suppose we have obtained $`t`$ disjoint directed triangles in this tournament. A repair of a triangle replaces each of its artificial arcs $`u\to v`$ by a genuine path $`u\to z\to v`$ through its own vertex of $`Z`$, retaining the triangle's original vertices. The ordered completion implies that a directed triangle cannot have three artificial arcs; it can have zero, one or two. Two artificial arcs in a directed triangle form a directed two-edge path and ask for different reserve vertices.

## Exact optimization for a supplied packing

The maximum number of triangles that can be retained by these repairs is computable by a single weighted undirected matching. For each altered triangle create two request vertices. If the triangle has two artificial arcs, one request represents each. If it has just one artificial arc, the second request is a dummy equipped with a private dummy witness. Add an edge between the two requests of each triangle. For a real request, add edges to all its legal vertices of $`Z`$; for a dummy request, add only the edge to its private witness besides the internal request edge. Different real requests may be adjacent to the same reserve vertex. There are no other edges.

First maximize the number of request vertices covered by the matching, then among those matchings maximize the number of edges from requests to witnesses. This is a maximum-weight matching objective: weight coverage of each request by an integer greater than the total number of requests, and add one per edge from a request to a witness. All requests can be covered by the internal edges, so every optimum covers them all. A triangle is skipped if its two requests are joined to each other, and otherwise both are matched to distinct witnesses. Dummy witnesses do not enter the digraph. Conversely any set of repaired triangles yields a matching that covers every request, using internal edges for skipped triangles. Consequently the number of repaired triangles is exactly half the number of witness edges in the optimum; all unaltered triangles are added. The result is exact **for the given triangle packing and allowed two-edge repairs**, not for a general cycle-packing optimization.

## A finite guarantee with weak pairs and two-request patterns

Write $`\mu`$ for the matching number of the missing-pair graph on core vertices. For an integer $`L\ge0`$, call an artificial arc weak if it has fewer than $`L`$ legal witnesses. Let $`w`$ be the matching number of the undirected graph of weak pairs. Let $`q`$ be the maximum number of vertex-disjoint undirected two-edge paths in the missing-pair graph; these need not be induced. Set $`c=\max(\lfloor L/2\rfloor,L-q)`$. Then $`D`$ has at least
```math
t-\max\{w,\mu-c\}
```
disjoint directed cycles, of length three, four, or five.

Indeed, let $`b`$ be the number of altered triangles and $`a`$ the number containing a weak pair. Choosing one missing pair per altered triangle and one weak pair per weak triangle gives $`b\le\mu`$ and $`a\le w`$. At most $`q`$ triangles ask for two repairs, by disjointness and the existence of a two-edge path of missing pairs in each. Among the $`b-a`$ triangles with no weak request, select up to $`c`$. Any such selection uses at most $`L`$ requests: a selection of size at most $`\lfloor L/2\rfloor`$ has at most twice as many requests, while a selection of size at most $`L-q`$ has at most its size plus $`q`$. Thus distinct witnesses can be assigned greedily. The total loss is at most
```math
b-\min(b-a,c)=\max(a,b-c)\le\max(w,\mu-c).
```
The estimate uses only parameters of missing or weak pairs; no upper bound on their total count is needed. If all artificial arcs can be oriented from one bipartition side to the other, none of the triangles has two requests, and the same counting proof can take the earlier full-# Bermond–Thomassen: ordered completion and exact two-request repair

**Status: structural partial only.** The unrestricted conjecture remains open. Direct written self-audit; no independent review, Lean formalization, or priority claim.

Let $`D`$ be an oriented graph. Set aside a vertex reservoir $`Z`$ and complete the core to a tournament by orienting all missing pairs consistently with a chosen total order. Suppose we have obtained $`t`$ disjoint directed triangles in this tournament. A repair of a triangle replaces each of its artificial arcs $`u\to v`$ by a genuine path $`u\to z\to v`$ through its own vertex of $`Z`$, retaining the triangle's original vertices. The ordered completion implies that a directed triangle cannot have three artificial arcs; it can have zero, one or two. Two artificial arcs in a directed triangle form a directed two-edge path and ask for different reserve vertices.

## Exact optimization for a supplied packing

The maximum number of triangles that can be retained by these repairs is computable by a single weighted undirected matching. For each altered triangle create two request vertices. If the triangle has two artificial arcs, one request represents each. If it has just one artificial arc, the second request is a dummy equipped with a private dummy witness. Add an edge between the two requests of each triangle. For a real request, add edges to all its legal vertices of $`Z`$; for a dummy request, add only the edge to its private witness besides the internal request edge. Different real requests may be adjacent to the same reserve vertex. There are no other edges.

First maximize the number of request vertices covered by the matching, then among those matchings maximize the number of edges from requests to witnesses. This is a maximum-weight matching objective: weight coverage of each request by an integer greater than the total number of requests, and add one per edge from a request to a witness. All requests can be covered by the internal edges, so every optimum covers them all. A triangle is skipped if its two requests are joined to each other, and otherwise both are matched to distinct witnesses. Dummy witnesses do not enter the digraph. Conversely any set of repaired triangles yields a matching that covers every request, using internal edges for skipped triangles. Consequently the number of repaired triangles is exactly half the number of witness edges in the optimum; all unaltered triangles are added. The result is exact **for the given triangle packing and allowed two-edge repairs**, not for a general cycle-packing optimization.

## A finite guarantee with weak pairs and two-request patterns

Write $`\mu`$ for the matching number of the missing-pair graph on core vertices. For an integer $`L\ge0`$, call an artificial arc weak if it has fewer than $`L`$ legal witnesses. Let $`w`$ be the matching number of the undirected graph of weak pairs. Let $`q`$ be the maximum number of vertex-disjoint undirected two-edge paths in the missing-pair graph; these need not be induced. Set $`c=\max(\lfloor L/2\rfloor,L-q)`$. Then $`D`$ has at least
```math
t-\max\{w,\mu-c\}
```
disjoint directed cycles, of length three, four, or five.

Indeed, let $`b`$ be the number of altered triangles and $`a`$ the number containing a weak pair. Choosing one missing pair per altered triangle and one weak pair per weak triangle gives $`b\le\mu`$ and $`a\le w`$. At most $`q`$ triangles ask for two repairs, by disjointness and the existence of a two-edge path of missing pairs in each. Among the $`b-a`$ triangles with no weak request, select up to $`c`$. Any such selection uses at most $`L`$ requests: a selection of size at most $`\lfloor L/2\rfloor`$ has at most twice as many requests, while a selection of size at most $`L-q`$ has at most its size plus $`q`$. Thus distinct witnesses can be assigned greedily. The total loss is at most
```math
b-\min(b-a,c)=\max(a,b-c)\le\max(w,\mu-c).
```
The estimate uses only parameters of missing or weak pairs; no upper bound on their total count is needed. If all artificial arcs can be oriented from one bipartition side to the other, none of the triangles has two requests, L`$ capacity, since the actual number of two-request triangles is zero regardless of # Bermond–Thomassen: ordered completion and exact two-request repair

**Status: structural partial only.** The unrestricted conjecture remains open. Direct written self-audit; no independent review, Lean formalization, or priority claim.

Let $`D`$ be an oriented graph. Set aside a vertex reservoir $`Z`$ and complete the core to a tournament by orienting all missing pairs consistently with a chosen total order. Suppose we have obtained $`t`$ disjoint directed triangles in this tournament. A repair of a triangle replaces each of its artificial arcs $`u\to v`$ by a genuine path $`u\to z\to v`$ through its own vertex of $`Z`$, retaining the triangle's original vertices. The ordered completion implies that a directed triangle cannot have three artificial arcs; it can have zero, one or two. Two artificial arcs in a directed triangle form a directed two-edge path and ask for different reserve vertices.

## Exact optimization for a supplied packing

The maximum number of triangles that can be retained by these repairs is computable by a single weighted undirected matching. For each altered triangle create two request vertices. If the triangle has two artificial arcs, one request represents each. If it has just one artificial arc, the second request is a dummy equipped with a private dummy witness. Add an edge between the two requests of each triangle. For a real request, add edges to all its legal vertices of $`Z`$; for a dummy request, add only the edge to its private witness besides the internal request edge. Different real requests may be adjacent to the same reserve vertex. There are no other edges.

First maximize the number of request vertices covered by the matching, then among those matchings maximize the number of edges from requests to witnesses. This is a maximum-weight matching objective: weight coverage of each request by an integer greater than the total number of requests, and add one per edge from a request to a witness. All requests can be covered by the internal edges, so every optimum covers them all. A triangle is skipped if its two requests are joined to each other, and otherwise both are matched to distinct witnesses. Dummy witnesses do not enter the digraph. Conversely any set of repaired triangles yields a matching that covers every request, using internal edges for skipped triangles. Consequently the number of repaired triangles is exactly half the number of witness edges in the optimum; all unaltered triangles are added. The result is exact **for the given triangle packing and allowed two-edge repairs**, not for a general cycle-packing optimization.

## A finite guarantee with weak pairs and two-request patterns

Write $`\mu`$ for the matching number of the missing-pair graph on core vertices. For an integer $`L\ge0`$, call an artificial arc weak if it has fewer than $`L`$ legal witnesses. Let $`w`$ be the matching number of the undirected graph of weak pairs. Let $`q`$ be the maximum number of vertex-disjoint undirected two-edge paths in the missing-pair graph; these need not be induced. Set $`c=\max(\lfloor L/2\rfloor,L-q)`$. Then $`D`$ has at least
```math
t-\max\{w,\mu-c\}
```
disjoint directed cycles, of length three, four, or five.

Indeed, let $`b`$ be the number of altered triangles and $`a`$ the number containing a weak pair. Choosing one missing pair per altered triangle and one weak pair per weak triangle gives $`b\le\mu`$ and $`a\le w`$. At most $`q`$ triangles ask for two repairs, by disjointness and the existence of a two-edge path of missing pairs in each. Among the $`b-a`$ triangles with no weak request, select up to $`c`$. Any such selection uses at most $`L`$ requests: a selection of size at most $`\lfloor L/2\rfloor`$ has at most twice as many requests, while a selection of size at most $`L-q`$ has at most its size plus $`q`$. Thus distinct witnesses can be assigned greedily. The total loss is at most
```math
b-\min(b-a,c)=\max(a,b-c)\le\max(w,\mu-c).
```
The estimate uses only parameters of missing or weak pairs; no upper bound on their total count is needed. If all artificial arcs can be oriented from one bipartition side to the other, none of the triangles has two requests, q`$. More generally the exact matching formulation can outperform the bound; it may repair triangles with a weak request when witness sets rarely overlap.

## Scope and prior work

The [one-request reservoir result](bermond-thomassen-bridge-reservoir.md) keeps one request per triangle by bipartiteness. Ordered completion removes that restriction at the cost of possible two-request triangles. Weighted graph matching is standard; the reduction pairs the two requests so covering one by a witness can never leave the other partially repaired. [The tournament triangle-packing input](https://www.lirmm.fr/~bessy/publis/bt.pdf) can be used to produce the initial packing, but neither a small weak matching nor a large bridge supply follows for arbitrary graphs. A bounded search did not establish priority for this exact repair encoding and loss bound.
