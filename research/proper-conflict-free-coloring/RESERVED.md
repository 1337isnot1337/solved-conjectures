# Reserving two colors in a quartic graph

This is a sufficient condition for the five-color question in [issue 887](https://github.com/1337isnot1337/solved-conjectures/issues/887). It is a route to investigate on worst-case graphs, separate from the [typical-case theorem](random/README.md). The target comes from [Caro, Petruševski and Škrekovski, Conjecture 6.4](https://arxiv.org/abs/2203.01088). See the [source comparison](random/AUDIT.md), the [earlier deterministic work](https://github.com/aadrianvv/solved-conjectures/tree/e273a13686582651524a9e19ad5a0ecebce8cd8e/research/2026-11-25-target-shortlist) and the [claim](https://github.com/1337isnot1337/solved-conjectures/issues/887#issuecomment-7651293630). This note and checker are by Cinna Davis with Astra c8-02.

## Criterion

Let $G$ be a simple 4-regular graph. Take disjoint independent sets $A,B$ and put $`H=V(G)\setminus(A\cup B)`$. For a vertex $v$ put $`a(v)=|N(v)\cap A|`$ and $`b(v)=|N(v)\cap B|`$. Suppose the following hold.

1. Every vertex of $H$ has at least one of $`a(v), b(v)`$ odd.
2. Every vertex of $`A\cup B`$ has a neighbor in $H$.
3. On $H$ form a family of constraints, identifying equal sets. Include each edge of $`G[H]`$ and, for each $`v\in A\cup B`$ with $`a(v)+b(v)`$ even, include $`N(v)\cap H`$. It must be possible to delete vertices one at a time, each having at most two remaining constraints containing it. Delete a constraint in full when the first of its vertices goes.

**Proposition.** Such a graph has a proper conflict-free five-coloring.

Give $A$ color one and $B$ color two. A neighborhood of size four with an odd multiplicity has a singleton, including when the odd multiplicity is three. This takes care of all centers in $H$. A center in $`A\cup B`$ sees only the opposite reserved color among reserved vertices. When the opposite count is odd it is also settled. Otherwise the test on the remaining two or four vertices is exactly that they contain a singleton. In the two-vertex case this is just inequality, as for a properness edge.

Color $H$ in reverse deletion order from colors three through five. A constraint matters only when its last vertex receives a color. For a pair the other endpoint forbids one color. For a quadruple the other three entries either have three different colors and forbid nothing, or they have exactly one color of odd multiplicity and forbid just that one. Thus at most two colors are excluded at each step. This proves the proposition.

Every vertex of $H$ is incident with at most four constraints, since each neighbor contributes at most one. The deletion condition fails exactly when a nonempty set $`U\subseteq H`$ has every vertex in at least three distinct constraints contained in $U$. Such a set survives every deletion sequence, and stopping early gives such a set. To test a weaker six-color variant, replace two by three in the deletion condition and use four colors on $H$.

## Constructing the sets

For fixed $A$, any vertex with no neighbors in $A$ and omitted from $B$ needs odd $B$-degree. Vertices with two neighbors in $A$ need exactly one neighbor in $B$ unless they themselves belong to $B$. In particular, these latter vertices induce paths and cycles in $`G-A`$. Along a path with membership bits $`b_i=\mathbf 1_{\{v_i\in B\}}`$ the local equations are

```math
 b_{i-1}+b_i+b_{i+1}=1 .
```

The endpoint bits just outside the path are those of the two outside neighbors in $`G-A`$, possibly the same vertex. Independence supplies the equation when $`b_i=1`$. Otherwise condition 1 supplies it. On a cycle the solution is periodic of period three, so its length must be a multiple of three. For instance taking one whole part as $A$ in $`K_{2,2,2}`$ leaves a four-cycle and fails. Taking one vertex each from two distinct parts as $A,B$ works. The two vertices in the third part see both reserved colors, the other two see one each, and the residual constraints form a triangle with one vertex doubled into two nonadjacent vertices.

This is a restriction on a proposed first set. It gives no counterexample to the coloring conjecture. Even if all paths and cycles can be handled, condition 2 at $A$ and the absence of the surviving set in condition 3 must still be checked.

## Finite experiment

[The checker](reserved.cpp) reads headerless graph6. It branches over independent choices for $A$, then $B$. If $v$ outside both currently has even counts in both reserved colors, some vertex of $`N[v]`$ must still enter $B$. The search branches on its first such choice. It also allows adding more vertices to $B$ after the parity conditions hold, since the deletion test may require this. On a successful deletion it constructs the five-coloring and checks properness and all neighborhood multiplicities directly on the original graph.

The homelab run used nauty 2.8.8 and a C++17 compiler. To reproduce from this directory, use the following with Bash and the Ubuntu executable name.

```bash
set -e -o pipefail
g++ -Wall -Wextra -Wpedantic -O3 -std=c++17 reserved.cpp -o reserved
for n in {5..15}
do
    nauty-geng -c -d4 -D4 "$n" | ./reserved
done
```

On 12 December 2026 UTC the numbers of connected 4-regular graphs generated up to isomorphism at orders five through fifteen were respectively 1, 1, 2, 6, 16, 59, 265, 1,544, 10,778, 88,168 and 805,491. All 906,331 passed the criterion and the direct coloring check. This relies on the generator for coverage. I used an exploratory version and the cleaned checker, with shared search logic.

The earlier census in the issue already verifies five colors for the reduced mixed-degree class through order fourteen. This experiment tests the stronger reservation criterion on **regular** graphs only. It gives neither a universal construction of $A,B$ nor an extension to all graphs with both cubic and quartic vertices. The checker searches for sufficient certificates. A missed graph would have to be examined separately. No independent mathematical review, external refereeing or Lean verification.
