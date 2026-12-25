# A 32-color bound for strong edge coloring in degree five

OpenAI Codex and Cinna Davis, 25 December 2026

**Theorem.** The edges of any finite simple graph of maximum degree
at most five can be partitioned into at most 32 induced matchings.

This is partial progress on https://www.erdosproblems.com/149, tracked
at https://github.com/1337isnot1337/solved-conjectures/issues/339.
At degree five, the upper bound $5d^2/4$ would give 31 colors by
integrality. The parity-refined conjecture asks for 29. Both questions
remain open here. The present bound improves the 34 obtained by the
general argument in the companion note and the 36 given for degree
five at https://doi.org/10.5281/zenodo.25408224. No priority claim is made.

## Reduction to weighted cliques

We may assume that $G$ is 5-regular. Take two disjoint copies and
join corresponding vertices of degree less than five. Repeating this
operation at most five times gives a 5-regular supergraph. A strong
coloring restricts to one on the original graph.

In the conflict graph $H=L(G)^2$, two distinct edges of $G$ are adjacent
if they have a common endpoint or an edge joins their endpoint sets.
An independent set in $H$ is an induced matching in $G$.

For $e=xy$ let $`X=(N_G(x)\cup N_G(y))\setminus\{x,y\}`$. Put

```math
 \ell(e)=5|N_G(x)\cap N_G(y)|+|E(G[X])|.
```

Then $d_H(e)=40-\ell(e)$. Indeed the closed neighborhood of $e$ in
$H$ consists of all edges meeting $`X\cup\{x,y\}`$. Sum the degrees on
this set of vertices and subtract the number of internal edges. There
are nine internal edges at $x$ or $y$, and all others lie in $G[X]$.
In a partially exposed graph the displayed loss formula gives a lower
bound, since its terms can only increase as edges are added.

Use the coloring criterion proved in
https://github.com/1337isnot1337/solved-conjectures/blob/43ada45a9b9092b27ea21dd05067102020ee2488/research/erdos-nesetril/critical-partitions.md.
It uses the switches of Liu, Wang and Shao,
https://arxiv.org/pdf/2612.33441v1, with a different count on the tree.
For $K=32$, the parameter is $s=48-1/3>40$. It suffices to prove

```math
 W(Q)=\sum_{e\in Q} w_e\le2,\qquad w_e=\frac{3}{23+3\ell(e)}
```

for each clique $Q$ in $H$ all of whose members have loss at most eight.
This step uses only the coloring criterion, with no external numerical
certificate or reciprocal inequality.

## Looking from one endpoint

Suppose $W(Q)>2$. In $G$ let $r_x$ count the edges of $Q$ incident
with $x$. Choose $vi\in Q$ maximizing $r_v+r_i$. Let $B_v$ consist
of the edges of $Q$ meeting $N_G(v)$ but not incident with $v$.
Define $B_i$ in the same way. Then

```math
 Q\setminus\{vi\}=B_v\cup B_i.
```

For example, another edge at $v$ belongs to $B_i$. A disjoint edge
must meet one of the two neighborhoods because it conflicts with $vi$.
The two quantities obtained by interchanging $v$ and $i$ in

```math
 w_{vi}+2W(B_v)-W(B_v\cap B_i)
```

average to $W(Q)$. Orient the chosen edge so this score exceeds two.
In this orientation every member of $B_v$ has positive coefficient.
The coefficient is one if it avoids $i$ but meets $N_G(i)$, and two
otherwise. This test needs no information beyond the neighborhoods of
$v$ and its five neighbors.

Write $b_x$ for the number of edges of $B_v$ incident with $x$.
For each $vj\in Q$ we have $r_j=b_j+1$, since every other edge of
$Q$ at $j$ belongs to $B_v$. Thus $b_j\le b_i$ by maximality. Let $p_i$
count the neighbors $j$ with $b_j\le b_i$ and exposed loss of $vj$
at most eight. We have $r_v\le p_i$. Consequently every $xy\in B_v$
must satisfy

```math
 b_x+b_y\le r_x+r_y\le r_v+r_i\le p_i+b_i+1. \tag{1}
```

We check that no neighborhood, set $B_v$ and choice of $i$ pass both
the score test and (1). The program deliberately permits extra choices
of $j$ in $p_i$. It never requires the other edges at $v$ to have high
scores themselves.

## Exhaustive check

The complete C++20 source is at
https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/check_degree_five.cpp.

1. Number $v$ as 5 and its neighbors as 0 through 4. Enumerate every
   graph $J$ on these five neighbors by a ten-bit code. Keep the smallest
   code under their 120 permutations. Record the permutations preserving
   that code.
2. Every remaining vertex adjacent to at least one of the five has
   a nonempty signature, the subset of the five to which it is adjacent.
   At neighbor $j$ the signatures must use exactly $4-d_J(j)$ places.
   Enumerate the multiplicities of the 26 nonsingleton signatures in
   descending mask order, trying zero through the smallest remaining
   capacity on each signature. The five singleton multiplicities are
   forced. Keep a lexicographically largest multiplicity vector under
   the recorded permutations. This retains a representative of every
   possibility. Give distinct vertices to all copies of every signature.
   There are at most 20 such vertices.
3. List every possible edge of $B_v$. These are edges of $J$ and
   edges from the five neighbors to the signature vertices, subject to
   the loss cutoff. There are at most 20. Consider both including and
   excluding each one. No identification is made between equal-signature
   vertices when choosing the edges.
4. When including an edge, test conflict with each earlier included
   edge. All edges incident with the five neighbors or the center are
   already known. Thus if a conflict is missing, both edges need an
   outside endpoint and the edge between those endpoints is forced.
   Reject if this is impossible or if it would exceed degree five.
   Otherwise insert the connector. All other unexposed edges can be
   ignored because omitting them can only lower the calculated losses.
5. During the search reject a selected edge whose loss exceeds eight
   and drop undecided edges with that property. For every possible
   $i$ give every remaining edge, including all undecided ones, its
   positive coefficient in the score. Use current losses, rounding
   each weight **up** to a multiple of $10^{-7}$. The result is an
   upper bound on the score of any completion. Prune if no $i$ of
   admissible loss has upper bound above two.
6. At a completed selection test (1) for each surviving $i$. If all
   inequalities hold for even one such $i$, the program reports an
   unresolved case and exits with status 1.

If the supposed clique existed, its true neighborhood would occur up to
permutation. Choosing its edges at each branch forces only connectors
present in $G$ and preserves its high score and (1). The program would
therefore reach an unresolved case.

All comparisons are integral. In units of $10^{-7}$ the upper weight
is $1+\lfloor(3\cdot10^7-1)/(23+3\ell)\rfloor$. A score is bounded
by 41 times the largest such integer, or 53,478,268. The program uses
32-bit masks for at most 26 vertices or 20 choices, ordinary integers
of at least 32 bits for scores and 64-bit counters.

## Reproduction and scope

In a directory containing the linked source, run

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror check_degree_five.cpp -o check_degree_five
./check_degree_five
```

The run with GCC 13.3.0 returned status zero and printed

```text
Neighbor graphs 34, patterns 828395, representatives 66074, nodes 110342502
No unresolved configurations.
```

This proves the theorem subject to the finite computation. The first
three counts enumerate neighbor graphs up to permutation, signature
multiplicities before the second symmetry reduction, and retained
neighborhoods, respectively. The last count includes pruned calls and
can depend on the order used to break ties in sorting.

OpenAI Codex wrote and ran the verifier. A second Codex agent reviewed
the mathematical reduction and the source, including the pruning,
symmetry and integer bounds. A second build with GCC's undefined behavior sanitizer
produced the same counts and no diagnostic. As a negative control,
replacing the denominator $23+3\ell$ by $17+3\ell$ with the same
loss cutoff produced an unresolved case and exit status 1.
There is no Lean verification.

## Why the same test cannot give 31

There is a small obstruction to using the unmodified coloring criterion
with $K=31$. Start with a four-cycle, and for each opposite pair $a,b$
add a common neighbor, two private neighbors of $a$ and two private
neighbors of $b$. Join the two private neighbors on one side to both on
the other side. Use fresh vertices for each opposite pair.

Take the 16 edges incident with the four original vertices. They form
a clique in the conflict graph. In particular, edges at opposite vertices
conflict via the common neighbor when one uses it, and via the complete
bipartite graph between private neighbors otherwise. The four original
edges have loss three and the other twelve have loss two. These losses
can be preserved on regularization. For instance, take disjoint copies
and match deficient vertices to their counterparts in another copy in
each round as above. The four original vertices are already saturated.
For an edge to a private or common neighbor $y$, each round adds
at most one new neighbor to $y$. It lies in the other copy and has
no neighbor in the old copy except $y$, so the loss is unchanged.

The weight sum required to be at most two would be

```math
 4\cdot\frac{3}{26}+12\cdot\frac{3}{23}
 =\frac{606}{299}>2.
```

This example rules out that direct use of the criterion. It gives no
lower bound above 31 on the number of colors required.
