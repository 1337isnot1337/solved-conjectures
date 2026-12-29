# The half-order bound at cutwidth six and a two-terminal gluing theorem

[Mikita Aharodni](https://github.com/qqhgdkktu) with OpenAI Codex, 29 December 2026

Write $`c(G)`$ for the largest number of vertices inducing a 2-regular subgraph of a finite simple graph $`G`$. Such a set is a *packing*, possibly empty. Its surplus is twice its size minus the order of the graph.

**Theorem 1.** Every finite simple cubic graph of cutwidth at most six satisfies

```math
c(G)\ge |V(G)|/2.
```

Equality is possible by the [twelve-vertex example](CUTWIDTH.md). The earlier result gives a strict bound through width five. To pass to width six, we normalize the ordering at every maximum cut. Each excursion to six then becomes a single operation on a boundary of size five. The proof uses a finite, computer-checked induction with no bound on graph order.

The same calculation gives a [criterion for equality in cyclic assemblies](#two-terminal-rings) and a [substitution rule for rooted pieces](#rooted-pieces-and-bridges). Neither construction needs a width bound on the assembled graph. These are partial results on [Henning, Joos, Löwenstein and Sasse, Conjecture 1](https://arxiv.org/pdf/1406.0606#page=15), tracked in [#933](https://github.com/1337isnot1337/solved-conjectures/issues/933). The unrestricted conjecture remains open here.

## The peak reduction

We also allow a connected *fragment* with one or two distinct vertices of degree two, called terminals, and all other vertices of degree three. Place one free stub at each terminal. For a vertex order, count at each prefix the edges to later vertices **plus all free stubs at vertices of the prefix**. Require every such count to be at most six. For a cubic graph this is exactly the usual cutwidth condition. For fragments it includes the cost of the specified terminals.

Fix a connected graph or fragment with such an order. Among allowed orders choose one minimizing the sum of the cut counts. Inserting a vertex with $`h`$ earlier neighbors changes the count by $`3-2h`$, because free stubs always point forward.

Suppose the count is six between consecutive vertices $`u,v`$. Let $`a,b`$ be the numbers of their neighbors strictly before the pair, and let $`e`$ indicate adjacency of the pair. Both neighboring cuts are smaller, since changes are odd. Hence $`a\le1`$ and $`b+e\ge2`$. Swapping the pair changes only the middle count, by $`2(a-b)`$. Thus $`b\le a`$ by minimality. Simplicity now gives

```math
a=b=e=1.
```

The two neighboring counts are both five. Every six-cut is internal, and the resulting pairs are disjoint. We can therefore use just two kinds of steps.

* Insert one vertex incident to a subset of at most three distinct old boundary vertices, ending at a cut of size at most five. The empty subset is allowed.
* At size five, insert two adjacent vertices, each with one old neighbor and one remaining stub. Their old neighbors may coincide exactly when that old vertex has at least two stubs available. Interchanging the two new vertices gives the same fragment up to relabeling, so one unordered pair of old neighbors suffices. The two new vertices retain separate labels and can be selected independently. The next step can use either one.

Every proper nonempty prefix has a nonempty boundary by connectedness. We impose no connectivity requirement on the prefix itself. For a disconnected cubic graph, restrict the given order to each component, then add the packing sizes.

## Boundary profiles

Use the grouped boundary states from [the width-five proof](CUTWIDTH.md). A boundary vertex has $`p`$ open stubs and $`3-p`$ neighbors already present. A partial packing is a subset of the prefix. Selected vertices without stubs must have exactly two selected neighbors. For a selected boundary vertex, its *debt* is two minus its current number of selected neighbors. It must lie between zero and $`p`$. Unselected vertices have no debt. The labels are as follows.

| Stubs | Label 0 | Label 1 | Label 2 |
|---|---|---|---|
| 1 | unselected | unselected or selected with debt 0 | selected with debt 1 |
| 2 | unselected | selected with debt 1 | selected with debt 2 |
| 3 | unselected | impossible | selected with debt 2 |

The sum of debts is even, since it is twice the number selected minus twice the number of edges they induce. For the sorted list $`p`$ of stub counts, let $`V[y]`$ be the maximum surplus in the prefix compatible with a label word $`y`$ of even total debt, or $`-\infty`$ if infeasible. A selected vertex pays off one unit of debt for **each** new selected neighbor. This forces the induced condition, including along the edge inside a peak.

For each allowed step, the function `add_rule` in [the checker](check_cutwidth_six.cpp) enumerates all old words and both membership choices at each new vertex. It counts every edge with two selected ends, subtracts the counts from the old debts and from two at each new selected vertex, and rejects any resulting debt outside the available range. The only ambiguous input is label 1 at an old vertex with one stub. If the new neighbor is selected, the satisfied selected case would have degree three, and the unselected case is already represented by label 0. Thus we reject label 1 in that situation. If the new neighbor is unselected, both interpretations are allowed. Every new or changed unselected vertex left with one stub produces both labels 0 and 1. Untouched labels persist.

These rules lose no feasible extension. The only discarded interpretation of an ambiguous label is either impossible or available at another input label with at least the score of that interpretation. Conversely, every accepted term can use a maximizing partial packing for its input word. A step inserting $`k`$ vertices, of which $`s`$ are selected, shifts the score by $`2s-k`$. Taking the maximum over the terms for each output word gives the exact next profile. In particular each step is monotone in all input scores.

## The finite induction

Profiles with the same shape can be compared after any permutation of vertices with equal stub counts. Say $`A`$ lies below $`B`$ if, after such a relabeling, $`A[y]\le B[y]`$ for every word. Relabeling also transports the next neighbor choices. In a peak, reversing their order merely exchanges the new vertices, including their membership choices.

The checker generates a family $`\mathcal F(p)`$ for each shape, keeping lower profiles. It starts with surplus zero at the empty prefix and treats later empty boundaries as outputs only. A candidate is discarded when a stored profile lies below it. Otherwise it replaces every stored profile above it and is queued if its shape is nonempty. The search ends when the queue is empty.

A **second pass** verifies both obligations using the final families alone.

1. The first step from the empty prefix has some member of its output family below it.
2. For every member $`A`$ of every nonempty shape and every allowed step $`T`$ from that shape, some member of the output family lies below $`T(A)`$.

For clarity, suppose $`A`$ lies below the true current profile. Apply the transported step to $`A`$. Monotonicity puts that result below the true next profile, and obligation 2 puts a stored profile below the result. This proves the invariant for all orders by induction. It does not depend on a general termination theorem for the search.

The unique final profile of empty shape is $`(0)`$. At closure the actual score is $`2c(G)-|V(G)|`$, proving Theorem 1. For a fragment, the same invariant holds with its free stubs still open at the end.

For example, the Petersen graph falls outside both the width-five and [short-factor](SHORT-FACTORS.md) classes. Label the outer pentagon $`a_0,\ldots,a_4`$ and the inner pentagon $`b_0,b_2,b_4,b_1,b_3`$ in cyclic order, with spokes $`a_i b_i`$. Listing the two pentagons in the orders just given yields cuts $`3,4,5,6,5,6,5,4,3,0`$. There is no triangle or square, since a cycle using two spokes needs at least three other edges, and a cycle using four spokes needs at least four other edges. Thus every set of four vertices induces a forest and has at least six edges leaving it.

## Two-terminal rings

**Theorem 2.** Take $`k\ge2`$ disjoint connected two-terminal fragments admitting orders as specified above. Designate the terminals of each as left and right in either order. Join the right terminal of each fragment to the left terminal of the next, cyclically. The resulting cubic graph satisfies the half-order bound. Equality holds if and only if every fragment has all five of its terminal profile entries equal to zero.

Here the entries in order are $`00,01,10,11,22`$. For instance, $`01`$ requires the left terminal to be absent and allows either choice at the right terminal, with no debt. In $`22`$ both terminals need their joining edges. Each actual profile is bounded below, up to left-right exchange, by one of the following eight rows from the shape `11` output. The last two columns give $`I=V[01]+V[10]`$ and $`J=V[00]+V[11]`$ for that row.

| Row | 00 | 01 | 10 | 11 | 22 | I | J |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | −4 | 2 | 2 | 2 | 2 | 4 | −2 |
| B | 0 | 0 | 0 | 4 | −2 | 0 | 4 |
| C | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| D | −2 | −2 | −2 | 2 | 2 | −4 | 0 |
| E | −2 | 2 | 2 | 2 | 0 | 4 | 0 |
| F | 0 | 0 | 2 | 2 | $`-\infty`$ | 2 | 2 |
| G | −2 | 6 | 0 | 8 | $`-\infty`$ | 6 | 6 |
| H | −4 | 2 | 0 | 2 | 4 | 2 | −2 |

Any packing crosses the two-edge cut around each fragment evenly. Therefore either every joining edge is used or none is. Using all edges gives the sum of the $`22`$ entries whenever these are finite. For the other case, assign a bit $`x_i`$ to the edge from fragment $`i`$ to its successor. Permit the right terminal of fragment $`i`$ to be selected when $`x_i=1`$ and the left terminal of its successor when $`x_i=0`$, always forbidding the opposite endpoint. This realizes the sum of the entries

```math
V_i[1-x_{i-1},x_i].
```

Every packing using no joining edge is covered by some such assignment. At each edge at least one endpoint must be absent, since otherwise the induced graph would use that edge.

At each fragment choose the rule $`x_i=x_{i-1}`$ or $`x_i=1-x_{i-1}`$. Call the latter a flip. An even number of flips gives two consistent assignments, one for each initial bit. The sum of their surpluses is bounded below by the sum of $`I`$ at unchanged bits and $`J`$ at flips. A positive sum gives a strict improvement in at least one assignment. We check the possibilities using any lower row for each fragment.

* If none of B, F, G occurs, use every joining edge. This gives a positive surplus unless all rows are C or E. If E occurs among C and E rows, keep all bits unchanged to obtain a positive sum.
* Otherwise start by flipping exactly the D rows. All contributions are nonnegative. If the number of flips is odd, also flip one B, F or G. This makes the total strictly positive.
* For an even number of D rows, the original assignment of flips already gives a positive sum if any unchanged row has positive $`I`$. The remaining rows are B, C and D, with at least one B. If there are two or more non-D rows, flip two of them, including a B. The total is positive. If there is only one non-D row, there is one B and at least two D rows, so using every joining edge gives positive surplus.

Only the all-C case remains. Here every actual entry is nonnegative. A positive $`22`$ entry gives strictness by using every joining edge. Any other positive entry can also be realized, by setting the two distinct incident bits of that fragment and then choosing the other bits arbitrarily. If every entry is zero, the two exhaustive alternatives both give maximum surplus zero. This proves both directions.

## Rooted pieces and bridges

For a one-terminal fragment $`H`$ with a permitted order, write $`a`$ and $`m`$ for the maximum packing sizes avoiding and allowing the terminal. The sole lower profile of shape `1` is $`(-1,1)`$. Consequently

```math
2a-|V(H)|\ge-1,\qquad 2m-|V(H)|\ge1.
```

In particular, the hypothesis holds for any ordinary width-six order ending at the terminal. The bounds also hold for the new one-terminal graph obtained by joining a fresh root to the roots of any two such pieces by bridges. The fresh root lies on no cycle and the two unrestricted optima give surplus at least $`1+1-1=1`$ even when the fresh root is forbidden.

These inequalities allow a substitution into **any** cubic graph. Subdivide an edge once at $`z`$ and join $`z`$ by a bridge to the root of a fresh piece satisfying the inequalities. Every original packing lifts with no loss of surplus. When both original endpoints are selected, include $`z`$ and avoid the root, earning at least $`1-1=0`$ extra. Otherwise omit $`z`$ and use the unrestricted optimum in the piece, earning at least $`-1+1=0`$ extra. Iteration is allowed. This complements the [exact rooted attachment](CUBIC-COMPLETION.md) and the [bridge reduction](BRIDGELESS.md).

The substitution produces graphs of unbounded cutwidth. Start with a subdivided edge of $`K_4`$ as a one-terminal piece, then repeatedly join two copies at a fresh root as above. The resulting pieces contain complete binary trees of arbitrarily large height. For completeness, if every order of a tree of height $`h\ge1`$ of this kind has a cut of size at least $`b\ge1`$, take three disjoint descendant trees of height $`h`$ rooted at depth two of the tree of height $`h+2`$. In any order, choose a witnessing cut inside each restricted order and lift it immediately after its last prefix vertex. At the middle of the three cuts, a path from an earlier vertex in the first tree to a later vertex in the third avoids the middle tree. This adds a crossing edge beyond the $`b`$ internal ones. Starting at height one proves unboundedness, which passes to containing graphs by order restriction.

## Reproduction and scope

From this directory, with C++20 and Python 3.10 or later, run

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic check_cutwidth_six.cpp -o check6
./check6
python3 -B check_cutwidth_six.py ./check6
```

The first program generates the families, checks closure, and prints the rows for cut sizes up to two. The last lines from the two programs are

```text
generated=1618492 processed=59846 kept=37772 max_n=57 verified=1028461
shapes=16 rules=115 peaks=29 assignments=5422
oriented_rings=16093
```

The calculation stores signed bytes for scores and reserves $`-100`$ for impossibility. All finite entries for a generated row of order $`n`$ are in $`[-n,n]`$. The program aborts before storing any row with $`n\ge90`$, and the largest generated order is 57. No scores are capped. The order guard applies to the finite certificate generation and verification only. Shape checks bound the word arrays by 122 entries. Sorted values in permutation orbits and packed samples only reject candidate comparisons. Every successful comparison rechecks the full coordinate inequality for an explicit allowed permutation.

The [separate Python check](check_cutwidth_six.py) compares the exported rules against unmerged membership and debt assignments at every shape. It charges an edge to both ends exactly when both are selected. It also checks the ring calculation for every list of two to four oriented lower rows. The all-length ring assertion follows from the flip argument above. Neither program is a Lean formalization.

The source is [*Induced Cycles in Graphs*, Conjecture 1](https://arxiv.org/abs/1406.0606). The [chordality and independence-number results](https://arxiv.org/abs/1406.2438) impose different hypotheses. The [counterexamples to two domination conjectures](https://arxiv.org/abs/2608.17851) satisfy the cycle bound, and [Radić, Radić and Tepeh, Section 4](https://arxiv.org/pdf/2610.26259#page=14) discuss the remaining question. The grouped states and monotone search come from [the width-five note and checker](https://github.com/1337isnot1337/solved-conjectures/tree/a328cfe626acc1f0518a5ed1e5135d8b1de7905a/research/henning-joos-lowenstein-sasse-induced-cycles). The peak reduction and the resulting terminal tables are the steps used here to pass that threshold.
