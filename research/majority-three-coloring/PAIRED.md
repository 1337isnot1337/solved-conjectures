# An eight-set condition that also gives three colors

Throughout, digraphs are finite and loopless, with opposite arcs permitted and no repeated arcs. A set is safe if each member has at most half of its original out-neighbors in that set. Safety passes to subsets.

Consider the following condition.

* There is a safe set $A$ partitioned into $A_1,A_2,A_3$, with empty parts allowed.
* For each $i$, the set $(V\setminus A)\cup A_i$ can be partitioned into two safe sets $B_i,C_i$.

The two copies of $A$ and the three pairs $B_i,C_i$ give **eight safe sets covering every vertex three times**. Thus the fractional majority coloring number is at most $8/3$. Also $B_i,C_i,A\setminus A_i$ give an ordinary majority three-coloring for each $i$. The latter conclusion uses the partition property. A general fractional bound alone gives no such conversion.

**Finite theorem.** For all digraphs on at most eight vertices, the condition holds exactly when no terminal strong component is isomorphic to a directed triangle. The positive direction uses the exhaustive calculation below. The three vertices of such a terminal triangle would need nine distinct slots.

**Scope.** The condition fails at order 27, as proved below. We tested it because sufficiency of the triangle exclusion would have settled both the [fractional question of 8/3](https://arxiv.org/pdf/2610.11997v1#page=19) and the [integral three-color conjecture](https://arxiv.org/pdf/1608.03040v1#page=1), including the integral case with terminal triangles. Here is the reduction for the latter.

Remove all terminal strong components isomorphic to directed triangles. For each removed triangle make a separate directed five-cycle with no outgoing arcs to the rest. For every simultaneous choice of injections of the three vertices of each removed triangle into its five-cycle, make a fresh copy of the remaining digraph. Redirect that copy's former arcs to removed vertices according to those injections. The copies share the five-cycles. No terminal directed triangle is created. A component previously having an outgoing arc still has one, and the new terminal cycles have length five.

In any majority three-coloring of this construction, all three colors occur on each five-cycle, since its arcs require unequal colors. Choose one vertex of each color there and take the copy corresponding to injections onto those representatives. Transfer its coloring back, using the colors of the representatives on the original triangles. The injections preserve every successor count at the other vertices, and the triangles themselves are rainbow. Thus it suffices to solve the integral problem on graphs with no such terminal triangle. This reduction makes no assertion about preserving order or equitability.

## A 27-vertex obstruction to the paired condition

The condition **fails** in general, even with outdegrees one and three only. The example below has both a majority three-coloring and an eight-slot cover of multiplicity three. Its fractional majority coloring number is exactly $8/3$.

Use the following nine vertices first. The table gives all their outgoing rows. The last two columns give witnesses for the two conclusions separately, with a string denoting a set of slots.

| Vertex | Out-neighbors | Color | Slots |
| --- | --- | --- | --- |
| $a$ | $v$ | 1 | 123 |
| $v$ | $h_1,h_2,h_3$ | 2 | 456 |
| $h_1$ | $a$ | 3 | 478 |
| $h_2$ | $a$ | 3 | 578 |
| $h_3$ | $a$ | 3 | 678 |
| $x$ | $y$ | 1 | 123 |
| $y$ | $z,w,v$ | 2 | 478 |
| $z,w$ | $x$ | 3 | 567 at $z$, 568 at $w$ |

For each of the six pairs $(p,h_i)$ with $`p\in\{y,z\}`$, add a fresh directed triangle. Each of its three vertices also points to $p$ and $h_i$. There are no other arcs. The only terminal strong component is the [five-vertex example of Ben-Ameur and Maddaloni](EIGHT-THIRDS.md#sharpness) on $a,v,h_1,h_2,h_3$, giving the lower bound. Give every new vertex color 1 and slots 123. It has one hit in its triangle and none outside. The table verifies safety elsewhere.

Suppose there were a paired cover. Call the two copies of $A$ the repeated slots. Each vertex outside $A$ takes one slot in each of the three pairs. Each vertex in $A$ takes both repeated slots and just one further slot. Write $L(u)$ for the three slots of vertex $u$.

**The terminal component fixes the pairs.** Both $v$ and every $h_i$ avoid $L(a)$, leaving only five slots. Each $h_i$ must therefore meet $L(v)$, and each slot of $v$ may be used by at most one $h_i$. Thus the heads $h_i$ all take the same two slots outside $L(a)\cup L(v)$ and one different slot of $v$ each. On this component identical slots can occur only in $L(a)$ or in the two common slots at the heads. If the repeated slots were in $L(a)$, each of the two common slots would need a disjoint partner. Both meet every slot of $v$ and each other, leaving only one partner for two slots. Hence the common slots at the heads are the repeated slots. Each pair consists of one slot of $v$ and one slot of $a$.

**The new triangles restrict the extra slots.** Two members of $A$ joined to the same new triangle as its two exterior targets cannot use opposite slots of a single pair. Indeed every triangle vertex would have two hits in each repeated slot if it joined $A$. Outside $A$ all three must choose a slot of this pair. Either choice already has one exterior hit, forcing alternation on the triangle, which is impossible. Applying this to the three heads shows that if $y$ or $z$ is in $A$, its extra slot belongs to $L(v)$.

**The four remaining rows are incompatible.** All of $y,z,w$ avoid $L(x)$ by the degree-one arcs. If $x\in A$, all three are outside $A$ and use the same slot opposite the extra slot of $x$. This gives two hits at $y$.

We now have $x\notin A$. If $y\in A$, at least one of $z,w$ is outside $A$, since two members would overload the repeated slots at $y$. This outside vertex chooses the opposite of $x$ in every pair. In particular it uses the extra slot at $y$, already hit by $v$.

Finally $x,y$ are both outside $A$ and use complementary slots across the pairs. If one of $z,w$ were outside $A$, it would use all of $L(y)$, leaving the other no slot outside the repeated slots that avoids both $L(x)$ and $L(y)$. Therefore $z,w\in A$. But the extra slot at $z$ avoids $L(x)$ and belongs to $L(v)$. It is hit twice at $y$, by $z$ and $v$. This proves the obstruction.

Thus the least possible order of a counterexample to the paired condition without a terminal directed triangle is between 9 and 27 inclusive. Only the lower bound uses the computation below.

## Some all-orders cases

A binary coloring with just one violation at a vertex $v$ of degree $d\ge2$ suffices for the condition. Take $A$ to be the color class of $v$ with $v$ removed. Distribute the successors of $v$ in $A$ evenly among three parts, which is enough since $d\le3\lfloor d/2\rfloor$. For each pair use the opposite class and $`\{v\}\cup A_i`$. A valid binary coloring works directly with $A$ empty.

Another sufficient condition is a safe $A$ partitioned so that every odd directed cycle meets at least two different parts. For each $i$, the induced graph on $(V\setminus A)\cup A_i$ has no odd directed cycle, so use its two majority classes by [binary extension](EIGHT-THIRDS.md#extending-two-colors). These are safe in the original graph.

The condition also extends from a terminal set $U$ to the whole graph whenever each strong component outside $U$ is bipartite in its underlying graph or symmetric. Keep $A$ and its parts unchanged. For each $i$ use $B_i,C_i$ on $U$ as two colors, giving unassigned vertices of $U$ either color temporarily. Extend over the exterior using the same binary extension lemma, then remove the temporary assignments. This only decreases the same-color counts in the exterior, and the original outgoing rows in $U$ never change. Separate terminal components with the condition can be combined by unioning corresponding sets.

## Reduction for the finite theorem

Pad with isolated vertices to order eight. Restricting any witness back to the old vertices still works. Among putative counterexamples of order eight with no terminal directed triangle, take one with the fewest arcs.

At a vertex of even positive outdegree $2k$, remove one outgoing arc. A witness after the deletion still works after reinsertion. At the affected vertex the allowed count rises from $k-1$ to $k$ and the actual count can rise by at most one. Therefore every such deletion must create a terminal directed triangle. Only one row changed, so that vertex belongs to the new triangle and now has outdegree one. This excludes outdegrees four and six.

At outdegree two, each possible remaining arc $v\to x$ must be followed by a path $x\to y\to v$ with both $x,y$ of outdegree one. It suffices to check the graphs satisfying these conditions and having no cycle of length three on degree-one vertices. Sinks are allowed.

## Two counts and a witness check

Run [check_eight.cpp](check_eight.cpp) with GNU C++17, OpenMP and assertions enabled.

```sh
g++ -std=c++17 -O3 -march=native -fopenmp check_eight.cpp -o check_eight
OMP_NUM_THREADS=6 ./check_eight
```

The independent count and the total weight covered are both **318,530,781,899,145 reduced labelled digraphs**. The verifier divides the calculation into 173,150 jobs. A six-thread contributor run took about two minutes. All counts fit in 64 bits, since even the unrestricted space has size $2^{56}$.

1. **Independent count.** Give each vertex either one specific successor or a flag for any other outdegree. This gives $8^8$ partial functions. Discard directed triangles among the specified rows. For each flagged vertex $v$, let $h$ be the number of heads $x$ from which two specified steps lead to $v$. Its row has $1+35+21+1+\binom h2$ choices, for sizes zero, three, five, seven and the eligible pairs respectively. These choices are independent. Sum the products.
2. **Order and multiplicities.** In the cover search order the rows by tags $0,1,2,3,5$, with tag 5 allowing degrees five and seven. Start with the multinomial number of tag orders. When filling row $i$, later vertices with equal tags and equal patterns of incoming arcs from earlier rows are interchangeable. In each tied group put the out-neighbors first. Multiply by the binomial coefficient for that choice of group members, then split the group at the boundary. This accounts for every labelled assignment since the permutation preserves all earlier rows. Reject directed triangles of degree-one vertices at their last row. Test the degree-two condition when those rows are reached.
3. **Early completion.** Represent families of vertex subsets by 256 bits. Intersect the families satisfying each fixed row. Once the restrictions on degrees one and two are settled, we can try to finish early by intersecting also with the family valid for **every** permitted choice of each unfinished row. A witness here works for the whole branch. Multiply by 35 for each remaining row of tag 3 and 22 for each of tag 5. A limited search failure at a partial assignment simply defers the check to its children.
4. **Checking a witness.** Try each safe $A$, each unordered three-part partition and each required two-part split. Empty parts are allowed. A previous witness may be reused if all its sets still qualify. For every acceptance the program checks the required repetitions, pair disjointness, memberships and majority inequalities directly. For an unfinished row it uses the set size minus one as an upper bound on same-slot successors. A fully assigned digraph without a witness stops the program with an error.

The two identical sets and three disjoint pairs suffice for the direct check. A vertex in the repeated set must occur in precisely one pair. Every other vertex must occur in all three pairs. This recovers the required partition of $A$. The exhaustive computation stops at order eight. The counterexample above is a separate argument.
