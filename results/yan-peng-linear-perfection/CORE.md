# Placing the core in disjoint lists

[Spanning lemma](NEAR.md) · [Local estimates](PLACEMENT.md) · [Next step](STARS.md)

Let $`A`$ be the $`o(t)`$ colors from [the spanning lemma](NEAR.md), including all star centers and no leaves. Fix any $`a>0`$. We will give a random placement of all these colors with the following properties.

* Every center goes to a position of degree at least $`\rho t`$, for a constant $`\rho>0`$ depending only on $`r,c`$.
* Some pattern edges, each containing exactly two placed positions, are reserved. Their sets of unplaced positions are disjoint. Every other fully placed edge avoids the forbidden sets.
* Omitting the reserved edges, every free position $`v`$ has $`D_v\le a`$.
* Any specified $`j`$ assignments have probability at most $`(K_1/t)^j`$ for some constant $`K_1`$ depending only on $`r,c,C,a`$.

We can take $`\rho`$ so that there are at least $`\rho t`$ positions of degree at least $`\rho t`$, since the degree sum is at least $`rct^2`$ and no degree exceeds $`t`$.

## 1. Slots and possible conflicts

Choose a sufficiently small constant $`0\lt\theta<1`$ as specified below, then a sufficiently large **constant** integer $`q`$. Each color in $`A`$ has $`q`$ slots. Each slot independently takes a uniform position, restricted for centers to the positions of degree at least $`\rho t`$. Thus each point probability is at most $`1/(\rho t)`$. We will condition these variables by [Section 1 of the local estimates](PLACEMENT.md). All required per-variable costs together will be below $`1/16`$.

Call a pair of distinct core colors difficult if $`p(x,y)>\theta`$. A color has at most $`C/\theta`$ such partners by the completion identity. For a set of $`j`$ slots of different colors, call it aligned if its positions are distinct and lie in one pattern edge. When $`j\ge2`$ the edge is unique. When $`j\ge3`$, even conditional on any one slot, the probability of alignment is at most

```math
K_2 t^{2-j},
```

with $`K_2`$ depending only on $`r,\rho`$, by choosing an incident edge and then positions in it. Call an aligned set of $`3\le j\le r`$ slots a conflict if the set $`T`$ of its colors has $`p(T)>\theta`$.

## 2. Disjointness and reservations

Forbid collisions of any slots. For any two slots of a difficult pair lying together on an edge, request that edge for potential reservation. Forbid any third slot on it. Also forbid an intersection between edges requested by two disjoint slot pairs. The costs at a variable are $`O_{q,\theta,r,c,C}(|A|/t)=o(1)`$. Indeed there are $`O(|A|)`$ requesting slot pairs and $`O(1)`$ through a given slot, with constants here allowed to depend on $`q,\theta`$. A third slot hits the edge with probability $`O(1/t)`$. Given a first edge, a disjoint pair requests an edge meeting it with probability $`O(1/t)`$, since there are only $`O(t)`$ edges through its bounded set of positions. For two requests sharing a slot, distinct edges meet only there by linearity and equal edges are already excluded by the third-slot condition. Thus each requested edge has precisely its two slots, and no unused position belongs to two requests.

## 3. Conflict incidence

For each $`j\ge3`$ we require that no slot be in more than $`K_3 q^{j-1}`$ conflicts of size $`j`$, with $`K_3`$ independent of $`q`$. For any slot, even with its position fixed, the sum of probabilities of incident size-$`j`$ conflicts is at most

```math
U_j=(K_2 C/\theta) q^{j-1}.
```

In fact the number of ordered choices of the other colors with $`p(T)>\theta`$ is at most $`t^{j-1}p(x)/\theta`$ by the completion identity, where $`x`$ is the color of the slot. Use the alignment estimate.

For a root slot forbid each family of $`h=\lceil L q^{j-1}\rceil`$ such conflicts disjoint off the root. When all positions are distinct, any two given slots belong together to at most $`2^r`$ conflicts, by linearity. Hence a greedy selection gives the asserted incidence bound with $`K_3=2^r r(L+1)`$. The root costs for the exclusions just imposed are at most

```math
2^{rh} U_j^h/h!.
```

To charge a variable in a nonroot slot, mark its conflict and choose the root in that conflict in at most $`r`$ ways. Sum its probability over conflicts at the variable, bounding the other disjoint choices conditional on the root position. This gives cost at most

```math
2^{rh} r U_j\cdot U_j^{h-1}/(h-1)!.
```

These estimates use independence off the root and the uniform conditional bound $`U_j`$. Choose $`L`$ large enough depending only on $`r,c,C,\theta`$ that the costs tend to zero as $`q`$ grows, by the factorial inequality. Fix $`K_3`$ accordingly.

## 4. The small terms

Create a bin for each position $`v`$. For each set of $`2\le j<r`$ slots with different colors $`T`$ and $`0\lt p(T)\le\theta`$, record the event that these slots occupy distinct positions other than $`v`$ on a common edge through $`v`$. Give it weight $`p(T)`$. Its probability is $`O_{r,c}(t^{1-j})`$ by counting edges at $`v`$. Summing the weights over choices of slots costs at most $`q^j |A| C t^{j-2}`$, by first choosing one color and using the completion identity. Thus the expected weight per bin is $`O_{q,r,c,C}(|A|/t)=o(1)`$. Through a given slot the weight sum over choices is at most $`q^{j-1} C t^{j-2}`$ before taking probabilities. There are $`t`$ bins, so the expected weight through a slot is bounded.

After avoiding collisions a realized slot different from $`v`$ determines at most one edge with $`v`$ and hence occurs at most $`2^r`$ times in the bin. Apply the second regime of [the weighted estimate](PLACEMENT.md) with $`b=r`$, $`d=2^r`$ and target $`a/2`$. This is the only smallness requirement on $`\theta`$ beyond $`\theta<1`$. It precedes $`q`$. The new costs tend to zero for fixed $`q`$ as $`t`$ grows. We can therefore impose all requirements with the conditional probability guarantee of that estimate.

## 5. Selecting one slot per color

Use the bipartite graph with left part $`A`$, right part the positions and edges the slots at their realized positions. Its left degrees are $`q`$ and right degrees at most one. The conflicts are matchings in this graph. Select a matching covering $`A`$ without any conflict by [Delcourt and Postle, Theorem 1.16, arXiv:2204.08981v4](https://arxiv.org/pdf/2204.08981v4#page=7).

In detail take graph uniformity two, configuration size bound $`r`$, $`\beta=1/2`$ and $`D=\lfloor q/2\rfloor`$. For large enough $`q`$ the graph degree and codegree bounds hold. The incidence bound $`K_3 q^{j-1}`$ is at most $`\alpha D^{j-1}\log D`$ for the constant $`\alpha>0`$ in that theorem. Each set of at least two slots lies in at most $`2^r`$ conflicts, enough for the higher codegrees. Both parameters concerning size-two conflicts vanish. All choices of constants in Sections 2–4 allow this increase in $`q`$.

Use any fixed rule for the selection. Reserve the edges requested by pairs of selected slots. A remaining fully placed forbidden edge would give a conflict since $`p(T)=1`$. On every remaining edge with at least two placed positions the selected color set has $`p(T)\le\theta`$, by the reservation rule for two and conflict avoidance for three or more. Hence at a free position these terms of $`D_v`$ total at most $`a/2`$ by Section 4. Edges with zero or one placed position contribute at most $`t p(\varnothing)+|A| C/t=o(1)`$ by linearity.

Finally, any $`j`$ specified assignments must be realized by some $`j`$ of their colors' slots. Summing over at most $`q^j`$ choices, the conditional guarantee on the slots gives the bound $`(2q/(\rho t))^j`$. The argument also works for an empty core with no assignments. This proves all the required properties.
