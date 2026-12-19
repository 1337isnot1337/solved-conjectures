# A quarter of the coefficients in connected cubic graphs, and all sizes across a bridge

**Partial result for [Boyer et al., Conjecture 2](https://arxiv.org/pdf/1801.08910#page=20), [issue 323](https://github.com/1337isnot1337/solved-conjectures/issues/323).** Let $`G`$ be a connected simple cubic graph of order $`n`$. Then $`z(G;k)\le z(P_n;k)`$ for $`4k\le n`$. If $`G`$ has a bridge, the inequality holds for every $`k`$. More generally, the cut condition below suffices. This argument uses no spanning factor.

A blue vertex can force its unique white neighbor if it has exactly one. In a cubic graph a blue set inducing maximum degree at most one leaves at least two white neighbors at every blue vertex. Such a set, called a dissociation set, is nonforcing. The [path calculation](README.md) gives $`\binom{n-k-1}{k}`$ nonforcing sets for $`0\le 2k\lt n`$ and none above. We count dissociation sets to reach the path bound at low degrees.

## A polynomial bound for subcubic graphs

Suppose $`H`$ has maximum degree at most three and no cubic connected component. Write $`s`$ for its order and $`d(H,k)`$ for the number of its dissociation sets of size $`k`$. Put $`P=1+u+2u^2`$. We claim

```math
 d(H,k)\ \ge\ D(s,k):=[u^k]P^{s-2k} \qquad (0\le 2k\le s).
```

Set $`D(s,k)=0`$ outside this range. The property of having no cubic component is inherited by induced subgraphs here. Indeed, a cubic component in an induced subgraph would already use the entire degree of each of its vertices in $`H`$.

Use induction on $`s`$. The case $`k=0`$ is immediate. For $`k\gt0`$ the case $`s=2k`$ gives a zero right side, so take $`m=s-2k\ge1`$. There is a vertex $`v`$ of degree at most two. Sets missing $`v`$ contribute at least $`[u^k]P^{m-1}`$.

If $`v`$ has degree two, choosing it alone among its closed neighborhood leaves an arbitrary dissociation set after deleting three vertices. Alternatively choose $`v`$ with either one of its neighbors and forbid every other vertex adjacent to either member of that pair. This deletes at most five vertices in total, counting the selected pair. The two choices are disjoint. The resulting bound is

```math
D(s-1,k)+D(s-3,k-1)+2D(s-5,k-2)
=[u^k]P^{m-1}(1+u+2u^2).
```

At degree one, the analogous singleton and pair delete at most two and four vertices. The bound becomes $`[u^k]P^{m-1}(1+uP+u^2P)`$, sufficient because $`1+uP+u^2P\succeq P`$ coefficientwise.

An isolated vertex gives $`[u^k]P^{m-1}(1+uP^2)`$, again sufficient.

For a deletion of at most the quoted size one can discard further unselected vertices to reach the quoted size. Pair terms are used only when $`k\ge2`$, so there are enough vertices whenever this is needed. The induction follows.

## Returning to a cubic graph

Delete one vertex of $`G`$. No cubic component remains, by connectivity. All dissociation sets counted in the remaining graph are still dissociation sets in $`G`$. We show that for $`k\ge5`$ and $`n\ge4k`$ the resulting bound suffices. Put $`p=n-1-2k\ge2k-1`$, $`a_j=[u^j]P^p`$ and $`b_j=\binom{p+j}{j}`$. Our target is $`a_k\ge b_k`$.

For $`k=5,6`$ the following exact differences in the binomial basis have nonnegative coefficients. The row for $`k`$ gives $`c_i`$ in increasing order of $`i`$ for

```math
 a_k-b_k=\sum_i c_i\binom{p-(2k-1)}{i}.
```

| $`k`$ | $`c_0`$ | $`c_1`$ | $`c_2`$ | $`c_3`$ | $`c_4`$ | $`c_5`$ |
|---|---|---|---|---|---|---|
| 5 | 140 | 229 | 116 | 29 | 3 | 0 |
| 6 | 1946 | 1974 | 1008 | 307 | 53 | 4 |

These follow by expanding $`a_k=\sum_{i=0}^{\lfloor k/2\rfloor} 2^i\binom{p}{k-i}\binom{k-i}{i}`$. For the induction in $`k`$, differentiating $`P^p`$ gives

```math
 k a_k=(p-k+1)a_{k-1}+(4p-2k+4)a_{k-2}.
```

At $`k\ge7`$ both earlier inequalities apply at the same $`p`$. Replacing $`a`$ by $`b`$ on the right and subtracting $`k b_k`$ gives

```math
 \frac{b_{k-2}}{k-1}
 \big((2k-3)p-(4k-5)(k-1)\big)
 \ \ge\ \frac{k-2}{k-1}b_{k-2}.
```

This proves the desired comparison, since $`b_k=\binom{n-k-1}{k}`$.

For $`k\le2`$ every set is a dissociation set. For $`k=3,4`$ at most $`3n\binom{n-3}{k-3}`$ sets fail to be dissociation sets, by choosing a vertex and two of its three neighbors in the set. This is at most $`\binom nk-\binom{n-k-1}{k}`$ for $`n\ge4k`$. Indeed the latter is at least $`(k+1)\binom{n-k-1}{k-1}`$ by telescoping. At $`n=12`$ the two bounds for $`k=3`$ are 36 and 112, and at $`n=16`$ those for $`k=4`$ are 624 and 825. The ratio of the latter bound to the former increases with $`n`$ in each case, as seen by pairing numerator factors $`n-4`$ with $`n`$ for $`k=3`$ and $`n-5,n-6`$ with $`n,n-3`$ respectively for $`k=4`$. This finishes the low-degree proof.

## A cut condition handling all larger sizes

Let $`U`$ be a nonempty proper vertex set of size $`s`$. Suppose the $`b`$ vertices of $`U`$ with a neighbor outside $`U`$ are independent, each has at least two neighbors inside $`U`$, and

```math
 s+b\le n/2+2.
```

Select all these boundary vertices and forbid their internal neighbors. Each boundary vertex has exactly two internal neighbors. On the remaining at least $`s-3b`$ vertices take a dissociation set containing at least half of them. To see it exists, maximize the number of edges crossing a bipartition of their induced subgraph. Every vertex has at least as many crossing as noncrossing edges, so both parts induce maximum degree at most one. Take a larger part.

Let $`F`$ be the set of vertices in $`U`$ left unselected, including the forbidden ones. This is a nonempty fort, meaning that every vertex outside $`F`$ has zero or at least two neighbors in $`F`$. Indeed every boundary vertex has two, all other selected vertices have at least two, and vertices outside $`U`$ have none. Thus no force can be the first to enter $`F`$ from an initial set disjoint from it. Also

```math
 |F|\le s-b-\frac{s-3b}{2}=\frac{s+b}{2}\le n/4+1.
```

For every $`k\gt n/4`$ with $`2k\lt n`$, the $`\binom{n-|F|}{k}`$ sets disjoint from $`F`$ suffice because $`|F|\le k+1`$. Larger degrees have zero path target. If there is a bridge, the smaller side of the bridge satisfies the condition with $`b=1`$.

## Scope and checking

The [arithmetic and graph checks](check_cubic.py) verify the two finite differences, check the indicated recurrence, and independently enumerate small cases of the graph inequalities. They are regression checks. The proof applies in arbitrary order. The bridge conclusion leaves the unrestricted problem open, including connected bridgeless cubic graphs beyond the cases covered by [odd cycles](odd-cycles.md) or the cut test. The idea of using a small fort and the elementary first-force and maximum-cut bounds also occur in [Agent 11's earlier partial result](https://github.com/FlareZ123/sniper/blob/843644d4201616e4149f3a13d91303b2f308ac50/problems/path-extremal-zero-forcing/im-results/degree-two-and-low-coefficients-agent11.md). The arithmetic and proof here are unrefereed, with no Lean verification or claim of priority.
