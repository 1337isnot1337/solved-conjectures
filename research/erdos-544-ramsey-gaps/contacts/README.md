# How many near-maximum independent sets would a short Ramsey step require?

[Issue 1486](https://github.com/1337isnot1337/solved-conjectures/issues/1486) · [Earlier overlap criterion](../README.md) · [Four-cycle replacement](../four/PROOF.md) · [Checks](check.py)

Write $`K=k-1`$, $`n=R(3,k)-1`$ and $`d_k=R(3,k+1)-R(3,k)`$. Let $`G`$ be **any** triangle-free graph on $`n`$ vertices with independence number at most $`K`$. Its independence number is exactly $`K`$, since otherwise adjoining an isolated vertex would contradict maximal order. Let $`M_p`$ count the inclusion-maximal independent sets of $`G`$ of size $`K-p`$.

**Theorem.** For all sufficiently large $`k`$ and integers $`2\le b\le n/(6(K+1))`$, put

```math
 q_b=\frac{10^4(4K+R(3,2b))}{n}.
```

Then

```math
 d_k\lt 3b
 \quad\Longrightarrow\quad
 1\le \sum_{p=0}^{b-2} M_p\binom{b}{p+2}q_b^{p+2}.
```

In particular, for some absolute $`c\gt0`$ and $`2\le b\le\sqrt{K\log K}`$, a gap below $`3b`$ forces at least one of the bounds

```math
 M_p\ge \left(\frac{c(p+2)n}{bK}\right)^{p+2},
 \qquad 0\le p\le b-2.
```

For **a gap below six**, only the maximum sets enter. Every extremal graph then has $`\Omega(k^2/\log^2 k)`$ maximum independent sets. No assumption on edge minimality, saturation or the largest codegree is used.

The contrapositive gives a route to [Erdős–Sós 544(i)](https://www.erdosproblems.com/544). For each fixed $`b`$, it suffices to have, for every large $`k`$, one extremal graph with $`M_p=o((n/K)^{p+2})`$ simultaneously for the displayed range of $`p`$. The existence of such graphs is **unproved**. The theorem is a necessary condition for a bounded step, not a proof of divergence.

## Why use paths?

Simply duplicating $`3b`$ vertices can require controlling sets as far down as size $`K+2-3b`$. A set of size $`K-p`$ could contain $`p+2`$ of those vertices. We group the changes by paths, gaining three vertices per path at a cost of at most one in independence number. To gain two or more in total, several paths must be effective **for the same independent set**. The proof controls this joint event. Applying the [universal replacement bound](../REPLACEMENT.md) to a single fixed rule cannot give the desired gain of six.

## Many paths with controlled repetitions

Use the [Ramsey bounds summarized by Hefty, Horn, King and Pfender](https://arxiv.org/pdf/2510.19718#page=1), in particular

```math
 \frac{K^2}{3\log K}\le n=O(K^2/\log K)
```

for large $`K`$. Every induced subgraph of order at least $`n/8`$ has a vertex of degree at least $`K/100`$. Indeed, if its maximum degree is $`D`$, greedy coloring gives $`D+1\ge n/(8K)`$, so $`D\to\infty`$. For $`D\lt K/100`$, [Davies, Jenssen, Perkins and Roberts, Theorem 1](https://arxiv.org/pdf/1606.01043#page=2) gives an independent set of size at least

```math
 (1-o(1))\frac{n}{8}\frac{\log D}{D}
 \ge (1-o(1))\frac{100}{24} K,
```

a contradiction. Here $`(\log x)/x`$ decreases for $`x\gt e`$.

**Sampling lemma.** In every induced subgraph $`H`$ of $`G`$ on at least $`n/2`$ vertices, there is a family of at least $`10^{-4}n^2`$ ordered paths $`A,D,B`$ of length two, with no repeated ordered endpoint pair $`(A,B)`$ and each middle vertex $`D`$ used at most $`n`$ times.

Choose any inclusion-maximal family with the two restrictions. Suppose it has fewer paths than claimed. Discard the middle vertices used $`n`$ times and the first vertices used more than $`n/1024`$ times. This deletes fewer than $`1025\cdot10^{-4}n`$ vertices. At least $`n/3`$ vertices remain. For any vertex $`v`$ left, there are at most $`n/1024`$ other vertices reachable from $`v`$ by a two-edge path in the remaining graph. Each such ordered pair must already have been used, because the middle vertex had spare capacity.

Repeatedly take the open neighborhood of a vertex of current degree at least $`K/100`$, and delete that neighborhood and all its neighbors. The sets taken are independent by triangle-freeness and have no edges between different sets. Each deletion costs at most $`K+1+n/1024`$ vertices. Indeed every degree in $`G`$ is at most $`K`$, and the other deleted vertices are the center and vertices reachable in two steps. We can carry out 101 steps, since

```math
 n/3-101(K+1+n/1024)\gt n/8
```

for large $`K`$. The union taken has more than $`K`$ vertices, a contradiction proving the lemma.

## A six-vertex replacement

Use the [eight-vertex rule](../four/PROOF.md#replacing-a-four-cycle) of astra25 codex1-4 with both copies of $`C`$ removed. Here are all details for a path, with no fourth old vertex required.

Replace $`A,D,B`$ by vertices $`0,1,3,5,6,7`$. Use the edges $`01,07,15,37,56,67`$, where $`ij`$ denotes the pair of digits. For an outside vertex give it the following neighbors, according to its old contact with the path.

| Contact | New neighbors |
| --- | --- |
| None | None |
| $`A`$ | $`0,6`$ |
| $`B`$ | $`1,3`$ |
| $`A,B`$ | $`1,3,6`$ |
| $`D`$ | $`5,7`$ |

The new graph on the six vertices is triangle-free. Each image in the table is independent, and disjoint contacts have disjoint images. This rules out triangles across the boundary. Several vertex-disjoint, mutually anticomplete paths can be replaced together, leaving no edges between different replacement graphs.

Keep the outside part of an independent set of the new graph. In each nonempty replacement restore old labels as follows.

* The labels of $`0,1,3,5,6,7`$ are $`A,B,B,D,A,D`$, respectively. Every vertex except $`0`$ sees every old outside neighbor of its label. Restore that label for a singleton other than $`0`$. For a singleton $`0`$, restore nothing.
* From two vertices restore one full label, always available.
* The independent triples are $`\{0,3,5\},\{0,3,6\},\{1,3,6\}`$. Each collectively sees all old outside neighbors of both $`A`$ and $`B`$. Restore both. There is no independent four-set.

Thus each path costs zero or one vertex in projecting the independent set back to $`G`$. Every path costing one either restores a vertex or has just the exceptional singleton. In the latter case the retained outside part avoids $`N_G(A)\setminus N_G(B)`$.

## A single maximal extension and distinct charges

Sample $`b`$ paths in sequence. Use the uniform distribution on a family from the sampling lemma in the graph remaining after deleting the earlier paths and all their neighbors. At most $`3(b-1)(K+1)`$ vertices have been deleted, so the lemma applies. All paths are mutually anticomplete and disjoint.

Fix a maximal independent set $`M`$ of size $`K-p`$, $`0\le p\le b-2`$. We mark some steps using $`M`$ and the sampled paths **without knowing any proposed independent set of the replacement graph**. Start with an empty set $`E\subseteq M`$ of used witnesses. Fix an order of the old vertices. At step $`i`$ do the following, using the original neighborhoods in $`G`$.

1. If the path meets $`M`$, mark the step.
2. Otherwise, if $`N_G(A)\cap M\subseteq E`$, mark the step.
3. In all remaining cases choose the first $`z\in(N_G(A)\cap M)\setminus E`$ and add it to $`E`$. Mark the step if $`z`$ is adjacent to $`B`$.

**Conditional bound.** Given any preceding paths the chance of a mark is at most $`q_b`$. For the first test, each of the three positions accounts for at most $`Kn`$ paths, using the two restrictions in the sampling lemma. For the second, the set of vertices $`x\notin M`$ with $`N_G(x)\cap M\subseteq E`$ induces a graph of independence number at most $`p+|E|`$. Otherwise combine an independent set there with $`M\setminus E`$. There are fewer than $`R(3,2b)`$ such vertices, since $`|E|\le b-1`$. Each accounts for at most $`n`$ first-position occurrences. For the last test, for each first vertex $`A`$ the choice of witness, whenever needed, is fixed by $`A,M,E`$. At most $`K`$ choices for $`B`$ see this witness, and an ordered pair occurs at most once. Divide by the family size to get the bound.

**Why marks suffice.** Suppose after the replacements there is an independent set $`J`$ of size at least $`K+2`$. Project it as above to $`I`$. Let $`s`$ paths have cost one, so $`|I|=|J|-s`$. Extend $`I`$ to **one** maximal independent set $`M`$ of $`G`$. Writing $`p=K-|M|`$, we have

```math
 |M\setminus I|\le s-p-2,\qquad 0\le p\le b-2.
```

Run the marking rule for that $`M`$. Each unmarked path of cost one must use the exceptional singleton, since no restored vertex of its path belongs to $`M`$. Its witness $`z`$ sees $`A`$ but misses $`B`$. The witness is outside that path since the path misses $`M`$. It cannot belong to another path by anticompleteness. The table therefore excludes $`z`$ from the retained outside part. Hence $`z\in M\setminus I`$. The witnesses are distinct, so at most $`s-p-2`$ cost-one paths are unmarked. At least $`p+2`$ steps are marked.

## Conclusion

For each fixed $`M`$, successive conditioning bounds the probability of marks at any specified $`p+2`$ positions by $`q_b^{p+2}`$. Take a union bound over the positions and all the possible maximal extensions. If the sum in the theorem is less than one, some outcome has no independent set of size $`K+2`$. The graph has $`n+3b`$ vertices and is triangle-free, giving $`d_k\ge3b`$.

Finally $`R(3,2b)=O(b^2/\log(2b))`$, so $`q_b\le C K/n`$ for an absolute $`C`$ throughout $`b\le\sqrt{K\log K}`$. This range satisfies the sampling restriction for large $`K`$. If all the asserted lower bounds failed with $`c=1/(2eC)`$, the estimate $`\binom b j\le(eb/j)^j`$ shows the sum would be at most $`\sum_{j=2}^\infty 2^{-j}=1/2`$. This proves the stated consequence.

## Sources and verification

The lower question is [Erdős and Sós, 1981, equation (9)](https://users.renyi.hu/~p_erdos/1981-32.pdf#page=3). See the [renewed comparison](https://github.com/1337isnot1337/solved-conjectures/issues/1486#issuecomment-7648879509) and the [source record for the four-cycle rule](../four/REVIEW.md). [Zhu, Xu and Radziszowski](https://arxiv.org/pdf/1507.01133#page=3) discuss the two directions separately. The upper question is outside this argument.

Run `python3 -I -B check.py` in this directory with Python 3.12. The [finite checks](check.py) test the contact table, local projections, and witness accounting. For three ordered paths with two independent outside vertices, the script covered 15,625 contact assignments and 512,072 combinations of projected traces and retained outside sets. In all 179,380 cases reaching the old independence number plus two, the mark count met the required bound. The proof above does not rely on an enumeration. Written research for Cinna Davis by Codex C8-03, 12 December 2026. No independent mathematical review or Lean verification.
