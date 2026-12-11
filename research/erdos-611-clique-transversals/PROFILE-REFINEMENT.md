# Hitting large maximal sets with a binary partition of the vertices

**Partial result for [Erdős #611](https://www.erdosproblems.com/611), first question.**
Work in the complement $`H`$, so that maximal cliques become maximal independent sets.
We prove the [strong version of Cooper and Hollars](https://arxiv.org/html/2607.15486v1#S7.SS2)
under a bound on how many cells the open neighborhoods cut.
The [source notes](PROFILE-SOURCES.md) give the scope and the comparison with earlier results.

## Theorem

Put the $`n`$ vertices in distinct slots at the leaves of a complete binary tree of height
$`h=\lceil\log_2 n\rceil`$, with $`N=2^h`$ slots. A cell consists of all slots
below one node. A cell is **mixed** for $`A`$ if it contains both a slot in $`A`$ and a
slot outside $`A`$. Unoccupied slots are outside every open neighborhood.

Suppose there exists a placement and a depth $`m=m(n)\le h`$ with $`m\to\infty`$
such that

```math
\sum_{b\in V(H)}
\#\{W:\ \mathop{\mathrm{depth}}(W)\lt m,\ W\text{ mixed for }N_H(b)\}
= O(nm).
```

For each fixed $`0\lt c\le 1`$, some set of $`o(n)`$ vertices meets every
inclusion-maximal independent set of size at least $`cn`$. In particular one can
take $`m=h`$ if there are $`O(n\log n)`$ mixed cells counted with multiplicity.
The bound is on the total, with no per-vertex or per-level requirement.

One point per sufficiently occupied cell at a single depth will suffice, together
with selected neighbors of those points. The issue is which neighbors to include.
If a neighborhood has many substantial pieces near the ancestors of a cell, we
can omit that neighbor. A single packing estimate controls the omitted choices
over an entire independent set. For the remaining choices we count **different
depths** of pieces, since paying for a vertex once covers all its pieces at that
depth.

## A packing estimate

For a set of slots $`A`$, let $`F(A)`$ consist of the maximal cells wholly contained
in $`A`$. They are pairwise disjoint. Write $`d(V)`$ for depth and $`|V|`$ for the
number of slots. For a node $`W`$ define

```math
P_A(W)=
\sum_{U\text{ strict ancestor of } W}
\ \sum_{\substack{V\in F(A)\\V\subseteq R(U,W)}}
4^{d(U)-d(V)} .
```

Here $`R(U,W)`$ is the child of $`U`$ off the path to $`W`$, and inclusion allows that
child itself. Each outer summand is at most one since
$`4^{d(U)-d(V)}=(|V|/|U|)^2`$ and the cells are disjoint. Along any downward
path the score increases by at most one per step.

If $`A\subseteq B`$ and $`x\in W\setminus B`$, then $`P_A(W)\le P_B(x)`$.
Indeed each included $`V`$ is contained in a maximal cell of $`B`$ in the
same other child, since a cell crossing back to the path would contain $`x`$.
Merging pieces increases the sum of squared relative sizes. Also

```math
\sum_{x\notin B} P_B(x)
\le \sum_{V\in F(B)}
    \sum_{U\text{ strict ancestor of } V}
       |U|\,4^{d(U)-d(V)}
\le \sum_{V\in F(B)} |V|=|B|.
\tag{1}
```

The inner sum is at most $`|V|\sum_{j\ge1}2^{-j}`$. The estimate counts slots,
so it also holds if we sum only over real vertices outside $`B`$.

## A bound on the number of different depths

Fix $`K`$. For any selection of nodes of $`F(A)`$ at pairwise distinct depths
with $`P_A(V)\le K`$, let $`T`$ be the union of their paths to the root.
If $`L`$ is its number of edges, the number of selected nodes is at most

```math
\epsilon L+C_{\epsilon,K}
\qquad\text{for every }\epsilon>0.
\tag{2}
```

We prove this uniformly over trees, with no dependence on height. The empty
selection is immediate. The selected cells are exactly the leaves of $`T`$.

At each internal node follow a child of greatest remaining height, breaking ties
arbitrarily. Call these edges preferred. Together they form disjoint paths, allowing
one-vertex paths. Assign a path to generation $`i`$ if reaching it from the root
uses $`i`$ nonpreferred edges. Each path ends in one selected leaf.

First, the sum of the generation numbers of the leaves is at most $`L`$.
A nonpreferred edge entering a subtree of height $`a`$ accounts for at most
$`1+a`$ leaves because leaf depths are distinct. Summing these bounds counts the
entering edges and the preferred paths starting at their lower ends. All those
edges are disjoint.

Second, let $`p_i`$ count the paths in generation $`i`$. We have $`p_0=1`$.
For a path ending at $`V`$, every side branch leads to a selected leaf in the
other child of some ancestor of $`V`$. If the nearest such leaf is at most $`D`$
edges from that ancestor, this branch contributes at least $`4^{-D}`$ to
$`P_A(V)`$. There are at most $`K4^D`$ such branches on the path. The remaining
branches from generation $`i`$ use more than $`D`$ edges each, including their
entering edge. They are disjoint for this fixed generation. Consequently

```math
p_{i+1}\le K4^D p_i+L/D .
```

For each fixed $`i`$, $`p_i=o(L)`$ as $`L\to\infty`$. Induct by dividing by $`L`$,
taking the upper limit with $`D`$ fixed, then letting $`D\to\infty`$.
The leaves in generations $`i\ge q`$ number at most $`L/q`$ by the first bound.
Taking $`q`$ large and then bounding the finitely many earlier generations proves
(2). For bounded $`L`$ the additive constant absorbs all leaves.

## Sampling and the cost

Use $`K=8/c`$. Choose $`j`$ uniformly from the integers between
$`\lceil m/4\rceil`$ and $`\lfloor m/2\rfloor`$. In every depth-$`j`$ cell
$`W`$ with at least $`c|W|/4`$ real vertices, sample one of them uniformly.
Put the samples in $`S`$. If a sample lies in $`A=N_H(b)`$ and its cell $`W`$ is
mixed for $`A`$ with $`P_A(W)\le K`$, also put $`b`$ in $`S`$.

Every such $`S`$ works. Otherwise take a missed maximal independent set $`I`$
of size at least $`cn`$, and let $`B=\bigcup_{b\in I}N_H(b)`$.
By independence $`B`$ misses $`I`$. The unsampled cells contain altogether at most
$`cN/4`$ real vertices. Thus more than $`cN/4`$ members of $`I`$ lie in sampled
cells, since $`n>N/2`$. For each such $`x`$, the sample in its cell is outside
$`I`$ and has a neighbor $`b\in I`$ by maximality. The cell is mixed for
$`A=N_H(b)`$ since $`x\notin A`$. As $`b\notin S`$, we have
$`P_B(x)\ge P_A(W)>K`$. This contradicts (1).

There are at most $`2^{m/2}=O(\sqrt n)`$ samples. For each $`b`$, write $`M_b`$
for its number of mixed cells above depth $`m`$, and truncate its binary partition
at depth $`m`$ or at the first nonmixed cell on each branch, whichever comes first.
The resulting tree has $`M_b`$ internal nodes, $`2M_b`$ edges and $`M_b+1`$ terminal
cells. A sample causing us to add $`b`$ lies in a terminal cell $`V`$ strictly
below its sampled cell $`W`$. It is either a full cell in $`F(A)`$ or a mixed
terminal cell of depth $`m`$.

Fix a positive integer $`r`$. We sum the probabilities of adding $`b`$ over all
possible choices of $`j`$, before dividing by the number of choices.

* If $`d(V)-j\le r`$ then, for $`m>2r`$, $`V`$ is full and
  $`P_A(V)\le K+r`$. Choose one representative of every depth of such full
  cells. By (2) on their path union, there are at most
  $`2\epsilon M_b+C_{\epsilon,K+r}`$ depths. Each allows at most $`r`$ choices
  of $`j`$. Count the cost at each such depth of sampling at most once per
  owner, however many pieces it has.
* If $`d(V)-j>r`$, the probability of sampling a point of $`V`$ is at most
  $`(4/c)2^{j-d(V)}`$, including the case where the ancestor is not sampled.
  Summing over these $`j`$ and all terminal cells costs at most
  $`(4/c)2^{-r}(M_b+1)`$.

The number of possible $`j`$ is of order $`m`$. Summing over owners and dividing
by $`nm`$ gives, up to a fixed factor, an upper bound on the expected fraction of
added vertices of

```math
O_{c}\!\left((r\epsilon+2^{-r})\frac{\sum_b M_b}{nm}\right)
+\frac{rC_{\epsilon,K+r}+O_c(1)}m .
```

First take the upper limit in $`n`$ at fixed $`r,\epsilon`$, then let $`\epsilon`$
decrease to zero and finally let $`r`$ grow. This proves the theorem.

## Scope

For example, an ordering with a bounded average number of intervals in an open
neighborhood gives the hypothesis by counting endpoints at each level. The
hypothesis also allows a neighborhood built from a choice of sibling cells
along a root-to-leaf path, even when this gives order $`\log n`$ separated
pieces. None of the full cells for one neighborhood have to share a level.
The theorem does not supply such a partition for arbitrary graphs. In particular,
the proof needs the mixed cell count to control pieces much finer than the sampled cells.

An [exact finite check](check_profiles.py) accompanies the argument.
The unrestricted [question](https://github.com/1337isnot1337/solved-conjectures/issues/830)
remains open.
