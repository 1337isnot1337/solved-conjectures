# Large transversals via induced matchings

**A negative answer to [21ybv, Question 11.1](https://zenodo.org/records/24820859/files/erdos611_progress.pdf#page=36)
and a partial result for Erdős #611.** Both proposed logarithmic upper
bounds fail. The proof below uses ordinary graphs throughout.

For a graph $G$, let $i(G)$ be
the minimum size of an inclusion-maximal independent set. Write $\tau(G)$
for the minimum size of a transversal of all those sets. Put $`u(n)=\log^* n`$,
the least number of natural logarithms required to reach a number at most one.

**Theorem.** For each fixed $0<c<1$ and all sufficiently large $n$, there
is a graph on exactly $n$ vertices with

```math
i(G)\ge cn,\qquad
\tau(G)\ge n\exp\big(-O(u(n)\log(u(n)+2))\big).
\tag{1}
```

These same graphs apply when the transversal only needs to hit
maximal independent sets of size at least $cn$, with no condition on
smaller ones, since in our examples all maximal sets are this large.

Complementing gives the same conclusion for minimum maximal clique size
and clique-transversal number. This rules out a general upper bound
$O_c(n/\log^{(r)}n)$ for **every fixed** positive number $r$ of iterated
logarithms, at any such $c$. Indeed $\log^{(r+1)}n$ grows faster than
$u(n)\log(u(n)+2)$, by the exponential towers defining $u$.

The factor multiplying $n$ in the displayed lower bound still tends to zero.
[Question 1 of Erdős #611](https://www.erdosproblems.com/611) and
[Cooper–Hollars Conjecture 1.1](https://arxiv.org/abs/2607.15486v1)
are addressed by the later [linear construction](LINEAR-TRANSVERSALS.md). See [the audit](PHASE-AUDIT.md) for source comparisons
and checks, and [issue #830](https://github.com/1337isnot1337/solved-conjectures/issues/830)
for coordination.

## Why two measures enter

Call a proposed transversal a set of *pins*. In a small graph, the chance
that random pins hit all maximal independent sets can be very low even
when a deliberately chosen set succeeds. We use the [input lemma](PHASE-SEED.md)
to bound this first probability. The second measure is uniform on a family of placements
of many blocks in one graph. Every small deterministic set of pins will
fail on most of those placements.

A placement must induce precisely the intended graph. We adapt the
[grid of Fischer et al., Theorem 16](https://people.csail.mit.edu/ronitt/papers/genmon.pdf#page=6)
to allow independent permutations in different placements even though
almost all vertices of the large part are reused. A graph of much smaller
order decides which spoiled blocks to discard. The grid gives a second
separation property, allowing us to add conflicts between choices from
different placements without disturbing the intended copies. These extra
edges ensure a large minimum even when no placement is selected.

## The induction statement

Fix a sufficiently large integer $b$. Work at orders $N$ with $u(N)\le\sqrt b$.
For a recursion of depth $s$ we construct a graph $G$ on exactly $N$ vertices
with

```math
\frac{i(G)}N\ge 1-\frac{20(s+1)}b,\qquad
\frac{\tau(G)}N>\rho=b^{-2000-60s},\qquad s\le 2u(N)+1 .
\tag{2}
```

### Starting the recursion

Stop when $\log N\le b^{100}$. If $N<b^{110}$ take the edgeless graph.
The pin budget is less than one. Otherwise use the
[input lemma](PHASE-SEED.md) with $z=(1-1/b)N/b$. The input graph $F$
fits, since its order is $b(m+g)$ and $g/m\le64b^{-6}$. Its minimum size
is at least $(1-2/b)bm\ge(1-5/b)N$. Fill any gap in order by adding
independent twins of one vertex. Every maximal independent set takes
all twins including that vertex or none. Thus projection to the old
graph preserves maximality and cannot increase set size. Every old maximal
set lifts, so projecting a transversal gives an old transversal.

A deterministic transversal of $F$ of size at most $b^{-2000}N$
would be contained in independent pins of probability $p=b^{-40}$ with
probability at least $p^{b^{-2000}N}$. This is greater than the upper bound
in the input lemma, since $m\ge N/(2b)$ and $h\le\log N\le b^{100}$ give

```math
40b^{-2000}N\log b
<\frac{m}{b^{30}(h+2)^{12}}.
```

This proves (2) at $s=0$.

## The grid of blocks

Suppose now that $\ell=\log N>b^{100}$. Put

```math
v=\log\ell,\qquad L=b^2,\qquad f=\lceil b^4 v^2\rceil,\qquad
d=L^2 f,\qquad Q=Lf,\qquad
M=Q^d,\qquad t=\lceil\exp(v^2)\rceil.
```

There exist $t$ distinct $f$-subsets of $[d]$ with pairwise intersections
smaller than $f/(4L)$. Indeed, for a fixed subset and a uniform second one,
an intersection of size at least $j=\lceil f/(4L)\rceil$ has probability at most

```math
\binom fj(f/d)^j\le (4e/L)^j .
```

Multiply by $\binom t2$ to get less than one for large $b$.
Each such subset $S$ specifies a placement of blocks.

Take the grid $\mathcal X=(\mathbb Z/Q\mathbb Z)^d$. For $x\in\mathcal X$
partition the residue of $\sum_{j\in S} x_j$ into $L$ consecutive bins
of $f$ residues, numbered from $0$ to $L-1$ starting at zero.
Write $k_S(x)$ for its bin. Every bin occurs equally often since $S$
is nonempty. A large part at $x$ is used for placement $S$ exactly when

```math
k=k_S(x)\in\mathcal K=\{2b+2,\ldots,L-2\}.
```

Thus every placement uses the same number $a=M|\mathcal K|/L\ge(1-4/b)M$
of blocks. For each such $x$ use small parts $i=1,\ldots,b$ at positions

```math
y_i=x-(k-2i)\mathbf 1_S\qquad\text{in }\mathcal X .
\tag{3}
```

The part used at that position has an extra index $k$. Its full address is
$(i,y_i,k)$. The translation sends the sum for $S$ to bin $2i$, and with
$k$ fixed is injective. Thus no part is reused within a placement.

Put a copy of $F$ in each of these blocks. Its large part has $m$ leaves
of each of $b$ indices, called colors below. Fix these colors once at
each grid point, the same for every placement. The guards of small part
$i$ have color $i$ and see leaves only of that color. Each copy permits
arbitrary permutations within each of the $b$ leaf colors and each
of the $b$ small parts.

**First separation.** Take the union of the edge sets over all placements.
On the vertices used for any one placement, the induced graph is exactly
its disjoint copies of $F$.

To check this, consider an edge installed for $S$. It joins distinct parts.
The difference of their position vectors is an integer multiple of
$\mathbf 1_S$ of magnitude at most $L$ in each coordinate. Hence for
another placement $S'$ the two sums have circular distance at most
$L|S\cap S'|<f/4$. If both endpoints were used in $S'$, their sums
would be in distinct small-part bins $2i,2i'$ or in one small-part bin
and one bin of $\mathcal K$. Such bins have at least one intervening bin
in either circular direction. This is impossible. The check does not
depend on vertex names inside the parts.

**Second separation.** If two blocks use the same large part at $x$
in two distinct placements $S,S'$, completely join every small part of
the first block to every small part of the second of a **different** color.
These added edges still have no two endpoints in any one placement.

Indeed suppose the two small parts have colors $i\ne i'$. In placement
$S$, the position from $S'$ has sum within $f/4$ of the large-part sum
at $x$ by (3), so it cannot have its required small-part bin. The same
applies with $S,S'$ interchanged. In a third placement $T$, both positions
have sums within $f/4$ of the sum at $x$. Their circular distance is
less than $f/2$, incompatible with the two distinct required bins $2i,2i'$.
This argument works for every pair of physical parts to which the
rule applies, even if they also have uses at other grid points.

**Consequence at a grid point.** In any independent set of guards,
at most $2m$ of the $bm$ leaves at $x$ have a neighbor in the set.
To see this, list every occurrence of a selected guard in a block at $x$,
recording placement and color. If the list has just one color, at most
$m$ leaves can be affected, since the leaf colors are fixed. If two colors
occur, their placements agree by the added conflicts. Every further
occurrence has a different color from at least one of these two and must
also use that same placement. Thus all relevant guards are an independent
collection in one copy of $F$. The [lift argument](PHASE-SEED.md#conflicts-and-the-lift)
bounds the number of leaves with a guard neighbor by $2m$ even for a
partial independent collection. Equivalently, if two copies of the same
original leaf have guard neighbors in the collection, their common
original guard has at least two selected colors. Such original guards
cover at most $m/b$ leaves. This proves the bound, also immediate for
an empty list.

## Sizes and depth

The smaller order in the recursion will be $a$. We record

```math
\log a\le\log M\le b^{10} v^3\le\sqrt{\ell},\qquad
tM\le\sqrt N.
\tag{4}
```

Indeed $d\le2b^8 v^2$, $Q\le2b^6 v^2$, and $v>100\log b$.
If the next order $a$ also requires a step, then $b^{100}<\log a\le b^{10}v^3$,
so $v>b^{30}$. The order $a'$ reached after two steps therefore satisfies

```math
\log a'\le b^{10}(\log\log a)^3
\le b^{10}(4\log v)^3 < v ,
```

giving $a'\le\log N$. This proves the depth bound in (2) by taking pairs
of steps.

Use the input lemma with $z=(1-4/b)N/(bM)$, which exceeds $b^{100}$
by (4). Put $W=bm$ and use a large part of size $W$ at every grid point,
and one small part of size $g$ at each possible address $(i,y,k)$, allowing
all $L$ indices $k$. These parts together cost

```math
MW(1+L g/m),\qquad
(1-5/b)N\le MW\le (1-4/b)N .
\tag{5}
```

By the input bounds $L g/m\le64b^{-4}$. The remaining vertices will
control which blocks to keep.

## Choosing live blocks by a smaller graph

Apply induction to $a$ sites, obtaining a graph $H$ with
$i(H)\ge\alpha_0 a$ and $\tau(H)>\rho_0 a$ using (2) at depth $s-1$.
Index the $a$ blocks of each placement by these sites, using any bijection.
For each placement $S$ make a private copy of $H$, replacing every site
by a clique of

```math
w=\left\lfloor\frac{W}{bt}\right\rfloor
\ge\frac{W}{2bt}
```

vertices, joining cliques completely on edges of $H$. The inequality holds
by (4) and (5). Join the clique for $x$ to every vertex of block $y$ of
this placement whenever $xy\in E(H)$. In particular the clique for $x$
does **not** see its own block. Make the private copies for distinct
placements complete to one another. Their total cost is $taw\le MW/b$.

All remaining vertices of the $N$ form a single clique of selectors.
There are at least $N/b$ such vertices by (5) and $Lg/m\le64b^{-4}$.
Assign them as evenly as possible to the $t$ placements. A selector for
$S$ is adjacent, outside this clique, to exactly the vertices **outside**
the blocks of placement $S$ and its private copy of $H$. This completes
the graph.

### Minimum size with and without a selector

Take any maximal independent set. If a selector is present, all its other
vertices must be in the associated placement and private copy. If no
selector is present, the selected private-clique vertices still belong
to at most one placement since different private copies are completely
joined. Use that placement for the argument. If there is neither a
selector nor a private-clique vertex, use any placement.

The selected private-clique indices form an independent set in $H$.
Extend it to a maximal independent set $J$ of $H$. No leaf in a block
indexed by $J$ has a selected selector or private-clique neighbor.
The only other possible neighbors are guards. The consequence at a grid
point bounds their damage by $2m$ leaves per block, including when
guards from many placements occur in the set. By maximality every
other leaf in these blocks is selected. Counting just those leaves gives

```math
i(G)\ge\alpha_0 a(1-2/b)W\ge(\alpha_0-11/b)N ,
```

using (5) and $a\ge(1-4/b)M$.

## Uniformity against all proposed transversals

For every block, choose permutations independently and uniformly on each
of the $2b$ classes described above. Make the choices independently across
all blocks and placements, including for reused vertices. We will fix all
permutations simultaneously.

Fix an arbitrary pin set $T$ with $|T|\le \rho N$, where $\rho=\rho_0 b^{-60}$.
For a given $S$, mark a block if the proportion of pins in any one permutation
class exceeds $p/4$, where $p=b^{-40}$. The classes of a placement are disjoint
and the smallest has at least $16m/b^6$ vertices by the lower bound on $g$.
Thus in every placement the number marked is at most

```math
\frac{4\rho N b^6}{16p m}\le \frac{\rho_0 a}{8}.
\tag{6}
```

In an unmarked block the permutation takes the pins back to independent
uniform subsets of the classes, each of fixed size at most $p/4$ of its class.
The probability these pins hit all maximal independent sets in the block
is at most

```math
\exp(-E),\qquad
E=\frac{m}{2b^{30}(h+2)^{12}}.
\tag{7}
```

Indeed, first generate independent pins at probability $p$. With probability
at least $1/2$ all $2b$ classes meet their required counts,
by the binomial lower tail and $p\cdot16m/b^6\ge16 b^{54}$.
Condition on that event and uniformly trim each class to its required
size. This gives the desired distribution. Hitting all maximal independent
sets is increasing, so its probability after trimming is at most twice the
bound in the input lemma. This gives (7) since $m$ grows faster than
$b^{30}(h+2)^{12}$, by the construction of $m$ there.

For this **fixed** $T$, the events in (7) for different placement-block
pairs are independent. Each depends only on its own permutations. Reuse
of physical vertices contributes no randomness to $T$, and no other
permutation can insert an edge on the placement by separation.

There is one choice for which **every** allowed $T$ hits fewer than
$\rho_0 ta/(8b)$ unmarked blocks in total, counted over placements.
Indeed the probability of any failure is at most

```math
2^{N+ta}\exp\left(-\frac{E\rho_0 t a}{8b}\right).
\tag{8}
```

To check the scales, the depth bound gives

```math
\log(1/\rho_0)\le (2060+120u(N))\log b=o(v^2)
```

uniformly as $b$ grows with $\ell>b^{100}$. Here $u(N)=2+u(v)$
and $u(v)=O(\log v)$ for large $v$, while $\log b<v/100$.
Also $am\ge N/(2b)$, $ta\le\sqrt N$ and $h\le\ell$.
Consequently the negative exponent in (8) divided by $N$ is at least

```math
\frac{\rho_0 t}{32 b^{32}(\ell+2)^{12}}\longrightarrow\infty .
```

This proves (8) is less than one. Fix the permutations.

For each allowed $T$, fewer than a $1/b$ fraction of placements have at
least $\rho_0 a/8$ unmarked blocks hit. Also at most $\rho N/w$ of the
private cliques over all placements are entirely pinned, so the fraction
of placements with more than $\rho_0 a/4$ such cliques is at most

```math
\frac{4\rho N}{w t\rho_0 a}\le \frac1b
```

by $w\ge W/(2bt)$ and $aW\ge N/2$. In every remaining placement put
extra pins on the sites of $H$ corresponding to marked blocks, hit
unmarked blocks, and entirely pinned cliques. Even counting overlaps,
(6) gives at most $\rho_0 a$ extra pins.

At least half the placements remain. Together they have at least $N/(4b)$
selectors since $t\le\sqrt N$, more than the pin budget. Choose an unpinned
selector for one of them. There is a maximal independent set $J$ of $H$
avoiding the extra pins for this placement. Take one unpinned member of
the private clique at each $x\in J$ and an avoiding maximal independent
set inside each corresponding block.

The separation properties ensure that the choices within the blocks do
not interfere. The private-clique choices are compatible with those blocks
and one another by independence of $J$. The selector dominates everything
outside this placement and its private copy. Every private clique and
every block at a site outside $J$ in this placement is dominated by
a selected private-clique vertex, by maximality of $J$. Inside $J$ the
selected cliques and blocks are individually dominated. We have a maximal
independent set of the full graph missing $T$, as needed for (2).

## Conclusion

For the requested order $N=n$ take $b=\lceil(u(n)+2)^2\rceil$.
Then $b$ tends to infinity, $u(n)\le\sqrt b$, and (2) gives
$i(G)\ge(1-o(1))n$ and the transversal lower bound (1).

The proof loses a factor $b^{60}$ in the guaranteed pin budget at each step.
In particular, charging fully pinned cliques takes a factor depending on
the space allocated to the smaller graph. The argument gives no positive
constant lower bound on the transversal fraction.
