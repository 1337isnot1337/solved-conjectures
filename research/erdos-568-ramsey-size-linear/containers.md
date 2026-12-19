# An ordered-clique bound for the Erdős–Faudree–Rousseau–Schelp question

**Partial progress on [Erdős #568](https://www.erdosproblems.com/568).** The
[original question as recorded at UCSD](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinearTree.html)
asks whether two tests imply Ramsey size linearity. The tree test is
automatic by [Proposition 1](PROOF.md). Suppose throughout that a fixed
graph $`G`$ satisfies the other test

```math
R(G,K_t)\le Ct^2\qquad(t\ge1)
```

for an integer $`C\ge1`$. Write $`n=v(H)`$ and $`m=e(H)`$.
The goal is $`R(G,H)=O_G(m)`$ for every $`H`$ without isolated vertices.
Here are three consequences of the clique test.

1. If deleting at most $`d`$ vertices of $`H`$ leaves maximum degree at
   most $`d`$, then $`R(G,H)=O_C(n d\log(2d))`$. This is within a
   logarithm of the desired bound for regular graphs.
2. More generally, for every $`d`$-degenerate $`H`$ on $`n\ge d`$ vertices,
   $`R(G,H)=O_C(n d\log(2n)\log(2n/d))`$. The maximum degree can be
   arbitrarily large compared with $`d`$.
3. If deletion of $`s`$ vertices of $`G`$ leaves a Ramsey size linear
   graph, then for $`H`$ without isolates and $`m\ge1`$,

```math
R(G,H)=O_G\left(m^{3/2-2^{-(s+1)}}(\log(2m))^{1-2^{-s}}\right).
```

In particular the exponent is strictly below $`3/2`$ for every fixed
$`G`$ satisfying the test, since one can leave just one vertex.
For a minimal counterexample to #568 the bound would be
$`O_G(m^{5/4}\sqrt{\log(2m)})`$. None of these estimates gives
size linearity in general. All logarithms below have base two and
$`d`$ is a positive integer.

## Method and attribution

The embedding rounds, nested lists, backwards count and control of bad
completions below come from [Draganić and Sudakov, *Ramsey Numbers of
Sparse Graphs: The Power of Many Cliques*, v1, §2](https://arxiv.org/pdf/2612.02430v1#page=7).
Their §3.2 places high-degree vertices on an initial clique. Their
Theorem 1.5 gives $`2nR(G,K_{4d})^2`$ for maximum degree $`d`$.
Under the test above this gives $`O_C(nd^4)`$. The first change here
is to vary the number of rounds, keeping the factorial in the count
of ordered cliques. In the second bound we encode an entire failed
embedding by keeping just one list for each of several successive
layers. The third bound combines the first with a red-neighbourhood
induction.

The [Chen–Lin diagonal theorem, v1, Theorem 1.4](https://arxiv.org/pdf/2612.04043v1#page=3)
also applies to fixed $`G`$ by taking a disjoint union with $`H`$.
It gives linear dependence on $`n`$ for fixed degeneracy, with a
coefficient exponential in $`O_G(d^2)`$. The second estimate here is
intended for growing degeneracy.

## Counting cliques

Work in a two-colouring of $`K_N`$ with no red $`G`$.
If $`N\ge Ct^2`$, every $`Ct^2`$-set contains a blue $`t`$-clique.
Counting pairs of such sets and cliques, there are at least

```math
t!\frac{\binom Nt}{\binom{Ct^2}t}
\ \ge\ \left(\frac{N}{eCt}\right)^t
```

ordered blue cliques of size $`t`$. We use the constants
$`A=2eC`$ and $`B=16A`$.

## 1. Long cliques and a small exceptional set

Put $`L=\log(32Ad)`$, $`k=\lceil16dL\rceil`$ and
$`N=\lceil Bnk\rceil`$. When $`n\le k`$ the clique test gives the
claim directly, so suppose $`n>k`$. Let $`h\le d`$ vertices be
exceptional, with maximum degree at most $`d`$ after their deletion.
We have $`N\ge C(k+h)^2`$. Since $`k+h\le2k`$, the count at
$`t=k+h`$ gives at least $`(N/(Ak))^{k+h}`$ ordered cliques.
There are at most $`N^h`$ ordered initial segments of length $`h`$.
Fix one for which the common blue neighbourhood $`U`$ of those $`h`$
vertices contains at least

```math
\frac{N^k}{(Ak)^{k+h}}
```

ordered blue $`k`$-cliques. Take $`U=V(K_N)`$ if $`h=0`$.
We have $`Bk\le2^{3L}`$ since $`k\le17dL`$ and $`L\ge5`$.
In particular $`(Ak)^{h/k}\le2^{3/16}<2`$, so the count implies
$`|U|\ge N/(Ak)^{1+h/k}\ge8n`$.
Map the exceptional vertices to the fixed initial segment. It suffices
to embed the rest inside $`U`$.

For an ordered blue clique $`W=(w_1,\ldots,w_k)`$ in $`U`$ and a list
$`x`$ of vertices in $`U`$, put

```math
A_i(x)=\{u\in U:u\text{ is blue-adjacent to every entry of }
(w_{i+1},\ldots,w_k,x)\}.
```

For each $`y\in U^d`$ use the prefixes $`x`$ of $`y`$ in increasing
order of length, starting with the empty prefix. Let $`S_i(y)`$ be the
first $`A_i(x)`$ of size below $`2n`$, or the empty set if none exists.
These candidate sets are nested. Call $`y`$ bad for $`W`$ if
$`w_i\in S_i(y)`$ for at least $`k-d`$ indices.

For fixed $`y`$, choose $`k-d`$ of those indices and expose the clique
backwards. At a chosen index $`S_i(y)`$ is already determined, so at
most $`2n`$ choices remain. Consequently at most
$`\binom kd(2n)^{k-d}N^d`$ cliques have $`y`$ bad.
If every clique had at least $`(n/d)^d`$ bad lists, the ratio of the
upper to the lower count of bad pairs would satisfy

```math
\begin{aligned}
1&\le \binom kd 2^{k-d}(Ak)^{k+h} d^d(n/N)^{k-2d}
\\ &\le (4A/B)^k (Ak)^h d^d(Bk)^{2d}
\\ &\le 4^{-k}(Bk)^{4d}
 \le 2^{-2k+12dL}<1.
\end{aligned}
```

Fix a clique with fewer bad lists. Call a prefix of length $`j`$
good when it has fewer than $`(n/d)^{d-j}`$ bad completions.
The empty list is good. A good list of length below $`d`$ has
fewer than $`n/d`$ possible next entries that destroy goodness,
by summing the disjoint families of bad completions.

At the start of round $`i`$, give each unembedded vertex the list
$`x`$ of images of its already embedded nonexceptional neighbours in
embedding order. It is active if $`|A_i(x)|\ge2n`$.
Choose a maximal independent set among active vertices. Embed it
one vertex at a time into the corresponding candidate sets,
preserving goodness of all remaining lists. The sets for these
vertices stay valid by independence. Each image must avoid fewer
than $`n`$ used vertices and fewer than $`n`$ further choices,
since at most $`d`$ neighbours need their lists extended.

If any vertex remains after round $`k`$, it was active at most
$`d`$ times by maximality, as every such round embedded a new
neighbour. In every inactive round its candidate set contained
$`w_i`$, since all earlier images are adjacent to the whole
remaining suffix. Every completion of its final list is therefore
bad by nesting. This contradicts goodness since $`|U|\ge n/d`$.
This proves the first estimate.

## 2. Layers and unbounded degrees

Partition $`V(H)`$ into nonempty ordered layers $`P_1,\ldots,P_a`$.
Suppose each vertex in $`P_j`$ has at most $`d_j`$ neighbours in
$`P_1\cup\cdots\cup P_j`$, with integers $`d_j\ge1`$. There is no
restriction on its degree towards subsequent layers. Put
$`S=\sum_{j=1}^a d_j`$. We claim

```math
R(G,H)=O_C(nS\log(2n)).
```

Take $`k=\lceil8S\log(2Bn)\rceil`$ and $`N=\lceil Bnk\rceil`$.
As before we can suppose $`k<n`$. There are at least
$`(N/(Ak))^k`$ ordered blue cliques $`W`$ of order $`k`$.

For each such $`W`$ run the rounds above with $`U=V(K_N)`$ and
no exceptional vertices. Only consider the first unfinished layer
in each round and take a maximal independent set of its active
vertices. Choose arbitrary unused images in the candidate sets.
Here we impose no goodness condition. Suppose this process ends
with some vertices still unembedded for every $`W`$.

The rounds spent on layer $`P_j`$ form a consecutive block, possibly
empty. For each nonempty block retain one vertex that survived to
the start of its last round. If the block finishes its layer, choose
a vertex embedded in that round. Otherwise choose a vertex that
remains at the end. In all but at most $`d_j+1`$ rounds of the block
this vertex was inactive. Indeed, each active round in which it
was passed over embedded a new neighbour in the same layer.

Keep the list of earlier neighbour images seen by this vertex up
to the moment of embedding, or up to the end of the process if
it was never embedded. Its length is at most $`d_j`$. Extend the
list arbitrarily to a tuple $`y_j`$ of length $`d_j`$, allowing
repetitions. Supply any tuple for an empty block. At each inactive
round $`i`$ in the block, $`w_i\in S_i(y_j)`$ by the same nesting
argument as before, now with prefix lengths through $`d_j`$.

There are at most $`(k+1)^S`$ choices of block lengths, $`N^S`$
choices of these tuples and $`2^k`$ choices of the exceptional
rounds. At most $`2S`$ rounds are exceptional. After fixing this
information, expose $`W`$ backwards. There are at most $`2n`$
choices at every nonexceptional round because the relevant
$`S_i(y_j)`$ only depends on the tuple and the suffix. Thus

```math
\left(\frac N{Ak}\right)^k
 \le (k+1)^S N^S 2^k N^{2S}(2n)^{k-2S}.
```

The right side divided by the left is at most
$`4^{-k}((k+1)N^3)^S<1`$, using $`k<n`$,
$`N\le2Bn^2`$ and the choice of $`k`$. This contradiction proves
the layer bound. The argument counts one tuple per layer even
when many vertices fail to finish.

In a $`d`$-degenerate graph, each induced subgraph of order $`u`$
has at most $`du`$ edges. Construct the layers in reverse order
by repeatedly removing all vertices of current degree at most
$`4d`$. This removes at least half the remaining vertices each
time, and once at most $`4d`$ remain it removes them all. Thus we
can take $`S=O(d\log(2n/d))`$, giving the second estimate.

## 3. Interpolation for arbitrary size

For $`m\ge1`$ set $`d=\lfloor\sqrt m\rfloor`$. Delete current
vertices of degree exceeding $`d`$ from $`H`$ until none remain.
This takes at most $`d`$ deletions because
$`(d+1)^2>m`$. Part 1 gives

```math
R(G,H)\le D n\sqrt m\log(2m)
```

for some $`D`$ depending only on $`C`$.

Write $`F_s(m)=m^{a_s}(\log(2m))^{b_s}`$ with
$`a_s=3/2-2^{-(s+1)}`$ and $`b_s=1-2^{-s}`$. Induct on
$`s`$, the base case following by assumption. For $`s\ge1`$
take $`v`$ among the vertices to delete from $`G`$. By monotonicity
$`G-v`$ also passes the clique test. The outer induction gives
$`R(G-v,H)\le E F_{s-1}(m)`$ for a fixed $`E`$.

We prove $`R(G,H)\le\lceil K F_s(m)\rceil`$ for isolate-free
$`H`$ by induction on $`m`$, choosing $`K\ge2`$ below. In a
counterexample colouring on $`N=\lceil K F_s(m)\rceil`$ vertices,
every red neighbourhood is red $`(G-v)`$-free, so the maximum red
degree is less than $`E F_{s-1}(m)`$.

Delete a minimum-degree vertex of $`H`$. Embed the remainder in
blue by the inner induction after setting aside its isolates.
An edgeless remainder needs no induction. Restore the isolates
using arbitrary unused vertices, possible since
$`N\ge 2m\ge n`$. If the deleted vertex cannot be restored, all
unused vertices are covered by the red neighbourhoods of the
images of at most $`2m/n`$ neighbours. Combining this inequality
with the first estimate of this section gives

```math
\begin{aligned}
N &\le n+(2m/n)E F_{s-1}(m),
\\ N^2&\le D\sqrt m\log(2m)(n^2+2mE F_{s-1}(m))
\\ &\le D(4+2E) m^{3/2}\log(2m) F_{s-1}(m)
 = D(4+2E) F_s(m)^2 .
\end{aligned}
```

Here $`n^2\le4m^2`$ and $`F_{s-1}(m)\ge m`$.
Choosing $`K^2>D(4+2E)`$ gives the contradiction.

## A stronger test with logarithmic saving

If $`R(G,K_t)\le Ct^2/\log(2t)`$ for all $`t`$, part 1 gives
$`R(G,H)=O_C(nd)`$ under the same deletion hypothesis. Thus one
gets the desired size-linear conclusion for regular graphs of
arbitrary degree, or whenever $`nd=O(m)`$.

Indeed keep $`k,L`$ unchanged and divide $`A,B`$ by
$`\log(2k)`$ in the rest of part 1. For $`t=k+h`$ the integer
$`R(G,K_t)`$ itself can replace $`Ct^2`$ in the clique count,
and $`R(G,K_t)\le Ct^2/\log(2k)`$. The ratio $`A/B`$ is
unchanged and the other upper bounds in the bad-pair count
only decrease. For $`n\le k`$ use
$`n/\log(2n)\le k/\log(2k)`$ for positive integers $`n\le k`$.
Since $`k/\log(2k)=O_C(d)`$, this proves the assertion.
Part 3 then works with every $`b_s=0`$ as well, since the
factor $`\log(2m)`$ can be dropped at its first step.

## A stronger power assumption

A [nested restriction argument](nested.md) now gives a linear bound for all target degree patterns if the clique bound has exponent five quarters, with a further factor allowed. The quadratic case below remains open.

## Remaining gap

The displayed clique lower bound alone does not pay for all
the unrestricted choices in the backwards count with only a
constant multiple of $`d`$ rounds and
$`N=O_C(nd)`$. Even a log-free maximum-degree estimate would
leave a second issue. A graph can have a dense core together with
many low-degree vertices, so $`n d`$ can greatly exceed $`m`$.
The interpolation above uses just the minimum degree to address
this discrepancy and still loses a power of $`m`$.

## Scope of the literature check, 11 December 2026

The [earlier notes](NOTES.md) are a dated snapshot. The
[question](https://www.erdosproblems.com/568) and its
[proof-claim page](https://www.erdosproblems.com/forum/thread/568/proof-claims)
still supplied no solution. I checked the two recent clique-method
papers cited above and searched for Ramsey size linearity, the
problem number, and its authors, including arXiv, DataCite,
the GitHub trackers and the AI result catalogues. This is a bounded
search. OpenAlex search was rate limited.

An important distinction concerns [#566](https://www.erdosproblems.com/566).
[Howe, Huffman, Kohlmeyer and Kruer, v1, Theorem 1.1](https://hexagonmath.org/pdf/2611.00786v1#page=1)
claim a locally sparse bipartite counterexample in which

```math
R(G,K_{2^{570j}})>2^{1144j-1}.
```

In their stated theorem the ratio to the square of the clique
order exceeds $`2^{4j-1}`$. Thus this announced example fails the
hypothesis of #568. The result above does not rely on the
correctness of their construction. A proof of #568 would still
need a way to use the clique test beyond the local edge inequality.

One obstruction for the present method is that two successive
scales need different common neighbourhoods. Putting the high-degree
part inside one blue clique lets us use the same remaining set for
every other vertex. But if the degree cutoff is much smaller than
$`\sqrt m`$, the exceptional set can be much larger than
$`\sqrt m`$, already beyond what the clique test at linear size
guarantees. In part 2 a long last block can account for nearly
all the rounds. The cost of that block can still depend on the
total number of vertices even if the earlier layers are small.
