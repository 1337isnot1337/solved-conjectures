# A sparse-graph criterion for the Erdős–Hajnal property

**Written research theorem for [ProofAtlas rank 93](https://www.proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture).**
The [iterated lift theorem](iterated-lifts.md) removes the separate
wonderfulness hypothesis from the reduction of
[Huang, Ju and Zhou, Lemma 1.12](https://arxiv.org/abs/2606.06258v3).
In particular, for every fixed graph with a leaf whose deletion has
the Erdős–Hajnal property, **purity is equivalent to the Erdős–Hajnal
property**. Purity here is Nguyen's quantitative condition on pairs of
blocks, recalled below. Consequently the Erdős–Hajnal conjecture for
all forests is equivalent to purity for all forests.

A graph has the Erdős–Hajnal property if every nonempty graph of order
$n$ excluding it as an induced subgraph has a clique or a stable set of
size at least $n^c$, for some fixed $c>0$. Say a class has the property
if the same bound holds throughout the class. Hereditary classes are
closed under induced subgraphs. A homogeneous set in this note means
a clique or a stable set. A graph is $y$-sparse if its maximum degree is
at most $y$ times its order, and $y$-restricted if it or its complement
is $y$-sparse. All blocks are disjoint nonempty vertex sets. A pair of
sets is pure if all or none of the cross edges are present.

## Criterion

Let $\mathcal C$ be a proper hereditary class closed under complement.
Suppose that for each sufficiently large integer $a$ there are constants
$d\ge 4$, $b\ge 1$, $c>0$ such that for all
sufficiently small $y>0$, every nonempty $y$-sparse $G\in\mathcal C$ of
order $n$ has at least one of the following outcomes.

1. A homogeneous set of size at least $`(y^d n)^c`$.
2. A $y^4$-restricted induced subgraph of order at least $y^d n$.
3. For some integer $k\ge 1/y$, at least $k$ blocks each of size at
   least $n/k^d$, all pairs complete, or all pairs anticomplete.
4. A pure pair $X,Y$ of sizes at least $y^d n$ and $(1-by)n$ respectively.
5. At least $y^{-a}$ blocks of size at least $y^d n$, each pair complete
   or of edge density at most $y^{8a}$.

**Theorem.** Then $\mathcal C$ has the Erdős–Hajnal property.

The constants and the threshold for $y$ may depend on $a$.
The fifth outcome allows an arbitrary pattern of complete pairs and
bounds only the **average** edge density of each remaining pair.
The exact completeness on the first kind of pair matters.

### Descent through classes

For a hereditary class $\mathcal D$ closed under complement, put

```math
L(\mathcal D)=\{Q:\text{some two-labeled lift of }Q
                   \text{ belongs to }\mathcal D\}.
```

Here a two-labeled lift has the precise meaning in the
[iterated lift theorem](iterated-lifts.md). Start with
$\mathcal C_0=\mathcal C$ and let $\mathcal C_{i+1}$ consist of
$`L(\mathcal C_i)`$ and the complements of its members.
These classes are hereditary, by restricting a lift to the chosen
indices with their two labels and the apex. They are nested, since
the $z$ labels induce the index graph. Each is closed under complement.

For some finite $m$, $\mathcal C_m$ contains no nonempty graph.
Indeed choose a graph $J$ outside $\mathcal C$. A nonempty member of
$\mathcal C_m$ would yield a sequence of $m$ steps ending in
$\mathcal C$, each taking a lift, possibly complementing its input
beforehand. Move these complements across the sequence by changing
the orientation of individual steps. In detail, write the sequence
as $Q_0,\ldots,Q_m$ where $Q_{j+1}$ is a lift of
$Q_j$ or of its complement. Record the choice by $e_j=0$ or $e_j=1$
respectively. Set $s_m=0$ and $s_j=s_{j+1}+e_j$ modulo two.
Replace $Q_j$ by its complement when $s_j=1$. Each new step is now
either an ordinary lift or the operation of complementing, lifting
and complementing back, according as $s_{j+1}$ is zero or one.

Both kinds preserve an induced copy of the input on the $z$ labels.
Take the more frequent kind and skip every step of the other kind
by restricting to those labels. At each retained step restrict the
lift to the previously retained indices, keeping both labels and its
apex. This gives at least $m/2$ consecutive lifts inside the terminal
graph, after complementing throughout if needed. Since $\mathcal C$
is hereditary and closed under complement, taking $m=2N(J)$ contradicts
the iterated lift theorem.

We prove the Erdős–Hajnal property downwards from $\mathcal C_m$. Suppose it holds
with exponent $\gamma>0$ on $\mathcal C_{i+1}$. We show that for
$\mathcal C_i$ we can dispense with outcome 5, allowing a larger
constant $d$ and replacing $b$ by $\max(b,4)$. This is the key step.

### Turning the fifth outcome into one of the first four

Choose an integer $a\ge 6$ large enough for the hypothesis and with
$a\gamma/2\ge 5$. Use the corresponding $d,b,c$, enlarging $d$ so
that $d\ge 4a$. Set $\epsilon=y^a$. Assume outcome 5 holds. If
$n\le y^{-d}$, a singleton gives outcome 2. Otherwise take
$\ell=\lceil 1/\epsilon\rceil$ blocks and let $w=\lceil y^d n\rceil$.
Inside each block choose a uniform $w$-subset independently. On pairs
originally of density at most $\epsilon^8$, the expected sum of the
new densities is at most $\ell^2\epsilon^8\le 4\epsilon^6$.
Fix choices with sum no greater than this. In each part remove vertices
with more than $\epsilon^2 w$ neighbors in any one of the corresponding
sparse parts. By summing their degrees at most $4\epsilon^4 w$ vertices
per part are removed. Keep exactly $W=\lceil w/2\rceil$ vertices
in each part, writing $B_i$ for the resulting blocks. Sparse pairs now
have cross degrees at most $2\epsilon^2 W$ in both directions.
Complete pairs are preserved. The whole union has size at most
$4y^{d-a}n\le yn$ for small $y$.

If some block has at most $yn$ outside vertices of degree strictly
between zero and $W/2$ into it, then at most another $2yn$ vertices
have degree at least $W/2$ into it, by $y$-sparsity of $G$.
Outside refers to vertices outside the whole union. Thus this block
is anticomplete to at least $(1-4y)n$ outside vertices. Its size
is at least $y^d n/2$, giving outcome 4 with the adjusted constants.

Otherwise double counting gives one outside vertex $v$ with these
intermediate degrees on more than $y\ell$ blocks. Choose just
$r=\lceil y^{-a/2}\rceil$ of them, possible for small $y$.
On these indices make $Q$ by declaring the sparse pairs to be its
edges. In each block choose a neighbor $b_i$ of $v$ in $G$. Then in
turn choose a nonneighbor $z_i$ of $v$ in $G$, avoiding the neighbors
of previously chosen vertices in adjacent index blocks. There are
more than $W/2$ candidates and at most $4r\epsilon^2 W<W/2$
exclusions per block. In the complement of $G$ the chosen vertices
with $v$ induce a two-labeled lift of $Q$. In particular the pairs
of $b$ labels across nonedges of $Q$ are nonedges in that complement
because the original pairs were complete in $G$.

Thus $Q\in\mathcal C_{i+1}$, and it has a homogeneous set of size
$t\ge r^\gamma$. On the union of its blocks the maximum degree in
$G$ for a clique of indices, or in the complement for a stable set,
is at most the following fraction of the order of the union.

```math
1/t+2\epsilon^2\le y^{a\gamma/2}+2y^{2a}\le y^4 .
```

This gives outcome 2. The first four outcomes therefore suffice on
$\mathcal C_i$, with $d+1$ in place of $d$ and the indicated change of
$b$. The argument in the next section proves the inductive step and
hence the theorem.

### Sparsification once the fifth outcome is removed

Suppose the first four outcomes hold for all sufficiently small $y$
with constants $d,b,c$ in a proper hereditary class closed under
complement. We give the details to keep track of all scale losses.
Increasing $d$ if necessary is harmless.

For small $y$ and any $y$-sparse graph of order $n$ in the class,
one of these holds for a fixed $D\ge d$.

- A homogeneous set has size at least $`(y^D n)^c`$.
- A $y^2$-restricted induced subgraph has order at least $y^D n$.
- For some $k\ge y^{-1/2}$ there are $k$ blocks of width at least
  $n/k^D$, all pairs complete or all pairs anticomplete.

In fact, repeatedly apply the first four outcomes at $2y$ to a
remainder of order at least $n/2$. The first three give these conclusions
directly since $(2y)^4\le y^2$ for small $y$, increasing $D$ to cover
the factor two in width. In the fourth record $X$ and continue inside
$Y$. This loses at most $2byn$ vertices per step. Thus unless done, one
can record $\lfloor 1/(4by)\rfloor$ blocks, each of size at least
$y^d n$, each complete or anticomplete to all later blocks. Taking the
more frequent kind gives $k\ge y^{-1/2}$ for sufficiently small $y$,
so $D=2d+2$ suffices.

Choose a fixed sufficiently small starting value $y_0$ and apply
[Rödl's theorem as stated in Nguyen, Theorem 2.4](https://arxiv.org/abs/2610.24887v2)
with a graph excluded from the class. In any member of order $n$,
this gives a $y_0$-restricted induced subgraph of order at least
$\delta n$ for fixed $\delta>0$. Fix $A\ge D$ large enough that
$y_0^A\le\delta$. Maintain a $y$-restricted induced subgraph of size
at least $y^A n$, complementing when needed. While $y>n^{-1/(4A)}$,
apply the preceding alternatives to it. A homogeneous set gives at
least $n^{c/2}$ vertices. A restricted subgraph allows replacement
of $y$ by $y^2$ since $A+D\le 2A$. The block outcome gives width at
least

```math
y^A n/k^D\ge n/k^{2A+D}.
```

For sufficiently large $n$ the starting value exceeds the stopping
threshold. If the iteration reaches the threshold, the final $y$ is
at least $n^{-1/(2A)}$, so the final graph has order at least $\sqrt n$.
The greedy bound on independence number in the sparse orientation
gives at least $n^{1/(4A)}/2$ vertices in a homogeneous set.

This proves that every sufficiently large member has a homogeneous
set of polynomial size or a complete or anticomplete family of $k\ge 2$
blocks of width $n/k^{2A+D}$. The conclusion follows by induction
using cographs, the graphs built from singletons by disjoint union and
complete join. Choose $\eta>0$ smaller than $1/(2A+D)$ and small enough
that the homogeneous-set alternatives give at least $n^\eta$ vertices,
including the finitely many smaller orders by using a pair when $n\ge2$.
Each block gives an induced cograph by induction and they combine to
one of order at least $k(n/k^{2A+D})^\eta\ge n^\eta$.
In every cograph the product of clique and independence numbers is at
least its order, by induction on unions and joins. Thus the exponent
$\eta/2$ works.

## Application to leaf deletion

Let $H$ have a leaf $v$ and assume $F=H-v$ has the Erdős–Hajnal
property. We may take $h=|H|\ge3$, since the two-vertex case is immediate.
Let $\mathcal C$ consist of the $H$-free graphs and the complements of
$H$-free graphs. This is hereditary, closed under complement, and
proper since it excludes the disjoint union of $H$ and its complement.

First consider a $y$-sparse $H$-free graph $G$. We include the standard
leaf argument underlying [Huang, Ju and Zhou, Lemma 2.7](https://arxiv.org/abs/2606.06258v3).
By [Bucić, Fox and Pham](https://doi.org/10.1112/blms.70493), $F$ is viral.
Thus for some fixed $D\ge 1$, either there is a $y^4$-restricted set of
size at least $y^{4D}n$, or there are at least
$`(y^{4D}n)^{h-1}`$ labeled induced copies of $F$. In the latter case
fix the images of all vertices of $F$ except the neighbor $u$ of $v$
so that at least $y^{4D(h-1)}n$ choices remain for $u$, by averaging.
Take $X$ to be $\lceil y^{4D(h-1)}n\rceil$ such choices. Take $Y$
outside $X$, the fixed tuple and all its neighborhoods.
For $n\ge y^{-4D(h-1)}$ this leaves at least $(1-(2h+2)y)n$ vertices.
An edge between $X$ and $Y$ would extend the copy to $H$, so this gives
outcome 4. For smaller $n$ a singleton suffices for outcome 2.

Now suppose the class of complements of $H$-free graphs is generalized
nice as in [Huang, Zhou and Zhou, Definition 2.7](https://arxiv.org/abs/2611.01963v1).
Apply that condition at $\epsilon=y^a$ to a sparse member of this class.
The first alternative is outcome 5, since its density exponent is at
least eight. Its other three alternatives are outcomes 1, 3 and 2
respectively, increasing $d$ as necessary. The theorem therefore gives
the Erdős–Hajnal property for $H$. This proves the stated removal of
wonderfulness. Only sparse members of the complementary class needed
the generalized niceness assumption.

## Equivalence for purity

Following [Nguyen, Section 2](https://arxiv.org/abs/2610.24887v2), call $H$
pure if for some $s\ge2$, every $0<\epsilon\le 1/2$ and every $H$-free
graph of order $n>\epsilon^{-s}$ admit at least $1/\epsilon$ blocks of
size at least $\epsilon^s n$ such that, for each pair of blocks, either
every vertex has fewer than an $\epsilon$ fraction of the other block
as neighbors or every vertex has fewer than that fraction as nonneighbors.
The choice can vary with the pair.

If $H$ is pure and $F=H-v$ as above has the Erdős–Hajnal property, use
virality of $F$ and [Nguyen, Lemma 2.8](https://arxiv.org/abs/2610.24887v2)
on the complement of a $\overline H$-free graph, with parameter
$\epsilon=y^{8a}$. This gives either an $\epsilon$-sparse induced
subgraph of order at least $\epsilon^{s'} n$ in that complement,
or at least $1/\epsilon$ blocks of size at least $\epsilon^{s'} n$
there, each pair anticomplete or mutually $(1-\epsilon)$-dense,
for a fixed $s'$. Back in the original graph these give outcome 2
or 5. Together with the sparse $H$-free case, this proves sufficiency.

Conversely, for **any** $H$ with the Erdős–Hajnal property the
polynomial Rödl theorem of Bucić, Fox and Pham gives an
$\epsilon^4$-restricted set of size $m\ge \epsilon^{4D} n$
for a fixed $D\ge1$. Take $s=4D+6$ and $n>\epsilon^{-s}$.
Within this set take $\lceil 1/\epsilon\rceil$ disjoint parts of
size $\lceil\epsilon^2 m\rceil$. They fit because
$`(1/\epsilon+1)(\epsilon^2+1/m)\le(1/\epsilon+1)(\epsilon^2+\epsilon^6)<1`$
for $\epsilon\le1/2$. Their width exceeds $\epsilon^s n$ and
the relevant cross degrees are at most $\epsilon^4 m$, giving purity.

Thus a minimum-order counterexample to Erdős–Hajnal with a leaf
would have to fail purity. The assertion also applies after taking
complements. For forests, a smallest counterexample has an edge
since edgeless graphs have the property by Ramsey's theorem, and
hence it has a leaf. This gives the claimed equivalence for the
whole family.

## Scope

The sparse criterion is sufficient for general forbidden graphs,
including those without leaves. The proofs here do not show its
hypotheses hold in general. Even for forests, proving purity for the
whole family remains a separate task. The leaf argument, polynomial
Rödl and viral equivalences, and purity-to-blockade implication used
above are prior results. The new ingredients in this approach are the
universal iterated lift argument and the descent through hereditary
classes. This is a written research result with no independent review,
Lean verification, or assertion of priority.
