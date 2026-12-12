# A multipartite graph with a small hitting probability

**Probability lemma.** Fix a sufficiently large integer $b$. For every
sufficiently large real $X$ there is a graph $F_X$ on $b+1$
independent parts. Call one part the leaves and the other parts the
guards, one part for each color $1,\ldots,b$. The leaves are also
colored, with all colors equally frequent. For some constants
$k_0,p_0,\eta>0$ depending only on $b$ we have the following.

1. The number of leaves $A$ satisfies
   $(1-b^{-10})bX\le A\le bX$. Each guard part has size between
   $k_0 X$ and $66b^{-4} X$. Each leaf color class has size at least
   $k_0 X$.
2. A guard sees leaves only of its own color. For **any** independent
   set of guards at most $16A/b$ leaves have a neighbor in that set.
   In particular every maximal independent set contains at least
   $(1-16/b)A$ leaves.
3. If each vertex is pinned independently with probability $p_0$, the
   probability that the pins meet all maximal independent sets is at most

```math
\exp\left(-\eta X/(\log\log X)^{36}\right).
```

This is the first step in the [linear lower bound](LINEAR-TRANSVERSALS.md).
The point is that $b$ and the pin probability stay fixed. The proof
uses the [forest input](PHASE-SEED.md) and the two separation properties
in [the grid description](LINEAR-TRANSVERSALS.md#a-grid-for-reusing-the-same-vertices).
The grid description is independent of this lemma. All implicit constants
in this proof may depend on $b$.

## Two consequences of the forest input

We first record the properties needed at two different orders.

**Inside a block.** At scale $z$ the input gives a graph $F$ with
$bm$ leaves, in $b$ colors of $m$ each, and $b$ independent guard parts
of $g$ vertices each, one per color. Here $m,g=\Theta_b(z)$ and
$g\le64m/b^6$. All leaves together are independent. A guard sees only
leaves of its own color. For every independent set of guards at most
$2m$ leaves have a selected neighbor. This follows from the
[lift argument](PHASE-SEED.md#conflicts-and-the-lift), including for
a partial independent collection. By the input tail bound a random set
at pin probability $p=b^{-40}$ is a transversal with probability at most

```math
\exp\left(-\Omega_b\big(m/(\log m)^{12}\big)\right).
\tag{1}
```

**On the block indices.** At any sufficiently large order $a$ we also
need a graph $H$ with a set $P$ of designated leaves such that

* $|P|\ge (1-2/b)a$, and the open neighborhood of each vertex of $P$
  is a clique.
* For any independent set $I$ of $H$, at most $2a/b$ members of $P$
  have a neighbor in $I$.
* For a constant $\kappa>0$ depending only on $b$,

```math
\tau(H)>D_a,\qquad D_a=\kappa a/(\log a)^{12}.
\tag{2}
```

Use the **original graph before lifting** in the forest input, with
$z=(1-1/b)a$. Its $m'$ leaves number at least $(1-2/b)a$ and its
total order is at most $a$ by the upper bound on its guard count.
Add independent twins of any one leaf to reach exact order $a$.
Let $P$ consist of the original leaves. All neighbors of one such
leaf lie on its ancestor chain and form a clique. Only guards can
dominate leaves, and the slot bound
[(2) of the input proof](PHASE-SEED.md#conflicts-and-the-lift) gives
at most $m'/b$ original leaves with a selected guard neighbor.

For (2), recall what the [input tail proof](PHASE-SEED.md#tail-estimate)
does before lifting. It finds an **old** maximal independent set avoiding
all damaged old vertices except on an event of probability at most
$\exp(-\Omega_b(a/(\log a)^{12}))$. Damage is independent across old
vertices, with probability $1-(1-p)^b\ge p$. Hence the same upper bound
holds for hitting with independent $p$-pins on the old graph. A fixed
transversal of size $s$ would be contained in those pins with probability
$p^s$. This proves (2) for a sufficiently small positive $\kappa$.
Adding independent twins cannot reduce the transversal number, since old maximal sets
lift by including the whole twin class whenever they contain its original
vertex, and a transversal projects back. This proves all three properties.

## Installing copies

Set $v=\log\log X$. Use the grid of the main proof at parameter $z=v$,
with its notation $L,f,d,Q,M,t,a$. In particular

```math
\log M=O_b(v^2\log v),\qquad
a\ge (1-4/b)M,\qquad
t=\lceil\exp(v^2)\rceil,\qquad
Mt=X^{o(1)} .
\tag{3}
```

Use the first forest consequence at scale $X/M$, so $m=\Theta_b(X/M)$.
Install a copy of $F$ in each block of each placement. Give all leaf parts
the same fixed division into $b$ colors of size $m$. Use independent
uniform permutations within **each leaf color separately** and within
each guard part, independently in all blocks and placements. Include
the extra conflicts of the second separation. Thus the induced graph
on any one placement is the disjoint union of its $a$ blocks.

The leaf coverage argument in the grid description, with
$\gamma=2/b$, shows that at any leaf position at most $2m$ leaves can
have a neighbor in an independent set of grid guards. It applies even
when these guards occur in several placements.

## Additional vertices and colors

Take $H$ from (2) on the $a$ block indices. For each placement $S$
choose any bijection between the sites of $H$ and its blocks. Put

```math
w=\left\lfloor\frac{m}{b^6 t}\right\rfloor\ge\frac{m}{2 b^6 t}
```

for sufficiently large $X$. First specify the following additional vertices,
which will be called *names* before taking colored copies.

* For each placement take a private copy of $H$ with each site replaced
  by a clique of $w$ names. Join two such cliques completely on edges
  of $H$. Join the private graphs for distinct placements completely.
  A private name for site $j$ of placement $S$ sees exactly the grid
  vertices in the blocks of $S$ indexed by **neighbors** of $j$ in $H$.
* Give each placement $aw$ selector names. All selector names form one
  clique. A selector for $S$ sees all private names outside the private
  graph of $S$, and all grid vertices outside the blocks of $S$. It
  sees no other private name or grid vertex.

Replace each name by $b$ independent copies of colors $1,\ldots,b$.
For each prescribed adjacency involving a name, use the following rule.

* To a leaf, keep the edge exactly for **equal** colors.
* To a guard or between copies of two different adjacent names,
  keep the edge exactly for **different** colors.

The grid edges are unchanged. In particular two copies of one name
are never adjacent. All leaves form one independent part. All nonleaves
of any fixed color form another independent part, since even the extra
grid conflicts require distinct colors. In the statement of the lemma the **guards**
comprise both the grid guards and the colored copies of names.
Their edges to leaves respect the same color rule. The leaf count
is $A=bmM$. Each of the $b$ nonleaf parts has size

```math
LMg+2taw\le (64b^{-4}+2b^{-6})mM\le 66b^{-4}X .
```

Its lower bound follows from $g\ge16b^{-6}m$ and
$mM\ge(1-b^{-10})X$. This proves property 1.

## Minimum size

Take any maximal independent set, and consider its selected nonleaves.

**Selectors.** If the selected selector copies use at most one color, they
can dominate at most $m$ leaves at any position. If two colors occur
they must be copies of the same name, since distinct names conflict in
different colors. Every further selector copy must also have this name.
Its placement omits at most $4M/b$ leaf positions, and at all the
remaining positions these selectors dominate no leaves.

**Private names.** If at most one color of private copy occurs,
again at most $m$ leaves per position can be dominated by them.
If at least two colors occur, all selected private copies belong to a
single placement. Indeed any two of different colors have to use the
same placement, and any other copy differs in color from at least one
of them. We may ignore the at most $4M/b$ positions outside that
placement and the at most $2a/b$ blocks whose indices are outside $P$.

At an index $j\in P$, the private names **of this placement** that see
its block before coloring form a clique. This holds because the neighbors of $j$ in $H$ form a clique
and we replaced each by a clique. Thus for two leaf colors there to have
selected private neighbors requires a **single** private name selected in
two colors. The names selected in two or more colors form an independent
set in the graph before coloring. Otherwise two selected copies of
different colors would conflict. Their site indices therefore form an
independent set of $H$. By the second property of $P$, at most $2a/b$
indices in $P$ can be affected by such a name. At every index in $P$
outside this exception at most one leaf color can be dominated by private
copies.

In total the selector and private exceptions cover at most $12M/b$
positions. At every other position the guards dominate at most $2m$
leaves, and the two kinds of additional vertices each dominate at most
$m$. All other leaves must be selected by maximality. There are at least

```math
(1-12/b)M(b-4)m\ge(1-16/b)A
```

selected leaves. Any independent set of nonleaves extends to such a
maximal set and thus can have neighbors among at most $16A/b$ leaves.
This proves property 2.

## Probability of hitting

We first work jointly with the random permutations and independent pins
on every physical vertex at rate $p_0=p/16$. We bound four kinds of failure that together cover the hitting event.
Call a name lost if any of its copies is pinned. These events are
independent for different names and each has probability at most
$b p_0<1/2$.

**Heavy blocks.** Call a block heavy if any of its $2b$ permutation
classes has a pin fraction greater than $p/4$. Each class has size
$\Omega_b(m)$, so a given block is heavy with probability at most
$\exp(-\Omega_b(m))$ by the binomial upper tail. The blocks within
one placement use disjoint vertices. The probability that **some**
placement has at least $D_a/4$ heavy blocks is at most

```math
t 2^a\exp(-\Omega_b(m D_a)).
\tag{4}
```

This estimate uses no independence between placements.

**Other hit blocks.** Condition on the full physical pin set. On a
nonheavy block, pulling the pins back by the permutations produces
independent uniform subsets of the $2b$ classes of prescribed sizes.
Independent pins of rate $p$ can be conditioned
to meet the required counts and trimmed to those sizes. The conditioning
event has probability at least $1/2$ for sufficiently large $X$ by the
binomial lower tail, since the $2b$ classes all have size tending to
infinity and need at most one quarter of their expected count.
The trimmed subsets have precisely the pullback law and hitting is
increasing. By (1), the probability that all maximal independent sets of the block
are hit is at most $\exp(-\Omega_b(m/(\log X)^{12}))$.

The events for different placement-block pairs are independent conditional
on the pins. Indeed the permutations are separate and grid separation
prevents interference. Thus the probability that at least $tD_a/16$
nonheavy blocks are hit across the placements is at most

```math
2^{ta}\exp\left(-\Omega_b\left(
\frac{m t D_a}{(\log X)^{12}}\right)\right).
\tag{5}
```

The bound is uniform in the physical pins, so also holds unconditionally.

**Lost choices.** A private clique of names is lost if all $w$ names
are lost. For a fixed clique this has probability at most $2^{-w}$.
A placement loses its selectors if all $aw$ selector names are lost.
Independence on disjoint name sets shows that the probabilities of
at least $tD_a/16$ lost private cliques in total, or at least $t/4$
placements losing their selectors, are at most, respectively,

```math
2^{ta}2^{-wtD_a/16},\qquad 2^t 2^{-awt/4}.
\tag{6}
```

We may round nonintegral thresholds up in these union bounds.

**Putting the estimates together.** From (2) and (3),

```math
mD_a=\Omega_b(X/v^{36}),\qquad
ta=X^{o(1)},\qquad t/(\log X)^{12}\longrightarrow\infty.
```

Indeed $\log a=O_b(v^3)$ and $ma=\Theta_b(X)$, whereas
$t/(\log X)^{12}\ge\exp(v^2-12v)$. Also $wt\ge m/(2b^6)$.
Hence the sum of (4), (5) and (6) is
$\exp(-\Omega_b(X/v^{36}))$.

Outside these events every placement has fewer than $D_a/4$ heavy
blocks. Fewer than $t/4$ placements have at least $D_a/4$ other hit
blocks. Fewer than $t/4$ have at least $D_a/4$ lost private cliques,
and fewer than $t/4$ have lost their selectors. Choose a placement
satisfying all four requirements.

On its copy of $H$ mark the indices of heavy blocks, other hit blocks
and lost private cliques. There are fewer than $D_a$ marked indices.
By (2) take a maximal independent set $J$ of $H$ avoiding them.
Select **all colors** of one intact selector name for the placement,
and all colors of one intact private name at every site of $J$. Inside
each block indexed by $J$ take a maximal independent set of $F$ avoiding
the pins.

These choices are independent since the selected names did not see each
other or any chosen block before coloring. Different blocks in the
placement do not interfere. Each intended neighbor of a fully selected
name is dominated in every color, since we have both equal and different
colors available. Thus the selector dominates outside the placement and
its private graph, and dominates all other selector names. By maximality
of $J$ the selected private names dominate all the blocks and private
cliques outside $J$ within the placement. They also dominate the other
names in their own cliques. Inside the chosen blocks we used maximal
sets. This gives a maximal independent set missing all pins.

The joint hitting probability is therefore bounded by the sum above.
Averaging over the permutations fixes a single graph with the same
upper bound for independent pins. The part sizes and minimum estimate
held for every choice of permutations. This proves the lemma.
