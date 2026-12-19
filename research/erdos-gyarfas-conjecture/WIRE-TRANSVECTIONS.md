# Testing a simultaneous exchange by a product of transvections

Research note for [Erdős #64](https://www.erdosproblems.com/64),
[issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. This gives an algebraic test for the remaining
exchange problem. It does not prove that the test must succeed in
all sufficiently dense diagrams. No independent review or formal
verification.

## Two matchings and ordered contacts

Use the short blocks and disjoint exterior tripods of
[the common-arc note](ORDERED-TRIPODS.md). An exchange must preserve
the edges between blocks and give one simple cycle. The path case
uses the usual extra closing edge. From
[eg20's exposure lemma](https://github.com/1337isnot1337/solved-conjectures/blob/8d6fcc317ba87e8021dcc66e7e7588b3faaea94a/research/erdos-gyarfas-conjecture/DETOUR-MATRIX-EG20.md)
we may, under the no-exchange hypothesis, split each block into two
lists directed **inward** from its ends. Along each list, tripod names
occur in one common order. An empty list is allowed. The results
below apply to any such ordered model.

Call the lists wires. There are $`2k`$ wires for $k$ blocks. Their
initial ends are joined by the matching $J$ of protected connections,
their final ends by the matching $L$ of middles of blocks. The
union $`J\cup L`$ on wire names is one circuit. At the time of a
tripod we may ignore it or allow the passage between any two of its
three tips. Once a pair is allowed, the third tip is unused in this
test. Equivalently the input is any ordered list of possible links
between distinct wires, with private link interiors. The order of
links along every wire must be the indicated order, with no further
condition on coincidences of wire pairs.

Choose some of the allowed links. On a wire start with the initial
segment retained and toggle retention at each chosen link incident
there. At each final pair in $L$ the two final states must agree.
Retain that middle exactly if both its states are retained. With
this rule the inserted links and retained arcs are a disjoint union
of circuits containing all of $J$. We seek one circuit using at
least one link. For the tripod application the chosen passages
then give a strict length gain by the exchange rule.

## A polynomial test

Work in characteristic two. Assign an arbitrary direction to each
allowed link. A link $e$ from wire $j$ to wire $i$ gives the matrix
$`I+x_e E_{ij}`$, with the usual single-entry matrix unit and a
separate indeterminate. Form their product $T$, **earliest on the
right**, acting on column vectors. Let $W$ be symmetric with an
independent diagonal $`d_i`$, entries $`w_f`$ on each pair $f$ of
$L$ and zeros elsewhere. For a symmetric matrix $K$ define

```math
 {\cal H}_J(K)=
 \sum_{P:\ P\cup J\ \text{one circuit}}\ \prod_{\{i,j\}\in P} K_{ij},
```

where $P$ ranges over perfect matchings and coincident edges are
counted with multiplicity in the circuit test.

**Theorem.** There is no connected nonempty exchange if and only if,
for every choice of directions, as a polynomial,

```math
          {\cal H}_J(T^\top W T)=\prod_{f\in L} w_f .
```

This keeps all the wires, including the two halves of each block
with opposite directions along the original circle. The determinant
approach of eg20 motivates the test. The proof uses two colors so
that the single-circuit count remains visible after multiplying
many local matrices.

### Proof

A transversal $S$ of $J$ takes one end of each pair. Fix one
particular wire $u$ in advance. With complements taken in the full
set of wires,

```math
 {\cal H}_J(K)=\sum_{S:\ u\in S}\det K_{S,\bar S}
```

over transversals. In fact a matching with $c$ components together
with $J$ occurs $`2^{c-1}`$ times, from the colorings with opposite
colors on each edge and one fixed color at $u$.

Apply Cauchy–Binet to each minor of $`T^\top W T`$ and to the
individual factors of $T$. Think of a first set of particles,
colored orange, initially on $S$, and a second set, colored green,
initially on $`\bar S`$. Each color separately occupies a set of
wires. Two particles at a wire must have different colors. At a
transvection of direction $`j\to i`$, each color may stay put or
move one particle of that color from $j$ to $i$, provided the target
does not yet have that color. Each moved particle contributes
$`x_e`$. These are exactly the nonzero minors of the transvection.
At the end multiply by $`\det W_{A,B}`$, where $A,B$ are the
resulting sets of the first and second colors.

Fix a monomial in the $`x_e`$ variables. Its exponents are zero, one
or two. Thus it determines the **number** of particles at each wire
at every step, starting with one at each wire. Reject any impossible
counts. Select just the links with exponent one. A segment of wire
has one particle precisely when it is retained. A move of two
particles can only exchange a doubly occupied wire and an empty
wire. Neither segment at either side of this event is retained there.

At a final pair $`f=\{a,b\}`$ the numbers of the two colors must
be equal in that pair for the final minor to be nonzero. Thus
both wires have one particle, of opposite colors, or both have
even occupancy. In the first case the factor is $`w_f`$. In the
second case the factor is one if both wires are empty, $`d_i`$ if
just $i$ has both particles, and $`d_a d_b+w_f^2`$ if both have
both particles. These factors are nonzero polynomials independent
of the colors on the retained segments.

There is exactly one color choice to propagate across a selected
link once the color of one incident retained segment is specified.

- If it sends the single particle into an empty wire, or sends
  from a double to a single, the two retained segments have the
  same color.
- If it sends from a single to a single, or from a double to an
  empty wire, they have opposite colors.

Equivalently the color changes across a link just when the two
retained segments both point into it or both point out. The same
rule holds at $J$ and at retained pairs of $L$, where the colors
must differ. Consequently the colors on any complete retained
circuit simply encode a choice of direction around that circuit.
There is no consistency obstruction. For fixed occupancies, every
such coloring determines the particle history since an empty or
double wire carries no further choice. There are $`2^{c-1}`$
histories after fixing the color at $u$. Only one-circuit terms
survive. With no selected links no double move is possible, so
the constant term in the link variables is exactly the stated
product.

Conversely suppose a connected nonempty exchange is given. Pair
the first and second selected tips on each wire, the third and
fourth, and so on, leaving a possible final singleton. These pairs
and the selected links make paths and even circuits alternating
between the two types of edges. Orient each such component along
itself. Use the resulting directions on the selected links,
arbitrary ones elsewhere. Take their square-free monomial. In each
pair on a wire one link enters and the other leaves, so the
occupancy begins at one, goes to zero or two, then returns to one.
An unpaired last link only makes the first change. The prescribed
agreement across every final pair holds by the exchange rule.
The one circuit therefore gives a nonzero coefficient. This proves
the converse.

## Two ways to contradict the identity

A **cut of pairs** partitions the wires into two nonempty unions
$A,B$ of pairs of $J$. If $`K_{A,B}`$ has rank at most one then
$`{\cal H}_J(K)=0`$. Indeed in each contributing circuit remove the
crossing edges. Take the resulting path on the $A$ side containing
a fixed vertex there. Reconnect its ends to the same two ends in
$B$ in the other order. This reverses that path in the circuit
and is a fixed-point-free involution. Each matched pair of terms
has equal weight by the vanishing two-by-two minor. This argument
also gives zero when one of the two weights vanishes.

Thus it suffices to specialize $T,W$ over any characteristic-two
field with all $`w_f\ne0`$ so that such a cut has rank at most one.

**Growth from one protected pair.** Start with a nonempty subset
of the two wires in a fixed pair of $J$, assuming $`k\ge2`$. Process
links in order. Across a link from an occupied wire one may toggle
membership of the other wire or do nothing. If the final set is a
union of pairs of $L$, there is a connected nonempty exchange.

Indeed write $v$ for the initial binary indicator. These updates
are transvections acting on $v$, with weights zero or one, giving
the final indicator $`Tv`$. Set all $`w_f=1`$. At every pair of
$L$ put both diagonal entries equal to one, so $`W Tv=0`$. Thus
$`T^\top W T`$ annihilates $v$ and the cross matrix at the initial
pair has rank at most one. The right hand side is one, a
contradiction. For a three-tip event one may use any one of its
three pairs for the update.

This last growth test is only sufficient. The algebraic identity
quantifies over the choices of pair, direction and matrix entries.
Finding a useful specialization uniformly at superlinear density
remains open here.

## A necessary rank inequality for all unions of pairs

Let $B$ be the $`k\times 2k`$ matrix adding the two coordinates on
each pair of $L$. Put $`X=BT`$ and specialize $`W=B^\top B`$.
For every $T$ as above, including every numerical specialization
over a field of characteristic two, absence of a connected exchange
implies

```math
 1=\sum_{S:\ u\in S} \det X_S\, \det X_{\bar S},
```

where $S$ is again a transversal of $J$ and subscripts select
columns. This follows by factoring each square minor of
$`X^\top X`$ in the transversal formula.

For every nonempty proper union $A$ of $r$ initial pairs we must
therefore have

```math
                     \mathop{\mathrm{rank}} X_A\ge r+1.
```

Indeed at rank below $r$ all terms vanish. At rank $r$, choose
coordinates so the columns in $A$ have only their first $r$ entries
possibly nonzero. This changes the sum by a nonzero scalar. Each
determinant now factors into the corresponding minor on $A$ and
the minor on its complement using the last $`k-r`$ rows. Swap the
chosen ends on all pairs of whichever part does not contain $u$.
This is a fixed-point-free pairing of the terms, preserving the
product. This proves the strict inequality. It includes the growth
test at $`r=1`$ and, using all but one pair, a dual test from the
other end.

For example, number the wires from zero and use consecutive pairs
of $L$ beginning with $`(0,1)`$. Use consecutive pairs of $J$
beginning with $`(1,2)`$, wrapping at the end. With eight wires and
two successive links both between 0 and 4, taking both links gives
a connected exchange. The two links alone do not let a nonempty
subset of one initial pair grow into a union of final pairs.
Indeed a changing set must start with 0 or 4. Its initial pair
is then disjoint from both 1 and 5 and these two wires can never
enter. A nonempty subset of one initial pair is not already a
union of final pairs.

## The one-direction case

Suppose all contacts on each block occur on the same half when
the blocks are oriented around the cycle. Call the active halves
the forward wires and use the same block numbers for both sets of
halves. The other halves can be empty. Let $T_0$ be the transvection
product on the forward wires. With the diagonal of $W$ zero and
all $`w_f=1`$, the effective matrix between the two sets is
$`T_0`$ up to transposition. Contracting $J$ in a contributing
matching gives a directed Hamilton cycle. For clarity take block
$i$ to have its forward half pointing out of the gap immediately
before it, and its other half joined by $J$ to forward half $`i+1`$.
Then no connected exchange implies

```math
     \sum_{\pi\ {\rm one\ cycle}}
           \prod_i (T_0)_{\pi(i)-1,i}=1
```

with indices reduced cyclically. Thus if the shifted matrix of
entries $`(T_0)_{j-1,i}`$ can be made block triangular on a
nontrivial partition, the desired exchange exists. In particular
it suffices to send one basis vector indexed by $i$ to the one
indexed by $`i-1`$. The rank inequality for multiple pairs puts the
same obstruction on moving any proper nonempty coordinate subspace
to its backward cyclic shift. The order restriction on the
transvections matters for such transfers.

## Sources, scope and finite checks

The motivation is [eg20's symmetric determinant](https://github.com/1337isnot1337/solved-conjectures/blob/8d6fcc317ba87e8021dcc66e7e7588b3faaea94a/research/erdos-gyarfas-conjecture/DETOUR-MATRIX-EG20.md).
Eg20 independently noted the Hamiltonian coefficient for an
endpoint matrix of maximal nullity. This argument realizes an
ordered product of transvections and treats the two inward halves,
arbitrary directions and the square terms directly. The cancellation
by the number of components is standard, compare
[Cygan et al., Cut and Count](https://arxiv.org/abs/1103.0534)
and [Björklund and Husfeldt, directed parity](https://thorehusfeldt.com/wp-content/uploads/2010/08/pdhc.pdf).
See [Curticapean, Lindzey and Nederlof](https://arxiv.org/abs/1709.02311)
for the matchings connectivity matrix. Its rows concern the same
single-circuit pairing condition. The rank inequality above concerns
a different matrix of ordered transfers.

Further overlap search, 12 December 2026 UTC. Queries included
“transvection” with “Hamiltonian cycles”, “Hamilton cycle”, “matching
connectivity”, “characteristic two”, “Cauchy Binet”, “temporal graph”
with “two trees”, and “Hamiltonian” with “cut and count”. Checked
GitHub issues, repositories, commits and code, the project branches
and current drafts, [Hexagon Math](https://hexagonmath.org/api/v1/works?q=Hamiltonian%20cycle),
[DataCite](https://api.datacite.org/dois?query=%22matching%20connectivity%20matrix%22),
[Zenodo](https://zenodo.org/api/records?q=%22matching%20connectivity%22&size=20),
[OpenAIRE](https://api.openaire.eu/search/publications?keywords=counting%20Hamiltonian%20cycles%20parity&format=json&size=50)
and arXiv. [N. Ouskof, v1.0](https://doi.org/10.5281/zenodo.22847340)
discusses state and decision complexity of matching connectivity.
[V. Tulsyan, Hamiltonian](https://hexagonmath.org/pdf/2610.00672v1)
and [Eulerian](https://hexagonmath.org/pdf/2611.00088v1) discuss
counting algorithms under additional algorithmic assumptions.
[Casteigts et al.](https://arxiv.org/abs/2011.03738) study sharp
thresholds for random temporal graphs including pairs of time-ordered
trees. We do not assume random ordering. Searches are bounded and
there is no priority claim.

[Finite checks](check_wire_transvections.py) enumerate symbolic
polynomial terms directly and compare to a separate tracing of
retained circuits. They cover all three-link lists on two blocks,
plus 40 seeded four-link lists each on three and four blocks, with
links between distinct blocks. Of 144 diagrams, 100 have a nonempty
connected choice and 86 pass the binary growth test. The comparison
covers all 1,792 direction lists and 3,382 nonzero polynomial terms.
This is a finite check of the transfer.
