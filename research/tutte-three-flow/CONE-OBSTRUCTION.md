# A closed-cone obstruction for four-port flow tensors

**Partial tensor result, November 29, 2026.** The smallest closed convex
cone containing all four-port 3-flow tensors obtained by deleting a
degree-four vertex from a 4-edge-connected graph is the entire
nonnegative orthant in three dimensions. In particular, no closed convex
cone containing these tensors can have strictly positive inner product
between every two of its nonzero elements. Edge connectivity also gives
no uniform positive lower bound on their normalized inner products.
This does not disprove finite nonvanishing, and does not prove Tutte's
conjecture. Priority for this particular obstruction is unestablished.

The point is specific to the proposed tensor method. Reflection
positivity makes gluing a fragment to its reflected copy a squared norm;
it does not make every mixed gluing positive. The general framework is
due to [Freedman–Lovász–Schrijver](https://homepages.cwi.nl/~lex/files/hom-final.pdf).
The construction below rules out strengthening that observation by a
fixed closed cone with pairwise strictly positive inner products on
four-port signatures alone.

## Convention and finite gadget

Each port has value $+1$ or $-1$, and each internal vertex requires
divergence zero modulo three. Four boundary values must consist of two
of each sign. Reversal identifies them in three pairs. List the counts
for fixed patterns $`(++--),(+-+-),(+--+)`$ as a vector
$`(a,b,c)`$. Two fragments with these port identifications glue with
contraction $`2(aa'+bb'+cc')`$.

Start with a nine-vertex fragment $H$ with vertices $`0,\ldots,8`$
and twenty internal edges:

```text
05 01 04 03 15 18 14 28 24 27
23 26 36 38 45 57 56 68 67 78
```

Its five ordered ports are attached at $`(0,1,3,4,7)`$. Adding one
vertex 9 incident to all five ports gives a simple 5-regular,
5-edge-connected graph. The exact checker verifies all 511 nontrivial
cuts up to complementation. The counts for a prescribed boundary having
one negative port and four positive ports, ordered by the negative
port's position, are

```math
(108,88,68,88,60)=4(27,22,17,22,15).
```

These five counts, and the five reversed prescriptions, are verified
both by tensor contraction and by independent enumeration of all
$2^{20}$ internal orientations.

Take two copies of $H$. Join their corresponding ports at positions
$0,1,3$, leaving positions $2,4$ on each copy as four external ports,
ordered by copy. For the grouped boundary pattern, the minority ports
must coincide on one of the three joined edges. For each mixed pattern,
the two copies have opposite majority signs and minority external ports.
The resulting four-port fragment $K$ therefore has signature

```math
\begin{aligned}
a&=108^2+88^2+88^2=16\cdot1697,
\\ b&=2\cdot68\cdot60=16\cdot510,
\\ c&=68^2+60^2=16\cdot514.
\end{aligned}
```

An independent contraction of the eighteen-vertex gadget verifies this
signature. In particular $`a>b+c`$.

Closing its four ports at a new vertex gives a 4-edge-connected graph.
To prove this, take any nonempty cut shore avoiding the new vertex, and
let its intersections with the two copies of $H$ be $S_1,S_2$.
Each nonempty $S_i$ has cut size at least five in its original
five-port closure. The sum of these cut sizes overcounts by twice the
number of joined edges having both ends in the cut shore. If only one
$S_i$ is nonempty, there is no such edge and the cut has size at least
five. If both are nonempty, there are at most three such edges, and its
size is at least $`5+5-2\cdot3=4`$.

## Series composition and a coordinate-ray limit

View the first two ports as the left pair and the last two as the right
pair. A transfer matrix indexes the left pair by its inward signs and
the right pair by the negatives of its inward signs. In state order
$`++,+-,-+,--`$, the transfer matrix of $K$ is

```math
M=16\begin{pmatrix}
1697&0&0&0
\\ 0&514&510&0
\\ 0&510&514&0
\\ 0&0&0&1697
\end{pmatrix}.
```

Join the right pair of each copy to the left pair of the next copy,
in matching order. For a chain of $k$ copies, tensor contraction is
matrix multiplication, so its transfer matrix is $M^k$. Its four-port
signature is

```math
v_k=16^k\left(1697^k,\ \frac{1024^k-4^k}{2},\ \frac{1024^k+4^k}{2}\right).
```

Every finite $v_k$ has all three coordinates positive. Since
$`1024<1697`$, its normalization satisfies

```math
\frac{v_k}{\|v_k\|_1}\longrightarrow(1,0,0).
```

Each chain still has a 4-edge-connected closure. Indeed, take a nonempty
cut shore avoiding the common closing vertex. Suppose it intersects
$r$ copies nontrivially, arranged in $s$ nonempty runs along the chain.
The cut sizes in the individual four-port closures sum to at least
$4r$. There are at most $`2(r-s)`$ joined edges with both ends in
the cut shore, so subtracting twice this number leaves at least
$`4r-4(r-s)=4s\ge4`$.

Port relabeling realizes every permutation of the three signature
coordinates. Hence the normalized signatures also approach $(0,1,0)$
and $(0,0,1)$. A closed convex cone containing all these actual
4-edge-connected signatures must contain the three coordinate rays,
and therefore their nonnegative span. All signature entries are
nonnegative, proving the stated description of the smallest cone.
Taking chains whose dominant coordinates differ also makes their
normalized mixed contraction tend to zero.

The result rules out a uniform angular margin and the stated closed-cone
strategy. It leaves open a proof using a nonclosed invariant class,
quantitative information depending on the graph, richer boundary data,
or a different contraction inequality. Establishing that every relevant
finite mixed contraction is nonzero remains the missing step.

The stronger finite target that all three coordinates are positive has
an established connection with the conjecture. Kochol's extension
equivalence, stated in [Han–Lai–Li, Theorem 1.3](https://lijiaao-dm-nk.com/pdf/pub/Jiaao06_4trees3flow_JGT2018.pdf),
says that the 3-flow conjecture is equivalent to extension of every
admissible orientation at every vertex of every 4-edge-connected graph
whose degrees are four or five. Our chain closures belong to this
class. Thus their highly unequal positive entries do not suggest a
finite counterexample to extension; they show why a graph-independent
positive margin cannot establish it.

## A sufficient positive-contraction theorem

There is also a positive conclusion for an explicitly checkable class.
Let $Q$ be any connected loopless 4-regular multigraph. Replace each
vertex $v$ by a four-port fragment $F_v$, and join its ports according
to the edges of $Q$. Suppose all six balanced boundary assignments
have positive counts in every $F_v$. Then the resulting tensor
contraction is strictly positive, regardless of the complexity of $Q$
or the port orderings. This is a sufficient construction criterion,
not a claim that every graph has such a decomposition.

For proof, choose an Eulerian orientation of $Q$, which exists because
every degree is even. It prescribes two inward and two outward signs at
each fragment, so each fragment admits at least one compatible internal
orientation. These choices glue to a nowhere-zero 3-flow. More precisely,
if $h_v$ is the boundary tensor of $F_v$, the contraction is

```math
Z=\sum_{D\text{ Eulerian orientation of }Q}
       \prod_{v\in V(Q)}h_v(\sigma_v(D))
  \ \ge\ 2\prod_{v\in V(Q)}\min_{\sigma\text{ balanced}}h_v(\sigma)>0.
```

Indeed, every flow on the expanded graph restricts to a balanced
four-port assignment at each fragment and hence to an Eulerian
orientation of $Q$. Conversely the displayed summands count all
independent internal choices. An Eulerian orientation and its reversal
give the lower bound.

Taking each $F_v$ to be any chain of $k_v\ge1$ gadgets above makes
the hypotheses finite and explicit: its minimum boundary count is
$`16^{k_v}(1024^{k_v}-4^{k_v})/2>0`$. All vertices of the expanded
graph have degree five. This supplies arbitrarily large examples with
arbitrary 4-regular quotient topology and a proved nonzero contraction.

If $Q$ is 4-edge-connected and each fragment's four-port closure is
4-edge-connected, the expanded graph is also 4-edge-connected.
Here is a cut proof. A cut partially crossing a fragment, with $k$
ports on one side and $c$ internal crossing edges, satisfies
$`c+k\ge4`$ and $`c+4-k\ge4`$; hence $`c\ge2`$.
Two partially crossed fragments already contribute four cut edges.
A cut crossing no fragment is a cut of $Q$. With exactly one partially
crossed fragment, let $A$ and $B$ be the fully included and fully
excluded quotient vertices. If either is empty, the fragment's closure
inequality applies directly. Otherwise let $q$ count quotient edges
between $A$ and $B$, and let $t_A,t_B$ count their edges to the partial
fragment. Then $`t_A+t_B=4`$ and the two quotient cuts give
$`q+t_A\ge4`$, $`q+t_B\ge4`$. Thus $`q\ge2`$, which together
with the fragment's $`c\ge2`$ proves the claim.

## Reproduction

```sh
python3 research/tutte-three-flow/cone_boundary.py
```

[The checker](cone_boundary.py) verifies the primitive cut and count
certificates, the composed signature, and the displayed matrix powers
for $`k=1,\ldots,20`$. The cut-sum and eigenvalue arguments above prove
the claims for every positive integer $k$.
