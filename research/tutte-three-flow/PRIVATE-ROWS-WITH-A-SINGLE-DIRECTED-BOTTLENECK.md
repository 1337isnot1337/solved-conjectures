# Private rows with a single directed terminal bottleneck

**Reviewed research comparison, December 1, 2026.**
This tests a specific proposed continuation of
[DP's invariant freely paired packing](FREELY-PAIRED-COMMON-FIBER-PATHS.md).
There are simple quintic graphs with the exact ordinary minority profile,
a connected binary-atomic cubic change, growing unused attachment rank,
and an actual zero-private row at EVERY physical edge, but the freely
paired directed packing number in the unchanged graph is one. The graph
even admits a displayed nowhere-zero zero-boundary flow. Thus absence of
the prescribed boundary and full criticality, not merely the existence of
private rows, must enter any source argument excluding this bottleneck.

This is not an original seven-owner source, an original weak-set minimum,
or a counterexample to the three-flow conjecture. Unlike BO's fixed-path
half-integrality example, the obstruction here applies to ALL freely
chosen terminal pairs and paths. The private rows below are constructed
on the same physical graph, with no contraction or omitted incidence.

## 1. Two trees and a connected atomic change

Fix an integer $`h\ge2`$. Let T be the complete rooted four-ary tree of
height h, with leaf set A and $`t=|A|=4^h`$. Take copies $`T^+,T^-`$,
identify their corresponding leaves, and keep their internal vertices
disjoint. Their roots are $`r^+,r^-`$. Add one edge
$`e_0=r^-r^+`$. Call the resulting graph U.

Partition A into equal parts P,Q. On A choose a connected simple cubic
bipartite graph K. Such a choice is explicit: index both parts by
$`\mathbb Z/(t/2)\mathbb Z`$ and join $`P_i`$ to
$`Q_i,Q_{i-1},Q_{i+1}`$. The three neighbors are distinct, and the first
two types of edges already form a connected spanning cycle. Put
$`G=U\cup K`$. These edge sets are disjoint. **PB1**

Orient $`T^+`$ away from its root, $`T^-`$ toward its root,
$`e_0`$ from $`r^-`$ to $`r^+`$, and K from P to Q. Call this
orientation D and assign current one to every directed edge. Every
internal tree vertex has physical degree five, including the roots.
Every leaf has two tree incidences and three K incidences. Thus G is
simple, connected and quintic, with

```math
|V(G)|=\frac{5t-2}{3},\qquad |E(G)|=\frac{5(5t-2)}6. \tag{PB2}
```

Every internal vertex of $`T^+`$ has outdegree four; every internal
vertex of $`T^-`$ has outdegree one. A leaf in P has outdegree four, and one in Q has
outdegree one. Hence D has the same ordinary nonpole profile as the
original LG3 table, and its current is a nowhere-zero zero-boundary
$`\mathbb F_3`$-flow. No owner or prescribed pole is inserted. **PB3**

The K current has integer divergence $`3(\mathbf1_P-\mathbf1_Q)`$.
A binary null subset of its edges must use zero or three edges at every
vertex: all three incident currents have the same sign. Since K is
connected, its only binary null subsets are empty and K. Reversing K
therefore gives a second zero-boundary orientation with the same
unchanged edges U, and with the selected ordinary colors on A exchanged.
Both orientations have minority degree one everywhere. **PB4**

## 2. Exact undirected and directed packing counts

U is connected, so its attachment rank with terminal set A is t minus
one. The t/4 parents immediately above the leaves in $`T^+`$ have
pairwise disjoint sets of four leaf children. At each parent select a
path between two of those children. These are t/4 physically
vertex-disjoint undirected A-paths in U. **PB5**

On the other hand, every directed A-path in $`D|_U`$ uses $`e_0`$.
Starting at a leaf, its only outgoing U edge enters $`T^-`$. All
subsequent edges in that tree point toward $`r^-`$. The only way from
there to any leaf is $`e_0`$, followed by downward edges of $`T^+`$.
This also describes a simple directed path from any leaf a to every
distinct leaf b. Its interior contains no leaf. Consequently

```math
\max_{S\subseteq A}\nu_D(S)=1,
\qquad
\nu_D(S)=1\quad(\varnothing\ne S\ne A). \tag{PB6}
```

In particular U is strongly connected. Its strong connectivity and
arbitrarily large terminal attachment rank do not force even two such
paths. This is a common-edge obstruction, not a failure to find a
favorable terminal bipartition.

At each internal U vertex the minority degree is one; every terminal
has one incoming and one outgoing U edge. Thus DP3--DP4 apply. Keep
these exact U outdegrees fixed and keep K fixed. DP7--DP9 show that
PB6 holds in EVERY orientation of this entire integer fiber, even
when the terminal pairing and all paths may be reselected. The global
ordinary selected set, not merely each vertex's degree, is unchanged.
This observation asserts no original weak-set minimum. **PB7**

## 3. A tree extension with prescribed path currents

For bookkeeping, a current assignment on either rooted copy of T is
written using parent-to-child values. In $`T^+`$ these are its actual
directed values x; in $`T^-`$ they are the values y on the oppositely
oriented physical edges. Conservation at an internal vertex in either
copy is the equation

```math
\sum_{\text{children }w}x_{vw}=x_{\text{parent},v},
\qquad
\sum_{\text{children }w}y_{vw}=y_{\text{parent},v}. \tag{PB8}
```

At the roots, the parent value means the common return-edge value z.
If $`\alpha(a)`$ is the K divergence at a leaf, the full leaf equation
is

```math
x_a-y_a=\alpha(a). \tag{PB9}
```

The following extension fact will be used three times. Fix a path L
between two distinct leaves in T and prescribe arbitrary nonzero
$`\mathbb F_3`$ values on all its edges. These values extend to a
nowhere-zero assignment satisfying PB8 at every internal vertex and
having root parent value z=1.

To prove this, let u be the lowest common ancestor of the two leaves.
Give every edge on the root-to-u path value one. At u the two prescribed
child values leave a demand for its other two child values. Two nonzero
elements of $`\mathbb F_3`$ can have ANY prescribed sum, so choose them
accordingly. This works also when u is the root, whose parent value
was fixed to one. At every other internal L vertex, its prescribed
parent and one prescribed child leave a demand for three other child
values. Three nonzero elements can likewise have every residue as
their sum. At an ancestor of u, give its three children off the path
value one. Finally, in every remaining hanging subtree, give all edges
the value on its first edge. This satisfies PB8 because $`4a=a`$ in
$`\mathbb F_3`$. These instructions never assign two values to an edge.
**PB10**

For later use, a tree increment with leaf values $`e_a-e_b`$ is unique:
each internal edge carries the sum of its descendant leaf increments.
It is supported exactly on the a-to-b path, is nonzero at every edge
of that path, has root increment zero, and satisfies homogeneous PB8.

## 4. Every physical edge has a genuine zero-private row

We prove that for EVERY physical edge f there is an assignment
$`\phi_f`$ satisfying

```math
\partial\phi_f=0,\qquad \phi_f(f)=0,\qquad
\phi_f(e)\ne0\quad(e\ne f). \tag{PB11}
```

First let $`f=ab\in K`$, with $`a\in P,b\in Q`$. Give f value zero
and every other K edge value one. Then
$`\alpha=-e_a+e_b`$. Let $`\Delta`$ be the tree increment with those
leaf values. By PB10 choose a nowhere-zero tree assignment y whose
values on its supporting path are exactly $`\Delta_e`$, and whose
root value is one. Put $`x=y+\Delta`$. On the path this is
$`2\Delta_e=-\Delta_e\ne0`$; off it x equals y. Both root values
are one. PB8--PB9 give a full flow with exactly the zero f. **PB12**

Next let f be a tree edge in $`T^+`$. Removing its corresponding edge
from T separates a nonempty proper leaf set from the other leaves.
Connectedness of K supplies an edge $`ab\in K`$ crossing this leaf
cut. Give that K edge value minus one and every other K edge value
one. Its divergence is now $`\alpha=e_a-e_b`$, where
$`a\in P,b\in Q`$. The corresponding increment $`\Delta`$ has a
leaf-to-leaf support path containing f. Prescribe

```math
y_e=\Delta_e\quad(e\in L\setminus\{f\}),\qquad
y_f=-\Delta_f.
```

Extend y by PB10 and set $`x=y+\Delta`$. Exactly at f, x is zero.
Every other x value, every y value and the return value one are nonzero.
The K values remain nonzero, and PB8--PB9 again prove full conservation.
For f in $`T^-`$, use the same K change, the increment with leaf values
$`-\alpha`$, a nowhere-zero x prescribed in the same way, and
$`y=x+\Delta`$. The same calculation applies. **PB13**

Finally let $`f=e_0`$. Set z=0. Give the four root-child edges in T
values $`1,1,-1,-1`$ and extend each of these branches constantly.
This satisfies PB8 with root value zero and every tree edge nonzero.
Use this identical assignment in the two copies, and give every K
edge value one. The leaf differences vanish and K has zero divergence,
so PB9 holds. The return edge is the only zero. This completes PB11.
**PB14**

## 5. What this rules out in the proposed forcing step

The example simultaneously retains simplicity, connected quintic
degree, the ordinary minority profile in both actual states, a
connected binary-atomic cubic change, growing unused attachment rank,
strong connectivity of the unchanged orientation, and the complete
one-zero family PB11 on every physical edge. Its directed freely
paired terminal packing is nevertheless one in the entire common
selected-set fiber.

The original source has more information. Its prescribed seven-owner
boundary is ABSENT, its proper identification quotients are flowable,
and its references belong to the original minimum class. PB3 explicitly
makes the zero boundary present here. Therefore the example does not
admit the original AP argument excluding a coordinate copy that repairs
a private zero: such a repair would simply produce a flow already known
to exist. We do not claim a common AP atomic family, original EC3 cut
profile, original poles, closest opposite branch, or seven-owner ledger.
**PB15**

Accordingly the next positive DP step must use those remaining
simultaneous source conditions, or change the selected set/change
support with an actual original-objective comparison. Attachment rank,
private-row existence, strong connectivity and fixed-fiber optimization
alone cannot supply an unbounded directed packing lower bound. The
construction is a diagnostic for that precise inference, not a new
named-conjecture target or a claimed classification of all obstructions.

## Review status

The author and independent five-flow reviewer read and passed the complete
PB1--PB15 proof at SHA-256
`5d106bba46322facc742b4e3b08486e5e74a2a3e6d090d5a5b741b60163b4cd7`.
Both reopened DP's full integral packing/fiber argument; the author also
reopened AP's actual private-witness convention. The independent review
checked the fixed root-current extension, all three private-row cases,
the physical quintic profile, atomic change and invariant packing one.
It retained the explicit missing absent-boundary/critical/minimum gates.
The distinction from the existing BO fixed-path obstruction is stated
above. The proof uses only the displayed tree recursion and elementary
three-element arithmetic; no external packing theorem is imported.
An auxiliary exact calculation checked all 65 and 265 private rows at
heights two and three. This is a finite cross-check, not the proof of the
uniform construction. No Lean or hosted-render verification is claimed.
