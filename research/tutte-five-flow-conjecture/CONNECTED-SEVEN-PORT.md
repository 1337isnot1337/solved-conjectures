# Connected seven-port caps constrain a genuine marked shore

**Supporting research, November 30, 2026.** Every connected cubic-tree
cap pairs positively with the full seven-port tensor of an opened
marked shore in the actual cross-smoothed counterexample core. This
excludes the saved nonlinear raw tensor and, with an exact finite
rank certificate, every deterministic extension keeping its existing
output choices. Arbitrary coupled shore responses remain unclassified;
the 5-flow conjecture and a further core reduction remain open.

## Connected-tree positivity uses the actual graph

Use the [genuine cross-smoothed core](PLATEAU-COMPONENTS.md#cross-smoothing-gives-a-smaller-rigid-exact-five-graph)
$`K`$ of a smallest bridgeless cubic counterexample $`G`$. Thus
$`|V(K)|=|V(G)|-2`$, $`K`$ is cyclically five-edge-connected and has
girth at least ten. Let $`B\mid C`$ be a cyclic five-cut and let the
artificial marked edge $`p`$ lie wholly in $`B`$. Open $`p`$ to form
$`J=K[B]-p`$, keeping its two half-ports and the five original ports.
Write $`X_J\in W_7`$ for its full extension-count tensor, including
every charged row.

The [five-cut and seven-port lemmas](PLATEAU-COMPONENTS.md#five-cut-marginals-in-the-actual-cross-smoothed-core)
give that $`K[B]`$ is connected and bridgeless, so $`J`$ is connected.
Every bridge of $`J`$ separates the two half-ports of $`p`$: adding
$`p`$ must heal it in $`K[B]`$. No assumption that the marked
endpoints avoid the original cut ports is needed.

**Connected-cap lemma.** For every connected cubic tree $`F`$ with
seven labeled ports,
```math
 \langle X_J,T_F\rangle>0.
```
To prove this, glue the ports of $`F`$ to $`J`$. Every nonbridge edge
of $`J`$ is already on a cycle. Its bridges are healed by the
connected cap, which joins the marked half-ports on their two
shores. Every internal cap edge separates two nonempty port sets;
connected $`J`$ joins their attachment vertices, putting that edge
on a cycle. The same argument with another cap port handles a glued
port edge. Coincident attachment vertices, loops and parallel edges
cause no problem. The closure is therefore connected, cubic and
bridgeless. Its tree cap has five internal vertices, and
```math
 |B|+5\lt |B|+|C|+2=|V(G)|,
```
since the cyclic shore $`C`$ has at least ten vertices. Minimality
of $`G`$ supplies the required flow. In particular this test remains
valid when $`J`$ has bridges.

## A path cap excludes the saved raw nonlinear tensor

Write $`D_\pi`$ for the partition indicator. On original ports
$`1,\ldots,5`$ and marked half-ports $`6,7`$, put
```math
 A=D_{17\mid23456}-D_{17\mid26\mid345},\qquad
 C=D_{16\mid27\mid345},\qquad X=A+C.
```
Both summands are actual nonnegative graph tensors. For $`A`$, take
a wire $`17`$ disjoint from an edge $`uv`$, with ports $`2,6`$ at
the cubic $`u`$ and ports $`3,4,5`$ at the quartic $`v`$. The edge
$`uv`$ is nonzero precisely when $`x_2+x_6\ne0`$, giving the
displayed difference. For $`C`$, take wires $`16,27`$ and the
three-star $`345`$. The supports are disjoint: a common row would
give $`x_1=x_2`$ and $`x_6=x_7=-x_1`$, making the $`A`$ internal
edge zero.

On the selected balanced slice $`(b,q,-q)`$, this is the previously
saved response $`q=b_1`$ when $`b_1+b_2\ne0`$ and $`q=b_2`$
otherwise. Here the entire raw tensor is essential.

Take the five-vertex cubic path with port groups, in order,
```math
 (1,7)\mid2\mid6\mid5\mid(3,4).
```
Its four internal values are nonzero exactly when the sums on
$`17,127,1267,34`$ are nonzero. Total conservation makes the third
condition equivalent to nonzero sum on $`345`$. Every $`A`$ row
has zero sum on $`17`$; every $`C`$ row has zero sum on $`345`$.
Thus $`\langle X,T_F\rangle=0`$, contrary to the connected-cap
lemma. The full raw $`X`$ cannot be the tensor of such a genuine
opened shore. A graph with the same selected diagonal response may
have additional off-diagonal states; this argument does not exclude it.

## Partial-sum support factors in at most seven legs

The [partition-space model](GRAPHIC-PATH-FACE.md#conventions-and-the-finite-linear-certificates)
identifies $`W_b=(V^{\otimes b})^{S_5}`$, where $`V`$ is the
four-dimensional standard representation. To see equality, color
equality tensors span the permutation invariants, by inversion on
the lattice of equality patterns. Projecting every leg to $`V`$
commutes with the group action and spans its invariant tensors.
Singleton blocks project to zero; Fourier transformation of the
remaining blocks gives nonzero multiples of the partition indicators.

Suppose $`b\le7`$ and $`T\in W_b`$ is supported on
$`\sum_{i\in I}x_i=0`$ for a nonempty proper subset $`I`$. Then
```math
 T\in W_{|I|}\otimes W_{|I^c|}.
```
Indeed the support condition is invariance under the color-translation
five-cycle on the $`I`$ legs alone. Conjugation by diagonal $`S_5`$
gives every five-cycle there, hence partial $`A_5`$. Combining this
with global $`A_5`$ gives independent $`A_5`$ actions on both sides.
Each side's invariant space decomposes into trivial and sign
summands under $`S_5/A_5`$. The global odd action leaves only
trivial tensor trivial and sign tensor sign. One side has at most
three legs, where the sign summand is zero: $`V^{\otimes r}`$
embeds in the permutation module on ordered $`r`$-tuples of five
colors, and every tuple with $`r\le3`$ has an odd transposition in
its stabilizer, exchanging two unused colors. Only separate
$`S_5`$ invariants remain. This complex-representation argument
descends to the real tensor spaces.

For $`I=\{1,6,7\}`$ the first factor is the one-dimensional
three-star space. Any nonzero complementary row therefore supplies
all three nonzero pairs $`(x_6,x_7)`$ with sum $`-x_1`$, with equal
values. This is tensor factorization, not graph separation.

## The entire fixed-output space has a connected-tree annihilator

For a raw five-boundary $`b`$ put $`\beta=\sum_i b_i`$. The tensor
$`X`$ has one supported output pair in every row except
$`\beta=b_1`$, where the row is empty. Allow only that output in
each old nonempty row, but all three possible outputs in each old
empty row. The subspace of $`W_7`$ with this allowed support has
the following nine-element basis:
```math
 X,\quad C,\quad
 D_{17\mid2i6\mid jk}\ (i=3,4,5),\quad
 D_{167\mid2345},\quad
 D_{167\mid2i\mid jk}\ (i=3,4,5),
 \qquad \{i,j,k\}=\{3,4,5\}.
```
Every listed tensor has the required support. The
[exact checker](verify_connected_seven_port.py) normalizes $`x_1=1`$
and obtains $`819`$ seven-port states, $`162`$ partition columns,
and $`459`$ forbidden rows. Their restriction matrix has rank
$`138`$ modulo $`1009`$, while the nine displayed vectors have
rank nine modulo that prime. The invariant dimension is
```math
 \dim W_7=\frac{4^7+10\cdot2^7+20-44}{120}=147.
```
Reduction modulo a prime can only decrease an integer matrix's
rank, so the support subspace has dimension at most nine over
$`\mathbb Q`$ or $`\mathbb R`$. The nine independent supported
vectors prove equality. This is an exact finite rank certificate,
not a numerical feasibility conclusion.

In fact the entire nine-dimensional space has a common connected-tree
annihilator. Use the five-vertex cubic path with successive port groups
```math
 (1,7)\mid6\mid2\mid5\mid(3,4).
```
Its four internal edges require nonzero sums on $`17,167,1267,34`$;
total conservation makes the third requirement equivalent to a nonzero
sum on $`345`$. The $`17`$ split kills the first graphical summand of
$`X`$ and all three $`D_{17\mid2i6\mid jk}`$ terms. The $`345`$ split
kills $`C`$, the other summand of $`X`$. Finally the $`167`$ split
kills all four remaining basis vectors. Thus every vector in this
space vanishes pointwise on the cap support. The checker verifies
this for all nine basis vectors and the cap's $`243`$ normalized states.
Connected-tree positivity excludes every such fixed-output completion
as a genuine opened-shore tensor, even when its previously empty raw
rows have several supported outputs. No determinacy assumption on
those rows is needed.

This does not force an arbitrary shore tensor to keep $`X`$'s old
outputs. General partially overlapping responses and a
response-preserving reduction remain open.

## A deterministic shore gives a mirror counterexample

Call a tensor **raw deterministic** if every fixed assignment on
ports one through five has at most one nonzero output pair on
ports six and seven. This includes every charged row. For a real
$`T\in W_7`$, extend the entries by zero off total conservation and
form its $`16\times1024`$ matrix $`M`$, with output pairs indexing
rows. Raw determinacy implies
```math
 MM^*=cI_{16},\qquad c\ge0,
```
with $`c>0`$ unless $`T=0`$. Indeed, the invariant-tensor identification
above makes $`M`$ an intertwiner from the dual of $`V^{\otimes5}`$
to $`V^{\otimes2}`$, so $`MM^*`$ commutes with the output action.
Raw determinacy makes it diagonal. In the orthonormal nonzero-frequency
basis, the color transposition exchanging zero and one acts by
```math
 U_{ij}=\delta_{ij}
       -\frac{(1-\zeta^{-i})(1-\zeta^j)}5,
 \qquad \zeta=e^{2\pi i/5},\quad 1\le i,j\le4.
```
Every off-diagonal entry is nonzero, and every diagonal entry is
$`1-(2-2\cos(2\pi i/5))/5>0`$. Thus $`U\otimes U`$ is entrywise
nonzero, and a diagonal matrix commuting with it is scalar. For
an actual count tensor, $`c`$ is an integer sum of squares.

Now let $`B\mid C`$ be a genuine cyclic five-cut of the actual
cross-smoothed core $`K`$, with the artificial mark $`p`$ wholly in
$`B`$, and put $`J=K[B]-p`$ as above. Assume $`X_J`$ is raw
deterministic. It is nonzero because $`K`$ is flowable. Glue two
copies of $`J`$ along their corresponding five original cut ports,
leaving the four marked half-ports open. Their tensor is
```math
 \begin{aligned}
 F(t,s,u,v)
 &=\sum_b X_J(b,t,s)X_J(-b,u,v)
 \\&=\sum_b X_J(b,t,s)X_J(b,-u,-v)
 \\&=c\,\mathbf1_{t+u=0}\mathbf1_{s+v=0}.
 \end{aligned}
```
The second equality is global flow negation. Attach one new cubic
vertex $`a`$ to the two port-six halves and another $`d`$ to the two
port-seven halves, and join $`a`$ to $`d`$. The displayed tensor
forces the joining edge to zero, so the resulting cubic graph
$`G_B`$ has no nowhere-zero five-flow.

The graph $`G_B`$ is connected and bridgeless. Each nonbridge of
$`J`$ already lies on a cycle. Every bridge of $`J`$ separates its
two marked half-ports, so the route through $`a,d`$ heals that
bridge. Each original-port cross-copy edge lies on a cycle through
another such edge and paths in the two connected copies of $`J`$.
Finally the new joining edge and spokes lie on cycles through a
path between the marked endpoints in a copy of $`J`$. These
arguments allow coincident port attachment vertices and parallel
edges. Since
```math
 |V(G_B)|=2|B|+2,
 \qquad |V(G)|=|B|+|C|+2,
```
minimality of $`G`$ excludes raw determinacy whenever $`|B|\lt|C|`$.

At equal size the same conclusion holds if $`J`$ has a bridge
$`g`$. Its shores $`S,T`$ contain the respective halves of $`p`$.
Both contain an original cut port: a shore without one would give
the two-cut $`\{p,g\}`$ in $`K`$. In $`G_B`$, the two copies of
$`S`$ together with $`a`$ have boundary exactly
$`g_{\mathrm{first}},g_{\mathrm{second}},ad`$. An original-port cross-copy
edge joins the two copies of $`S`$, producing a cycle through $`a`$;
the complementary copies of $`T`$ likewise produce a cycle through
$`d`$. This is a cyclic three-cut. But $`G_B`$ now has the same
minimum order as $`G`$, so it too must satisfy the established
cyclic-six property of a minimum counterexample. This contradiction
excludes raw determinacy also in the equal-sized bridged case.
The equal-sized bridgeless case is not settled here.

For the two actual shore matrices $`A,B`$, compatible orientations
give $`AB^*=cI_{16}`$ from the original pure four-port tensor.
Nonnegativity forces matching singleton output supports on each
column supported on both shores. A column supported only on one
shore can have several outputs. In the mirror of a strictly
smaller shore, every nowhere-zero flow must use such a private
multivalued column: a shared or singleton column would force the
new joining edge to zero. Thus the mirror argument does not prove
either shore deterministic, restore a private row on the other
shore, or give a response-preserving replacement.

## Verification

The graph proof and support-factorization argument are symbolic.
The fixed-support classification uses the reproducible exact rank
certificate above. Run
```sh
python3 research/tutte-five-flow-conjecture/verify_connected_seven_port.py
```
The checker asserts the state and row counts, raw response,
nonnegative two-summand decomposition, support and ranks, the equal
three-output restriction, and the common path annihilator. It
contains no optimizer or graph census. On November 30, 2026 (UTC),
the coordinating and independent three-flow reviewers checked the
complete scratch proof and exact rank calculation. Both then read
the integrated proof, saved checker and README, and independently
ran the saved checker successfully. Both final mathematical and
code reviews passed. The author also ran the checker and scoped
Markdown and diff checks successfully. No Lean verification is claimed.

The later whole-space cap strengthening keeps the same rank
certificate and adds its pointwise nine-vector assertion to the
checker. The mirror argument is symbolic. Its complete scratch proof,
including the equal-size bridge case, passed independent mathematical
reviews by the coordinating and three-flow reviewers. Both then
reviewed the final integrated proof, changed checker and README;
both mathematical and code reviews passed. The author and three-flow
reviewer independently ran the revised saved checker successfully.
The coordinating reviewer also checked the new nine-vector
annihilation symbolically. Scoped Markdown, control-byte and diff
checks passed. No core-order bound is inferred from these results.
