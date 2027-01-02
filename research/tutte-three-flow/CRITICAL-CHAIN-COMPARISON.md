# Why criticality and balanced transfers alone do not bound order

This is a comparison for the [global three-corner reduction](GLOBAL-SINGLE-ZERO.md#6-full-partition-criticality-preserves-a-bounded-boundary).
The graph family is classical. Its explicit transfers verify that the
bounded-boundary, criticality and balanced-transfer hypotheses alone
permit unbounded order. It is excluded by the additional
[cut-packing budget](GLOBAL-SINGLE-ZERO.md#7-disjoint-cut-deficits-and-boundary-support)
retained from the actual original core. It is not a counterexample to
that full reconstruction class or to Tutte's conjecture.

Sections 5--8 add a closest-response comparison: ordinary quintic poles
can be arbitrarily far apart, with growing unused attachment rank but
zero directed terminal-path packing throughout a common integer fiber.
The original selected three-unit transfer-core hypothesis is not supplied.

## 1. The classical family

For $`k\ge1`$, let $`L_k`$ have layers
$`P_i=\{a_i,b_i\}`$, $`0\le i\le k`$. Include the rung
$`a_i b_i`$ in each layer and all four edges between consecutive
layers. This is the chain of $`K_4`$ two-sums described by the
construction in [Li et al., Definition 4.2 and Lemma 4.3](https://www.sciencedirect.com/science/article/abs/pii/S019566982100144X).
The family and its connected-contraction criticality are not new.
We give explicit transfer calculations to test the stronger package
of properties relevant here.

The graph is simple, has $`2k+2`$ vertices and $`5k+1`$ edges.
The four vertices in $`P_0\cup P_k`$ are cubic; every other
vertex is quintic. Designate these four cubics as $`B_L`$, with
total degree twelve, and use boundary zero everywhere. The graph is
three-edge-connected: every nontrivial cut crosses at least one of
its consecutive-layer $`K_4`$ subgraphs, and crosses at least
three edges of that subgraph.

## 2. Nonflow by an exact two-by-two transfer

Orient each rung from $`a_i`$ to $`b_i`$ and every edge between
layers $`i,i+1`$ towards layer $`i+1`$. Write $`z_i`$ for
the rung value and $`X_i`$ for the $`2\times2`$ matrix of
cross-edge values, with rows in layer $`i`$ and columns in
layer $`i+1`$. Values are in $`\{1,-1\}\subset\mathbf F_3`$.

In a zero-boundary flow every $`X_i`$ has total sum zero, hence
two entries of each sign. There are three types, up to negation:
uniform opposite rows ($`R`$), uniform opposite columns ($`C`$),
or the checkerboard ($`D`$). Only type $`R`$ has nonzero row
sums; only type $`C`$ has nonzero column sums. At an interior layer,

```math
z_i=\mathop{\mathrm{col}}_a(X_{i-1})
       -\mathop{\mathrm{row}}_a(X_i).
```

At the left endpoint, $`z_0\ne0`$ forces $`X_0`$ to have
type $`R`$. Its column sums are zero, so the displayed equation
forces $`X_1`$ to have type $`R`$, and so on. At the right
endpoint, however, $`z_k\ne0`$ requires nonzero column sums
of $`X_{k-1}`$, which is impossible. Thus $`L_k`$ has no
nowhere-zero zero-boundary flow.

## 3. Every pair has a transfer, balanced at ordinary endpoints

First take $`u\in P_i`$, $`v\in P_j`$ with $`i<j`$.
Use type $`R`$ on all cuts strictly to the left of $`i`$,
and type $`C`$ on cuts from $`j`$ onward. On each intervening
cut use a matrix with one $`+1`$ entry and three $`-1`$
entries. Its total is $`1`$ in $`\mathbf F_3`$; its minority
row has sum zero and the other row has sum one, and likewise for
columns.

Choose the first minority row to be $`u`$ and the last minority
column to be $`v`$. At every intermediate layer, choose the
minority row of the next matrix different from the minority column
of the previous matrix. These choices are compatible: each matrix's
row and column labels can be chosen independently. The difference
of the two relevant sums then makes its interior rung nonzero.

At layer $`i`$, choose the rung value to balance the vertex
other than $`u`$; its required value is nonzero because that
vertex's outgoing row sum is one. The resulting divergence at
$`u`$ is $`1`$. At layer $`j`$, balance the vertex other
than $`v`$ in the same way; its incoming column sum is one,
and $`v`$ has divergence $`-1`$. All remaining vertices
have divergence zero. Thus this is a nowhere-zero flow with boundary
$`\mathbf1_u-\mathbf1_v`$ in the outward-divergence convention.

When $`u`$ is quintic, its two left incidences have opposite
values (the preceding matrix is type $`R`$), and its two right
incidences have opposite values (its row is the minority row).
Its four nonrung incidences are therefore two in and two out.
The rung gives outdegree two or three. The same holds at an ordinary
$`v`$, using the minority column and the following type $`C`$.

For $`u=a_i,v=b_i`$ in the same layer, use type $`R`$ to
the left and type $`C`$ to the right. Choose any nonzero rung
value at layer $`i`$. Each existing external pair has zero sum,
giving opposite defects at $`u,v`$. At an ordinary layer the four
external incidences form two opposite pairs, giving balanced outdegrees.
Global negation
supplies the other transfer sign in both constructions, since the
prescribed boundary is zero.

Identifying either transferred pair cancels its defects. Thus every
pair identification is flowable, and pushing a flow through further
identifications proves full partition criticality. As usual, this
also gives a private one-zero witness for every edge. All of these
properties hold at arbitrarily large order.

## 4. Boundary-free cuts and the exact limitation

For a shore $`S`$ disjoint from $`B_L`$, let
$`t_i=|S\cap P_i|\in\{0,1,2\}`$, so $`t_0=t_k=0`$.
Its cut size is

```math
|\delta(S)|=
\sum_i\mathbf1_{t_i=1}
 +\sum_{i=0}^{k-1}2(t_i+t_{i+1}-t_it_{i+1}).
```

Decompose the nonzero $`t_i`$ into maximal consecutive runs.
A run consisting of a single one contributes five; a single two
contributes eight. A longer run of all twos contributes eight from
its ends. If a longer run has exactly one one, its two ends contribute
at least six, a transition contributes at least two, and the rung
contributes one. If it has at least two ones, its ends contribute at
least four, an internal transition contributes at least two, and its
rungs contribute at least two. Consequently every nonsingleton
boundary-free shore has cut at least eight, and the only such cuts
through size five are single-vertex five-stars.

Hence simplicity, bounded boundary size and capacity, ordinary
quintics, the boundary-free low-cut restriction, full partition
criticality, every-edge private witnesses, and all balanced
ordinary-pair transfers do **not** by themselves bound order.
The family is excluded by the actual retained packing inequality:
its four cubic singleton shores have total deficit eight.

This is not an assertion that the packing inequality suffices for
a finite bound. It identifies additional reconstruction information
that must remain in any global criticality or compression argument.
No census or numerical test is used.

## 5. The actual critical source and two pair rows

Use the chain $`L_k`$ from Sections 1--3: layers $`\{a_l,b_l\}`$ for
$`0\le l\le k`$, one rung in each layer, and all four edges between
consecutive layers. The source proof establishes absence of a
nowhere-zero zero-boundary flow and a nowhere-zero pair-error response
for every vertex pair. Identifying that pair cancels its two errors;
pushing forward through any further identifications proves full
partition criticality. Every loop retained by contraction may be given
an arbitrary nonzero value.

In particular every edge has a private zero-boundary row. Contract it,
take a nowhere-zero quotient flow, and separate its endpoints. The
unique value restoring conservation on the contracted edge must be
zero, since otherwise the absent zero-boundary flow would exist.
Simplicity means no other edge is lost in this one-edge contraction.
No independent private-row assumption is added. **CB1**

Fix $`1\le i<j\le k-1`$ and put $`d=j-i`$. All of
$`a_i,b_i,b_j`$ are ordinary quintics. Orient rungs from $`a_l`$
to $`b_l`$ and cross edges from layer $`l`$ to layer $`l+1`$.
Rows and columns of each cross matrix have order $`a,b`$. Set
```math
 R=\begin{pmatrix}1&1\\-1&-1\end{pmatrix},\qquad
 C=\begin{pmatrix}1&-1\\1&-1\end{pmatrix},\qquad
 Z=\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
 W=\begin{pmatrix}1&-1\\1&1\end{pmatrix}.
```
Both rows use rung currents $`z_l=1`$ for $`l\le i`$ and
$`z_l=-1`$ for $`l>i`$. Let $`\alpha_0`$ use $`R`$ on
cross layers $`l<i`$ and $`C`$ on $`l\ge i`$. Let
$`\alpha_1`$ keep every rung, use $`Z`$ at $`l=i`$,
$`W`$ at $`i<l<j`$, and the same matrix as $`\alpha_0`$
elsewhere. Every displayed current is nonzero in $`\mathbb F_3`$.

With tail-positive divergence, the $`a_l`$ equation is its rung
current plus its outgoing cross-row sum minus its incoming cross-column
sum. The $`b_l`$ equation has the negative rung current. These equations,
including the two end layers, give
```math
 \partial\alpha_0=e_{a_i}-e_{b_i},\qquad
 \partial\alpha_1=e_{b_j}-e_{b_i}.                       \tag{CB2}
```
For example, $`R`$ has row sums $`-1,1`$ and column sums zero;
$`C`$ has row sums zero and column sums $`-1,1`$.
Both $`Z,W`$ have column sums $`-1,0`$; their row sums are
$`(-1,0)`$ and $`(0,-1)`$, respectively. Thus the common negative
pole is $`b_i`$, while the positive pole moves from $`a_i`$ to
$`b_j`$; it is not a pair of arbitrary boundary changes.

## 6. Exact support and the closest-response property

The two rows agree off the path
```math
 F=a_i b_{i+1}b_{i+2}\cdots b_j,\qquad |E(F)|=d,           \tag{CB3}
```
and are opposite on it. In the unit orientation $`D_0`$ of
$`\alpha_0`$, this path runs from $`b_j`$ backwards to $`a_i`$.
The second orientation reverses precisely this path. Every internal
path vertex retains its integer outdegree.

For ANY nowhere-zero row $`\psi`$ with boundary
$`e_{b_j}-e_{b_i}`$, the difference $`\psi-\alpha_0`$ has
boundary $`e_{b_j}-e_{a_i}`$. Summing over each component of its
support shows that one component contains both $`a_i,b_j`$.
Their distance in $`L_k`$ is $`d`$: every edge changes the layer
number by at most one, and CB3 attains this length. Consequently
```math
 |\{e:\psi(e)\ne\alpha_0(e)\}|\ge d.                    \tag{CB4}
```
Equality forces the entire difference support to be a length-$`d`$
path with one cross edge at every intervening layer and no rung.
At each changed coordinate, two nonzero $`\mathbb F_3`$ values are
opposite, so $`\psi-\alpha_0=\alpha_0`$ there. The path must
therefore be directed from $`b_j`$ to $`a_i`$ in $`D_0`$.
Across each of these $`C`$ layers, a backward arc starts at the
right-hand vertex $`b_{l+1}`$. A shortest path cannot pass through
an intermediate $`a_l`$, which has no backward outgoing cross arc.
Its intermediate vertices are therefore exactly $`b_{i+1},\ldots,b_{j-1}`$.
This proves that $`\alpha_1`$ is the UNIQUE closest target-pair
response to $`\alpha_0`$. Appending one oppositely directed formal
edge completes its difference to a simple directed cycle; no proper
nonempty binary-null subset occurs. **CB5**

## 7. Growing attachment but no directed unused paths

Let $`U=E(L_k)\setminus E(F)`$. It contains every rung and the
entire $`a`$-rail, so its spanning graph is connected. Since
$`F`$ is a tree with $`d+1`$ vertices, the attachment rank used
in [CQ12](MINIMAL-TRANSFER-RANK-AND-CHARGE.md#11-independent-attachment-directions-of-the-minimal-transfer) is exactly
```math
 a(F)=|V(F)|-c(L_k\setminus E(F))=d.                     \tag{CB6}
```
The three unused incidences at an internal transfer vertex $`b_l`$
are
```math
 b_l\longrightarrow a_{l-1},\qquad
 b_l\longrightarrow a_l,\qquad
 b_l\longrightarrow a_{l+1}.                            \tag{CB7}
```
They have these directions in BOTH rows. Remove the pole set
$`X=\{a_i,b_i,b_j\}`$, put $`H=U[V(L_k)\setminus X]`$,
and use terminals $`A=\{b_{i+1},\ldots,b_{j-1}\}`$.
Every terminal is a pure source in $`H`$. The first may lose its
edge to $`a_i`$; no new incoming incidence is created.

Keep every edge outside $`H`$ fixed and prescribe the integer
outdegrees of $`D_0|_H`$. Every realization of this common fiber
still makes every terminal a pure source. There is therefore no
nonempty directed path between two distinct terminals, in either
direction. In particular, for every $`S\subseteq A`$,
```math
 \nu_D(S)=0,\qquad \max_{S\subseteq A}\nu_D(S)=0           \tag{CB8}
```
throughout this fiber. This conclusion needs no interchange of max
and min and no assumed orientation-selection theorem.

The degree premises of the freely paired path argument are also
valid here, rather than being imported from the seven-owner table.
In $`D_0`$, every nonpole quintic has outdegree one or four, and
the four cubic end vertices have outdegree zero or three. The same
holds for $`D_1`$ away from its poles. After deleting $`X`$,
all remaining vertices have minority degree at most one; removing
fixed incidences only lowers the two directional degrees. Terminals
are one-directional, as just proved. Thus the actual elementary
[DP3--DP8 capacity proof](FREELY-PAIRED-COMMON-FIBER-PATHS.md#2-a-global-integral-packing-formula)
applies to this fiber as well. **CB9**

For each consecutive pair $`b_l,b_{l+1}`$ of terminals, the unused
undirected path $`b_l a_l a_{l+1}b_{l+1}`$ lies in $`H`$.
Choose disjoint consecutive pairs. Their paths are vertex-disjoint,
with interiors outside $`A`$, giving at least
```math
 \left\lfloor\frac{d-1}{2}\right\rfloor                 \tag{CB10}
```
undirected terminal paths. Each has a turn before its final terminal;
none is a directed terminal path.

Every common-fiber change preserves BOTH actual pair boundaries in
CB2 and their full integer outdegrees, since their difference is
confined to the fixed path $`F`$. The reversed-path response still
has distance $`d`$ from its new reference and is still closest by
the graph-distance lower bound CB4. Uniqueness is claimed for the
displayed reference only. **CB11**

## 8. Exact missing source conditions

Letting $`d`$ grow proves that absence, full partition criticality,
all physical private rows, ordinary quintic poles, a closest response,
and unbounded unused attachment rank do not by themselves force a
positive freely paired directed unused-path packing.

This is not the original conditional seven-owner graph. The four
cubic exceptions have total deficit eight relative to degree five,
violating the saved original deficit budget. Its boundary is zero,
not the five-majority/two-minority boundary. The change path has no
selected gains or losses at internal vertices: all its growing
attachment is neutral. In particular it is not DT's selected
three-unit core with $`|P|=|Q|\ge1`$ or the whole support obtained
from that core in CC. No original weak minimum, fixed singleton
exterior, or exact two-state branch hypothesis is asserted. **CB12**

The classical graph, its absence and criticality, and its attribution
remain those of Sections 1--4. This addition supplies the
explicit closest-response and common-fiber packing calculation. It
does not exclude an original source or prove a graph-order bound.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow
reviewers passed the actual scratch proof of the matrix transfers,
full partition criticality and analytic cut bound. The classical
construction was checked against the primary publisher text; the
independent reviewer also read the full indexed Definition 4.2 and
Lemma 4.3 from the author's published PDF, printed page 12. Direct
opening of that PDF timed out, so that source check is specifically
an indexed-text check. The displayed proofs do not rely on importing
an unproved strengthening of the cited lemma.

For Sections 1--4, both reviewers then passed the final integrated
comparison note, the linked cut-packing and boundary-support proof, and
the README. Scoped Markdown and whitespace checks passed. No census or
numerical test was used for those sections. No finite-core conclusion
is claimed.

For CB1--CB12 in Sections 5--8, the author, coordinating reviewer and
independent five-flow reviewer read the entire argument. The author and
both reviewers reopened the complete saved chain proof and the used DP
degree and integral-packing argument. The independent review recomputed
the matrix and pole signs, unique closest path, attachment rank and
every unused terminal incidence. Temporary exact current checks at three
chain sizes agreed with the formulas; the uniform proof does not rely
on them. The author read the complete saved note and the entire README
diff. The independent five-flow reviewer read every new saved section
and the complete two-file diff, verified all four dependency headings
and the incoming link, and independently confirmed that Sections 1--4
are byte-identical to the preceding committed proof. Scoped Markdown,
repair idempotence, whitespace and local Pandoc/MathML checks passed.
The coordinating review recorded above covers the complete underlying
CB proof and its sources; no separate saved-conversion review by that
reader is claimed here. No new hosted-render check is claimed.
