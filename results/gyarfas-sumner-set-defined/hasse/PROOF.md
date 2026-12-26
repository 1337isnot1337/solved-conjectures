# A comb or a ladder in a Hasse diagram

For $`n\ge 2`$, write $`P_n`$ for the path on $`n`$ vertices.
Write $`T_n`$ for the tree obtained by attaching a **single**
new leaf to each vertex of $`P_n`$, and $`L_n`$ for the ladder consisting
of two copies of the path and all the rungs between corresponding vertices.

**Theorem.** For each $`n`$ there is a constant $`c_n`$ such that every
finite Hasse diagram of chromatic number greater than $`c_n`$ contains
an induced $`T_n`$ or an induced $`L_n`$.

**Corollary.** Within Hasse diagrams, every tree formed by attaching
one leaf at each of any pairwise nonconsecutive vertices of a path
is χ-bounding. Indeed, keep the spine and just the requested leaves
in the comb. In the ladder keep one rail and the corresponding vertices
of the other rail. The spacing means that the latter are independent.
This allows arbitrarily many branch vertices. The later [general theorem](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104/Solution.lean#L9-L14) answers
the tree question in [Davies and Yuditsky, Problem 4.3](https://igt.centre-mersenne.org/item/10.5802/igt.17.pdf#page=9).

The proof uses the [finite shift-union theorem](../shift/PROOF.md)
of Cinna Davis. We first find directed paths on which finite
patterns repeat. A private neighbor on such a path supplies either
leaves or a parallel path. If every neighbor returns to the path,
the vertices of two-edge detours across a position can be read
from either side of that position. This gives the shift labels.

## A large set of arcs avoiding all proposed shift labels

Orient the diagram upwards and call it $`D`$. This is an acyclic
orientation with **no bypass**. An arc cannot have the same endpoints
as a longer directed path. Restricting to an induced subgraph preserves
these conditions, and such an orientation is the cover orientation of
its reachability order.

Suppose the theorem fails for some $`n`$. Take a countable disjoint
union of finite counterexamples of unbounded chromatic number,
first passing in each component to an induced subgraph minimal for
its chromatic number. We can take the components to have chromatic
number at least three. In a component no two distinct vertices have
the same open neighborhood, since one could be deleted and then
given the other's color. Write $`V`$ for the resulting vertex set and
put

```math
 A(x)=N_D^-(x),\qquad B(x)=N_D^+(x).
```

Let $`X`$ be the vertices with both sets nonempty. The other vertices
lie in the union of the sources and sinks, each independent, so
$`X`$ has unbounded chromatic number. We use the supremum over
finite induced subgraphs when discussing subsets of $`V`$.

Fix a topological ordering in each component. Consider **all** choices
of a function $`C`$ on $`X`$ assigning to each vertex a set in its
component disjoint from both $`A(x)`$ and $`B(x)`$. For such a choice
give $`x`$ the two labels

```math
 I_C(x)=C(x)\cup A(x),\qquad O_C(x)=C(x)\cup B(x).
```

Tag labels by component. Order subsets in each component by putting
the set containing the last vertex of the symmetric difference later,
and order components consecutively. We have $`I_C(x)\lt O_C(x)`$
because the successors are later than all the predecessors.
The pair determines both neighborhoods by taking the two differences,
so it determines the vertex. In particular the arcs with

```math
 O_C(x)=I_C(y)
```

give a subgraph of a shift graph. Equality is required only on the
arcs we keep. We do not need the converse.

Choose an ultrafilter $`p`$ on $`V`$ containing $`X`$ and the complements
of all sets of bounded chromatic number. This is possible by the finite
intersection property, since finite unions of such sets still have
bounded chromatic number. We use an ultrafilter only as a collection
of large sets, closed under finite intersections, excluding the empty
set and containing exactly one of each set and its complement.

There is an ultrafilter $`e`$ on the arcs with both endpoint marginals
$`p`$ which avoids the displayed equality for **every** such $`C`$.
Indeed, prescribe both endpoints in any $`U\in p`$ contained in $`X`$,
and forbid equality for any finite list of functions. If impossible,
the graph on $`U`$ would be a union of that many shift subgraphs.
By the finite shift-union theorem applied to $`T_n`$,
all its finite induced subgraphs would have bounded chromatic number.
This contradicts $`U\in p`$. These prescriptions have the finite
intersection property, so extend to $`e`$ by the ultrafilter lemma.
The endpoint prescriptions give the two asserted marginals.

## Choosing paths

Let $`\mathcal F`$ consist of the functions $`f:V\to V`$ choosing one
out-neighbor at each nonsink and fixing each sink. There is an
ultrafilter $`u`$ on $`\mathcal F`$ such that the following two choices
give exactly $`e`$. Choose $`f`$ according to $`u`$, then $`x`$ according
to $`p`$, and return $`(x,f(x))`$. Here and below, successive choices
are nested ultrafilter quantifiers, outermost first. In detail, for
each $`E\in e`$ require

```math
 \big\{f:\{x:(x,f(x))\in E\}\in p\big\}\in u .
```

For finitely many $`E`$, intersect them and take a function following
an arc of that intersection at every tail where possible. Such tails
form a member of $`p`$. This proves existence, and agreement on all
members of $`e`$ identifies the arc ultrafilter. In particular, under
these choices $`f(x)`$ has ultrafilter $`p`$.

For a word of length $`m+1`$, choose

```math
 f_m,\ f_{m-1},\ \ldots,\ f_1\quad\text{according to }u,
 \qquad v_0\quad\text{according to }p,
 \qquad v_i=f_i(v_{i-1}) .
```

Say a property is **typical** if it holds under these nested
quantifiers. The choice order matters. On dropping the last vertex,
the outermost function is unused. On dropping the first vertex,
the innermost pair of choices gives $`v_1`$ with ultrafilter $`p`$.
Consequently every contiguous subword has exactly the rule just
given for its own length. Typical words are directed paths, since
each step has ultrafilter $`e`$ and the orientation is acyclic.
Every finite list of typical properties of a word holds simultaneously
on some actual path. No probability or countable intersection is used.

## A private vertex gives the comb or the ladder

Put $`L=n^2`$. We claim that typically, writing $`A_i=A(v_i)`$
and $`B_i=B(v_i)`$,

```math
 B_0\subseteq\bigcup_{j=2}^L A_j,\qquad
 A_L\subseteq\bigcup_{i=0}^{L-2} B_i .
```

Suppose the first inclusion fails typically. At every position $`i`$
with $`L`$ more steps available, choose $`w_i`$ by the same rule,
taking the first out-neighbor of $`v_i`$ in the topological order
that does not point to any of $`v_{i+2},\ldots,v_{i+L}`$. This rule
uses only the window starting at $`i`$. Use a typical word through
position $`2L`$ and the choices for $`0\le i\le L`$.

The vertices $`w_i`$ are distinct and outside the spine
$`v_0,\ldots,v_L`$. Indeed the $`B_i`$ are pairwise disjoint by no
bypass. A later path vertex in $`B_i`$ could only be $`v_{i+1}`$,
which points to $`v_{i+2}`$ and so is excluded. For the same reason
of no bypass, no other path vertex points to $`w_i`$. In the opposite
direction the choice excludes the later vertices at distance at least
two, an arc to $`v_{i+1}`$ would bypass $`v_iv_{i+1}`$, and an arc to
an earlier vertex or to $`v_i`$ would make a cycle. Hence the only
edges between these two lists are the rungs. Also any edge between
$`w_i,w_j`$ for $`i\lt j`$ points forward, since a reverse arc would
give a bypass of $`v_iw_i`$.

For each $`1\le d\lt n`$, whether $`w_iw_{i+d}`$ is an arc has
one typical answer independent of $`i`$. This follows by applying
the contiguous-subword property to the two windows together. Impose
all these typical answers at all available positions simultaneously.

* If every answer is negative, the first $`n`$ spine vertices with
  their chosen neighbors induce the comb.
* If the answer for $`d=1`$ is positive, those same vertices induce
  the ladder. The directed path on the $`w_i`$ has no chords by
  no bypass.
* Otherwise choose any positive answer $`d\ge2`$. The vertices
  $`w_0,w_d,\ldots,w_{(n-1)d}`$ form an induced directed path.
  The corresponding $`v_0,v_d,\ldots,v_{(n-1)d}`$ are independent,
  since the original directed path has no chords. With the rungs
  this is the comb. The last index is at most $`L`$.

All alternatives are excluded. Reversing the words and all arcs gives
the second inclusion by the same argument. Reversed words still have
the contiguous-subword property. This step needs no assertion about
reversing the order of ultrafilter quantifiers.

## Reading the crossing set from either side

In a sufficiently long typical path, at every position with the
required room the two inclusions now read

```math
 B_i\subseteq\bigcup_{j=i+2}^{i+L} A_j,\qquad
 A_j\subseteq\bigcup_{i=j-L}^{j-2} B_i.
```

The $`A_j`$ are pairwise disjoint, as are the $`B_i`$.
If $`B_i\cap A_j`$ is nonempty then $`j\ge i+2`$, by acyclicity
and no bypass. For an interior position $`s`$, put

```math
 C_s=\bigcup_{i\lt s\lt j}(B_i\cap A_j).
```

This set misses both $`A_s`$ and $`B_s`$ by disjointness.
For positions with $`2L`$ steps available on each side we have

```math
 C_s=
 \left(\bigcup_{i=s-L+1}^{s-1} B_i\right)
 \setminus\left(\bigcup_{j=s-L+1}^{s} A_j\right)
 =
 \left(\bigcup_{j=s+1}^{s+L-1} A_j\right)
 \setminus\left(\bigcup_{i=s}^{s+L-1} B_i\right).
```

Indeed an earlier $`B_i`$ meeting a later $`A_j`$ across $`s`$
must have $`j-i\le L`$ by the forward inclusion at $`i`$ and
disjointness. Each element of a displayed $`B_i`$ on the left
reaches exactly one $`A_j`$, and the subtraction removes exactly
the cases $`j\le s`$. The right expression follows by reversing the
argument. In particular the left and right expressions agree typically
on a window with $`L`$ steps each way, by restriction from a longer
word.

We also have, for consecutive interior positions,

```math
 C_s\cup B_s=C_{s+1}\cup A_{s+1}.
```

Both sides are the union of $`B_i\cap A_j`$ over $`i\le s\lt j`$.
The forward inclusion accounts for all of $`B_s`$, and the backward
one accounts for all of $`A_{s+1}`$.

## One function of a vertex

The last identity involves sets defined on a path. We need a single
assignment on $`X`$. Consider the typical equality of the left and
right expressions on a centered window with $`L`$ steps each way.
The $`L`$ functions generating the future are the **outermost**
choices. Fix one tuple of those functions for which the equality
holds typically in the remaining choices. With this tuple fixed, the
right expression is a function $`C(x)`$ of the center vertex alone.
Thus on a typical path of $`L`$ steps the left expression at its end
equals $`C`$ of that endpoint.

By the subword property this same function agrees with $`C_s`$ at
each interior position of a typical long path. In particular for
$`p`$-many vertices it is in the correct component and disjoint from
both neighborhoods. Replace it by the empty set wherever it fails
these conditions. Typical agreements persist because each position
has marginal $`p`$.

Now the identity at consecutive positions says that
$`O_C(v_s)=I_C(v_{s+1})`$ typically. This is precisely equality
on a member of $`e`$, contrary to its construction. This proves the
theorem.
