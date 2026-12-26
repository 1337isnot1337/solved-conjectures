# Pruning the exact three-corner core

This is a conditional continuation of the
[compatible splitting construction](PHASE-CORE-SPLITTING.md).
It reduces the resulting one-cubic response to a minimum core whose
two marked edges have disjoint endpoints. Every nontrivial ordinary
five-shore contains a whole marked edge and cannot leave the other
mark wholly opposite. The [five-cut continuation](THREE-CORNER-FIVE-CUTS.md)
excludes the remaining placements, so every cut through size five
is a vertex star. Every double edge meets a marked endpoint.
The three-corner response itself and a bound on the core's order
remain unresolved.

## 1. Keep the three minimum classes separate

Write $`\mu(X)=|V(X)|+|E(X)|`$. Retain the original minimum
$`R`$ among all clean two-cubic ordinary-edge/phase cores and the
conditional minimum $`P`$ among the nonadjacent two-cubic phase/phase
cores. Their definitions and the saved conversion lemmas are in
[the marked-core note](MARKED-CORE.md). The preceding constructions give

```math
\mu(P)\le\mu(R)-21\le\mu(H)-34.
```

The compatible splitting supplies a nonempty class of graphs $`T`$
with these properties:

- $`T`$ is loopless and three-edge-connected, with one cubic vertex
  $`r`$ and every other vertex quintic;
- its only three-cut is the $`r`$-star, and it has no four-cut;
- two distinct oriented ordinary edges $`g,h`$ have exactly the
  normalized joint support $`(++),(+-),(-+)`$ when $`b_r=1`$;
- $`\mu(T)\le\mu(P)-6`$.

Reverse both marked orientations when necessary to absorb the common
sign $`\tau`$ of the preceding construction. Minimize $`\mu`$ over
**all** graphs with these properties. Neither simplicity nor disjoint
marked endpoints is assumed in this class.

We will use a support-restoration observation. Suppose a smaller
graph $`T'`$ has the same degree and cut conditions, with distinct
ordinary marked edges, and every nowhere-zero flow of $`T'`$ lifts to
$`T`$ preserving $`r,g,h`$. It is flowable by $`H`$-minimality: mark
$`r`$ and any other vertex. Its normalized support is a nonempty
subset of the three displayed corners. Every proper subset satisfies
one of

```math
g=b_r,\qquad h=b_r,\qquad g=-h.
```

The saved one-cubic phase/edge or one-old-cubic edge-pair conversion
then gives an admissible nonflow graph with measure
$`\mu(T')+5\lt\mu(H)`$. Those conversions allow shared ordinary
endpoints and parallel marked edges; the edges remain distinct and
avoid the cubic. Thus the support is again all three corners and
$`T`$-minimality applies. This uses at most three marks, not an
edge-pair conversion retaining two old cubics.

## 2. An ordinary five-shore contains a whole marked edge

Let $`B`$ be a five-shore containing no cubic and neither whole marked
edge. The marks may cross its boundary. Put $`A=V(T)\setminus B`$ and
$`m(A)=|A|+|E_T(A)|`$. The quintic cap of $`B`$ is
five-edge-connected: its proper cuts pull back to ordinary cuts of
$`T`$ of size at least five. The complementary $`r`$-star cannot
lie inside $`B`$.

Expanding that cap into the three-cubic path for any chosen five-port
minority type gives the saved admissible three-mark test graph, of
measure $`m(B)+10`$. If $`A`$ contains $`k`$ quintic vertices besides
$`r`$, then

```math
2|E_T(A)|=5k-2,\qquad m(A)=\frac{7k}{2}\ge7.
```

Here $`k`$ is positive and even. Since
$`\mu(T)=m(A)+m(B)+5`$, each test graph has measure at most
$`\mu(T)-2\lt\mu(H)`$. Hence $`B`$ has full five-port support.

Replace $`B`$ by one quintic vertex. Both marks survive, either as old
edges or as distinct cap spokes, and every new flow extends through
$`B`$. The capped $`A`$ graph retains the sole cubic-star three-cut
and absence of four-cuts. Its measure is

```math
\mu(T')=\mu(T)+1-m(B).
```

For $`|B|>1`$ this is strictly smaller, contradicting support
restoration and the minimum. Thus every nontrivial ordinary five-shore
contains $`g`$ or $`h`$ as a whole edge. Five-shores containing a mark
are not excluded.

## 3. A double edge meets a marked endpoint

Cubic parallel edges are already impossible: exactly two give a
four-cut, and three give a cut of size at most two. An ordinary pair
with at least three parallel edges likewise gives a cut of size at
most four. Suppose $`u,v`$ form a double and neither vertex is an
endpoint of either marked edge.

Delete the double and identify $`u,v`$ to an even degree-six vertex
$`s`$. Every cut of the resulting graph $`L`$ pulls back to a cut of
$`T`$ with $`u,v`$ on the same side. Local edge-connectivity between
surviving ordinary vertices is at least five, and between any two
surviving vertices it is at least three. Complete Mader splitting at
$`s`$ preserves these values. The intermediate degree-two vertex has
no incident bridge: such a bridge would separate surviving vertices,
or leave that degree-two vertex alone on a one-edge boundary.

A created ordinary loop would lower its vertex's cut degree to at
most three, contradicting connectivity five to another ordinary
survivor. A cubic loop similarly contradicts connectivity three.
The untouched marks supply at least two ordinary survivors. Thus the
final graph $`T'`$ is loopless, with one cubic, all others quintic,
only the cubic-star three-cut and no four-cut. The marks remain
distinct ordinary edges.

Every flow lifts through the splitting. After separating $`s`$ back
into $`u,v`$, any prescribed $`\mathbb F_3`$ charge is a sum of two
nonzero values, so the deleted double can also be restored. The lift
preserves the marks and cubic phase, while

```math
\mu(T')=\mu(T)-7.
```

Support restoration contradicts the minimum. Every ordinary double
therefore meets a marked endpoint. This does not yet establish full
simplicity: splitting at such an endpoint can merge the marks or move
one to a cubic incidence.

## 4. A common marked endpoint cannot be a through incidence

Suppose $`g=x\mathbin{\to}v`$ and $`h=v\mathbin{\to}y`$ at a common
ordinary endpoint $`v`$. If $`x=y`$, the supported $`(++)`$ state gives
a directed two-edge cycle; reversing it produces $`(--)`$ while fixing
$`b_r`$. Hence $`x\ne y`$. Both are ordinary.

Split this pair at $`v`$ into $`k=x\mathbin{\to}y`$, leaving $`v`$
cubic. The $`(++)`$ flow descends. Every flow of the new graph $`S`$
lifts with $`g=h=k`$, and therefore satisfies $`k=b_r`$. Its measure
is $`\mu(S)=\mu(T)-1`$.

For a shore $`U`$ omitting $`v`$, the cut decreases by two exactly
when $`x,y\in U`$. No cut of size at most two results: old four-cuts
are absent, and the only relevant old three-cut is the $`r`$-star,
which contains neither $`x`$ nor $`y`$. A new three-cut comes from an
old five-shore containing both distinct endpoints. If that shore
omitted $`r`$, it would contain neither whole mark; Section 2 would
make it a singleton, which is impossible. Thus all three-cuts of
$`S`$ separate $`r,v`$, and none contains $`k`$.

The saved three-cut localization gives an original clean
ordinary-edge/phase core retaining $`k`$. Three edge-disjoint
$`r`$--$`v`$ paths avoiding $`k`$ supply the ordinary violating witness
and survive localization. Its measure is at most
$`\mu(T)-1\lt\mu(R)`$, contradicting the original minimum. The
cubics may be adjacent in this argument; the $`R`$ class permits that.

## 5. A fork returns a smaller phase core

Now suppose $`g,h`$ form a fork at a common ordinary endpoint $`v`$.
Replace $`v`$ by a cubic $`c`$ carrying $`g,h`$ and a quartic $`d`$
carrying its other three incidences, joined by $`cd`$. Call this graph
$`J`$. Both other marked endpoints are ordinary, so $`r,c`$ are
nonadjacent.

A $`J`$-flow contracts to a $`T`$-flow, and the cubic forces $`g=h`$.
Only the $`(++)`$ corner is available. Thus $`b_c=b_r`$ when the fork
points away from $`v`$, and $`b_c=-b_r`$ when it points toward $`v`$.
Conversely a $`(++)`$ flow extends over $`cd`$. Hence $`J`$ is flowable
and $`\mu(J)=\mu(T)+2`$.

**Cut audit.** Put $`W=V(T)\setminus\{v\}`$. Shores containing both
$`c,d`$ or neither correspond to old shores. Complement a mixed shore
to $`U\cup\{d\}`$, where $`U\subseteq W`$, and let $`b`$ count the
three $`d`$-legs whose old ends lie in $`U`$. Then

```math
|\delta_J(U\cup\{d\})|=|\delta_T(U)|+4-2b.
```

For proper nonempty $`U`$, the old cut is at least five except when
$`U=\{r\}`$. In that exception $`b\le1`$ by cubic simplicity, so the
new cut is at least five. The extremes $`U=\varnothing,W`$ give the
$`d`$-star of size four and the complementary $`c`$-star of size
three. Therefore $`J`$ is three-edge-connected.

Suppose the mixed shore is ordinary, so $`r\notin U`$. It contains
neither whole mark of $`T`$, since $`v\notin U`$. A new ordinary
three-cut would require $`|\delta_T(U)|=5,b=3`$. Section 2 makes
$`U`$ a singleton with three edges to $`v`$, giving an old cut of size
at most four around that pair, impossible.

A new ordinary four-cut would require $`|\delta_T(U)|=6,b=3`$.
Let $`a`$ count the two marked incidences whose other ends lie in
$`U`$, with multiplicity. Then

```math
|\delta_T(U\cup\{v\})|=6+5-2(3+a)=5-2a.
```

For $`a=2`$ this is one. For $`a=1`$ it is three, but cannot be the
complementary $`r`$-star: an ordinary marked endpoint still lies
outside $`U\cup\{v\}`$. For $`a=0`$ it is a nontrivial ordinary
five-shore containing neither whole mark, again excluded by Section 2.
Thus the only ordinary cut of $`J`$ below five is the $`d`$-star, and
every three-cut separates $`r,c`$. Parallel fork marks are included.

**Quartic removal.** Add two temporary parallel $`rc`$ edges. The
resulting $`Q`$ has just the $`d`$-star below five: separating the cubic
marks adds two to a cut, and a shore with both marks has an ordinary
complement. Thus local connectivity is at least five between survivors
other than $`d`$, and at least four overall.

Completely split $`d`$ by Mader's theorem. Its degree-two stage has no
incident bridge by the surviving-vertex argument of Section 3. Every
survivor has degree five; a loop would lower its cut degree below the
preserved connectivity five. There are at least four survivors:
$`T`$ has even order, and a loopless graph with its degree sequence
cannot have order two. An extra $`rc`$ edge is also impossible, since
together with the two temporary ones it would give a cut of size at
most four around $`\{r,c\}`$.

Delete the temporary edges. The resulting $`S`$ has nonadjacent cubic
vertices $`r,c`$, quintics elsewhere, ordinary shores with cuts at
least five, and all three-cuts separating $`r,c`$. It is flowable by
$`H`$-minimality with those two marks. Set only the temporary edges
to zero and lift through the splitting. Every actual $`J`$-edge remains
nonzero, so the universal relation $`b_r=\pm b_c`$ survives. Moreover

```math
\mu(S)=\mu(J)-3=\mu(T)-1\le\mu(P)-7.
```

The saved [phase-core cleanup](MARKED-CORE.md#a-fixed-star-cap-phase-reduces-to-a-nonadjacent-two-cubic-core)
applies with these hypotheses and gives a member of the full $`P`$
class of no greater measure, a contradiction. Thus a fork is impossible
as well. Together with Section 4, the marked edges of a minimum $`T`$
have disjoint endpoints.

## 6. A five-cut cannot separate the two whole marks

Suppose $`B`$ is an ordinary five-shore with $`g`$ wholly in $`B`$
and $`h`$ wholly in $`A=V(T)\setminus B`$. Then $`r\in A`$ and
$`m(A)\ge7`$ as in Section 2. We retain the full seven-port tensor
obtained by cutting $`g`$, rather than assume its two halves remain
opposite in an arbitrary closure.

**Deterministic five-port types.** The quintic cap of $`B`$ is
five-edge-connected, so the three-cubic path tests again give full
five-port support at measure $`m(B)+10\lt\mu(H)`$. Write a balanced
boundary as four entries $`a`$ and one entry $`-a`$. Its type is the
minority position. Let $`D_\sigma`$ be the types on which every
extension has $`g=\sigma a`$, for $`\sigma\in\{1,-1\}`$.
The two sets are disjoint. On every other type both marked values
occur, for each fixed boundary.

For any three types $`S`$, attach the cubic/quartic cap with two ports
outside $`S`$ at its cubic $`c`$, three ports in $`S`$ at its quartic
$`d`$, and edge $`cd`$. It realizes exactly $`S`$, with cubic phase
$`-a`$, and has measure $`m(B)+8`$. Its only three-cut is the
$`c`$-star. A proper mixed $`d`$-side three-cut would require an old
five-shore $`U\subset B`$ with at least three of the original ports.
Writing $`k(U)`$ for that port count gives the impossible even cut

```math
|\delta_T(B\setminus U)|=5+5-2k(U)\le4.
```

The mixed $`c`$-side cuts have size at least four; extreme shores give
the cubic and quartic stars. If $`S\subseteq D_\sigma`$, the cap has
the universal relation $`g=-\sigma b_c`$. The saved one-cubic
conversion, with the quartic retained, yields an admissible nonflow
graph of measure

```math
m(B)+13=\mu(T)+8-m(A)\le\mu(T)+1\lt\mu(H).
```

Therefore $`|D_+|,|D_-|\le2`$.

**An intrinsic three-state cap.** Cut $`g`$ into outward ports $`u,v`$
of $`B-g`$, with $`u=g`$ and $`v=-g`$ on the original slice. A
normalized balanced seven-tuple has five majority entries and two
minority entries, so identify its type by the unordered minority pair.

Choose distinct original ports $`i,j,k`$ and call the remaining two
$`l,m`$. Use the path

```math
c_A\;--\;q\;--\;c_0\;--\;c_B,
```

with $`c_A,c_0,c_B`$ cubic and $`q`$ quartic. Assign ports $`l,m`$
to $`c_A`$, ports $`i,j`$ to $`q`$, port $`u`$ to $`c_0`$ and ports
$`v,k`$ to $`c_B`$. Its exact support is

```math
\{u,i\},\qquad \{u,j\},\qquad \{v,k\}.
```

Indeed, if the outward phase at $`c_B`$ is $`b`$, that at $`c_0`$
is $`-b`$. When $`c_A`$ has phase $`b`$, the two $`q`$-ports are
opposite and the minority pair is $`u`$ with $`i`$ or $`j`$. When
$`c_A`$ has phase $`-b`$, both $`q`$-ports are $`-b`$ and the
minority pair is $`\{v,k\}`$. Negating all cap boundary values to
orient them outward from $`B-g`$ preserves the minority pair. Every
listed state has a nonzero extension. In particular this cap itself
forces $`u=-v`$; no charged row was discarded after gluing.

Contract the cap to a seven-valent root. For nonempty $`U\subseteq B`$ the cut
in the contracted graph $`Q`$ is

```math
|\delta_Q(U)|=|\delta_T(U)|+2\mathbf1[g\text{ is internal to }U]\ge5,
```

and the full shore $`B`$ has cut seven. For a gadget vertex set
$`Z`$, let $`h(Z)`$ count its ports and $`d(Z)`$ its boundary including
ports. Complement the whole cut so $`h(Z)\le3`$. The nonempty proper
possibilities are:

| $`Z`$ | $`h(Z)`$ | $`d(Z)`$ | $`d(Z)-2h(Z)`$ |
| --- | ---: | ---: | ---: |
| $`\{c_A\}`$ | 2 | 3 | $`-1`$ |
| $`\{q\}`$ | 2 | 4 | 0 |
| $`\{c_0\}`$ | 1 | 3 | 1 |
| $`\{c_B\}`$ | 2 | 3 | $`-1`$ |
| $`\{c_A,c_0\}`$ | 3 | 6 | 0 |
| $`\{q,c_0\}`$ | 3 | 5 | $`-1`$ |
| $`\{c_0,c_B\}`$ | 3 | 4 | $`-2`$ |

The mixed cut is $`|\delta_Q(U)|+d(Z)-2a(U,Z)`$, where
$`a(U,Z)\le h(Z)`$. It has size at least four except possibly in
the last row. A three-cut there separates two new cubic marks from
the third. Extreme old shores give pure gadget cuts, whose only
three-cuts are cubic stars. Thus the graph is bridgeless and
admissible with its three cubic marks. Its measure is
$`m(B)+13\lt\mu(H)`$, so it is flowable.

For each original minority type $`j`$, the two opposite-half states
are $`\{u,j\},\{v,j\}`$, and full five-port support makes at least
one present. A deterministic type omits exactly one. If three types
were deterministic, the bounds on $`D_\pm`$ would supply two omissions
on one of the $`u,v`$ stars and a third on the other, at distinct
original ports. The displayed cap would have zero pairing, a
contradiction. Therefore at most two types are deterministic: at least
three admit both nonzero values of $`g`$.

**Return to the original edge core.** Choose three such types $`S`$.
For any $`A`$-extension on a fixed boundary of one of these types,
$`B`$ can be glued with either value of $`g`$. If $`h=-b_r`$, choosing
$`g=-b_r`$ gives the forbidden corner. Hence every such $`A`$-extension
has $`h=b_r`$.

Close $`A`$ by the cubic/quartic cap selecting exactly $`S`$. The old
cubic has at most one boundary incidence: two or three would make
$`|\delta_T(A\setminus\{r\})|=8-2k`$ equal four or at most two.
Mixed cuts on the new cubic side are therefore at least four.
A new quartic-side three-cut would require an old five-shore $`U`$
with at least three boundary ports, making
$`|\delta_T(A\setminus U)|=10-2k(U)\le4`$ even, again impossible.
Only the old and new cubic stars are three-cuts.

This graph has measure $`m(A)+8\lt\mu(H)`$ and is flowable by marked
minimality. All its flows satisfy $`h=b_r`$. Completely split its
quartic, which is away from $`h`$, preserving local connectivity at
least four between noncubic survivors and at least three overall.
The two ordinary endpoints of $`h`$ survive. The degree-two stage is
bridgeless; a loop would lower a quintic cut to three or a cubic cut
to one, violating the retained bounds.

The resulting graph has two cubics and quintics elsewhere. A
three-cut cannot separate ordinary vertices, and the two-cubic shore
has even boundary, so only cubic-star three-cuts remain. Marked
minimality supplies a flow, and lifting preserves $`h=b_r`$. The
ordinary edge $`h`$ crosses no three-cut, so three avoiding paths give
the ordinary violating witness. This belongs to the full original
$`R`$ class, with measure

```math
m(A)+5=\mu(T)-m(B)\lt\mu(R),
```

a contradiction. A five-cut cannot have one whole mark on each shore.

## Scope and verification

The minimum core has four distinct marked endpoints. An ordinary
double may still meet those endpoints. The [five-cut continuation](THREE-CORNER-FIVE-CUTS.md)
excludes the remaining shores containing both whole marks or containing
one whole mark and crossed by the other. Every cut through size five
is therefore a vertex star. No finite order bound or contradiction
to the three-corner response has been proved.

On 2026-11-30 UTC, the coordinating and independent five-flow agents
reviewed both exact temporary proofs. Both actual-draft reviews passed,
including the separate minima, support restoration, cut and measure
calculations, both incidence cases, and the return from the fork to
the phase minimum. Both agents then reviewed this integrated file and
the README; both final actual repository-file reviews passed on
2026-11-30 UTC. No numerical test, graph census or Lean verification
is used.

The coordinating and independent five-flow agents also reviewed the
exact temporary proof of Section 6 on 2026-11-30 UTC. Both actual-draft
reviews passed, including the intrinsic seven-port opposition, every
cap-cut case, marked fibre flexibility and the return to the original
minimum. Both agents then reviewed the integrated Section 6 and README;
both final actual repository-file reviews passed on 2026-11-30 UTC.
The contracted-root bound explicitly assumes a nonempty shore. No
numerical test or graph census is used.
