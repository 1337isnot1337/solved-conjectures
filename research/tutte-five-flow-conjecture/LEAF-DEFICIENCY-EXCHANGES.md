# Allocation exchanges for physical leaf deficiency

Two families of allocation changes preserve the full joint minimum:
a pole transport replaces one physical leaf by another, and every
perfect matching among the balanced two-vertex flexible components
gives a new allocation. The first move reduces matching deficiency
under an explicit incidence condition. The second gives an exact
joint matching problem with fixed external incidences. Neither
argument proves that an improving move exists or bounds the
unmatched count.

Use the [full variable-pole minimum GI12](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum)
and [PT1–PT2 pole normalization](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#1-moving-a-correction-preserves-the-bisection).
The selected bisection is $`A`$, the endpoint allocation is $`x`$,
and its vertex totals are $`d_A+1_p-1_q`$, where $`d_A`$ is two
on selected vertices and seven on unselected vertices. The flexible
edges $`F`$ have endpoint allocations one and two; saturated edges
have endpoint allocations zero and three. GI12 first minimizes the
size of the negative family and then $`|F|`$, over bisections,
allocations and both pole positions.

The [physical leaf graph](PHYSICAL-LEAF-DEFICIENCY.md#2-the-exact-matching-deficiency)
has the pole-free flexible leaves $`Z`$ as vertices and the
saturated edges between them as edges $`E_{\rm leaf}`$. Write
$`u_{\min}`$ for its maximum-matching deficiency. When a third
objective is imposed below, it minimizes $`u_{\min}`$ over all
full GI12 minimizers.

## 1. A zero-cost pole reversal

Suppose the positive pole $`p`$ is selected and isolated in $`F`$,
with allocation multiset $`(3,0,0)`$. Assume its tail-three saturated
edge leads to an ordinary selected **flexible-internal** vertex $`b`$.
Its other two allocations are one and one. Choose a flexible neighbor
$`c`$ of $`b`$ which is an ordinary unselected **flexible-internal**
vertex. Thus $`c`$ has allocations $`(2,2,3)`$, and the old
allocations on the directed edges $`p\to b\to c`$ are respectively
$`(3,0)`$ and $`(1,2)`$.

Transport the positive correction along this physical two-edge path:
subtract one from each tail allocation and add one at its head. The
two pairs become

```math
 (3,0),\ (1,2)\quad\longmapsto\quad(2,1),\ (0,3).
 \tag{PL1}
```

All edge sums remain three. The total at $`p`$ drops from three to
two, the total at $`b`$ stays two, and the total at $`c`$ rises from
seven to eight. The corrected demands are therefore
$`d_A+1_c-1_q`$. The other pole is unchanged. Since $`c`$ was
ordinary, the new poles remain distinct.

The bisection $`A`$ and its entire negative family are literally
unchanged. The edge $`pb`$ enters $`F`$ and $`bc`$ leaves $`F`$,
so the number of flexible edges is unchanged as well. This is another
**full GI12 minimizer**, rather than an intermediate allocation of
larger flexible cost.

Apply [PT2](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit)
to that new minimizer. Its positive pole $`c`$ is unselected, so its
flexible component must be a two-vertex unselected edge $`cd`$.
Consequently $`c`$'s other old flexible neighbor $`d`$ is an
ordinary unselected leaf. This is forced by PT2, not an extra
assumption. The old component through $`b,c`$ was pole-free: neither
normalized old pole component can contain the ordinary unselected
internal vertex $`c`$.

## 2. The physical leaf graph changes by one vertex replacement

Let $`Z',E'_{\rm leaf}`$ be the new pole-free leaves and physical
leaf graph. The old $`c-d`$ end of its flexible path becomes the new
pole component; on the other side, adding $`pb`$ extends the
$`b`$-side path by the old $`p`$. Every other pole-free flexible
leaf is unchanged. Hence

```math
 Z'=(Z\setminus\{d\})\cup\{p\}.
 \tag{PL2}
```

The physical leaf graph is obtained **exactly** by deleting $`d`$
and adding $`p`$ with its physical saturated incidences to the
retained leaves. Indeed $`pb`$, the only removed saturated edge,
was not an old leaf edge because $`p`$ was a pole. The only newly
saturated edge is $`bc`$, and it is not a new leaf edge because
$`c`$ is the new pole. All other physical saturated edges retain
their allocations. The vertex $`p`$ has at most two such new
incidences; their old endpoints, when retained leaves, are unselected.

No other vertex changes leaf membership. This statement retains actual
physical edges and does not identify different owners.

## 3. An explicit condition for strict deficiency improvement

Suppose $`d`$ lies in an odd-order path component $`D`$ of the old
physical leaf graph whose surplus colour is unselected. A maximum
matching can expose **any** surplus-colour vertex of an odd bipartite
path: delete that vertex and perfectly match each of the two even
path pieces. This includes an isolated vertex.

Suppose also that an old saturated neighbor $`z`$ of $`p`$ lies in
a **different** odd-order unselected-surplus component $`H`$ of the
physical leaf graph. Because $`z`$ is unselected, choose maximum
matchings in $`D,H`$ exposing $`d,z`$, respectively, and maximum
matchings in all other components. Their union $`N`$ is a maximum
old matching exposing both $`d,z`$.

Delete the unmatched $`d`$, add $`p`$, and add the physical edge
$`pz`$. By PL2 this is a new physical leaf matching, with one more
edge on the same number of vertices. Therefore

```math
 u_{\min}(E'_{\rm leaf})\le u_{\min}(E_{\rm leaf})-2.
 \tag{PL3}
```

If deficiency is minimized as a third objective, this cross-component
incidence cannot occur. When the old deficiency is exactly two, the
same conclusion needs no third-objective assumption: PL3 would give
a physical full cover at a full GI12 minimum, contradicting
[PB4](PHYSICAL-LEAF-DEFICIENCY.md#6-consequence-and-the-remaining-matching-problem).

The symmetric statement for the negative pole follows by interchanging
the two colours, sending every endpoint allocation $`x`$ to $`3-x`$,
and swapping $`p,q`$. This preserves the corrected-demand convention.

## 4. The pole-exchange hypotheses are not forced

The selected endpoint of $`p`$'s tail-three edge can instead be a
flexible leaf, so the internal-neighbor hypothesis of Section 1 is
substantive. Even under that hypothesis, $`d`$ need not lie in an
unselected-surplus odd leaf component, and $`p`$'s other neighbors
need not meet a different such component. PL1–PL3 alone give no
deficiency upper bound, guaranteed reversal or global augmentation.

PL1 changes the allocation, flexible forest and physical leaf graph
while fixing the bisection. Its admissibility for the third objective
is proved before the matching argument is applied.

A [fourth-objective refinement](POLE-REVERSAL-SURPLUS-EXCLUSION.md)
retains these same internal-neighbor hypotheses. After minimizing
deficiency and maximizing the number of flexible pole edges, both
the discarded leaf and every old pole leaf neighbor avoid the specified
surplus-colour path components. It does not force a PL route.

## 5. The bipartite graph of balanced flexible pairs

Now let $`R`$ consist of the vertices on pole-free flexible components
of order **two**. Here $`R`$ is a new local notation for this paired
vertex set, not the intersection of the negative shores. Their flexible
edges form a perfect matching $`M_0`$ of $`R`$. Each such edge joins
a selected vertex $`s`$ to an unselected vertex $`u`$, with endpoint
allocations two and one. Every other incidence at these ordinary
vertices is saturated, with allocation zero at $`s`$ and three at
$`u`$.

Thus the actual induced graph $`H=G[R]`$ is bipartite with the
inherited colours. Its old flexible edges are exactly $`M_0`$;
every other edge of $`H`$ is saturated. All poles and all longer
flexible paths are outside $`R`$ and will be frozen.

## 6. Every perfect matching of the paired graph is admissible

Let $`M`$ be **any** perfect matching of $`H`$. On each edge
$`e=su`$ of $`H`$, with $`s`$ selected and $`u`$ unselected,
define

```math
 x'(s,e)=2\,1_{e\in M},\qquad
 x'(u,e)=3-2\,1_{e\in M}.
 \tag{BM1}
```

Leave every edge outside $`H`$ unchanged. Each edge sum is three.
Every selected vertex of $`R`$ now receives total two from its unique
$`M`$ edge and zero on its other incidences. Every unselected vertex
receives one from its $`M`$ edge and three on each other incidence,
total seven. Outside $`R`$ all totals and both pole corrections are
unchanged.

Consequently $`A,p,q`$ and the entire negative family are unchanged,
and

```math
 F'=(F\setminus M_0)\cup M,\qquad |F'|=|F|.
 \tag{BM2}
```

The new allocation is again a full GI12 minimizer. Its changed
components are still two-vertex flexible paths with opposite colours.
This does not rely on an undirected bypass certificate: the bisection
itself is unchanged, so its negative family agrees literally.

For a circulation interpretation, $`M_0\mathbin\triangle M`$ is a
disjoint union of even alternating physical cycles. Orient each old
saturated edge from unselected to selected, and each old flexible
edge from selected to unselected. Sending **two** units around a
cycle changes each old flexible pair $`(2,1)`$ to $`(0,3)`$ and
each saturated connector $`(3,0)`$ to $`(1,2)`$. This is an ordinary
integer circulation with no wrap and no repeated physical edge.
It is exactly BM1.

## 7. The exact joint matching problem on all flexible leaves

Set $`T=Z\setminus R`$. The vertices of $`T`$ are the ends of the
longer frozen flexible paths. The set $`Z`$ is unchanged by BM1.
Its induced physical graph is

```math
 K=G[Z]=E_{\rm leaf}\cup M_0.
```

Indeed the only flexible edges with both ends in $`Z`$ are the whole
two-vertex components $`M_0`$. The graph $`K`$ is bipartite: those
components have opposite colours, and every saturated edge between
ordinary leaves also joins opposite colours. The new physical leaf
graph is exactly

```math
 E'_{\rm leaf}=K\setminus M.
 \tag{BM3}
```

The largest leaf matching achievable by these allocation changes
therefore equals the maximum of $`|N|`$ under the joint conditions

```math
 \begin{gathered}
 M\text{ is a perfect matching of }K[R],
 \\ N\text{ is a matching of }K,\qquad M\cap N=\varnothing.
 \end{gathered}
 \tag{BM4}
```

Every pair satisfying BM4 gives the concrete allocation BM1, so this
is both a necessary and a sufficient description for this family of
moves. It retains the frozen long-path leaves $`T`$: $`M`$ cannot
use them, while $`N`$ may do so. No integrality of a naive two-colour
linear relaxation with per-edge coupling is asserted.

If deficiency is minimized after both GI12 objectives, the old
$`M_0`$ must maximize the matching size of $`K\setminus M`$ over
all perfect matchings $`M`$ of $`K[R]`$. A pair in BM4 with larger
$`|N|`$ certifies a strict third-objective improvement, with the first
two objectives already proved unchanged.

## 8. The external boundary incidences stay fixed

Every $`z\in Z`$ has exactly two saturated incidences in the original
graph. Their incidences to $`V(G)\setminus Z`$ are unchanged by BM1.
Write $`b(z)`$ for their number, retaining incidences rather than just
distinct outside owners. Equation BM3 gives

```math
 2-\deg_{E'_{\rm leaf}}(z)=b(z).
 \tag{BM5}
```

Every component of $`E'_{\rm leaf}`$ is a path or even cycle. Each
path has exactly two external saturated incidences, counted with
multiplicity; an isolated vertex has both incidences. Cycles have none.
Thus the number of path components and the physical boundary-incidence
set are independent of $`M`$, but their pairing into paths may change.

An odd-order path pairs two boundary incidences of the same colour;
an even-order path pairs opposite colours. Hence the deficiency of
$`E'_{\rm leaf}`$ is exactly the number of same-colour port pairs in
this realized path pairing. This is an exact boundary response under
BM4, not a claim that every abstract pairing is realizable.

The omitted saturated incidences may lead to arbitrarily many longer
flexible paths or other frozen vertices. Their number remains
unbounded. BM1–BM5 do not prove a better pair exists, bound the minimum
deficiency, or produce a finite core. No ordinary max-flow or
matroid-intersection formulation is inferred.

A separate [internal matching replacement](INTERNAL-MATCHING-FOREST-OBSTRUCTION.md)
acts on saturated edges between ordinary internal flexible vertices.
It fixes the entire physical leaf graph and all four objectives. Every
resulting flexible remainder must be a forest, so a proposed cycle
gives a Hall obstruction with all exterior flexible paths retained.
It does not directly reduce the leaf deficiency.

## Written-proof review

Two independent collaborators read and passed the complete PL1–PL3
and BM1–BM5 drafts. The PL reviews checked the full GI12 equality
before applying PT2, exact leaf membership, physical edges and the
surplus-path matching construction. The BM reviews checked all
perfect-matching replacements, frozen incidences, both objectives and
the exact joint matching and port-pair descriptions. They used the
previously checked PT/PB dependencies; the independent flow reviewer
also reopened those saved definitions. Both reviewers then read and
passed the complete saved proof and all three navigation diffs at the
recorded physical hashes. Scoped Markdown, local proof links, control
bytes, final newlines and whitespace checks passed. The final change
records only these completed reviews. No numerical test, enumeration
or formal verification is claimed.
