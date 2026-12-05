# A physical cut signature bounds all original five-cuts

**Reviewed partial theorem, December 1, 2026.** Let
$`G`$ be a globally vertex-minimum four-edge-connected loopless
multigraph without a nowhere-zero $`\mathbb F_3`$-flow. The minimum
class allows parallel edges and all vertex degrees. Then $`G`$ has
at most **32 distinct unoriented nontrivial five-edge cuts**.
The bound includes crossing cuts.

More precisely, if $`h`$ is the number of nontrivial four-cuts,
choose one distinct physical edge from each. Their membership indicators
partition the five-cuts into at most $`2^h`$ compatible families,
each of size at most eight. Grouping the nonzero signatures into
six compatible chains improves the total bound to 32. The
[original four-cut theorem](AT-MOST-FOUR-ORIGINAL-FOUR-CUTS.md)
gives $`h\le4`$. We also prove that an original four-cut cannot
cross an original five-cut. Removing all edges of all nontrivial
four- and five-cuts leaves at most 71 connected regions.
The membership partition defined by all these cuts has at most
37 nonempty atoms, which need not be connected. Neither count
bounds the vertex orders of its parts.

## 1. The original support and size constraints

Write $`n=|V(G)|`$ and $`d(S)=|\delta_G(S)|`$.
A cut is nontrivial when both shores have at least two vertices.
Two cuts cross when their four intersections are all nonempty;
otherwise they are compatible. Cuts are counted without choosing
an orientation.

For every nontrivial five-cut shore $`S`$, cap its five physical
ports by one vertex. Its cap is a smaller four-edge-connected
graph, so its projective ternary support $`P_S`$ is nonempty.
There are five types, indexed by the minority port. The two
original shore supports are disjoint. Thus
```math
             1\le s(S):=|P_S|\le4.                       \tag{FFC1}
```
The complete
[support-replacement and five-copy arguments](TENSOR-SECTIONS.md#support-replacement-across-four--and-five-edge-cuts)
give, for any two five-cut shores, including overlapping ones,
```math
 s(S)\le s(T)\ \Longrightarrow\ |S|\ge|T|,
 \qquad n\le5|S|+1.                                      \tag{FFC2}
```
These use fresh copies and the actual original minimum. A cut
splitting both five-port pieces has at least two internal edges
in each, so arbitrary port relabeling preserves four-edge
connectivity. Every flow after support inclusion lifts back.
The size inequality uses the already proved five-copy obstruction,
not a minimum within a fixed regular class.

Equal support sizes force equal shore orders. There are therefore
at most four distinct five-cut shore orders. This set of orders
is closed under $`a\mapsto n-a`$. Consequently the smaller-shore
orders of unoriented five-cuts take at most two distinct values.
Indeed, three such values would give at least five distinct
shore orders, even if one were $`n/2`$. **FFC3**

The original graph is simple and has minimum degree at least five,
by [OR2](ORBIT-SEPARATION-FORCES-A-SMALLER-CUT.md#1-equal-order-parallel-reconnections-must-be-flowable)
and [OR8](ORBIT-SEPARATION-FORCES-A-SMALLER-CUT.md#3-a-six-port-contraction-excludes-orbit-separation).
For $`2\le|S|\le4`$, simplicity would give
```math
 d(S)\ge5|S|-|S|(|S|-1)=|S|(6-|S|)\ge8.
```
Thus every nontrivial five-cut shore has at least five vertices.
In particular, for its smaller order $`a`$,
```math
                         a\ge5,\qquad n\le5a+1.           \tag{FFC4}
```

## 2. Crossing cuts differ on a fixed four-cut edge

Let two five-cuts $`A,C`$ cross. Denote their four nonempty
regions by $`X=A\cap C`$, $`Y=A\setminus C`$,
$`Z=C\setminus A`$, and $`W=V(G)\setminus(A\cup C)`$.
Uncrossing gives
```math
               d(X)+d(W)\le10,\qquad d(Y)+d(Z)\le10.
```
If none of the four boundary sizes were four, original
connectivity would force all four to equal five. But then
```math
                2e(X,Y)=d(X)+d(Y)-d(A)=5,
```
which is impossible. Hence some corner $`S`$ has $`d(S)=4`$.
It is a nontrivial four-cut: its complement contains three
nonempty regions, and its own size is not one because the
original minimum degree is at least five. **FFC5**

Reorient the two five-cuts, if necessary, to make this corner
their intersection. Put $`P=A\setminus S`$ and
$`Q=C\setminus S`$ in these orientations. They are disjoint
nonempty sets. The identities
```math
 d(P)=5-4+2e(S,P),\qquad d(Q)=5-4+2e(S,Q)
```
show that their boundaries are odd, hence at least five.
Posimodularity gives $`d(P)+d(Q)\le10`$. Therefore
```math
 d(P)=d(Q)=5,\qquad e(S,P)=e(S,Q)=2.                       \tag{FFC6}
```
These four incidences exhaust $`\delta_G(S)`$.
Every physical edge in $`\delta_G(S)`$ consequently belongs
to exactly one of $`\delta_G(A)`$ and $`\delta_G(C)`$.
The assertion is unchanged when either cut orientation is reversed.

List the $`h\le4`$ nontrivial four-cuts, and choose one edge
$`e_i`$ from the boundary of each. Choose the edges distinct: at
each step at most three of the four choices have been used. Define the orientation-independent signature
```math
 \omega(A)=
 \bigl(\mathbf1_{e_i\in\delta_G(A)}\bigr)_{i=1}^{h}
 \in\{0,1\}^{h}.                                         \tag{FFC7}
```
If two five-cuts cross, FFC5 supplies a four-cut in the list,
and FFC6 shows that their corresponding coordinate differs.
Thus **each signature class is a compatible family of cuts**.
This is a simultaneous physical-edge certificate for the entire
five-cut family, not a choice of a corner made separately in the
eventual count. If $`h=0`$, the empty signature gives one
compatible family.

## 3. Eight cuts per signature

Fix one signature class. For each non-bisection choose its
unique smaller shore. Equal-size smaller shores in this class
are pairwise disjoint: containment would force equality, their
union has size less than $`n`$, and an intersection without
containment would make the cuts cross. There is at most one
bisection in the class, since distinct unoriented bisections cross.

If only one smaller order $`a<n/2`$ occurs, FFC4 gives at most
$`\lfloor n/a\rfloor\le5`$ cuts. A class consisting only of
bisections has size at most one. If the two orders are
$`a<b=n/2`$, there are at most five cuts of order $`a`$
and one bisection, hence at most six.

It remains to take $`a<b<n/2`$. There are at most five
$`a`$-shores. There are at most four $`b`$-shores, since
```math
                    5b\ge5a+5>5a+1\ge n.                \tag{FFC8}
```
If there are at most four $`a`$-shores, the total is at most
eight. Suppose instead that there are five. They are disjoint
and leave at most one vertex outside by FFC4.

Any $`b`$-shore $`B`$ is compatible with each of these five
shores. Since $`a+b<n`$ and $`b>a`$, every one that meets
$`B`$ is wholly contained in $`B`$. Also $`B`$ must meet
at least one, because its order is greater than the number of
outside vertices. If $`b\ge2a`$, disjointness bounds the
number of $`b`$-shores by
$`\lfloor(5a+1)/(2a)\rfloor=2`$.
If $`b<2a`$, each contains exactly one $`a`$-shore and the
unique possible outside vertex. This forces $`b=a+1`$ and
permits at most one $`b`$-shore, since they are disjoint.
Thus the five-small-shore case has at most seven cuts.

Every signature class has at most eight cuts. In particular this
applies to the zero signature.

There is a stronger restriction on cuts sharing physical edges.
For a crossing pair in the orientations of FFC6, let $`W`$ be
the remaining corner. The common boundary edges connect the two
exclusive petals $`P,Q`$, because FFC6 leaves no edge from $`S`$
to $`W`$. Uncrossing with its exact slack gives
```math
 d(S)+d(W)=10-2e(P,Q).
```
Since $`d(S)=4`$ and $`d(W)\ge4`$, a crossing pair shares at
most one physical edge. If it shares one, then $`d(W)=4`$ as
well. The opposite corners $`S,W`$ give distinct nontrivial
four-cuts: both have at least two vertices by minimum degree,
and their union omits two nonempty petals. Applying FFC6 at
each of the two corners shows that **at least two coordinates**
of the two signatures differ.

It follows that any family of five-cuts sharing two fixed distinct
edges is compatible. The same holds for a family sharing one fixed
edge when its signatures differ pairwise in at most one coordinate.
Any compatible family sharing even one fixed edge $`uv`$ forms a
chain after orienting each shore to contain $`u`$ and omit $`v`$.
Two such shores intersect and their union omits $`v`$, so
compatibility forces containment. FFC1–FFC2 give at most four
shores in that chain.

Pad the signatures to four bits with zeros and identify each
signature with its positive coordinates. All nonzero signatures
are covered by the following six families:

- All signatures containing $`\{1,2\}`$.
- All signatures containing $`\{3,4\}`$.
- For each of the four rows below, the singleton signature and
  its indicated two-element extension.

| Singleton | Extension |
| --- | --- |
| 1 | 1, 3 |
| 2 | 2, 4 |
| 3 | 2, 3 |
| 4 | 1, 4 |

The first two families are chains by the two-edge condition. The
four rows are chains by the one-edge, one-coordinate condition.
Any pattern involving an absent coordinate is empty. A pattern
avoiding both displayed pairs contains at most one coordinate from
each pair and is therefore a singleton or one of the four extensions.
Double counting the pattern containing all four only weakens the
upper bound. Together with the zero-signature bound, this gives
```math
 \boxed{\#\{\text{nontrivial unoriented five-cuts of }G\}
             \le\min\{8\cdot2^h,\,8+6\cdot4\}\le32.}      \tag{FFC9}
```
In particular a pairwise-crossing family has at most seven
members, one from each of the six chains and the compatible
zero-signature class. No graph census is needed.

## 4. Four-cuts are compatible with every five-cut

For completeness the original support constraints also exclude
crossing between the two cut sizes. Suppose a four-cut $`A`$
crosses a five-cut $`C`$, with regions $`X,Y,Z,W`$ as above.
The five-cut shores are internally at least two-edge-connected:
for an internal cut with $`c`$ edges and $`t`$ external ports,
$`c+t\ge4`$ and $`c+5-t\ge4`$ imply $`c\ge2`$.
Therefore $`e(X,Z),e(Y,W)\ge2`$. Since $`d(A)=4`$,
both equal two and both diagonal bundles are empty.
The same internal bound in the four-cut shores gives
$`e(X,Y),e(Z,W)\ge2`$. Their sum is $`d(C)=5`$.
After complementing $`A`$, they equal two and three respectively.
It follows that
```math
                     d(X)=d(Y)=4,\qquad d(Z)=d(W)=5.
```
All these four-cut shores are nontrivial by minimum degree.
The four-port support-order theorem, applied to
$`X,Y\subsetneq A`$, forces $`s(X)=s(Y)=2`$ and $`s(A)=1`$.
Since $`s(X^c)=1`$ and $`A^c\subsetneq X^c`$, it also
forces $`s(A^c)=2`$. The three fragments
$`X,Y,A^c`$ cover the original graph and each support two
four-port types. The complete positive-gluing argument in the
[same tensor source](TENSOR-SECTIONS.md#support-replacement-across-four--and-five-edge-cuts)
gives a nowhere-zero three-flow on their actual wiring, a
contradiction. Thus no original four-cut crosses a five-cut.
**FFC10**

Finally remove the union $`E_*`$ of the boundaries of all
nontrivial four- and five-cuts. FCT6 and FFC9 give
```math
                |E_*|\le4\cdot4+5\cdot32=176.
```
Let $`C_1,\ldots,C_r`$ be the connected regions of $`G-E_*`$.
Each lies wholly on one side of every original nontrivial
four- or five-cut. Contract these regions to a quotient $`Q`$,
retaining all physical edges between them. Its edges belong to
$`E_*`$.

If $`r\ge3`$, original connectivity gives $`d(C_i)\ge4`$.
Every region of boundary four has at least two vertices by the
original minimum-degree bound, and its complement has at least
two vertices because it contains the other regions. Its cut
is therefore nontrivial. Distinct such regions give distinct
unoriented four-cuts: they are disjoint and cannot be complements
when a third region is nonempty. There are at most $`h\le4`$
of them. All other regions have boundary at least five.
Consequently the full physical degree sum in $`Q`$ gives
```math
       5r-h\le\sum_{i=1}^{r}d(C_i)
             =2|E(Q)|\le2|E_*|\le352,
       \qquad
       r\le\left\lfloor\frac{356}{5}\right\rfloor=71.
                                                               \tag{FFC11}
```
The same bound is immediate if $`r\le2`$.

This is a bounded-interface decomposition of the original
counterexample. The regions need not inherit its minimality,
degree pattern or boundary support, and their vertex orders
are not bounded here. Singleton degree-five cuts are excluded
from the interface count throughout.

## 5. A finite algebra of all small-cut membership patterns

Let $`k\le32`$ be the number of nontrivial five-cuts.
Choose one shore from each of the $`h`$ four-cuts and $`k`$
five-cuts, and regard their indicators as functions on $`V(G)`$
over $`\mathbb F_2`$. This indicator field is separate from
the ternary flow field. Put
```math
 \mathcal V=\mathop{\mathrm{span}}_{\mathbb F_2}
       \bigl(\mathbf1,\{\mathbf1_S:S\text{ is a chosen shore}\}\bigr).
```
This space is closed under pointwise multiplication.

Indeed, for compatible cuts with shores $`A,B`$, their
intersection is empty, one of the two shores, or, when
$`A\cup B=V(G)`$, has indicator
$`\mathbf1+\mathbf1_A+\mathbf1_B`$. Thus
$`\mathbf1_A\mathbf1_B\in\mathcal V`$.
Any crossing pair consists of two five-cuts by FCT4 and FFC10.
FFC5 supplies a four-cut corner $`S`$, and
$`\mathbf1_S\in\mathcal V`$ regardless of the chosen orientation.
Writing $`X=A\cap B`$, the four possible corner positions give
```math
 \mathbf1_X=
 \begin{cases}
   \mathbf1_S,&S=A\cap B,
   \\ \mathbf1_A+\mathbf1_S,&S=A\setminus B,
   \\ \mathbf1_B+\mathbf1_S,&S=B\setminus A,
   \\ \mathbf1+\mathbf1_A+\mathbf1_B+\mathbf1_S,
       &S=V(G)\setminus(A\cup B).
 \end{cases}
```
Every product of two generators therefore lies in $`\mathcal V`$,
and bilinearity proves the subalgebra assertion.

A nonempty membership atom consists of vertices with the same
indicator values for every chosen shore. Its indicator is a
product of the generators and their complements
$`\mathbf1+\mathbf1_S`$, hence belongs to $`\mathcal V`$.
The nonempty atom indicators are linearly independent because
they are disjoint. Conversely every generator is constant on
every atom. Consequently
```math
 \boxed{\#\{\text{nonempty small-cut membership atoms}\}
           =\dim_{\mathbb F_2}\mathcal V
           \le1+h+k\le37.}                                \tag{FFC12}
```

There is a sequential form. Start with all four-cut indicators
and then add the five-cut indicators in any order. Every prefix
span is already a subalgebra by the same argument: all four-cut
corners needed by any crossing pair are present from the start.
Adding one indicator increases its dimension by at most one,
and that dimension equals the number of current membership
atoms. Since a binary coordinate splits each old atom into at
most two, **each added five-cut splits at most one preexisting
membership atom**. It may instead be a union of existing atoms.

Every connected region from FFC11 lies in one atom; an atom
may contain several disconnected regions. Thus the 37-atom
bound and the 71-region bound concern different partitions.
They give a finite quotient recording all original nontrivial
four- and five-cuts, without a bound on the sizes of the pieces
or a flow extension theorem for arbitrary replacement pieces.

## Review and scope

The author read the complete saved argument and reopened the
original support-replacement, five-copy and positive-gluing proofs,
the original simplicity and degree-four exclusion, and the
complete four-cut bound. An independent reader checked all 220
saved lines at SHA-256
1ee55daeda6ef4ab0bb996c998f1c66110568419e5a905377d0d98cf705e5f50
and the complete navigation diff, reopening those same full
dependencies. The physical signature, two size classes,
eight-per-class count, four/five crossing exclusion and the
initial 657-region count all passed. A new reader checked the
complete saved proof and the quotient-degree and indicator-algebra
arguments in FFC11–FFC12. The new proof of the six-chain bound
sharpens the original 128 to 32. An independent reader checked
the saved FFC9–FFC12 proof and its navigation at SHA-256
abcfd05a27d91af5c5cf56e6d091f4d3d52290158bb3c90166320a70c9a5f34c,
including the intersection of crossing boundaries, six-chain cover,
quotient degree sum and sequential refinement of membership atoms.
The author read the final status and receipt changes.
Scoped Markdown, repair idempotence,
Pandoc mathematical conversion, exact local headings, controls,
whitespace and EOF checks passed. There is no new external
theorem import, enumeration or formal verification in this note.
