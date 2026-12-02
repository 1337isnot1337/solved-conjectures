# At most ten fully pairable original six-cuts

**Reviewed partial theorem, December 1, 2026.** Work in the globally
vertex-minimum four-edge-connected graph $`G`$ without a
nowhere-zero $`\mathbb F_3`$-flow, with the multigraph and original
minimum conventions of
[PRG1--PRG12](ALL-PAIRING-RIGIDITY-OF-A-SIX-CUT.md).
Put $`n=|V(G)|`$. A nontrivial six-cut is fully pairable when
every perfect matching of its six physical ports gives a
four-edge-connected closure on each shore.

There are at most ten distinct **unoriented** fully pairable six-cuts.
If their common shore-size pair is $`\{n/2,n/2\}`$, there are at
most two. The proof bounds crossing cuts as well as nested cuts.
It does not bound the orders of the regions left by these cuts,
or count six-cuts outside this class.

## 1. Internal cuts and compatibility with lower cuts

Let $`H`$ be one shore of a fully pairable six-cut. For
$`\varnothing\ne S\subsetneq H`$, write
$`d_H(S)=|E(S,H\setminus S)|`$, and let $`a_H(S)`$ count its
physical ports to $`V(G)\setminus H`$. A perfect matching of the
six ports can have zero pairs crossing $`S`$ if $`a_H(S)`$ is
even, and one if it is odd: pair within the two port sets after
choosing that one crossing pair when necessary. Therefore
```math
 d_H(S)+(a_H(S)\bmod2)\ge4.                               \tag{PCX1}
```
In particular every proper internal cut of either shore has size
at least three.

Two vertex shores cross when all four of their intersection regions
are nonempty. A cut of size at most five cannot cross a fully
pairable six-cut: its boundary would include an internal cut of
size at least three in each of the latter's two shores. Also,
if $`S\subsetneq H`$ is nonempty and $`|\delta_G(S)|\le5`$,
then PCX1 and $`|\delta_G(S)|=d_H(S)+a_H(S)`$ give
```math
                         a_H(S)\le1.                    \tag{PCX2}
```
These are statements about the original physical cuts, including
all unused incidences.

We will use the failed-closure conclusion
[PRG6--PRG7](ALL-PAIRING-RIGIDITY-OF-A-SIX-CUT.md#3-a-failed-closure-exposes-an-original-smaller-cut):
if one shore $`H`$ of any original six-cut has a matching closure
with a cut of size at most three, some proper nonempty
$`S\subset H`$ satisfies
```math
 |\delta_G(S)|\in\{4,5\},\qquad 2\le a_H(S)\le3.            \tag{PCX3}
```
This does not assume that $`H`$ is already fully pairable.

## 2. Three pairwise-crossing cuts would give a six-region cycle

Let two fully pairable six-cuts have shores $`A,C`$ that cross.
Name their four nonempty regions
```math
 X=A\cap C,\quad Y=A\setminus C,\quad
 Z=C\setminus A,\quad W=V(G)\setminus(A\cup C).
```
The cuts inside $`A,A^c,C,C^c`$ all have at least three edges.
Thus $`e(X,Y),e(Z,W),e(X,Z),e(Y,W)\ge3`$. The two original
cut sizes are six, forcing
```math
 e(X,Y)=e(Y,W)=e(W,Z)=e(Z,X)=3,\qquad
 e(X,W)=e(Y,Z)=0.                                       \tag{PCX4}
```
In particular the two original edge-cut sets are disjoint. Each
region has original boundary six and is connected: two induced
components would each have original boundary at least four.

Suppose a third fully pairable cut $`D`$ crosses both $`A`$ and
$`C`$. Applying PCX4 to each pair shows that $`D`$ cuts none
of the twelve inter-region edges in PCX4. Put
$`d_Q=|E(Q\cap D,Q\setminus D)|`$ for each old region $`Q`$.
The internal crossing sizes for $`A,C`$ and their complements
give
```math
 d_X=d_W=3-t,\qquad d_Y=d_Z=t,\qquad 0\le t\le3.           \tag{PCX5}
```

No $`d_Q`$ can equal two. To see this, let $`r`$ of the six
external edges of $`Q`$ have their $`Q`$ endpoint in $`D`$.
All these edges stay on one side of $`D`$. The part $`Q\cap D`$
has exactly two ports across $`D`$ and $`r`$ internal boundary
edges within $`D`$; the other part has two ports and $`6-r`$
internal boundary edges within $`D^c`$. Both parts are proper
subsets of those shores, since $`D`$ crosses $`A`$. PCX1
would require $`r\ge4`$ and $`6-r\ge4`$, a contradiction.
Hence $`t=0`$ or $`3`$.

Interchanging $`C,C^c`$ if needed, assume $`t=0`$.
The connected regions $`Y,Z`$ are unsplit by $`D`$, whereas
$`X,W`$ are split by three internal edges each. Moreover
$`Y,Z`$ lie on opposite sides of $`D`$. If they lay on the
same side, the nonempty opposite part of $`X`$ would have no
external ports and original boundary three, impossible.
Consequently the two three-edge boundary bundles of each of
$`X,W`$ have their endpoints on opposite sides of $`D`$.
This is the physical six-region cycle; no contraction or flow-support
subgraph has replaced any original incidence.

## 3. Both split regions give fully pairable cuts

We prove this for $`X`$; the argument for $`W`$ is identical.
First consider a supposed failed matching closure on $`X`$.
PCX3 supplies $`S\subsetneq X`$ of original boundary at most
five meeting at least two of $`X`$'s six external ports.
Apply PCX2 inside $`A`$ and inside $`C`$. At most one of
these ports can lead to $`Z`$, and at most one can lead to
$`Y`$. There are no other external edges of $`X`$, by PCX4.
Thus $`S`$ has one port in each bundle.

Those two endpoints lie on opposite sides of $`D`$. The regions
$`Y,Z`$ supply vertices of both sides outside $`S`$, so
$`S`$ crosses $`D`$. This contradicts the compatibility of
cuts of size at most five proved in Section 1. Every closure on
$`X`$ is therefore four-edge-connected.

The complement $`X^c`$ must be checked separately. Suppose it
has a failed closure and take its witness
$`\varnothing\ne S\subsetneq X^c`$ from PCX3.
Its cut is compatible with both $`A`$ and $`C`$. Since $`X`$
is outside $`S`$, these two compatibility conditions force
$`S`$ to be contained in one of $`Y,Z,W`$.
Indeed, if it meets $`Y`$ and either other region, compatibility
with $`A`$ forces it to contain all of $`Z\cup W`$;
compatibility with $`C`$ then forces all of $`Y\cup W`$,
contradicting $`S\subsetneq X^c`$. The case of meeting
$`Z,W`$ is the same with $`A,C`$ interchanged.

There are no ports of $`X^c`$ at $`W`$. If $`S\subset Y`$,
its at least two such ports lead to $`X`$ and are ports of
the fully pairable shore $`C^c`$, contradicting PCX2.
For $`S\subset Z`$ use $`A^c`$ instead. Thus every closure
on $`X^c`$ is four-edge-connected as well. Both the $`X`$
cut and the $`W`$ cut are nontrivial, since $`D`$ splits
each region.

We now have three strictly nested fully pairable shores
```math
                      X\subsetneq A\subsetneq V(G)\setminus W.
                                                               \tag{PCX6}
```
This contradicts the simultaneous two-shore-size result
[PRG11--PRG12](ALL-PAIRING-RIGIDITY-OF-A-SIX-CUT.md#5-one-shore-size-pair-for-all-fully-pairable-six-cuts).
We have proved:

**PCX7.** No three fully pairable original six-cuts are pairwise
crossing. The proof uses both sides of each newly produced cut;
there is no assumption that arbitrary intersection shores inherit
full pairability.

## 4. A uniform lower bound for these shore orders

Let $`H`$ be any fully pairable six-cut shore. Closing any one
pair of its ports gives a four-port fragment with a
four-edge-connected cap. For a tested cut with the cap outside,
its size equals the original cut size unless both closed ports
lie inside, in which case it is smaller by two. A bad cut would
therefore have original size at most five while containing at
least two original ports, contrary to PCX2. The cut consisting
of all $`H`$ has size four in the capped fragment.

The pentagon profile has five missing balanced types. Choose two
distinct missing types, orient their positive triples to intersect
in two labels, and close the pair given by their two differing
labels. The resulting four-port type has exactly those two possible
six-port lifts, both missing. The uniform state cannot lift it
because the closed ports have opposite currents. Thus this
four-port fragment has a missing type and the same vertices as
$`H`$. A possible new loop is harmless: its two port currents
are opposite and it may be assigned either nonzero value.
Loops may be deleted before applying the loopless original minimum;
this changes neither cuts nor nowhere-zero flowability.

Apply the complete
[duplicated-port and five-copy construction](TENSOR-SECTIONS.md#support-replacement-across-four--and-five-edge-cuts).
For clarity, a missing four-port type $`12\mid34`$ permits
duplicating port 1 at its existing endpoint. The resulting
five-port fragment misses minority position 2: replacing its
two equal port-1 currents by their sum would otherwise extend
the missing four-port state. Its cap stays four-edge-connected.

Use five copies on a five-cycle with doubled links, connect each
copy's missing minority port to one new central vertex, and retain
the two port incidences for each adjacent doubled link. This
five-port gluing preserves four-edge connectivity. A flow would
give a modulo-three orientation of the doubled five-wheel with
no spoke minority at its cycle endpoint. Reversing globally so
the center has integer divergence $`-3`$, four cycle vertices
would have divergence $`3`$ and one divergence $`-3`$.
The total would be six, impossible. The constructed nonflowable
graph has exactly $`5|H|+1`$ vertices. The original minimum gives
```math
                           n\le5|H|+1.                     \tag{PCX8}
```
This application uses the original four-edge-connected class;
the duplicated port need not preserve regularity. Unlike the
earlier six-port reduction, no essential-six-connectivity
assumption is needed: PCX2 proved the required cap connectivity.

## 5. Counting all the cuts, including crossing ones

If there are any fully pairable nontrivial six-cuts, PRG12 gives
one unordered shore-size pair $`\{a,b\}`$, with
$`a\le b`$ and $`a+b=n`$.

If $`a=b`$, any two distinct unoriented cuts are crossing:
two distinct half-size shores cannot be nested, and disjoint
ones are complementary and specify the same cut. PCX7 then
bounds the total by two.

If $`a<b`$, choose the unique shore of size $`a`$ from every
cut. Two of these distinct shores intersect if and only if
their cuts cross: equal sizes prevent containment, and their
union has size at most $`2a<n`$. No vertex belongs to three
chosen shores, by PCX7. If there are $`r`$ cuts, double counting
vertex membership and then using PCX8 gives
```math
                  ra\le2n\le10a+2.                         \tag{PCX9}
```

The original graph is simple by
[OR2](ORBIT-SEPARATION-FORCES-A-SMALLER-CUT.md#1-equal-order-parallel-reconnections-must-be-flowable)
and has minimum degree at least five by
[OR8](ORBIT-SEPARATION-FORCES-A-SMALLER-CUT.md#3-a-six-port-contraction-excludes-orbit-separation).
A two-vertex shore would consequently have boundary at least
$`5+5-2=8`$. Our nontrivial six-cut shore therefore has
$`a\ge3`$. PCX9 gives $`r<11`$, hence
```math
 \boxed{r\le10;\qquad r\le2\ \text{if }a=b=n/2.}             \tag{PCX10}
```

## Review and scope

The author read the complete saved argument, including the separate
complement-closure proof in Section 3 and the original five-copy
construction. An independent reader checked all 247 lines at SHA-256
bb750d3622ad37fd598e6b5bbd9db6d2b9c917a1d20092c42984139255a20ea8,
reopening PRG's complete support and size interface, the full
four-port cap-gluing, duplicated-port and five-copy proof, and OR2/8.
That review checked the third-cut geometry, both new closures and
the exact global count. The author read the final status, receipt
and navigation changes. Scoped Markdown, repair idempotence, Pandoc
mathematical conversion, heading targets, controls, whitespace and
EOF checks passed.
The crossing argument is a physical cut proof, not a classification
of abstract support sets. No graph census or external theorem is
used beyond the already written source arguments linked above.
The theorem bounds this entire family of original six-cuts. It
does not bound the vertices in a piece, count other six-cuts, or
prove a uniform finite core for the full conjecture.
