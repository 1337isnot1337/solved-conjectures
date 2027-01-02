# The five-cubic four-cut exception has a smaller four-cubic piece

This continues the [global low-cut theorem](LOW-CUT-STRUCTURE.md) using
the [original reconstruction annotations](GLOBAL-SINGLE-ZERO.md#8-a-bounded-cubic-closure-sharpens-the-boundary-reduction).
It proves a smaller fully critical
zero-boundary obstruction with controlled cubic placement. It does not
assert that the resulting graph belongs to the original $`R`$, $`P`$ or $`T`$
minimum class, or that all reconstruction data survive.

## 1. Setup and the exact cut identity

Suppose the reconstructed $`J`$ has five cubics and a four-cut without a
quartic-singleton or adjacent-cubic-pair shore. Write $`A`$ for its
three-cubic singleton-support shore and $`B`$ for the two-cubic shore.
The committed theorem gives boundary port multiplicities $`(2,1,1)`$ on $`A`$:
the repeated pair is at a quintic $`v`$; the other two ports have distinct
endpoints different from $`v`$. The wire cap excluding $`A`$'s singleton type
has exactly one closure loop, at $`v`$. After its deletion the cap $`L`$ is
fully partition-critical, has at least four cubics, and has vertex set $`A`$.

Five cubics occur only in the reconstruction case $`a=0,b=7`$ with no final
identification. Thus $`J`$ consists of the old $`Q`$ and the added five-vertex
cubic tree $`C`$, with one port at each of the seven supported $`Q`$ vertices.
All seven deleted incidences have been used individually: the three
$`r`$-spokes and the four ends of the distinct marked edges $`g,h`$ occur at
seven distinct original $`T`$ vertices and seven distinct $`Q`$ vertices.
The saturated-incidence calculation gives degree at least four at
supported $`Q`$ vertices and at least five elsewhere. Attaching the
port raises each supported degree by one, so every old $`J`$ vertex
has degree at least five.

Put $`U=A\cap V(Q)`$, $`F=A\cap V(C)`$, and let $`S`$ be the
original $`T`$-preimage of $`U`$. Here $`|F|=3`$. Let $`c,d`$ count
the components of $`C[F]`$ and $`C[V(C)\setminus F]`$,
respectively. Let $`\eta`$ count tree ports from $`F`$ into $`U`$, and
let $`i(S)`$ count the marked edges $`g,h`$ wholly inside $`S`$.

The old set $`U`$ is nonempty because it contains $`v`$. It is proper: otherwise
$`B`$ would consist of its two tree cubics, and a cut of size four would make
them adjacent, contrary to the nonstandard-shore hypothesis. Therefore
$`S`$ is a proper ordinary $`T`$-shore whose complement contains $`r`$ and another
vertex. In particular $`\delta_T(S)\ge5`$, with equality only for a singleton.

For the old-vertex set $`U`$ in $`J`$, the restored tree ports cancel the losses
at all deleted boundary incidences. A deleted marked edge internal to $`S`$
contributes no original cut edge but gives two restored ports. Hence

```math
\delta_J(U)=\delta_T(S)+2i(S).
```

The three cubic vertices in $`F`$ have cut degree $`3+2c`$ before being joined
to $`U`$. The four-cut condition is therefore the exact identity

```math
4=\delta_T(S)+2i(S)+3+2c-2\eta.
```

There are $`c+d-1`$ internal $`C`$ edges between $`F`$ and its complement, so the
number of old-$`Q`$ ports on $`F`$ is

```math
3+2c-(c+d-1)=4+c-d.
```

Consequently $`\eta\le4+c-d`$ and

```math
\delta_T(S)+2i(S)\le9-2d\le7.
```

## 2. The deleted-incidence budget fixes the tree placement

From the cut identity and $`\delta_T(S)\ge5`$ we get $`\eta\ge c+2\ge3`$. Distinct tree ports have
distinct old $`Q`$ endpoints, so $`S`$ has at least three vertices. Its old
ordinary cut is therefore at least six; the identity makes that cut odd, so it is
at least seven. Equality in the upper bound now gives

```math
\delta_T(S)=7,\qquad i(S)=0,\qquad d=1,\qquad\eta=3+c.
```

In particular $`S`$ contains neither whole marked edge, and every port on
$`F`$ enters $`U`$. Let $`t`$ be the number of supported $`Q`$ vertices in $`U`$. Because
$`S`$ can contain at most one endpoint of each marked edge and at most the
three neighbors of $`r`$, $`t\le5`$. Also $`\eta\le t`$.

If $`t=5`$, $`S`$ contains all three neighbors of $`r`$ and one endpoint of each
mark. Adjoining $`r`$ gives

```math
\delta_T(S\cup\{r\})=7+3-2\cdot3=4,
```

contrary to the defining absence of four-cuts in $`T`$. This is a proper
shore because $`U`$ is proper. Thus $`t\le4`$. Since $`c\ge1`$ and $`\eta=3+c`$, it follows
that

```math
c=1,\qquad\eta=t=4.
```

Those four supported vertices consist of exactly two neighbors of $`r`$
and one endpoint of each marked edge: the alternative of three
$`r`$-neighbors and only one marked endpoint again gives the forbidden
four-cut after adjoining $`r`$.

We have proved that $`C[F]`$ is a three-vertex path and its complement in $`C`$
is one edge. All four ports of $`F`$ enter $`U`$, and no port of the opposite
two tree vertices enters $`U`$. The original four-cut consequently consists
of one internal tree edge and three old $`Q`$ edges. The old $`Q`$ cut has
two incidences at $`v`$ and one at another old vertex $`q`$. The tree-cut
incidence on $`A`$ is at a cubic $`p`$. The nonloop closing wire is $`pq`$.

## 3. The smaller critical graph and its retained scope

The graph $`L`$ is exactly $`J[A]`$ plus the edge $`pq`$; the other closing wire
was the deleted loop at $`v`$. Therefore

```math
\mu(L)=\mu(J[A])+1=\mu(J)-\mu(J[B])-3\lt\mu(J).
```

Its cubics are precisely the three vertices of the path $`C[F]`$ and $`v`$.
All other vertices retain their degrees from $`J`$. The old vertex $`v`$ has
at most one edge to $`C[F]`$, since every $`Q`$ vertex has at most one tree
port. The new wire $`pq`$ does not join two cubics, because $`q`$ is an old
noncubic vertex distinct from $`v`$. Thus the induced cubic graph of $`L`$ is
either a connected four-vertex tree or a three-vertex path plus an
isolated cubic.

The graph $`L`$ is three-vertex-connected. The general transfer and
critical-piece argument in [Sections 1–4 of the separator proof](CUBIC-FRAME-SEPARATORS.md#1-setup-and-two-connectivity) applies
without any reconstruction-specific final degree step: at a two-vertex
separator, each nontrivial piece needs at least two old cubics, and the
poles are noncubic. Four cubics would therefore have to split two versus two as
unions of connected components of their induced subgraph. Neither of
the two placements just obtained permits that split. The initial
two-vertex-connectivity follows from full criticality, as in that note.

The bounded frame also survives. In this no-fusion case, take the old
boundary and all five tree vertices as the frame. There are at most
12 vertices, and their total degree is at most $`48+7+15\le75`$.
Keep its vertices in $`A`$ and add $`v`$ if necessary. Two old tree
cubics were removed, and the
only possible added frame vertex $`v`$ has degree three in $`L`$. Hence the new
frame has at most 11 vertices and total degree at most 72. Every vertex
outside it is still quintic. The global low-cut proofs reapply to $`L`$:
every four-cut has a quartic-singleton or adjacent-cubic-pair shore,
and every cubic-free five-shore is a quintic singleton.

For a cubic-free vertex set $`X`$ of $`L`$, its cut size is exactly its old cut
size in $`J`$: it omits $`v`$ and the three remaining tree cubics; the only
remaining changed boundary incidence, at $`q`$, is replaced by the wire $`pq`$.
Thus those cut profiles are retained directly, not only reproved.

This is a strictly smaller fully critical nonflow obstruction. It does
not bound the discarded $`B`$-shore or the original order. In particular,
no claim is made that $`L`$ retains the complete original marked-response
tensor, the exact seven-incidence reconstruction for arbitrary shores,
or the balanced-transfer witnesses defining earlier minimum classes.
It cannot yet be used as a contradiction to $`R`$-, $`P`$- or $`T`$-minimality.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow
reviewers passed the actual scratch proof, including the exact cut
identity, seven-incidence squeeze, cubic placement, criticality and
connectivity, frame bounds and retained-scope limitations. Both reviewers
also passed the final integrated file, its dependency links and the
README summary. The full Markdown and whitespace checks passed.
No graph enumeration or numerical test is used; no ordinary-order
bound is claimed.
