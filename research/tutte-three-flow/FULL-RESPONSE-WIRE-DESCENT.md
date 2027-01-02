# A simultaneous wire replacement preserves the full three-corner response

This strengthens the [four-cubic-piece descent](FOUR-CUBIC-PIECE.md) after a
permitted choice of the [bounded closure tree](GLOBAL-SINGLE-ZERO.md#8-a-bounded-cubic-closure-sharpens-the-boundary-reduction).
It replaces an original six-shore by three wires and preserves exactly the
three allowed marked responses. The smaller graph already has only its
cubic-star three-cut. Four-cuts may remain, so the original minimum defining
$`T`$ does not yet give a contradiction.

## 1. Choose the closure tree as a path

Use the actual $`T,Q,J`$ of the reconstruction. The normalized marked support
of $`T`$ is $`(++),(+-),(-+)`$ relative to its sole cubic $`r`$ and distinct
ordinary edges $`g,h`$. All other vertices are quintic, its only three-cut
is the $`r`$-star, and it has no four-cut. The saved
[five-shore theorem](THREE-CORNER-FIVE-CUTS.md) makes every ordinary five-shore
a singleton. The four marked endpoints are distinct. Also
$`\mu(T)\le\mu(H)-40`$, where $`\mu(X)=|V(X)|+|E(X)|`$.

In the reconstruction case $`b=7`$, the prescribed boundary values have
multiplicities five and two. The three deleted $`r`$-spokes have one sign
$`s`$, and each deleted mark contributes one $`s`$ and one $`-s`$. Choose
the cubic closure tree $`C=P_5`$: its bipartition has exactly five ports of
one sign and two of the other. Thus it realizes the prescribed boundary,
and all previous reconstruction and low-cut arguments apply to this choice.

Suppose the resulting $`J`$ has five cubics and a nonstandard four-cut.
Retain the notation of the [exact cut squeeze](FOUR-CUBIC-PIECE.md#1-setup-and-the-exact-cut-identity):
$`A`$ is its three-cubic singleton-support shore, $`B`$ the two-cubic
complement, $`U=A\cap V(Q)`$, $`F=A\cap V(C)`$, and $`S`$ the original
$`T`$-preimage of $`U`$. That proof gives:

- $`C[F]`$ is a three-vertex path and $`C-F`$ is connected with two vertices;
- $`\delta_T(S)=7`$, and $`S`$ contains exactly two $`r`$-neighbors and one
  endpoint of each mark;
- all four old-$`Q`$ ports of $`F`$ enter $`U`$, and no port of $`C-F`$ does;
- the four-cut consists of one internal $`C`$ edge and three old-$`Q`$ edges;
- $`B`$ supports exactly the two balanced four-port types other than
  $`A`$'s singleton type.

Because $`C=P_5`$, the set $`F`$ is an end $`P_3`$. Its four old-$`Q`$ ports
have signs $`s,s,s,-s`$: its middle vertex supplies the minority port.
Two of these ports are the equal $`r`$-spoke labels. Therefore the selected
$`g,h`$ labels in $`S`$ have opposite signs, as do their opposite ends.

Put $`W=V(T)\setminus(S\cup\{r\})`$. Then

```math
\delta_T(W)=\delta_T(S\cup\{r\})=7+3-2\cdot2=6.
```

Its six ports consist of three labelled ports from $`r`$ and the outside
ends of $`g,h`$, and three interface ports from the old-$`Q`$ cut. Denote
the labels by $`R,G,H`$ and the interface ports by $`1,2,3`$. Their outside
endpoints lie in $`S\cup\{r\}`$. In the forbidden corner the labelled triple
is nonuniform, with its minority at $`G`$ or $`H`$, because those two labels
are opposite. The $`R`$ endpoint is $`r`$; all interface endpoints are ordinary.

## 2. Match the ports using the exact forbidden fibre

The two cubics of $`C-F`$ form a two-cubic four-pole. Three of its ports are
the prescribed $`R,G,H`$ labels; the fourth is the internal tree-cut edge.
Fixing the forbidden-corner labels fixes that fourth value. Hence the exact
two-type support of $`B`$ says that its old-$`Q`$ portion, at those three
prescribed labels, admits exactly two of the three possible nonuniform
interface triples. The same holds after global negation. One interface
minority position is forbidden and the other two are allowed.

Match $`R,G,H`$ bijectively to $`1,2,3`$ and join matched ports by wires.
The fixed labels determine one interface tuple. It is forbidden exactly
when the minority labelled port is matched to the forbidden interface
position. This excludes one cell of the $`3\times3`$ assignment matrix,
in the $`G`$ or $`H`$ row.

Every ordinary outside vertex has at most two $`W`$-incidences: adjoining a
vertex with at least three to $`W`$ would give an ordinary cut of size at
most five with a nonsingleton shore. The vertex $`r`$ has exactly one
$`W`$-incidence. Thus the $`R`$ row cannot create a loop, and each of the
$`G,H`$ rows has at most one loop-producing assignment. The minority marked
row has at most two forbidden cells, the other marked row at most one,
and the $`R`$ row none. Choose an allowed cell in the first row, then an
allowed remaining cell in the other marked row; $`R`$ takes the last column.
An allowed loopless cross-matching therefore exists.

Let $`D`$ replace $`W`$ in the original $`T`$ by those three wires. Retain
the $`G,H`$ wires as the marked edges, oriented to agree with their original
outside incidences. They are distinct ordinary nonloop edges, even if they
share endpoints or are parallel. All surviving degrees are unchanged.

A forbidden-corner flow of $`D`$ would give an allowed interface tuple at
the prescribed labelled values. Push its outside portion through the
$`Q`$ bags contained in $`S`$ and attach the corresponding old-$`Q`$
$`B`$-shore flow. This would be a nowhere-zero $`\beta`$-flow on $`Q`$,
a contradiction. This uses forward contraction of a flow; it does not
assume that a $`Q`$-flow lifts to $`T`$.

For $`m(W)=|W|+|E_T(W)|`$, the exact measure is

```math
\mu(D)=\mu(T)-m(W)-3.
```

The three prescribed old-$`Q`$ label vertices in $`W`$ are distinct, so
$`|W|\ge3`$. Quintic degrees and $`\delta_T(W)=6`$ make $`|W|`$ even. Thus
$`|W|\ge4`$ and $`m(W)\ge11`$, giving $`\mu(D)\le\mu(T)-14`$.

## 3. Audit all three closures simultaneously

Choose the shore $`X`$ of any cut of $`D`$ to omit $`r`$. It is an ordinary
$`T`$-shore. Let $`k`$ count its old $`W`$-ports and $`j`$ the matching
wires with both endpoints in $`X`$. Then $`k\le5`$, $`j\le2`$, and

```math
\delta_D(X)=\delta_T(X)-2j.
```

For $`Y=V(T)\setminus(W\cup X)`$, which contains $`r`$,

```math
\delta_T(Y)=\delta_T(X)+6-2k.
```

There is no cut of $`D`$ of size at most two. For $`j=0`$ use the ordinary
lower bound five; for $`j=1`$ such a cut would require an old cut of size
at most four. For $`j=2`$, an old five-cut would be a singleton and could
not contain four ports. An old six-cut would have $`k\ge4`$ and give a
nonempty $`Y`$-cut of even size at most four, impossible in $`T`$.

For a three-cut, $`j=1`$ would require an old quintic singleton with an
internally closed pair, exactly a prohibited loop. If $`j=2`$, the old cut
has size seven. For $`k=5`$, $`Y`$ has cut three, so $`Y=\{r\}`$; this is
the surviving cubic-star cut. For $`k=4`$, $`\delta_T(Y)=5`$, whose
complementary shore $`W\cup X`$ is ordinary and nonsingleton. The saved
five-shore theorem excludes it. Thus $`D`$ already has only its $`r`$-star
three-cut. No three-cut localization is needed.

## 4. Restore all three allowed responses

The graph $`D`$ is admissible for the original $`H`$ class using $`r`$ and
one marked endpoint. Its measure is below $`H`$, so it has a nowhere-zero
flow. Its normalized support is a nonempty subset of $`\{++,+-,-+\}`$.
Every proper nonempty subset forces one of

```math
g=b_r,\qquad h=b_r,\qquad g=-h.
```

The [saved five-unit conversions](MARKED-CORE.md#rigid-pairs-permit-a-change-of-marked-vertex)
apply without assuming the absence of four-cuts. For a phase/edge relation,
delete $`r`$ and that ordinary edge, then attach the three-cubic path
selecting the forbidden five-port type. The only old three-cut was the
deleted $`r`$-star, so the contracted-cap graph is four-edge-connected.
Its path expansion is admissible with three marks.

For $`g=-h`$, delete the two distinct ordinary marked edges and attach the
two-cubic four-pole selecting the forbidden wire type. The sole remaining
old three-cut is the $`r`$-star; the expansion is bridgeless and every
three-cut separates $`r`$ and the two new cubic marks. Shared endpoints
or parallel marked edges do not change either cut formula. Each conversion
costs five and gives a smaller admissible nonflow graph than $`H`$.
Consequently $`D`$ has exactly all three original marked responses.

## 5. Exact output and remaining scope

The replacement $`D`$ is loopless and three-edge-connected, with one cubic
and quintic vertices elsewhere, distinct ordinary marked edges, only its
cubic-star three-cut, and exactly the original three-corner response. It
satisfies

```math
\mu(D)=\mu(T)-m(W)-3\le\mu(T)-14.
```

This preserves the full marked support, rather than only the unmarked
nonflow obstruction of the earlier descent. It does not assert equality
of all six-port tensors or of flow counts.

The [minimum class](THREE-CORNER-CORE.md#1-keep-the-three-minimum-classes-separate)
defining $`T`$ also excludes four-cuts. That property has not been established for $`D`$.
The definition allows shared marked endpoints, so those alone do not prevent
class containment. The possible four-cuts remain the sole obstacle to
invoking the existing $`T`$-minimum. A broader-minimum argument must retain
its upstream reconstruction hypotheses, or provide a response-preserving
decomposition at those cuts. No order bound or full three-flow contradiction
is claimed.

## Verification and scope

On November 30, 2026, the coordinating and independent five-flow reviewers
passed the actual scratch proof, including the path choice, exact fibre,
loopless matching, simultaneous cut audit, measure and complete response
restoration. Both also checked the simplification excluding the apparent
nonstar three-cut by the old five-shore theorem. Both reviewers then passed
the final integrated proof, README summary and dependency navigation.
No enumeration or numerical test is used.
