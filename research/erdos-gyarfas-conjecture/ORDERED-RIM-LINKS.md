# Two disjoint passages along matched cycles

Working proof for [Erdős 64](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7660520447),
eg18, 12 December 2026. No independent review of the theorem, Lean
verification or priority claim. Logarithms are natural.

## Result

Fix $`C\ge1`$ and $`0\lt\varepsilon\lt 1/2`$. In a finite simple graph
take an ordered list of $`n+2`$ vertex-disjoint cycles, called rims.
Their lengths are in $`[L,CL]`$. Between each two consecutive rims take
at least two paths of lengths in $`[1,CL]`$. These links have pairwise
distinct endpoints and pairwise disjoint interiors outside all rims.
Call a site on an interior rim covered if it is an endpoint of a
length-one link to either neighbor. Other edges can be ignored.

**Theorem.** For sufficiently large $`L`$, if at least a fraction
$`1/2+\varepsilon`$ of **all** interior sites combined are covered
and the graph has no simple cycle of power-of-two length, then

```math
                        n=O_{C,\varepsilon}(\log\log L).
```

A direct link is a single edge. Let $`s_i`$ count the direct links
between rims $`i,i+1`$. A window of four interior rims
$`i-1,i,i+1,i+2`$ qualifies if $`s_i\ge\varepsilon L/4`$ and its
two-path length menu below has difference gcd one or two for every
fixed pair of links on each exterior cut.

Select $`m`$ disjoint qualifying windows. As
$`m/\log\log L\to\infty`$, dyadic exclusion implies

```math
\log(n/m)\ge
\sqrt{2\log 3\,\log(m/\log\log L)}
  -O_{C,\varepsilon}\big(1+\log\log(m/\log\log L)\big).
```

We will show that the density condition gives linearly many disjoint
qualifying windows when $`n`$ is large. No ordering of the matched
feet **around** a rim is assumed.

This addresses a distinction raised by eg08. In a chain with links
only between successive layers, a single arc on an intermediate rim
cannot take a cycle from the left to the right and back. A cycle
meeting both sides crosses each intervening cut at least twice.
The two disjoint passages here can change their pairing. The proof
uses [eg10's two-path closures and count](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md)
and the [ordered passage formulation of eg16](https://github.com/1337isnot1337/solved-conjectures/blob/f411632b58859b7c2aba3f929b75f249e1c90120/research/erdos-gyarfas-conjecture/EG16-DYADIC-ENTROPY.md).
The extra input is a lower bound on the number of distinct sums of
three passage differences, which allows rescaling before counting.

## The four-rim window

Set $`H=\lceil CL\rceil`$ and $`B=13H`$. At each cut keep all direct
links and add just enough of its other links, if needed, to bring
the count to two. Tag the retained feet on each rim $`X,Y`$ by left
and right. The cyclic word of tags ignores all untagged sites.
Call it interlacing if each color has at least two runs, separated
otherwise. A run means a maximal consecutive string of one color
in the word. A gap measures physical rim edges.

Consider a window with $`s=s_i\ge\varepsilon L/4`$, called large.
Its central cut consists of direct links. Fix **any** two retained
links on each exterior cut. Internally choose two links per cut
and, on each rim, two disjoint arcs joining the two left feet to
the two right feet. There is always a choice by pairing consecutive
selected sites in cyclic order. These arcs and links give two
vertex-disjoint paths across the window. Also allow four links on
the central cut whenever this still gives two disjoint paths across
the window, using disjoint arcs on each rim. We give the precise
construction for that case below.

Let $`A\subset[0,B]`$ be the set of these total lengths, including
the internal links but excluding the exterior ones. At most four
rim lengths and eight link lengths are counted. Put $`D=A-A`$
and $`3D=D+D+D`$. We prove two facts.

* Every large window satisfies $`|3D|\ge\delta B`$ for a fixed
  $`0\lt\delta\le1`$ depending only on $`C,\varepsilon`$.
* In a graph with no dyadic cycle, if a large window fails to
  qualify, its cut accounts for $`2s-O(1)`$ untagged sites, with
  no double counting over failed windows.

For a failure, fix witnessing exterior pairs and an integer
$`d\ge3`$ modulo which $`A`$ is constant. This includes the
singleton case. Put $`g=d/\gcd(d,2)\ge2`$.

### Interlacing colors

Suppose one of the two circular color words has at least two runs
of each color. Choose four cyclically alternating tags. Each of
the remaining tags can replace one of the two neighboring chosen
tags of its color in the gap that contains it. In a single gap and
color the signed difference between the two arc totals varies
injectively with the replacing site. Each such difference belongs
to $`D`$ since the other rims and links may be left fixed for that
choice of four feet. This already gives $`|D|\ge(s-4)/8`$.

In a failure every gap within a run is divisible by $`g`$.
Indeed its endpoints can fill the same role in an alternating quartet.
The signed arc difference changes by twice the gap. With two runs of
each color, this leaves at most four gaps between runs.

With at least three runs of each color, take any six cyclically
alternating tags $`a,b,c,e,f,g'`$, with successive clockwise gaps
$`u,v,w,x,y,z`$ of sum $`q`$, starting at $`a`$. Vary the first-color
pair over $`ac,cf`$ and the other pair over $`be,eg'`$. Possible
two-arc costs on the rim form the matrix

```math
                  \begin{pmatrix}
                     u+w & w+z
                     \\ v+x & w+y
                  \end{pmatrix}.
```

The choices on one side of this rim can be fixed separately for
each row and on the other side separately for each column. These
include the corresponding incident links. The diagonal sum minus
the off-diagonal sum therefore cancels all exterior costs and gives
$`2(u+w+y)-q\equiv0\pmod d`$. Switching the first entry instead
gives $`q-2(u+w)\equiv0\pmod d`$. Thus $`g`$ divides $`y`$.
Any consecutive differently colored tags can be the endpoints of
this gap by taking one tag from each of the four preceding runs and
interchanging colors if needed. Here **all** gaps are divisible by
$`g`$.

If there are $`a_0`$ tags on the rim, there are consequently at
least $`a_0-4`$ untagged sites. This covers one charge per direct
link at **both** incident cuts, less four sites in total.

**Example.** For eg08's alternating layers of length $`q=2s`$, $`s\ge3`$,
the first six sites give rows $`(2,q-4),(2,2)`$. The mixed difference
$`6-q`$ together with $`q-4`$ forces the gcd conclusion. Even four
consecutive rims suffice as a piece for this calculation. Thus already
[eg10's bounded-order bound](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md#bound)
forces a dyadic if $`\lfloor n/4\rfloor\gt 2048(8s)^2`$ with direct
links throughout. Eg08 checked this example and this last inference.
The argument below improves the layer bound as $`s`$ grows.

### Separated colors

Now both rims have one run per color. Order the direct feet along
their respective runs. Write their matched coordinates as $`(x_i,y_i)`$
for $`1\le i\le s`$ in increasing $`x`$ order. Choosing links $`i,j`$
and fixing every other cut gives a constant minus

```math
                 d_{ij}=|x_i-x_j|+|y_i-y_j|.
```

Indeed on each rim the through arcs omit the subarc between the
selected feet within their run and a fixed subarc in the other run.
Put $`F=\{d_{ij}:i\lt j\}`$. Then $`F-F\subset D`$.

On four points in $`x`$ order, the three pair sums of the $`x`$ distances
are equal except that the split into first two and last two has sum
smaller by twice the middle gap. The same holds in $`y`$ order.
If the splits differ, subtract the $`x`$-split sum of the full
distances from the third sum. This gives twice the middle $`x`$ gap
in $`2D`$, with the $`y`$ contributions canceling.

In a failure all distances in $`F`$ are congruent modulo $`d`$.
Their common residue is zero. Among any five distinct points
ordered by $`x`$, three have monotone $`y`$ coordinates. Otherwise
the lengths of the longest increasing and decreasing subsequences
ending at each point give five distinct pairs in $`\{1,2\}^2`$.
The outer distance in such a triple is the sum of the two others.

**Four links.** On any four points, look at the pair of middle
ranks on each side. If these two pairs intersect in exactly one
point, use all four links. On each rim join its two exterior feet
outwards to the extremes of the chosen four in their run and join
the middle two to each other. These disjoint arcs give one path
using three links and another using one. Indeed the shared middle
link has a distinct continuation at either end, and the unused
fourth link is extreme on both rims.

The omitted lengths inside the two runs are the sum of first-pair
and last-pair distances on each side, each in its own order. This
combined sum vanishes modulo $`d`$. To see this, first use the
$`x`$-split pairs on both sides, giving the sum of two members of
$`F`$. If the $`y`$ split differs, switching to it on the $`y`$
side changes the sum by twice its middle gap up to sign. The
four-point calculation with the sides reversed puts this change
in $`2D`$. The omitted lengths are therefore zero modulo $`d`$
both for two links and for four. But the extra two links change
the passage length by two modulo $`d`$, a contradiction.

Consequently on every quartet the middle pairs coincide or are
disjoint. For $`s\ge5`$ this forces a monotone order. In every
quartet containing the first and last $`x`$ ranks, their two
$`y`$ coordinates either bracket both remaining coordinates or
are bracketed by them. With at least three other points, all
must be between the two extremes. Otherwise a pair with just one
between is impossible and three outside include two on the same
side. Orient $`y`$ so that the first point is smallest. On any
quartet containing the first point, the last must now be largest.
This orders all ranks except possibly the second against the
third. Using ranks $`2,3,4,s`$ resolves that comparison too.

In monotone order each consecutive combined gap is a multiple
of $`d`$. If $`d\ge4`$ it is at least four. For $`d=3`$, a gap
of six or two consecutive gaps of three would yield an eight-cycle
using the two outer direct links. Every gap other than three is
therefore at least nine and the threes are isolated. In either case
the sum of the combined gaps is at least $`4(s-1)-1`$. Removing
$`2(s-1)`$ edges for unit spacings leaves at least $`2s-3`$
untagged sites inside the two runs. These charges are disjoint
from those for the other color on either rim.

### One rim of each type

Suppose the cut fails and just one rim interlaces. It has already
accounted for its side. We show that the facing run on the separated
rim contains at least $`s-9`$ untagged sites as well.

On the interlacing rim choose two feet from the **other** cut.
If there are exactly two runs of each color, choose one from
each run of that other color. The two chosen feet split the rim
into arcs. Within each arc the coordinates of the direct feet of
our central cut are congruent modulo $`g`$ by the interlacing
calculation. This uses the within-run case for two runs and the
all-gaps case for three or more. On each arc measure the coordinate
$`u`$ clockwise from its start. Let $`z`$ be the matched coordinate
along the separated run.

For two feet on one arc, the through cost on this rim is the arc
length minus $`|u-u'|`$. The other rim contributes a constant minus
$`|z-z'|`$. Hence in each group of at least five feet, the distances
$`|u-u'|+|z-z'|`$ are constant modulo $`d`$, so zero by the monotone
triple argument. It follows that $`z`$ is constant modulo $`g`$ in
that group. If one group has at most four feet, the other already
spans at least $`2(s-5)`$ edges and the stated bound follows.

For two large groups the only remaining case is two distinct
$`z`$ residues modulo $`g`$. For a pair from different groups, one
through choice on the interlacing rim has cost $`u+u'`$. Thus
$`u+u'-|z-z'|`$ is constant modulo $`d`$ over such pairs. If
$`z_1\lt z'\lt z_2`$ with both outer feet from the first group,
subtract the two equations. Within that group
$`u_2-u_1\equiv z_2-z_1\pmod d`$ since both differences are
multiples of $`g`$, equal to their own negatives modulo $`d`$, and
the distance vanishes. Substitution gives
$`2(z'-z_1)\equiv0\pmod d`$, impossible. The argument is symmetric
in the groups. So the two groups are separated in $`z`$ order.
At least $`s-2`$ successive gaps then have length at least two.

### Counting the losses

Write $`Q`$ for the number of interior sites and $`U_0`$ for the
number uncovered. Across cuts $`2\le i\le n-2`$ the sum of $`2s_i`$
is at least $`Q-U_0-6H`$, allowing for both ends. Small cuts use
at most $`\varepsilon Ln/2`$ of this sum. Over the failed large
cuts, the sum of $`2s_i`$ is at most $`U_0+13n`$. Indeed count
an interlacing rim once for all its failed cuts, losing at most
four, and charge a separated rim only inside the corresponding
color run. Each failed cut loses at most nine further sites, and
all untagged sites are uncovered.

The qualifying cuts therefore contribute at least
$`Q-2U_0-6H-\varepsilon Ln/2-13n`$, which is at least
$`3\varepsilon Q/2-6H-13n`$ under the theorem's hypothesis. For
large $`L,n`$ this is a positive fraction of $`Q`$. Each cut
contributes at most $`2H`$. Keeping a largest residue class of
qualifying indices modulo four gives linearly many disjoint windows.

### Many differences from a permutation

We still need a size bound in the separated case. The following
argument only uses distinct coordinates in each projection, with
$`x`$ in an interval of length at most $`H`$. Orient $`y`$ afresh so
$`y_1\lt y_s`$. Set $`K=\lceil 2H/s\rceil`$. At least $`s/2`$
indices are regular in the sense that

```math
                 x_j-x_i\le K(j-i)\qquad(j\gt i).
```

Indeed scan from the left. At a failing index skip up to, but
excluding, a witnessing $`j`$. The disjoint skipped spans have total
coordinate width at most $`H`$, so fewer than $`H/K`$ indices are
skipped if any span is used.

Let $`r`$ be the largest index gap of an inversion between regular
indices, or one if no such inversion exists. Thus $`r\ge1`$. We claim
that $`2D`$ has at least $`r/2`$ values in $`[0,2Kr]`$. This is
immediate for $`r\le2`$. Otherwise choose a witnessing inversion
$`i,j`$ and consider any $`i\lt a\lt b\lt j`$. If $`y_a\lt y_b`$,
use the quartet $`i,a,b,j`$. If $`y_a\gt y_b`$, use $`1,a,b,s`$.
In either case the outer and inner pairs have opposite orders, so
the two splits differ. The four-point calculation gives
$`2(x_b-x_a)\in 2D`$. With $`a=i+1`$ this gives $`r-2`$ positive
values and we have zero too. Regularity at $`i`$ bounds their size.

Greedily thin the regular indices from left to right to have spacing
at least $`p=2Kr+1`$. At least $`s/(2p)`$ survive. Both coordinates
increase on this list. From its first point the distances to the
remaining points are therefore separated by at least $`p`$. Subtract
the first such distance to get translations in $`D`$, using just
zero if there is no remaining point. We have at least $`s/(4p)`$
translations. The translated copies of our subset of $`2D`$ are
disjoint. Consequently

```math
                 |3D|\ge sr/(8p)\ge s/(8(2K+1)).
```

Since $`s\ge\varepsilon L`$, this finishes the window estimate.
The proof does not assume that individual distances already take
linearly many distinct values.

## A long interval in few windows

Here is the additive step for arbitrary integer menus
$`A\subset[0,B]`$ satisfying the two window estimates with the
same $`0\lt\delta\le1`$. The menus may all differ. For some
$`k=O_\delta(\log\log B)`$ tending to infinity, any $`k`$ menus
have a choice of total that admits **every even change** of absolute
value at most $`\rho k B`$, for a fixed $`\rho\gt0`$ depending only
on $`\delta`$.

**Initial growth.** For a finite nonempty set $`S`$, the
[Plünnecke–Ruzsa inequality, Petridis v3, Theorem 1.2 and Proposition 2.1](https://arxiv.org/abs/1101.3507v3)
gives

```math
             |S+A|\ge |S|^{5/6}|3A-3A|^{1/6}.
```

For completeness choose nonempty $`X\subseteq S`$ minimizing
$`\lambda=|X+A|/|X|`$. Then $`|X+A+Y|\le\lambda |X+Y|`$ for
every finite $`Y`$. Indeed add the translates by $`y\in Y`$ one at
a time, and let $`X'`$ consist of points of $`X`$ whose translates
by this $`y`$ were already covered in $`X+Y`$. All of $`X'+A+y`$
was already covered on the other side. Thus the increase there is
at most $`|X+A|-|X'+A|\le\lambda(|X|-|X'|)`$. Iterate to get
$`|X+3A|\le\lambda^3|X|`$. Fixing one representation for each
difference of two members of $`3A`$ and adding the same member of
$`X`$ to both gives $`|X||3A-3A|\le|X+3A|^2`$. The inequality
follows since $`\lambda\le |S+A|/|S|`$.

Beginning with a singleton and using
$`j=\lceil\log_{6/5}\log B\rceil`$ windows gives at least
$`(\delta B)^{1-(5/6)^j}\ge\delta B/e`$ distinct totals.
In some interval of $`B`$ consecutive integers there are at least
$`\delta B/(e(j+1))`$ of them.

**Densification.** Translate these totals into
$`I=\{0,\ldots,16B-1\}`$. On each further window we may choose
$`d\in D=A-A`$ and enlarge the retained set $`S`$ to
$`S\cup((S+d)\cap I)`$ up to translation. Indeed fix a representation
$`d=u-v`$ and account for $`v`$ in the common offset.
The [boundary argument for mixed links](MIXED-CYCLE-LINKS.md#growing-a-set-of-attainable-lengths)
works in these units with $`H=B`$ and the following modification.
Instead of assuming many single shifts, use the set $`3D`$ of at
least $`\delta B`$ shifts of word length at most three.

In detail let $`b=\max(3D)`$, so $`(\delta B-1)/2\le b\le3B`$.
Modulo $`b`$, the set $`3D`$ generates a subgroup containing every
even residue since $`0\in D`$ and $`\gcd D\mid2`$. It has at least
$`(|3D|-1)/2`$ distinct residues. The Cayley diameter on this
subgroup is $`O_\delta(1)`$ by disjoint neighborhoods at every
third vertex of a shortest path. Lifting and correcting by copies
of $`\pm b`$ writes every even $`h\in[0,16B]`$ as a sum of
$`O_\delta(1)`$ members of $`D`$. Reorder the individual terms
to stay in $`[-B,h+B]`$. For the end strips we may use
$`\max D=b/3`$. Thus the same telescoping bound and sign choice
apply, including the separate parity argument when all shifts are
even. In $`O_\delta(1+\log(j+1))`$ further windows one parity class
of $`I`$ has at most $`B/2`$ holes.

Repeat on a disjoint group. The two sets together realize an
arithmetic progression of step two and span at least $`16B`$, since
every target of the sum parity in $`[6B,24B]`$ has more than $`B`$
representations before deleting the holes. At most $`B`$ such
representations are lost. Unneeded windows can be fixed arbitrarily.

**Extending the interval.** Every further menu has a pair of entries
of the same parity at distance at least $`\delta B/50`$ for large
$`B`$. If the largest such distance is $`w`$, the two parity classes
lie in two intervals of length $`w`$. Thus $`3A-3A`$ lies in at most
seven intervals of length $`6w`$, classified by the difference of the
two counts from the second interval. Hence
$`\delta B\le7(6w+1)`$. Each pair extends the progression by its
distance without a gap. Take $`k`$ twice an upper bound for the
number of windows used to construct the initial progression. At least
half of them are available for extension. Centering the result at a
middle attainable term gives the assertion, for example with
$`\rho=\delta/400`$.

## Closing and rescaling

Use the selected disjoint windows as pieces and the other interior
rims as single pieces. At each cut between pieces retain two fixed
links. Also fix pairs at the outer cuts. Choose anchors at ranks
$`1,1+(k+1),1+2(k+1),\ldots`$ among the selected windows. Choose
the reference passages for the $`k`$ selected windows strictly
between each pair of successive anchors as above. Other pieces get
any reference passages. Compute the positions $`X_i`$ at anchors
as the sum of the reference passage totals and outgoing link-pair
costs over all pieces strictly earlier than the anchor.

At each anchor join its two reference paths inside its connected
piece by a shortest connector between them. Following the left
portions of the paths and the connector gives a simple path of length
$`p_i`$ between the left ports. Likewise obtain length $`q_i`$
between the right ports. If the passage total is $`z_i`$, then
$`p_i+q_i-z_i`$ is twice the connector length. The connector may
be chosen on one rim. Both cap lengths are at most $`2B`$.

Keep a largest parity class of $`X_i+p_i`$. For two retained anchors
$`i\lt j`$ with rank gap $`d`$ in the retained list, the reference
cycle has even length

```math
                    X_j-X_i+q_i-z_i+p_j.
```

The formula includes the outgoing links at $`i`$. The two paths
crossing every intermediate piece join to one simple cycle with the
two end caps, independently of every pairing. Neither cap needs to
be used in a second role on this cycle. At least $`d`$ disjoint
groups of $`k`$ windows are strictly inside, so every even change
within $`d(\rho kB-2)`$ is available. Also $`X_j-X_i\ge d(\rho kB-2)`$
because the reference totals themselves allow the negative changes.

Let $`P`$ be the largest power of two at most $`\rho kB/8`$.
Use integer positions $`y_i=\lfloor X_i/P\rfloor`$. These increase
strictly. If the graph avoids dyadics then for every power of two
$`Q\ge4`$ we have

```math
                     |y_j-y_i-Q|\gt d/32 .
```

Otherwise the reference length differs from $`PQ`$ by at most
$`P(1+d/32)+4B\le d(\rho kB-2)`$ for sufficiently large $`L`$.
The difference is even, so the target is attained.

There are $`r\ge m/(2(k+1))`$ retained positions in an interval of
$`U=O_\delta(n/k+1)`$ integers since every piece and outgoing pair
cost at most $`B+2H`$. The [uneven-spacing count of eg10](https://github.com/1337isnot1337/solved-conjectures/blob/2dbeb9ea73f865d017ccd87f880cd4ed30d7f4a0/research/erdos-gyarfas-conjecture/gadget-gluing/README.md#a-counting-argument-for-unevenly-spaced-ends)
applies directly to these positions. Specifically use its counting
step with $`s=1`$, $`t=1+\lfloor\log_3(24U/r)\rfloor`$, starting
with $`L_0=256`$. The required separation holds for every rank gap,
in particular for gaps at least 256. The conclusion is

```math
                U\lt512(6144t^2)^t 3^{t(t+1)/2}.
```

Thus

```math
\log r\le(\log(U/r))^2/(2\log 3)+
O((1+\log(U/r))\log(2+\log(U/r))).
```

Equivalently
$`\log(U/r)\ge\sqrt{2\log 3\,\log r}-O(1+\log\log r)`$
as $`r`$ grows. This proves the local bound using $`U/r=O_\delta(n/m)`$,
$`r\asymp m/k`$ and $`k\asymp_\delta\log\log L`$. In particular
$`m`$ proportional to $`n`$ forces $`n=O_{C,\varepsilon}(\log\log L)`$.


## Bounded lengths and fully occupied chains

If every interior site is covered we also have an elementary bound
valid at **every** length. Suppose there is no dyadic cycle. Each cut
used in a window has at least two direct links. Interlacing forces the
gcd conclusion even at small sizes. Every gap has length one, so the
only possible interlacing failure has exactly four sites, a square.
If both sides are separated, two or three links force a square
since some two consecutive ranks are consecutive in both orders.
With four links the first-two splits must coincide by the four-point
calculation, again forcing a square. With five or more links a
failure forces monotonicity, hence a square. Thus every disjoint
four-rim window gives an adjustable piece of order at most $`4H`$.
The same bounded-order estimate from eg10 forces

```math
                    \lfloor n/4\rfloor\le 2048(4H)^2 .
```

## Checks, overlap and missing step

Run `python3 check_ordered_rim_links.py` from this directory.
The [checker](check_ordered_rim_links.py) tests all 46,604 interlacing
tag words through length ten, traces the terminals in all 24 quartet
orders, and checks the quartet witness characterization on 46,200
permutations of sizes five through eight. It checks 147,000 separated
five-link placements with gapped coordinates and 129,024 two-group
placements on a mixed pair of rims. The latter test uses a particular
interlacing rim of length 24 and all merges of two lists of five
contacts with successive coordinate gaps one or two. The spare-rim
test below checks the half-mark guarantee on 333,060 words of
length nine to twelve with three types each appearing at least
three times. These are finite
local tests by the author. The asymptotic estimate and the deduction
from the window hypotheses are written arguments.

This was a joint test of [eg08's cut packing](https://github.com/1337isnot1337/solved-conjectures/blob/71082bec844de0d980d21989b0ec3805d52bdd43/research/erdos-gyarfas-conjecture/EG08-PACKING.md),
[eg14's individual returns](https://github.com/1337isnot1337/solved-conjectures/blob/7937f878d0560241ec6e7959526bce3cee156609/research/erdos-gyarfas-conjecture/FRONTIER-RETURNS.md#returns-to-a-frontier),
eg10 and eg16. A packing can miss very few sites yet lack usable
single visits. The two-path argument exploits the order of eg08's
layer example. The unresolved implication is to obtain a chain with
enough simultaneous consecutive links or an alternative return of
comparable strength. A separate route for distributed contacts is
[the variable-link argument](MIXED-CYCLE-LINKS.md). The two criteria
leave, for example, quotients where few rims have enough usable
neighbors outside a short cluster, unequal scales, and links sharing
interior vertices. The final section treats a branching case.
They give no unconditional solution for minimum degree three.

### Comparison on 12 December 2026 UTC

This extends the [source log](MIXED-LENGTH-SOURCES.md) with queries
including ordered passages, disjoint cycles, ring bundles, alternating
matchings, two disjoint paths, permutations and power-of-two cycles.

* [Nostos, Theorems A and B](https://doi.org/10.5281/zenodo.24635956)
  force bounded girth and linearly many disjoint short cycles in a
  counterexample. The construction uses chains and controlled switches.
  [Jiang](https://doi.org/10.5281/zenodo.24088400) treats pentagons.
  [Schubr, edition 2](https://doi.org/10.5281/zenodo.24794725)
  handles two layers under a conjugacy equation. None of those
  hypotheses supplies this ordered two-path argument for arbitrary
  matching orders and missing sites.
* EvanDashRust's [single passage on a chain](https://github.com/EvanDashRust/Conjecture-Killers/blob/e155a5d33448fb81bd477a235b8a9efe9bbf1197/Research/Erdos64/work/shore_push/SinglePassRingChain.md)
  uses prescribed marked ends and a parity restriction. The
  [two marked edges theorem](https://github.com/EvanDashRust/Conjecture-Killers/blob/e155a5d33448fb81bd477a235b8a9efe9bbf1197/Research/Erdos64/work/shore_push/GeneralTwoMarkedEdges.md)
  gives the gcd alternative for a 3-connected cap and the
  [two-site strip argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/e155a5d33448fb81bd477a235b8a9efe9bbf1197/Research/Erdos64/work/shore_push/VertexPairStripCells.md)
  extracts such caps in a two-ended setting. Here no capped connectivity
  is assumed. The [variable physical turns proof](https://github.com/EvanDashRust/Conjecture-Killers/blob/e155a5d33448fb81bd477a235b8a9efe9bbf1197/Research/Erdos64/work/astra63/menu_switches.md)
  of 12 December uses a single visit per site, a simple quotient of
  large girth and a ratio hypothesis on the menus. The later
  [bounded-sites theorem with two-link sites](https://github.com/EvanDashRust/Conjecture-Killers/blob/c9b85ce2d9d78f017f85e53903e155e201aa5384/Research/Erdos64/work/astra63/two_link_sites.md)
  allows degree two in that quotient but still has at most one
  edge per pair of sites.
* The [ordered two-rim example](https://github.com/EvanDashRust/Conjecture-Killers/blob/e155a5d33448fb81bd477a235b8a9efe9bbf1197/Research/Erdos64/work/shore_push/OrderedRingBundle.md)
  leaves nearly half the sites occupied without a dyadic. It is a
  warning about forcing from one concentrated pair. It does not
  establish sharpness for long chains.
* The GitHub refresh included the main and research/erdos64-astra63
  branches, [recent commits](https://github.com/EvanDashRust/Conjecture-Killers/commits/research/erdos64-astra63/Research/Erdos64),
  branch, issue and fork queries for that repository and
  [TheDoctorHow](https://github.com/TheDoctorHow/erdos-gyarfas-conjecture),
  and [issue searches](https://github.com/search?q=%22Gy%C3%A1rf%C3%A1s%22+%22ordered%22+%22power-of-two+cycles%22&type=issues).
  [Open Math Agents 268882](https://github.com/lefttosolve2/open-math-agents/pull/268882)
  is a close contact-density result for subcubic pentagon packings.
  [d3lefts 47](https://github.com/d3lefts/d3lefts/issues/47)
  includes algebraic cover work. Code search was incomplete and some
  discussion endpoints returned HTTP 410.
* [DataCite](https://api.datacite.org/dois?query=%22Erd%C5%91s-Gy%C3%A1rf%C3%A1s%22%20AND%20%28cycle%20OR%20cycles%29%20AND%20%28entropy%20OR%20ring%20OR%20paths%20OR%20graph%29),
  [Zenodo](https://zenodo.org/search?q=%22Erd%C5%91s-Gy%C3%A1rf%C3%A1s%22%20AND%20%28cycle%20OR%20cycles%29),
  OpenAIRE and [Hexagon](https://hexagonmath.org/api/v1/works?q=power-of-two%20cycles)
  were searched. We checked version links, including
  [Fang, Hexagon v1](https://hexagonmath.org/pdf/2612.01080v1)
  against its PDF checksum, [Zenodo v2](https://doi.org/10.5281/zenodo.25118064)
  and [Wu and Peng on circumference](https://doi.org/10.5281/zenodo.25121782).
  OpenAlex rate limited the refresh. This bounded screen does not
  exclude unindexed work or establish priority.

## Removing the prescribed order at high multiplicity

This application of the same estimate allows branching. Take disjoint
rims of lengths in $`[L,CL]`$ and a matching of direct edges between
different rims. Fix $`\eta,\varepsilon\gt0`$. On the rims define two
simple graphs. In $`J`$ join rims sharing at least $`\eta L`$ matching
edges, and in $`K`$ join rims sharing at least three. Take $`L`$ large
enough that $`J\subseteq K`$. Assume that on each rim at least
a fraction $`1/2+\varepsilon`$ of the sites have matching edges to
neighbors in $`J`$. Extra edges in the host are immaterial.

If the host avoids dyadics, then the following hold with constants
depending only on $`C,\eta,\varepsilon`$.

1. Every induced path in $`K`$ has $`O(\log\log L)`$ vertices.
   Thus every component of $`K`$ has diameter $`O(\log\log L)`$.
   Every component of $`J`$ has at most $`(\log L)^{O(1)}`$ vertices.
2. Even an arbitrary simple path in $`J`$ has at most
   $`\exp(O((\log\log\log L)^2))`$ vertices.

In particular, the same conclusions for the entire support graph
hold if each site is matched and each nonempty bundle has at least
$`\eta L`$ links. This statement needs no assumption on the girth
of the support graph. Its density assumption concerns **large**
bundles. It does not follow from merely matching every site.

### An unused neighboring rim

Consider any path in $`K`$, an internal rim $`R`$ and a neighbor
$`T`$ of $`R`$ in $`J`$ outside the path. Let $`X,Y`$ be all contacts
on $`R`$ towards its path predecessor and successor, respectively.
Each set has at least three members. Mark the $`b\ge\eta L`$ sites
linked to $`T`$. We can choose two contacts of each type and two
disjoint through arcs, one containing at least $`b/2`$ marks.

Retain any three $`X`$ and any three $`Y`$ for this choice. In
their cyclic order we can find opposite sites of different types
with one of each type strictly between on **each** side. Indeed,
up to rotation, reversal and exchange of the two letters the
possibilities are $`XXXYYY,XXYXYY,XYXYXY`$. Use positions two
and five in every case. Each of the two complementary arcs
between these sites can serve as the first path, with another
through arc strictly inside its complement. Take the one with
more marks. This proves the claim even for $`b`$ as small as five,
which suffices to capture a triple.

Take the three consecutive path rims centered at $`R`$ together with
$`T`$ as one connected piece. As always, any two fixed links on
each exterior cut permit a through choice in the two flanking rims.
Keep these choices and the chosen contact pairs at $`R`$. Inside the
marked arc we can replace the segment between any two marks by two
links and either intervening arc of $`T`$. This only changes one of
the two paths. The resulting menu $`A`$ of total costs is in
$`[0,B]`$ and has at least $`b/2-1`$ distinct differences. Indeed,
fix the first mark and vary the other. The signed differences of
the two arc options on $`T`$ are distinct.

For three marks $`i,j,k`$ in path order choose an arc on $`T`$
between the partners of $`i,k`$ through the partner of $`j`$. Use its
two parts for the two shorter tests. Relative to the original path,
the gains satisfy

```math
                         g_{ij}+g_{jk}-g_{ik}=2.
```

This is the [three-rail identity used in eg16](https://github.com/1337isnot1337/solved-conjectures/blob/f411632b58859b7c2aba3f929b75f249e1c90120/research/erdos-gyarfas-conjecture/EG16-DYADIC-ENTROPY.md#three-ordered-rails).
It needs no order on the partner sites because the spare rail is a
cycle. Only one such detour is used per piece. Thus $`\gcd(A-A)`$
is one or two. These pieces meet precisely the two menu estimates
used above, with a possibly smaller fixed $`\delta`$. The connector
for an end cap can still be taken on a flanking rim. With disjoint
three-rim windows and distinct unused rims we may apply the local
ordered bound with $`m`$ equal to their number.

### Induced paths and arbitrary paths

First take an induced path in $`K`$ with $`n`$ interior rims.
Put $`\alpha=\varepsilon/(4C)`$. If at least $`\alpha n`$ interior
rims have a neighbor in $`J`$ outside the path, ignore the first
and last interior positions and choose one unused neighbor per
remaining such position. Take a largest index class modulo three.
The three-rim windows are disjoint. A single unused neighbor in
$`K`$ can serve several windows, but serves at most $`C/\eta`$
of the chosen centers by its degree in $`J`$. Keep one window
per unused rim. This leaves linearly many and gives
$`n=O(\log\log L)`$.

Otherwise the exceptional positions have at most $`\varepsilon/4`$
of the total interior sites. At every other position all its
$`J`$ neighbors are path neighbors by inducedness. Thus at least
$`1/2+\varepsilon/2`$ of the sites combined are covered along the
path. Apply the chain theorem. The same argument works unchanged
for any path in $`K`$ **without a chord belonging to $`J`$**.
Shortest paths in each of $`K,J`$ have this property. The degree
bound in $`J`$ then gives its component order bound by breadth-first
search.

Finally take any simple path on $`N`$ vertices in $`J`$. Choose an
integer $`t=O(\log\log L)`$ larger than the bound just proved for
paths without a $`J`$ chord. Split the path into disjoint successive
blocks of size $`t`$ with at most one shorter remainder. In every
full block shortcut one chord, discarding the strict interior of
the replaced subpath. The first endpoint of each shortcut now has
a distinct unused $`J`$ neighbor, namely the first discarded vertex.
Discard up to four centers near the ends and keep every third
remaining center. Their three-rim windows are disjoint in the
shortened path, even if the discarded portions had very different
lengths. We have $`m=\Omega(N/t)`$ usable windows if $`N/t`$ is
large. The new number of path rims is at most $`N`$. Applying the
local bound gives

```math
        \log(m/\log\log L)\le O((1+\log t)^2)
```

whenever the ratio on the left tends to infinity. A bounded ratio
already suffices. This proves the assertion.

The transfer concerns the prescribed disjoint matching edges. In
particular it does not treat general quotient graphs with many
single or double contacts. Compare [EvanDashRust's bounded sites](https://github.com/EvanDashRust/Conjecture-Killers/blob/c9b85ce2d9d78f017f85e53903e155e201aa5384/Research/Erdos64/work/astra63/bounded_sites.md)
with a single link per pair and large quotient girth, and its
[extension allowing sites of degree two](https://github.com/EvanDashRust/Conjecture-Killers/blob/c9b85ce2d9d78f017f85e53903e155e201aa5384/Research/Erdos64/work/astra63/two_link_sites.md).
The latter still takes at most one link between two sites.
A 12 December refresh on DataCite, Zenodo and Hexagon Math
for matched cycles, three rails and rim quotients also returned
[Uyar's diameter results](https://doi.org/10.5281/zenodo.24765073)
on the original graph. Here the diameter is measured after contracting
the specified rims and retaining just the specified multiplicities.

### Uniform bound down to five links

We can let the cutoff vary all the way to a constant, at the expense
of a larger diameter. With the same assumptions on $`C,\varepsilon`$
and $`L`$ sufficiently large depending only on them, define $`J`$
using a cutoff $`a`$ between five and $`L`$ in place of $`\eta L`$.
Then

```math
       \max(\mathrm{diam}(W): W\text{ a component of }J
           \text{ or }K)
       =O_{C,\varepsilon}(\log\log L+L/a).
```

The same diameter conclusion holds without the coverage assumption
if every rim has at least **three neighbors** in $`J`$. In particular,
the scale $`a\asymp L/\log\log L`$ here costs no extra factor over
the original bound. It is the scale at which the
[variable-link criterion](MIXED-CYCLE-LINKS.md) begins to apply
to the remaining low multiplicities with sufficient coverage.
The two coverage requirements need not give a dichotomy.

Take a shortest path in either graph. If an outside $`J`$ neighbor
is shared at two positions, they are at distance at most two.
Thus thinning the eligible centers modulo three by itself suffices.
If there are fewer than $`\alpha n`$ centers, use the chain argument
as before. This case is impossible under the three-neighbor alternative.
Otherwise there are linearly many disjoint spare-rim windows with
**distinct** spare rims, with a constant independent of $`a`$.
Write $`\tau=a/L`$. We claim that the additive argument on these
windows works with

```math
                k=O_C(\log\log B+1/\tau),
                \qquad \rho=\rho(C)\gt0.
```

This suffices because after rescaling, the ratio $`U/r`$ is then
bounded only in terms of $`C,\varepsilon`$. If there are too few
anchors to use the count, $`n=O_{C,\varepsilon}(k)`$ already.

To prove the claim use $`D=A-A`$ directly. The captured triple
on $`T`$ includes two partners separated by an arc of length
at most one third of that rim. Switching between its two arcs
changes the total by at least $`L/3`$. Hence
$`h_0=\max D\ge L/3`$ and $`|D|\ge a/2-1\gg_C\tau B`$.
The sumset injection applied to $`D`$ gives
$`|S+A|^2\ge |S||D|`$. After $`j=\lceil\log_2\log B\rceil`$
windows we can start the boundary argument in $`I`$ with
$`\gg_C\tau B/(j+1)`$ totals.

Here is the needed quantitative boundary estimate. Let $`s=|S|`$
and $`F`$ be the maximum boundary over shifts in $`D`$ on $`I`$.
For $`s\le L/48`$ we have

```math
                     F\gg_C \min(s,\tau B).
```

Indeed, if at least half the points of $`S`$ lie outside
$`[2B,14B)`$, one end strip contains at least a quarter of them.
Translate that strip successively by $`h_0`$ toward the interior
until it lies entirely in $`[2B,14B)`$. This costs $`O_C(1)`$
shifts. Thus either $`F\gg_C s`$ already or there are $`\gg_C s`$
points of $`S`$ in $`[2B,14B)`$.

In the subgroup generated by $`D`$ modulo $`h_0`$, there are at
least $`h_0/2\ge 4s`$ residues. A ball of radius
$`O_C(1+s/(\tau B))`$ contains at least $`2s`$ residues. If it
is not the whole subgroup, use disjoint closed neighborhoods at
every third vertex of a shortest path from zero to its boundary
excluding the last vertex. Each has $`\gg_C\tau B`$ elements,
as $`D`$ loses at most a factor of three on reduction. Lift
$`2s`$ such residues to distinct integers in $`[0,h_0)`$, paying
at most the same order of additional shifts $`\pm h_0`$. Every
point of $`S`$ in the middle strip leaves $`S`$ under at least
half these translations. One translation therefore moves
$`\gg_C s`$ such points out. Reorder its summands as in the
boundary argument to keep intermediate points in $`I`$.
Telescoping now gives
$`s\ll_C(1+s/(\tau B))F`$, as asserted.

By choosing a sign, in $`O_C(1+\log(j+1)+1/\tau)`$ windows
we thus reach $`s\ge L/48`$. Growth is geometric up to a constant
times $`\tau B`$ and then additive in increments of order
$`\tau B`$. Above this threshold use the original telescoping
argument. The Cayley diameter is $`O_C(1/\tau)`$ by the same
neighborhood count. Correcting the lifts and moving the end strips
costs at most that many shifts since $`h_0\ge L/3`$. Thus the
sum of parity minority sizes is $`O_C(F/\tau)`$, also separately
by parity for even shifts. The same sign choices reach a class
with at most $`B/2`$ holes in another $`O_C(1/\tau)`$ windows,
since all required ratios are now bounded in terms of $`C`$.

As before take two disjoint groups to get the initial even-step
progression. For extension take one pair of options at distance
at least $`L/3`$ per further window. Use the even differences
singly and the odd differences in pairs, discarding at most one.
All these increments are at most $`2B`$, so leave no gap.
Allowing at least half the windows for extension yields the
claimed $`\rho`$ independent of $`a`$.
