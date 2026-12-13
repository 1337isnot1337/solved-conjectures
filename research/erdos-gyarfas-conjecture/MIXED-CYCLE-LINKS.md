# Variable links between disjoint cycles

Research for [Erdős 64, issue 296](https://github.com/1337isnot1337/solved-conjectures/issues/296#issuecomment-7659682555). Worker eg18, 12 December 2026. Working proof of a sufficient condition. No independent review, formal verification or priority claim.

## Statement

Fix $`C\ge1`$ and $`0\lt\varepsilon\le1/12`$. For sufficiently large $`L`$ there is the following criterion, with $`c\gt0`$ depending only on $`C,\varepsilon`$. In a finite simple graph take a nonempty family of vertex-disjoint cycles, called rims, with lengths $`q`$ between $`L`$ and $`CL`$. A link is a path of length between one and $`\varepsilon L/4`$ between distinct rims. All link interiors are pairwise disjoint and disjoint from all rims. Take a system of links whose endpoints are all distinct. Suppose

* on each rim at least $`(1/3+\varepsilon)q`$ vertices are endpoints, and
* each pair of rims has at most $`cL/\log\log L`$ links.

Then the graph has a simple cycle of length $`2^k`$ for some $`k\ge2`$. We use natural logarithms unless indicated. For an average-density application, **at least** $`2/3+2\varepsilon`$ of all rim vertices occupied suffices in place of the first condition. Peel rims with fewer than $`(1/3+\varepsilon)q`$ contacts remaining, charging each link when its first rim disappears. Exhaustion would give strictly fewer than $`(1/3+\varepsilon)\sum q`$ links.

The [eg08 argument](https://github.com/1337isnot1337/solved-conjectures/blob/f86467ef8c759502fff4da936a44faa02fa08060/research/erdos-gyarfas-conjecture/EG08-EARS.md) gives the one-third threshold, an ordinary short turn and a mod-four closure with three possible terminal rims. It allows repeated feet and unequal scales. For comparable rims with distinct feet its deletion hypothesis follows from a sufficiently small $`L/\log L`$ cap. The [earlier reflected packets of EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/ReflectedRingPackets.md) use fewer missing vertices and a smaller multiplicity cap with a different link length bound. Here we **vary the link itself** inside a two-rim passage. Two separate counts along a path, of turns and of opportunities to use many parallel links, suffice even if those opportunities have irregular spacings.

The proof does not derive the rim or link hypotheses from minimum degree three. The [ordered example](https://github.com/EvanDashRust/Conjecture-Killers/blob/becce34c9485c3251fa008afb5a635cc0b16041d/Research/Erdos64/work/shore_push/OrderedRingBundle.md) has two rims, direct matching links at nearly half of each rim and no dyadic cycle. It has degree-two vertices.

## Growing a set of attainable lengths

Set $`H=\lceil CL\rceil`$, $`I=\{0,\ldots,16H-1\}`$. In this section units are two physical edges. Suppose that at each step we can choose $`d`$ from a set $`D\subset[-H,H]\cap\mathbb Z`$, then choose a sign, and enlarge a nonempty $`S\subset I`$ to

```math
S\ \cup\ ((S\pm d)\cap I).
```

The set $`D`$ may depend on all earlier actions. Assume it has at least $`L/3`$ elements and $`\gcd(D-D)\le2`$. If the initial size is $`s`$, in $`O_C(1+\log(16H/s))`$ steps we can cover all but $`H/2`$ elements of either the even or the odd class of $`I`$.

**Boundary bound.** Write $`f=1_S`$ and

```math
B=\max_{d\in D}\sum_{j,j+d\in I}|f(j)-f(j+d)|.
```

Let $`I_0,I_1`$ be the parity classes of $`I`$. Then

```math
\sum_{i=0}^1\min(|S\cap I_i|,|I_i\setminus S|)=O_C(B).
```

Indeed, every even $`h`$ with $`0\le h\le16H`$ is a sum of $`O_C(1)`$ members of $`\pm D`$. Put $`a=\min D`$, $`b=\max D-a`$. Modulo $`b`$ use generators $`\pm(D-a)`$ on the subgroup they generate. This contains every even residue, since the common divisor is one or two. A shortest path in this Cayley graph has length $`O_C(1)`$. The closed neighborhoods at every third vertex are disjoint and have size at least $`|D|-1`$, in a group of order at most $`2H`$. Lift to the integers and correct with copies of $`\pm b`$, also differences of two members, using $`b\ge L/3-1`$. Reorder the signed summands to keep partial sums in $`[-H,h+H]`$ by taking a positive term when below zero, a negative term when above $`h`$, and any remaining term otherwise.

On $`J=\{H,\ldots,15H-1\}`$ the sum of $`|f(j)-f(j+h)|`$ over pairs in $`J`$ is therefore $`O_C(B)`$ by telescoping. Each intermediate displacement stays inside $`I`$. Summing over even $`h`$ bounds the total number of unordered same-parity pairs with unequal values in $`J`$ by $`O_C(HB)`$. Each parity class there has $`7H`$ elements. Thus all but $`O_C(B)`$ entries in each class agree with its majority value. To include either end strip of $`I`$, choose $`d\in D`$ with $`|d|\ge(L/3-1)/2`$. Translate the strip inward by an even multiple of $`|d|`$ between $`H`$ and $`3H`$, in $`O_C(1)`$ individual steps. At most $`O_C(B)`$ entries disagree with their images. This proves the bound. When all $`d`$ are even the proof works separately on either parity, summing only over that parity throughout.

**Choice of sign.** One of the two signs at a maximizer gains at least $`B/2`$ points. Until some class has at least $`4H`$ points, size therefore grows by a fixed factor exceeding one. Now focus on that class. At a step with only even shifts, shrink its remaining holes by a fixed factor using the separate bound. If a step offers an odd shift while the other class still has fewer than $`H`$ points, at most $`H`$ points are lost at the ends in translating the large class and we can give the other class at least $`H`$ points at once. Once both have at least $`H`$ points, each class's minority size is at least one seventh of its holes. The total holes thus shrink geometrically.

Only a bounded number of these steps is needed to bring the hole count in one class below the specified fraction.

**Two independent sets.** Repeat the construction with disjoint choices. If $`S,T`$ each cover all but $`H/2`$ of one class, then $`S+T`$ contains all numbers of the sum parity between $`6H`$ and $`24H`$. Every such target has more than $`H`$ representations by members of the two specified classes before deleting holes. Each hole destroys at most one representation. In physical lengths, up to an additive constant, this supplies a progression of step four and span at least $`4H`$. This use of two sets avoids a logarithmic cost for filling the final holes.

## Independent choices along a path of rims

Take a path of distinct rims $`A_0,\ldots,A_n`$, joined by links. A turn at $`A_i`$, $`1\le i\lt n`$, chooses an outgoing link and can later use either arc from the entrance to the departure site. We will have at least $`(1/3+3\varepsilon/4)q`$ distinct available departure sites at each ordinary or growth turn of a rim of length $`q`$. The availability proof below is independent of which departing links we use.

An **ordinary** turn chooses the smaller arc length $`s\le(1/3-\varepsilon/4)q`$ when selecting the outgoing link. At most $`(1/3+\varepsilon/2)q+1`$ positions fail. The arc can still be changed later. Charging any incident link of length $`a`$ gives

```math
(q-s+a)-2(s+a)=q-3s-a\ge\varepsilon q/2.
```

At a **growth** turn, write $`u`$ for clockwise distance from the entrance, so the difference of arc lengths is $`x=q-2u`$. Among three designated turns some two have the same parity of $`q`$. Hold the first value of each parity until the first repeat, selecting any available departing link on an unpaired turn. If the earlier value of that parity was $`x_0`$, switching one turn from clockwise to counterclockwise and the other oppositely gives the physical increment $`x-x_0`$, with either sign by choice of reference. Thus $`d=(x-x_0)/2`$ ranges over a translate of the negatives of the available distances, in $`[-H,H]`$. The common divisor of differences is at most two since more than $`q/3+1`$ positions are available. The boundary argument applies even though the earlier departures determined the new entrance and available choices. More precisely, if earlier attainable physical totals include $`b+2S`$, the new ones include $`b'+2(S\cup((S\pm d)\cap I))`$ with the appropriate new offset $`b'`$. Use a separate group of at most three turns per step.

A **variable link** consumes two successive turns. At the first, choose a fresh rim joined to the current rim by at least

```math
m=\eta L/\log L
```

links, where $`\eta\gt0`$ is a constant fixed below. At the second, fix any available exit to another fresh rim. Leave open which of the parallel links we use. The entrance on the first rim and the exit on the second are fixed independently of that choice. All contacts are distinct. The set $`V`$ of lengths through the two rims, including their intervening link, lies in $`[0,3H]`$ and satisfies

```math
|V-V|\ge m .
```

In fact fix either arc on the second rim for each link and switch the arc on the first. The signed differences $`q-2u`$ are distinct as the first foot varies. Neither the order of the other feet nor the link lengths enter.

For any finite nonempty set $`S`$ we have the elementary sumset inequality

```math
|S+V|^2\ge |S||V-V|.
```

Fix one representation $`v-w`$ per difference and inject $`(s,v-w)`$ into the pair $`(s+v,s+w)`$. Start with a singleton and take sums over $`k=\lceil\log_2\log L\rceil`$ disjoint variable links. There are at least

```math
m^{1-2^{-k}}\ge m/e
```

totals in $`[0,3kH]`$ for large $`L`$. In one interval of length $`H`$ and one parity we retain at least $`m/(2e(3k+1))`$ of them. After a translation and division by two these lie in $`I`$. This is the starting set for one application of the growth argument.

Consequently two constructions give progressions of step four and span at least $`4H`$ on their respective sets of turns.

1. Starting twice from singletons takes at most $`g=\lceil K\log L\rceil`$ growth turns in total.
2. Starting twice from disjoint sets of $`k`$ variable links, then growing each, takes at most $`g'=\lceil K\log\log L\rceil`$ growth turns after the $`2k`$ links have been completed.

Here $`K`$ may be chosen depending only on $`C`$, even before fixing $`\eta`$. Indeed, the second growth estimate uses the logarithm of $`O_C(k\log L/\eta)`$, bounded by $`3\log\log L`$ for sufficiently large $`L`$ once $`\eta`$ is fixed. Unneeded designated turns may be fixed arbitrarily. In each case the progression concerns the sum of the arc lengths on the selected turns and the lengths of their variable links. All other path links stay fixed.

## Scheduling with two counts

We mark certain turns as opportunities. At any marked turn we have a permitted fresh neighbor with at least $`m`$ links. The marking rule will depend only on the past and the available neighbors. A marked turn need not use those links.

Fix an integer $`D\ge1000(C+1)/\varepsilon`$. Count marks from the beginning and start a variable link on every $`D`$-th mark. These starts are never consecutive, including when the turn just after a start is marked. On the remaining turns, excluding starts and their successors, designate every $`D`$-th turn for growth and alternate these designations between the two constructions. Use ordinary turns elsewhere. In any interval of $`t`$ turns there are at most $`3t/D+5`$ turns other than ordinary. Each construction has at least $`t/(4D)-4`$ growth designations there. These bounds follow by counting at most $`t/D+1`$ starts in the interval plus a possible start just before it, and applying the every-$`D`$-th rule to the remaining ordered list.

Use consecutive groups of $`g`$ designations of the first kind for the first construction. For the second, collect $`2k`$ successive variable links, then take the next $`g'`$ growth designations of its kind. Ignore starts during this growth phase for purposes of forming the next group. Repeat, beginning a new collection just after finishing the previous growth phase. Unused variable links may be fixed. The two constructions share no turns. Fixed links **between** their turns cause no dependence, since the choices in a growth step affect just its arc lengths once its exit is chosen, and each variable link has its own two turns.

There are constants $`A,B_0`$, chosen before $`\eta,c`$, such that every interval containing either

```math
N=\lceil A\log L\rceil\ \text{turns}
\qquad\text{or}\qquad
R=\lceil B_0\log\log L\rceil\ \text{marks}
```

contains a full construction. Indeed $`2g`$ designations of the first kind suffice. For the second, $`2Dk+1`$ marks suffice to start and finish all variable links of one collection, and $`4D(g'+5)`$ further turns suffice for its growth. Counting a pending collection at the beginning and then a new one, we may take $`R`$ greater than twice the sum of these bounds plus four. Any incomplete last variable link when the path ends may be fixed arbitrarily, with its start still exceptional.

Two path indices are called separated if the turns strictly between them meet either bound. Separation is preserved when the interval is enlarged.

## Finding a return

For the rest of the proof strengthen separation to require at least
$`4N`$ intervening turns or $`4R`$ intervening marks. Thus there are
**four disjoint complete constructions** in a separating interval,
by cutting it into four intervals meeting the original threshold. We
will need to protect a residue choice that could affect three of them.

Grow the path one rim at a time. At $`P=A_n`$, call a fresh rim rich
if it has links to at least $`1024`$ pairwise separated indices among
$`1,\ldots,n-1`$. Count only completed turns strictly between the indices.
If at least $`513`$ different rich rims are linked to $`P`$, stop. Otherwise
discard all links from $`P`$ to rich rims and earlier path rims. Mark this
turn precisely if some fresh rim still has at least $`m`$ links from $`P`$.
Use the schedule above to exit to a fresh, nonrich rim. The first link
from $`A_0`$ is arbitrary and does not count as a turn.

Here is why the promised availability holds. When $`P`$ was chosen, it
was nonrich relative to indices up to $`n-2`$. In this earlier index range
take a maximal separated subset of the indices linked to $`P`$. Its size
is less than $`1024`$. Every index linked to $`P`$ in that range is either
selected or not separated from some selected one. Per selected index this
covers at most $`8N+3`$ indices and at most $`8R+3`$ marks. Indeed, on
each side all the covered indices lie within $`4N`$ steps, with fewer
than $`4R`$ marks strictly before the farthest one on that side.

At any earlier unmarked index in this range there were fewer than $`m`$
links to $`P`$. It was fresh then, and richness persists as the path grows,
so it was still nonrich at that index. For earlier marked indices use the
pair cap. Including $`A_0`$, the immediate predecessor and the discarded
rich neighbors, we lose at most

```math
1024(8N+3)m+
\big(1024(8R+3)+514\big)cL/\log\log L
```

sites. This is at most $`\varepsilon L/4`$ for sufficiently small fixed
$`\eta,c`$ and then sufficiently large $`L`$, since the scheduling constants
were chosen first. Thus all required departures exist. A pending variable
link determines its destination but can still vary after the next exit
has been fixed. The final stop exists by finiteness. Fix any unfinished
variable choice there.

## Closing modulo four

We give the [eg08 closure](https://github.com/1337isnot1337/solved-conjectures/blob/f86467ef8c759502fff4da936a44faa02fa08060/research/erdos-gyarfas-conjecture/EG08-EARS.md#closing-a-path-with-length-divisible-by-four)
with this separation rule. For reference only, fix one link on each
variable step and number the sites of each rim consecutively along a
spanning path. Use absolute differences for reference distances.
For a visited rim $`A_i`$ write $`a_i,b_i`$ for the entrance and exit
and $`L_i,P_i`$ for the reference prefix costs to them from the initial
departure. For each of $`513`$ rich neighbors $`E`$ fix one link to it
from $`P`$ as feeder. At each of its $`1024`$ separated hits fix a link
of length $`\ell`$ between $`c_i`$ on $`A_i`$ and $`t`$ on $`E`$. Color
the hit by four residues modulo four, namely

```math
x=\ell+|c_i-b_i|-P_i,\qquad
y=\ell+|a_i-c_i|+L_i,\qquad t,\qquad z,
```

where $`z`$ is feeder length plus reference distance from its foot on
$`E`$ to $`t`$. There are four hits in one color. Throughout, $`x+y`$
is even by parity of distances along a path. In each rich rim retain
four such hits in increasing order. Among the $`513`$ feeders choose
three with the same $`x,y,z`$ and the same departure residue on $`P`$,
using at most $`4^4`$ colors. The hit residue $`t`$ need only be constant
within each of their rims.

Name the three rims $`E,F,G`$ by nondecreasing second hit index. Denote
their hit indices by subscripts. A segment between increasing hit indices,
including both hit links, costs $`x+y`$ modulo four. A passage joining
two of the chosen hits on the same fresh rim costs zero modulo four.
A return through two feeders and $`P`$, with the passages on their fresh
rims from the specified hits to the feeders, costs $`2z`$.

* For $`x+y=0`$ use $`[F_1,F_4]`$ and close on $`F`$.
* For $`x+y=2`$ and $`z`$ odd, use $`[E_1,G_4]`$ and close through
  the feeders of $`E,G`$.
* Otherwise $`x+y=2`$ and $`z`$ is even. If $`F_3\lt G_4`$, use
  $`[E_1,F_2]`$ and $`[F_3,G_4]`$, join on $`F`$ and close through
  the feeders of $`E,G`$. If $`F_3\ge G_4`$ use $`[F_1,G_2]`$ and
  $`[G_4,F_4]`$, joining on $`F,G`$. In this last case
  $`F_1\lt G_2\lt G_4\lt F_4`$.

In all cases the reference length is zero modulo four. The segments
have disjoint rim sets, the additional rims occur just once, and all
links have private interiors and distinct feet. This is one simple
cycle. Its first segment has a separating strict interior by the ordering
of second hits. At most eight rims are outside the one or two strict
interiors. Complete constructions supported strictly inside these portions
retain all their choices. In particular a variable link varies only when
both adjacent turns are retained.

## Protecting a progression

Take the four complete constructions guaranteed in the first portion.
Treat the support of each as one menu of total costs, including its
variable links and both the nominal reference choice and its progression.
Its support comprises only its exceptional turns, even when other turns
are interspersed. All links outside the selected menus remain fixed.
Every other visit is a separate menu of its two arc lengths. These
choices concatenate independently, since the only moving feet are
internal to their two-turn supports.

Subtract the reference cost in each menu and work modulo four. Starting
from $`\{0\}`$ reserve a menu exactly when adding it strictly enlarges the
attainable residue set. At most three are reserved. Every skipped menu
consists of translations stabilizing the current set and hence also the
final set, since all contain zero. The reserved menus can therefore
restore the reference residue after **any** assignment of the skipped
ones. This is the residue argument in eg08, with whole constructions
as units. It avoids assuming that varying a link preserves its reference
residue.

Choose one unreserved construction at the low end of its progression,
use short arcs at all unreserved ordinary turns, and fix all other
unreserved choices arbitrarily. Restore zero modulo four with the
reservations. Keep them fixed. The winning progression now gives
multiples of four over a span of at least $`4H`$. Partition the remaining
ordinary arc increments into groups of at most four summing to zero
modulo four, leaving at most three unused. Among any four increments
some nonempty consecutive sublist works by the five prefix residues.
Each group may switch all at once, increasing the span without gaps
in multiples of four since its increase is at most $`4H`$.

Let $`v`$ be the total number of visited rims. At most $`3v/D+24`$
visits fail to be ordinary turns used in these groups. This counts the
two schedule errors, eight unrestricted visits, at most three reserved
ordinary turns and at most three leftovers. Charge an incident link
to each rim consistently around the cycle. At the resulting lower and
upper endpoints $`l,u`$, each grouped ordinary visit contributes at
least $`\varepsilon L/2`$ to $`u-2l`$. All other visits together contribute
at least $`-3H`$ times their number, by their maximum possible charge
at the lower endpoint. This is valid even for the correlated choices in
the winning progression. Thus $`u\gt 2l`$ by the choice of $`D`$ and
$`v\ge4\min(N,R)\to\infty`$. The lower endpoint is a positive multiple
of four, so the least power of two at least $`l`$ is in the progression.

The [ordered chain argument](ORDERED-RIM-LINKS.md) treats a different
case, in which substantial contact multiplicity is allowed but the
contacts follow an order. Neither criterion extracts its own hypotheses
in an arbitrary minimum-degree-three graph.
