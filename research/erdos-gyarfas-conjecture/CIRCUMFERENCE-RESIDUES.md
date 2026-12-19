# Compatible losses at a maximum in a prescribed class

Partial result for [Erdős 64](https://github.com/1337isnot1337/solved-conjectures/issues/296),
12 December 2026. The result applies at arbitrary circumference in a
3-connected graph. It gives many alternatives near a maximum, leaving
the exact power-of-two target open.

## The statement

Let $G$ be a finite simple 3-connected graph with no 4- or 8-cycle.
Use a simple cycle $P$ or a simple path $P$ between specified distinct
ends. Prescribe $h$ edges of $P$ to retain. As in the
[gap argument](CIRCUMFERENCE-GAPS.md#statement), let $m$ count the
sites of $P$ and $l$ its length. Fix any cover of the sites by chords
and exterior regions, with maximum number $b$ covering any one site.
Let $D$ be the maximum of one and the degrees in $G$ of vertices
outside $P$.

Label the edges arbitrarily in a finite abelian group $H$ of order
$q$. An object's label is the sum of its edge labels without regard
to traversal direction. A permitted object is a simple cycle or
a simple path of the original kind, retaining the prescribed edges,
the same ends in the path case and the original label. For instance,
labelling every edge by one in the cyclic group of order $q$ retains
length modulo $q$.

Fix integers $t\ge 1$ and $1\le g\le m$. Consider the following
two possible outcomes.

1. There are $t$ nonzero integers $a_i$ of one sign, with sum at most
   $g$ when positive, such that **every** subset $S$ gives a permitted
   length $l-\sum_{i\in S}a_i$. We can use disjoint sets of deleted
   and added edges for the individual changes and take exactly their
   unions for each subset. Lengths for different subsets may coincide.
2. At most

```math
O\left(\left(1+\log\big(bDqt(1+h+m/g)\big)\right)^2\right)
```

   powers of two from four through $m$ are missing as simple cycle
   lengths in $G$. This cycle count has no label or edge constraints.

**Theorem.** At least one outcome holds, with absolute implied
constant. In outcome 1 there is no upper bound on gains when all
$a_i$ are negative. If $P$ is longest among permitted objects, all
$a_i$ must be positive.

**Variant.** If every element of $H$ is killed by two, we may drop
$D$ in outcome 2 on weakening outcome 1 to $t$ distinct permitted
lengths, either all in $[l-g,l)$ or all greater than $l$. In particular
this works for parity with no degree restriction outside $P$.

For example, in a graph avoiding all the indicated powers, there is
an absolute $c>0$ such that for large $m$ the first outcome holds if

```math
bDqt(1+h+m/g)\le\exp(c\sqrt{\log m}).
```

Taking $q$ to control length and $P$ longest in that class gives
$t$ compatible positive losses divisible by $q$ of total at most
$g$. Prefix sums already give $t$ different shorter lengths.
No lower bound on the ratio of $m$ to the order of $G$ is used.

## Earlier work

EvanDashRust's [fixed residue proof](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/modulus_gap.md)
already proves the fixed-parameter distinct-length conclusion on
paths occupying a fixed fraction of the order in a least one-defect
obstruction and gives a bounded comparison in more general graphs.
It bounds both signs of change there. It supplies the packing
strategy, the trees with feet as leaves, the two-bin refinement,
the three-bin pairing and traces, and independent positive gains
in its progression alternative. We also use its
[parity precursor](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/parity_gap.md)
and [discrete entropy bound](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/discrete_scales.md).

Here the key issue is that the total size of off-path regions can
be arbitrarily large compared with $m$. The five-index argument below
needs neither bounded costs nor large spacings. Together with the
two-bin classification it makes the parameters quantitative. We give
the details since the orientation choices for different pairs of bins
need not be consistent.

## A packing observation

Suppose the first outcome fails. Split the sites into
$K\le h+\lceil 3m/g\rceil$ consecutive bins of diameter strictly
less than $g/3$ with no prescribed edge internal, as in the
[local rigidity step](CIRCUMFERENCE-GAPS.md#local-rigidity).
All later bins are subintervals of these.

Consider operations each deleting edges within the same at most three
bins and adding passages outside $P$, chords allowed. Require disjoint
closed support intervals between operations in each bin and disjoint
interiors of all added passages. Write the saving as deleted length
minus added length. Suppose every subset gives one simple object
retaining all prescribed edges and the original ends when applicable,
with the indicated edge changes. Then fewer than $2qt$ operations
can have nonzero saving. Otherwise choose $qt$ with the same sign,
partition into $t$ batches of size $q$ and in each batch take a
nonempty consecutive part whose total label change is zero. This
follows by equality of two of the $q+1$ partial sums starting with
zero. The selected parts give outcome 1, since the total omitted
length is less than $g$. If only the even-sized subsets are known to
work, use the product with a group of order two and add one in its
extra coordinate for each operation. The bound becomes $4qt$.
Both arguments also work under failure of the variant's first
outcome by using the prefix sums of the resulting changes.

## Bounding the number of feet

Work in one initial bin. Put $k=2qt$ and $d=3k$. There cannot be $k$
disjoint connected vertex sets outside $P$ each having at least $d$
distinct neighbors in the bin. Select the set whose third neighbor
comes earliest, take its first three, and delete this set and the
prefix of the bin up to and including that third neighbor. Each other
set loses at most three distinct neighbors, so we get $k$ triples on
disjoint closed intervals. In each selected set take a tree and
attach its three sites as leaves. Their tree distances satisfy the
strict triangle inequalities. Some pair therefore has distance
different from its span. The corresponding substitutions are
independent, contradicting the packing observation.

For one region take a tree in it with each of its feet in this
bin attached as a leaf, once each. Prune to those leaves. If there
are at least $d$ leaves, root at a nonleaf. Repeatedly remove a
deepest rooted subtree with at least $d$ remaining original leaves.
Each removal takes at most $D(d-1)$ such leaves since every child
has fewer than $d$. Its vertices other than the original leaves form
a connected set as above. Thus fewer than $k$ removals suffice and
fewer than $d$ marks remain. Each region has at most

```math
R=k D d
```

feet per initial bin.

For the variant, the pruned tree itself has maximum degree at most
$D'=q((2t-1)^2+2)$ without using the ambient degree. At a branch
vertex pick one leaf from each branch. Give it the color consisting
of the label from the start of $P$ to that site along $P$, plus the
label along the tree from the branch vertex to the leaf. Fix a linear
start in the cycle case. Any two picked leaves of one color admit a
label-preserving substitution via the branch vertex because negatives
equal positives in $H$. In one color write $x_i$ for site positions
in increasing order and $p_i$ for distances from the branch vertex.
For $i<j$ these substitutions have savings

```math
(x_j-p_j)-(x_i+p_i).
```

There are at most $2t-1$ possible values, counting zero, by failure
of the variant's first outcome. Fix the first leaf and then fix
the last. Among the intermediate leaves there are at most $2t-1$
values of $x_i-p_i$ and at most that many of $x_i+p_i$. Together
the two numbers determine $x_i$. This proves the degree bound by
summing over colors. Use $D'$ in place of $D$ in $R$ throughout.

## Refining the bins

In each initial bin take the closed intervals admitting a replacement
between their ends with nonzero saving, using only that interval
and at most two passages with ends in it and interiors off $P$.
This includes single chords. For a disjoint family of intervals,
choose one witness per interval. Any one region or chord supports
at most $R$ witnesses by its feet. Greedily thinning to avoid repeated
regions or chords costs at most a factor $2R$, so by packing the
family has size less than $4Rqt$. The usual greedy interval algorithm
pierces every interval with at most this many sites, by taking the
earliest right endpoint and deleting all intervals containing it,
then repeating. Isolate each chosen site in a singleton bin.
There are $K_1=O(KRqt)$ bins after this refinement.

Every passage internal to a resulting bin equals its span. Thus
there is no internal chord, and each region has at most two feet in
a bin by the three-leaf argument. Also two passages with disjoint
interiors cannot strictly interlace within a bin. Combining them
with the intervening segment in reverse order would gain twice
the overlap.

Now fix two of these bins. Call a pair of passages between them a
violation if the sites on either side are distinct, the interiors
are disjoint and the sum of the two lengths differs from the sum
of the two site distances. Allow passages through one region here.
Distinguish increasing and decreasing pairs by the two site orders.
Use unions of one closed interval in each bin whose rectangle
contains both an increasing and a decreasing violation. In a disjoint
family of $N$ such unions choose both witnesses in each. Each region
or chord occurs in at most two members by the foot bound in the
first bin. Thus we can keep at least $N/8$ members using disjoint
supports outside the bins. By the monotone subsequence theorem
at least $\sqrt{N/8}$ can be ordered identically on both bins
after possibly reversing the second.

In each of these rectangles choose the violation **decreasing**
in the new orders. Omit the two intervals between its contacts and
insert the passages. The two strands swap, so any even number of the
operations restores the two original rail pairings without a closed
piece. The rest of $P$ is unchanged. Packing gives
$N<128(qt)^2$.

The [two-interval argument](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/parity_gap.md#refining-intervals)
pierces these unions with at most $16N$ sites for maximum packing
size $N$. Indeed give the members nonnegative weights with sum at
each site at most one. If the total weight is $S$, the sum of products
over intersecting ordered pairs including self-pairs is at most $8S$,
by charging to one of the four endpoints of either member. A member
of positive weight then meets total weight at most eight if $S>0$.
Greedily removing such neighborhoods gives $S\le 8N$. Linear
programming duality gives site weights totaling at most $8N$ and
covering each union with weight at least one. Assign each union to
one of its intervals of weight at least a half and apply the ordinary
greedy bound on the two axes. Any packing of assigned intervals has
size at most $16N$.

Isolate the selected sites for all bin pairs simultaneously. The
final number of bins is $K_2=O(K_1^2(qt)^2)$. For each final pair
there is an orientation of each bin such that increasing passages
with disjoint interiors satisfy the exact sum identity. Indeed the
two types of violations cannot both remain, and singleton bins
admit neither. For two subintervals of the same preceding bin, the
ordinary reversal inside that bin gives the identity in its original
order. These orientations may depend on the pair.

## Three bins and five indices

Take any three final bins $A,B,C$ in traversal order. For every
chosen region meeting all three take one site in each. Retain
pairwise site-disjoint triples greedily at a cost of at most $3b$.
If $n$ remain, sort them by the first coordinate. Applying the
monotone subsequence theorem twice gives at least $n^{1/4}$ triples
strictly monotone in all three coordinates. Orient the bins in
their common index order. The first is forward on $P$.

Use the [three-bin pairing of EvanDashRust](https://github.com/EvanDashRust/Conjecture-Killers/blob/82da0380793c1df250a33f40b0443cd297fb9ca9/Research/Erdos64/work/astra63/modulus_gap.md#three-moving-groups).
Set $(U,V,W)=(A,B,C)$ if $B,C$ have the same orientation relative
to $P$, and $(U,V,W)=(B,A,C)$ otherwise. Let $u_i,v_i,w_i$ be the
three increasing coordinates. In each region $i$ fix passages of
positive lengths $p_i,r_i,s_i$ between the contacts in $UV,WU,VW$,
respectively. No disjointness is required among these three options
in a single region.

Use indices $x<y<z$ for the $UV,WU,VW$ passages in that order.
In each bin omit the interval between its two contacts. In the
oriented coordinates the resulting pairing of the left and right
ends of the three strands is

```math
U_L V_L,\qquad W_L U_R,\qquad V_R W_R .
```

Concatenating two successive copies of this pairing gives the same
pairing with no extra loop. Indeed the first $U_R$ continues through
the next $U_L V_L$, back through the first $V_R W_R$, then along
the next $W_L U_R$. Thus any positive number of triples on disjoint
successive index intervals gives this pairing. Restoring the original
two connectors between bins gives the following traces from the
entrance of $A$ to the exit of $C$, according to the orientations
of $B,C$.

```math
\begin{array}{c|l}
++ & A_L,B_L,A_R,C_L,B_R,C_R
\\ +- & A_L,B_L,A_R,C_R,B_R,C_L
\\ -+ & A_L,B_L,C_L,B_R,A_R,C_R
\\ -- & A_L,B_L,C_R,B_R,A_R,C_L
\end{array}
```

Each uses all six ends once, so the prefix and suffix or the final
cycle connector give one simple object.

The saving for this triple is

```math
\begin{aligned}
L(x,y,z)&=(u_y-u_x)+(v_z-v_x)+(w_z-w_y)-p_x-r_y-s_z
\\ &=F_x+J_y+M_z,
\end{aligned}
```

where $F_i=-u_i-v_i-p_i$, $J_i=u_i-w_i-r_i$ and
$M_i=v_i+w_i-s_i$.

**Five indices always suffice to find a nonzero saving.** If every
ordered triple on indices one through five gave zero, comparison
at fixed $(y,z)=(4,5)$ gives $F_3=F_1$, at fixed $(x,z)=(1,5)$
gives $J_3=J_2$, and at fixed $(x,y)=(1,2)$ gives $M_3=M_5$.
But then

```math
0=L(1,2,5)=F_3+J_3+M_3=-p_3-r_3-s_3<0 .
```

This avoids any assumption about the lengths of the contacts
relative to their spacing. With $10qt$ monotone indices we could
select one nonzero saving in each successive block of five, contrary
to packing. Thus $n<(10qt)^4$. A region meeting $j\ge3$ bins
covers at most $2j\le 6\binom j3$ sites. Summing over triples of
bins, the set $X$ of sites covered by these regions satisfies

```math
\lvert X\rvert\le18b(10qt)^4\binom{K_2}{3}.
```

## Finishing the count

Assume $m\ge4$, absorbing smaller orders into the absolute constant.
All regions have at least three feet by 3-connectivity. Outside the
regions counted in $X$, every chosen region meets exactly two bins.
Apply the [two-bin classification](CIRCUMFERENCE-GAPS.md#the-two-bin-regions).
It uses only the within-bin equality for this step. We get an edge
with two disjoint links of length two and possibly a repeated site
on one side. The local exclusion at the neighbor of a doubled foot
uses the identity for **one pair of bins at a time**, and applies
in the selected orientations. To fix either desired orientation in
the doubled bin, reverse both orders together if needed.

The [bin-change count](CIRCUMFERENCE-GAPS.md#counting-changes-of-bin)
therefore applies with $K_2$ bins, since a run count does not depend
on the orientation of its own bin. Explicitly, let $U_0$ count sites
without a chosen chord and $T$ count one- or two-site changes of
target bin. We have

```math
U_0\le (1+4b)\lvert X\rvert+4bT,\qquad
m-U_0\le 3b(K_2+U_0+T)+3\binom{K_2}{2}.
```

Consequently either $m=O(b^3(qt)^4 K_2^3)$ or $T$ is at least an
absolute constant times $m/b^2$. In the latter case, selecting the
same three bins, two link lengths and disjoint contacts as in that
count gives at least a constant times $m/(bK_2)^3$ ordered columns.
For the selected links from the center to each outside bin, the
order in that outside bin is strictly monotone since equal link
lengths one or two exclude alignment by a 4- or 8-cycle. The two
directions can be chosen independently, as required.

In the first case count all powers. In the second use the
[three-rail entropy argument](CIRCUMFERENCE-GAPS.md#counting-the-missing-powers).
Since $K_2$ is polynomial in $Dqt(1+h+m/g)$, this gives outcome 2.
For the variant, $D'$ is polynomial in $qt$, yielding the claimed
omission of $D$.

## Checks and limitations

The [trace replay](check_circumference_residues.py) uses only the
Python standard library. Run it from this directory with

```sh
python3 check_circumference_residues.py
```

On 12 December 2026 this verified 512 two-bin traces through eight
possible swaps and 10,648 three-bin traces through three successive
blocks of five indices. It covers paths and cycles, every direction
choice above, every even selection for two bins and every choice of
zero or one triple per block for three bins. It checks the degree
conditions, traversal without repetition, presence of all used edges
in a single component and the additive saving. This tests the finite
pairing logic. The parameter bounds and counting argument are written
proofs, without independent review or formal verification.

The estimates allow a cluster of permitted lengths far from a power.
In particular a large number of changes divisible by a fixed modulus
does not prescribe the sum of a subset. The proof also uses
3-connectivity to handle regions with few feet.
