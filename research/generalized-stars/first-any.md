# Splits at the first position and any later position

For the [generalized stars](README.md) in
[Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28),
suppose only positions $`1,b`$ split, $`2\le b\lt r`$.
Write $`A=d_1`$, $`B=d_b`$, $`D=AB`$, $`c=r-b`$, $`s=\min(b+1,r-1)`$.
Use the [conditional support reduction](reduction.md) of [Cinna Davis](https://itsdavis.com/solved-conjectures/results/generalized-stars/) from
[PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920).
For $`D\ge n`$ the full relation is obstructing by a test from position
one to the final position. At $`D=n`$ the first term below is already $`n^r`$.

**Theorem.** Put

```math
 F=\max\{n^{r-s}D^s,\ n^{r-2}A^2,\ n^b B^c\},\qquad
 H=\begin{cases}
 \max(F,n^{r-2}AD)& b=2,
 \\ \max(F,n^b D B^{b-1})& c=b\text{ and }b\text{ odd},
 \\ F&\text{otherwise}.
 \end{cases}
```

Write $`M`$ for the largest size of an obstructing relation on $`n`$ symbols. For $`D\le n`$,

```math
 M\le H\le (3/2)^b\binom{r}{c} M.
```

If $`B\mid n`$, the right factor can be reduced to $`\binom{r}{c}`$.
For $`n\ge r`$ the [finite transfer](direct.md#two-sided-reduction) gives
$`E_r(n,d)\asymp_r H`$ for the generalized star Turán number.
The exact statements below concern $`M`$.

* When $`c\ge2`$, equality $`M=H`$ holds whenever a term other than
  $`n^b B^c`$ attains $`H`$, or $`n=qB`$ for a prime power $`q\ge r`$.
* When $`c=1`$, we have $`H\le 2M`$. In this case $`M=H`$ if $`D\mid n`$ or
  if a term other than $`nD^b`$ attains $`H`$.

For example, at rank ten take $`b=5`$, $`A=2`$, $`B=2^{25}`$ and $`n=2^{31}`$.
The three terms in $`F`$ have values $`2^{280},2^{250},2^{280}`$.
The odd middle term gives $`M=2^{281}`$. At rank five, $`b=4`$, $`A=2`$,
$`B=3`$ and $`n=13`$ give $`M=13^4\cdot3=85{,}683`$. Neither degree divides
the alphabet size.

For $`c\gt b`$ this follows already from the
[separated splits theorem](chains.md) for $`b\ge3`$ and the
[consecutive split theorem](nested.md#two-consecutive-splits)
for $`b=2`$, since then $`n^bB^c\le n^{r-b-1}D^{b+1}`$. The endpoint
$`c=1`$ is covered by the [arbitrary first degree theorem](first.md),
and $`b=c=2`$ by the [rank-four formula](small.md#the-formula).
The [earlier two-split bound](two-levels.md) from [#3850](https://github.com/1337isnot1337/solved-conjectures/pull/3850) assumes $`r\gt 2b`$.
The argument below also covers $`2\le c\le b`$ for $`b\ge3`$.
At $`r=2b`$ it explains why the parity of $`b`$ matters. The
[December 12 research note](https://github.com/1337isnot1337/solved-conjectures/blob/414f508ce259524957876fbee6b8f4e97c178e1a/research/c2-03-archive/NEXT.txt) proposed using a common class of modular sums for three pairs.
The [six-uniform proof](six.md#three-constructions) in [#2986](https://github.com/1337isnot1337/solved-conjectures/pull/2986) verified that construction.
We extend it to every odd $`b\ge3`$ and show why the upper bound needs the extra term.

## Constructions

At $`c\ge2`$ the first term restricts $`b+1`$ coordinates to $`D`$ symbols
each. Some restricted coordinate occurs after $`b`$ in every order and
gives a test from position one. For the second term restrict two
coordinates to $`A`$ symbols and test the later one from position one.
For the third term let $`q=\lfloor n/B\rfloor`$.
Choose a maximal collection of length-$`r`$ words over $`q`$ labels
in which agreement on any $`b`$ positions forces equality.
Each selected word accounts for at most $`\binom{r}{b}q^c`$ words by
agreement on $`b`$ positions. By maximality this covers all $`q^r`$
words, so the collection has at least $`q^b/\binom{r}{c}`$ members.
This is [Gilbert's covering argument](https://www.cs.cmu.edu/~venkatg/teaching/codingtheory/notes/notes2.pdf#page=1).
Give each label $`B`$ private symbols. The labels in the first $`b`$
positions determine the label in the final position, so this relation
is obstructing. Its size is at least

```math
 \frac{q^b B^r}{\binom{r}{c}}
 = \frac{(qB)^b B^c}{\binom{r}{c}}.
```

Here $`q\ge A\ge2`$, so $`qB\ge2n/3`$, with $`qB=n`$ when $`B\mid n`$.
If $`q\ge r`$ is a prime power and $`n=qB`$, use all evaluations of
polynomials of degree below $`b`$ at $`r`$ distinct field elements to get
$`q^b`$ words. This gives the exact [suffix volume](suffix-entropy.md#explicit-factor-and-exact-relation-maximum).

At $`c=1`$, restrict the total sum modulo $`n`$ to $`B`$ residues.
Every choice of values in any $`b`$ positions leaves exactly $`B`$
choices for the remaining value, giving $`n^bB`$ tuples.
For the first term, take $`\lfloor n/D\rfloor`$ disjoint classes of
$`D`$ symbols each. Require every coordinate to belong to the same
class. The first symbol restricts the last to at most $`D`$ choices.
The size is $`\lfloor n/D\rfloor D^{b+1}\ge nD^b/2`$, and is exactly
$`nD^b`$ when $`D\mid n`$. This proves the asserted endpoint factor
since $`\binom{r}{1}=r\ge3`$.

For $`b=2`$ give two marked coordinates a [common index](first.md#lower-bounds)
from $`[B]`$ and private symbols from $`[A]`$. The later one, if second,
has at most $`A`$ choices given the first, and otherwise has at most $`D`$
choices. This gives exactly $`n^{r-2}AD`$ tuples.

For odd $`b`$ with $`c=b`$, partition the coordinates into $`b`$ disjoint pairs
and partition $`D`$ residues modulo $`n`$ into $`A`$ classes of size $`B`$.
Require all pair sums to belong to the same class. This gives exactly
$`n^b A B^b=n^b D B^{b-1}`$ tuples. If the first $`b`$ coordinates meet
each pair once, the mate of the first coordinate is after the middle
and costs at most $`D`$ given the first. Otherwise a complete pair
reveals the class. By odd parity some pair has exactly one known member,
so its mate costs at most $`B`$ given the first $`b`$.

The new term matters for every odd $`b`$. For an integer $`z\ge2`$, take
$`A=z`$, $`B=z^{b^2}`$ and $`n=z^{b^2+b+1}`$. Upon normalization by $`n^r`$,
the new term is $`z^{-b^2-b+1}`$, larger than $`F/n^r=z^{-b^2-b}`$
by a factor of $`z`$.

## Two safety thresholds

For the remaining upper bound take $`D\lt n`$, $`c\le b`$ and suppose an obstructing relation has size greater than $`H`$.
For a coordinate $`y`$ and a known set $`P`$ write $`\Delta(y\mid P)`$
for its maximum conditional support. Additional conditioning cannot
increase this quantity. Specifying coordinates successively with
these costs gives a product upper bound on the size of the relation.

At threshold $`L`$ a set $`S`$ is safe if each $`y\in S`$ satisfies
$`\Delta(y\mid V\setminus S)\gt L`$, where $`V`$ is the coordinate set.
The safe family contains the empty set and is union-closed. A set
is free at threshold $`L`$ if it contains no nonempty safe set at that
threshold. After its complement is known it can be specified at cost
$`L`$ per point, by removing a witness to failure of safety at each step.

Use the [ordinary selection fact](large.md#a-set-selection-fact)
from the earlier argument, based on the Frankl–Katona lemma as in
[Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).
If a union-closed family on $`m`$ points has no member of size $`k`$,
there is a free set of size $`\min(k,m-k+1)`$.
We also apply this to the restriction of a family to a smaller ground
set, keeping its original members and original support thresholds.

We cannot pay $`s`$ costs of $`D`$, two costs of $`A`$, or $`c`$ costs
of $`B`$, by the three terms of $`F`$.

Call $`x`$ eligible if there is no other point of cost at most $`A`$
given $`x`$. At least one point is eligible. Otherwise direct an arrow
from each point to such a target. A directed path on three distinct
vertices allows two costs of $`A`$. Without one, every arrow is reciprocated,
so there are two disjoint arrows since $`r\ge3`$, again enough.
The same argument shows that no set of at least three points can
have such an arrow out of every point to another point of that set.

For any $`x`$ put

```math
 K_x=\{y\ne x:\Delta(y\mid\{x\})\le D\}.
```

If $`x`$ is eligible then every $`B`$-safe $`c`$-set avoiding $`x`$ meets
$`K_x`$. Indeed put $`x`$ first, the rest of the complement next and
that set last. There is no test from position one to a position
through $`b`$, and $`B`$-safety excludes a test from position $`b`$.
Thus the first position must have a target in the set at cost $`D`$.

Put $`u=b-c\ge0`$. Fix an eligible $`x`$ and let $`k=|K_x|`$.
We have $`k\lt s`$, since $`x`$ lets us specify all of $`K_x`$ at cost $`D`$.
On $`W_x=V\setminus(\{x\}\cup K_x)`$ there is no $`B`$-safe $`c`$-set.
If $`k\le u`$, ordinary selection gives a $`B`$-free $`c`$-set, impossible.
Consequently $`k\ge u+1`$. This already excludes $`c=1`$, since then
$`s=b`$ and $`u+1=b`$. Henceforth $`c\ge2`$ and $`s=b+1`$.
In particular $`K_x`$ is nonempty for every $`x`$, whether eligible or not.

There is no $`D`$-safe $`c`$-set. Indeed put its complement first in
any order. Tests from either split into the set are excluded by
safety. Thus every point of the complement, on going first, must
have a target within the complement at cost $`A`$. For $`b\ge3`$ we
just ruled this out. For $`b=2`$ both points must target each other.
Starting from any point of the safe set, pay one cost of $`D`$
using its nonempty $`K_x`$. If this enters the complementary pair,
use the indicated $`A`$ cost for the other member. If it stays
outside the pair, pay one cost of $`A`$ within that untouched pair.
Both counts contradict the $`n^{r-2}AD`$ bound.

### Singletons at the selection threshold

Suppose a union-closed family on $`W`$, where $`|W|=h+c-1`$ and
$`h+2\le c`$, has no member of size $`c`$. If each $`(h+1)`$-set
contains a nonempty member, then **at least $`c-1`$ singletons
are members**.

To see this, take a smallest nonempty member $`T`$ inside a given
$`(h+1)`$-set. Suppose $`t=|T|\ge2`$. On $`W\setminus T`$ consider
the family of all $`S`$ for which $`S\cup T`$ is a member of the
original family. It has no member of size $`c-t`$.
Ordinary selection gives a free set $`P`$ of size
$`\min(h,c-t)`$. For $`x\in T`$ the set $`P\cup(T\setminus\{x\})`$
has at least $`h+1`$ points, so contains a nonempty original member
$`U`$. By minimality of $`T`$, the set $`U\setminus T`$ is nonempty.
It belongs to the new family by union closure, contradicting freeness
of $`P`$. Thus each $`(h+1)`$-set contains a singleton of the original
family, proving the assertion.

## How many successive costs are possible?

**Claim.** Starting with one given point $`x`$, we cannot specify
$`u+2`$ other points successively at cost $`D`$ per point.

Suppose otherwise. Write $`Y`$ for those $`u+2`$ points and put
$`W=V\setminus(\{x\}\cup Y)`$, of size $`2c-3`$.
Put $`h=c-2`$. Every $`(h+1)`$-set $`P`$ in $`W`$ contains a nonempty
$`D`$-safe set. Otherwise specify $`x`$ and the points of $`W\setminus P`$
freely, pay $`D`$ per point of $`Y`$ successively, then $`D`$ per point
of $`P`$ by freeness. This gives $`b+1`$ costs of $`D`$.
Since $`|W|=h+c-1`$ and no $`c`$-set is $`D`$-safe,
the singleton lemma yields $`Z\subseteq W`$ consisting of $`c-1`$
points whose singletons are $`D`$-safe.

Now $`V\setminus Z`$ has size $`b+1`$, so contains a nonempty
$`D`$-safe set $`S`$. Otherwise we could pay $`b+1`$ costs of $`D`$.
It has size greater than $`c`$, since we could pad any smaller
nonempty size up to $`c`$ with the $`c-1`$ safe singletons in $`Z`$.
Every $`z\in V\setminus S`$ has $`K_z\subseteq V\setminus(S\cup Z)`$
by safety, so $`|K_z|\le b-c=u`$. Thus no point of $`V\setminus S`$
is eligible. Starting at a point of $`Z`$, take two successive
tests at cost $`A`$. Their targets stay in $`V\setminus(S\cup Z)`$,
so all three points are distinct.
This proves the claim.

## Applying the claim

Suppose $`c\lt b`$. Pick an eligible point $`x`$. The claim forces $`k=u+1`$
for $`k=|K_x|`$. Ordinary selection on $`W_x`$ gives a $`B`$-free set of
size $`b-k=c-1`$. Therefore we can pay $`k`$ costs of $`D`$ and
then $`c-1`$ costs of $`B`$, giving the upper bound

```math
 n^c D^k B^{c-1}=n^cD^b/A^{c-1}.
```

If $`n/D\le A^{c-1}`$ this is at most $`n^{c-1}D^{b+1}`$.
Otherwise its ratio to $`n^bB^c`$ is $`A(D/n)^u\le1`$.
Both cases are impossible.

Now suppose $`c=b`$. Draw an arrow $`x\to y`$ for every $`y\in K_x`$.
Every point sends an arrow. A directed path on three distinct
points gives two successive costs of $`D`$, impossible by the claim
since $`u=0`$. Hence every arrow is reciprocated and there are no
further arrows out of either endpoint. This partitions the ground
set into $`b`$ reciprocal pairs.

Every pair is itself safe at $`D`$. If a pair fails safety,
specify the remaining $`b-1`$ pairs using one $`D`$ cost in each.
The failed pair then permits one $`D`$ cost by failure of safety and
one further $`D`$ cost by the arrow, contradicting the first term of $`F`$.

If $`b`$ is even, the union of $`b/2`$ pairs is a $`D`$-safe $`b`$-set,
which is impossible. Suppose $`b`$ is odd, so $`b\ge3`$.
Every point is eligible. Otherwise pay $`A`$ for one arrow and
$`D`$ for one arrow in each other pair. This gives the upper bound
$`n^b A D^{b-1}=n^b D^b/B`$. If $`n\le DB`$, it is at most
$`n^{b-1}D^{b+1}`$. If $`n\ge DB`$, division by $`n^{2b-2}A^2`$
gives $`(D/n)^{b-2}B\le B^{3-b}\le1`$. Both contradict the assumed size.

Thus each $`B`$-safe $`b`$-set meets
every pair by the arrow condition, so meets each exactly once.
Any choice of one point from each of $`b-1`$ different pairs is
therefore free at $`B`$. Indeed, suppose a nonempty subset of these
points is $`B`$-safe. If its size is even, adjoin the mate of one
of its points, using union closure with the corresponding pair,
which is safe at $`D`$ and hence at $`B`$. Now pad the odd size up to
$`b`$ by adjoining disjoint unused pairs. There are enough unused
pairs, and the resulting $`B`$-safe $`b`$-set includes a whole pair,
a contradiction.

Specify one pair with one free choice and one cost of $`D`$.
Specify one point of each remaining pair freely and finish their
mates at cost $`B`$ each by freeness. This gives the upper bound
$`n^b D B^{b-1}`$ and the desired contradiction.

## Lean verification

[StarFirstAnyTransfer.lean](StarFirstAnyTransfer.lean) proves
`Stars.FirstAny.first_pair_relation` for all $`b\ge2`$, $`c\ge1`$,
$`D\le n`$. The theorem `first_pair_stars` gives the two inequalities
for the finite hypergraph maximum for $`n\ge r`$. The theorems
`first_pair_exact`, `first_pair_field` and `first_pair_endpoint`
give the exact relation cases above. The field statement takes a
finite field of the required size as input.

[StarFirstAnyUpper.lean](StarFirstAnyUpper.lean) combines the
[early range](two-levels.md), the [last level](StarFirstAnyLast.lean),
the [second-level case](StarFirstAnyTwo.lean) for $`b=2`$ and the [middle argument](StarFirstAny.lean).
The [singleton lemma](StarFirstSingleton.lean) applies to arbitrary
union-closed families. The [successive-cost argument](StarFirstAnyReach.lean)
uses the formulation that all safe sets avoiding the starting point
also avoid the newly determined points.

The [odd construction](StarFirstAnyOdd.lean) includes both the exact
row count and the obstruction test. The [packing proof](StarFirstAnyPacking.lean)
gives the improvement under divisibility. The [endpoint argument](StarFirstAnyEndpoint.lean)
reuses the cyclic sum construction from [the consecutive case](StarNestedLower.lean). Its proof is unchanged. The verifier now audits `Stars.Nested.cyclic` directly.

Run the [verifier](verify_suffix.sh) from the repository root with
the pinned dependencies built.

```sh
cd lean
lake env bash ../research/generalized-stars/verify_suffix.sh
```

The nine additional statement checks include both numerical examples.
The [Python checks](first_any_check.py) are independent of the Lean proofs.

## Checks

Run `python3 -I -B first_any_check.py` with Python 3.10 or later.
It tests 296,674 choices of one arrow per vertex on three through
seven points. For the singleton step it exhausts the 15,853 multisets
of $`h+1`$ subsets of $`h`$ columns with at least one nonempty entry for
$`h\le4`$. Indeed if $`T`$ is a free $`h`$-set on $`2h+1`$ points, then for
each $`i`$ outside it we may choose a member consisting of $`i`$ and a
subset of $`T`$. The check finds a union of size $`h+2`$ whenever any of
these subsets is nonempty.

The script also tests 180 prefix choices on three explicit pair
relations, 5,150 parity and padding patterns through $`b=101`$,
and 58,000 parameter choices in the product comparisons.
It also counts the tuples for the cyclic sum on 13 symbols and tests every possible last position. These finite checks illustrate the proof.
