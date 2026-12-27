# Equality with a point in eight cliques

Consider the [remainder after removing complete six-sets](equality-eleven.md#removing-complete-six-sets).
The host consists of the triples of its four-cliques, has maximum
vertex degree at most eleven and attains $`R(n)`$. Suppose some point
belongs to eight cliques. We prove that **ten points remain** and that
the clique family has **four possible forms up to relabelling**.

## The forced matching

The [link argument](eleven.md#a-point-in-eight-cliques) gives two
complete five-sets sharing a triple $`C`$. Let $`P`$ be the four
peripheral points in their union and let $`Q`$ be the partition of
$`P`$ into the two pairs completing $`C`$ to those five-sets. Write
$`Z`$ for the points outside the union.

The two five-sets supply ten cliques. Each point of $`C`$ lies in
eleven host triples there, so every further clique avoids $`C`$.
Each point of $`P`$ lies in six triples of its five-set. Any further
clique through that point uses three of at most five remaining triples
there, since every internal triple through it meets $`C`$. The
[five-edge triangle bound](eleven.md#links-at-high-points) therefore
allows at most two further cliques per peripheral point.

The points in $`C`$ have clique degree eight, those in $`P`$ have
clique degree at most six, and all others have clique degree at most
eight. With $`n=6a+b`$, summing gives
```math
 0\le 8n-8-4R(n)=8b-12a-8-4\binom b4.
```
For $`a\ge1`$ this leaves only $`n=9,10,11`$. At nine points each
further clique needs at least two points of $`P`$, giving at most
$`10+4=14`$ cliques instead of fifteen. At eleven points at most one
further clique avoids $`P`$, giving at most $`10+8+1=19`$ instead of
twenty.

At ten points $`|Z|=3`$ and six further cliques are needed. At most four
can use just one point of $`P`$, since each then contains all of $`Z`$.
Consequently at least $`4+2\cdot2=8`$ peripheral incidences are needed.
All eight available incidences must occur. The four cliques with one
peripheral point are $`Z\cup\{p\}`$ for $`p\in P`$. Each peripheral
point still needs one incidence in the two remaining cliques. These
must therefore have the form
```math
 e\cup S_e \qquad (e\in M),
```
where $`M`$ is a perfect matching of $`P`$ and each $`S_e`$ is a pair
in $`Z`$. This is the [group equality lemma](StarEqualGroup.lean).
In the [Lean definition](StarEqualGroupDefs.lean), the matching and its
two assigned pairs are encoded by the two resulting four-sets.

## Realization and isomorphism

All choices work. Take the triples of the sixteen specified four-sets.
Each point of $`C`$ has degree $`6+6-1=11`$. Each point of $`P`$ has
degree $`6+3+2=11`$, counting the triples in its five-set, the triples
it forms with two points of $`Z`$, and those it forms with its partner
in $`M`$ and one point of the assigned pair. Each $`z\in Z`$ lies in
$`Z`$ itself, two triples with each peripheral point and one more
triple for each $`e`$ with $`z\in S_e`$. Thus its degree is at most
eleven. The [maximum at order ten](eleven.md) rules out any other
clique. The shadow has $`19+13+4=36`$ triples.

The three points of $`C`$ are exactly the points of clique degree eight.
The peripheral points have clique degree six, and a point of $`Z`$ is
in four to six cliques. The neighbours of $`C`$ outside $`C`$ recover
$`P`$. The cliques meeting $`C`$ twice recover $`Q`$ by taking their
other two points. The two cliques avoiding $`C`$ that each meet $`P`$
twice recover $`M`$ and its assigned pairs.

Two choices are therefore intrinsic. The matching $`M`$ can coincide
with $`Q`$ or differ from it, and the assigned pairs can coincide or
differ. Conversely, permutations preserving $`Q`$ interchange the two
other matchings on $`P`$. Permutations of $`Z`$ are transitive on
ordered pairs of equal two-subsets and on ordered pairs of distinct
two-subsets. These two choices give exactly four types.

## Bounded check

Run `python3 -I -B check_group_equality.py` from this directory.
The [checker](check_group_equality.py) fixes $`C,P,Q`$ and lists
target-size completions avoiding $`C`$ with at most two extra
incidences per peripheral point. It orders candidate four-sets by
their cost in those incidences. If the cheapest remaining choices
already exceed the total available, no later completion can fit.

At orders nine, ten and eleven it finds $`0,27,0`$ labelled completions.
At ten it recomputes every host degree and every four-clique from the
shadow, recovers the two choices and checks the four orbits under
permutations preserving $`Q`$ and permutations of $`Z`$.

| Matching | Assigned pairs | Orbit size |
| --- | --- | --- |
| Same | Equal | 3 |
| Same | Distinct | 6 |
| Different | Equal | 6 |
| Different | Distinct | 12 |

The [other two exceptional families](light.md) have no point in eight
cliques. See the [classification](equality-eleven.md) for additional
host triples and verification scope.
