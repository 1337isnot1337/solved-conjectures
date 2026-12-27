# Equality with at most seven cliques per point

Consider the [remainder after removing complete six-sets](equality-eleven.md#removing-complete-six-sets).
Suppose $`n\ge6`$ and every point belongs to at most seven four-cliques.
Then **ten points remain** and there are **two possible clique families
up to relabelling**.

The host $`H`$ consists of the triples of the cliques. Write $`d(x)`$
for the number of cliques through $`x`$. Call $`x`$ high if $`d(x)=7`$
and low otherwise. Two points are neighbours if they occur together
in a clique. Write $`N(x)`$ for the neighbours and
$`N[x]=N(x)\cup\{x\}`$. The [local conclusion](StarElevenDense.lean)
gives each high point six neighbours and eleven incident triples.

## The two constructions

Partition ten points into two triples $`L,R`$, called centres, and a
four-set $`W`$ of middle points. Mark a pair $`M_C`$ in each centre
$`C\in\{L,R\}`$. Partition $`W`$ into pairs $`P_L,P_R`$ and again
into pairs $`Q_L,Q_R`$ with $`Q_L\ne P_L`$. On each side $`C`$ take the
following eight four-sets.

* $`C\cup\{w\}`$ for every $`w\in W`$,
* $`e\cup P_C`$ for every pair $`e\subset C`$,
* $`M_C\cup Q_C`$.

In the **swapped** case $`Q_L=P_R`$. In the **mixed** case
$`|Q_L\cap P_L|=1`$.

For each side take the shadow of these eight four-sets. It consists
of $`C`$, the twelve triples with two points of $`C`$ and one of $`W`$,
the three triples formed by $`P_C`$ and one point of $`C`$, and the
two formed by $`Q_C`$ and one point of $`M_C`$. Thus the two sides
give thirty-six distinct triples. Each middle point has host degree
$`3+3+3+2=11`$ and each centre point has degree $`1+8+1=10`$, plus
one if marked. These triples realize all sixteen specified cliques,
which attain the [upper bound](eleven.md).

The four marked points have clique degree seven. Every other point
has clique degree six. The two distinct closed neighbourhoods of high
points are $`L\cup W`$ and $`R\cup W`$. Their intersection recovers
$`W`$ and their differences recover the centres. On each side $`P_C`$
occurs with all three centre pairs and $`Q_C`$ with just one, so the
two cases are distinguishable. Permutations of each centre move the
marked pair arbitrarily. After fixing the first partition of $`W`$,
swaps within its two pairs act transitively on the four mixed choices
of $`Q_L`$. This proves the count up to isomorphism.

## The order and the high points

At equality $`4R(n)\le7n`$. With $`n=6a+b`$, the necessary inequality
```math
 0\le 7n-4R(n)=7b-18a-4\binom b4
```
leaves just $`n=9,10`$. At both orders some point is high since
$`4R(n)>6n`$. We use the [triangle bounds](eleven.md#links-at-high-points)
in the link graph of a point $`v`$, whose edges are the pairs forming
a host triple with $`v`$. Each clique at $`v`$ supplies one triangle,
and each edge occurs in at least one such triangle.

**Nine points.** A high point $`x`$ misses two points $`y,z`$. Within
$`N[x]`$ lie eleven triples through $`x`$ and seven distinct opposite
triples from its cliques. If $`d(y),d(z)\ge6`$, each of $`y,z`$ lies
in at least nine host triples, since eight edges support at most five
triangles. Each also lies in at least five triples avoiding the other.
Indeed, with just four link edges avoiding the other point, at most
four triangles could use that point and at most one could avoid it.

Let $`m`$ be the number of host triples meeting $`\{y,z\}`$. We get
$`m\ge9+5=14`$. Each of $`y,z`$ has host degree at most $`m-5`$.
Counting all host incidences gives
```math
 3(18+m)\le 7\cdot11+2(m-5),
```
forcing $`m\le13`$. Thus every high point misses a point of clique
degree at most five. The total deficit $`\sum_v(7-d(v))`$ is three,
so there is only one such point and all high points miss it. It has
degree at least four, yet every clique contains a high point since
there are at most three low points. This contradiction
[excludes nine points](StarEqualLight.lean).

## Two high points share no clique

Now $`n=10`$ and there are sixteen cliques. We prove there must be two
nonadjacent high points. Suppose instead every two high points are
neighbours.

**Equal closed neighbourhoods.** Fix a high point $`x`$. Its link
graph on six points and eleven edges has a universal vertex $`y`$.
Indeed, every vertex has degree at least two. Deleting a vertex of
degree two leaves five points and nine edges. Its two neighbours are
adjacent, so at least one is adjacent to all four other points in the
five-point graph and is universal after restoring the vertex.
For minimum degree at least three, the complement has four edges and
maximum degree two. If it had no isolated point, its degrees would be
$`2,2,1,1,1,1`$. The [triangle count by inclusion-exclusion](eleven.md#links-at-high-points)
would give at most $`20-4\cdot4+2=6`$ link triangles.

After deleting $`y`$ the five remaining points span six edges, with
no isolated point because each edge at $`y`$ originally lay in a
triangle. There are at most two triangles left. Removing a point of
minimum degree one leaves five edges supporting at most two triangles.
At minimum degree two the deletion costs at most one triangle and
leaves just four edges supporting at most one. Thus at least five cliques
contain both $`x,y`$. Their distinct triples opposite $`x`$, together
with the five triples containing both $`x,y`$, use at least ten places
at $`y`$ within $`N[x]`$. A clique at $`y`$ reaching outside $`N[x]`$
would require two more triples there. Universality gives the reverse
inclusion, so [the two closed neighbourhoods agree](StarEqualTwin.lean).

**A point missed by all high points.** Consider the distinct sets
$`D=N[x]`$ at high points. For each let $`Q(D)`$ consist of all points
with closed neighbourhood $`D`$. These classes are disjoint and each
contains at least two points. Every $`D`$ contains every high point
by pairwise adjacency. Thus if $`y\in Q(D)`$ and $`x`$ is high,
then $`x\in N[y]`$ and $`y\in N[x]`$. Each $`Q(D)`$ is contained in all of
the sets. Since each set has seven points, there are at most three
distinct sets.

With three sets there are at least six common points, so their union
has size at most nine. With two distinct sets $`N[x]`$ and $`D`$,
suppose their union covered all ten points. Then $`N(x)\cap D`$ has
size three. The set $`Q(D)`$ contains at least two points, all in $`N(x)`$.
Every edge of the link at $`x`$ either avoids $`Q(D)`$ or lies inside
$`N(x)\cap D`$, since a triple at a point of $`Q(D)`$ stays inside
$`D`$. This gives at most $`\binom42+\binom32=9`$ edges instead of
eleven. With just one set the union has size seven. In all cases
[some low point](StarEqualLowCover.lean) has no high neighbour.

**Counting the low points.** Write $`\ell`$ for their number. The
deficit is now $`70-4\cdot16=6`$. Each low point contributes at least
one, so $`\ell\le6`$ and each low point has degree at least
$`7-(6-(\ell-1))=\ell`$. At a point with only low neighbours this
forces $`\ell\le\binom{\ell-1}3`$. Hence there are six low points, all
of clique degree six, and four high points.

The point with only low neighbours needs at least nine incident
triples and six opposite triples, all on the low points. At most
$`\lfloor110/3\rfloor=36`$ host triples exist, so at most twenty-one
meet the four high points. They supply forty-four high incidences.
At most four triples are entirely high. Counting two incidences per
triple, then adding one per entirely high triple, leaves room for at
most $`2\cdot21+4-44=2`$ triples with exactly one high point.

**Counting the high incidences.** No clique contains just one high
point, since it would need three such triples. At most one clique
contains exactly two high points, since it would use both available
triples with one high point, and their union determines it. Let
$`f_i`$ count the cliques containing exactly $`i`$ high points. Then
```math
 28=3(16-f_0)-f_2+f_4,\qquad f_2,f_4\in\{0,1\}.
```
This forces $`f_0=7`$, $`f_2=0`$, $`f_4=1`$. The other eight cliques
each use three high points and one low point.

Each high point has three low neighbours, giving twelve high–low
adjacencies. Every low point with a high neighbour has at least three.
If there are four such low points, each sees exactly three high
points and can lie in only one of the eight mixed cliques. Thus at
least three low points have no high neighbours. These three require
eighteen incidences among the seven all-low cliques. At most three
such cliques can use all three points, since there are only three
choices of a fourth low point. This allows at most
$`2\cdot7+3=17`$ incidences, a contradiction. This proves the
[nonadjacency claim](StarEqualNonadj.lean).

## Two neighbourhoods determine both centres

Take nonadjacent high points $`x,z`$ and put $`W=N(x)\cap N(z)`$.
These neighbourhoods both have size six and avoid $`x,z`$, so
$`|W|\ge4`$. If $`|W|=6`$, there are two points outside their union
and $`\{x,z\}`$. Each lies in at most two cliques, since fourteen
distinct cliques already use $`x`$ or $`z`$. Their combined deficit
would exceed six.

For $`v=x,z`$, write $`H_v`$ for the shadow of its seven cliques.
The eleven triples through $`v`$ and the seven opposite triples give
$`2\cdot11+3\cdot7=43`$ incidences on $`N(v)`$. Let $`c_v`$ count
those incidences on $`N(v)\setminus W`$. The $`s=|H_x\cap H_z|`$
common triples lie in $`W`$, so its degree cap gives
```math
 86-c_x-c_z-3s\le11|W|.
```

If $`|W|=5`$, the unique point of $`N(v)\setminus W`$ occurs in at
most five triples through $`v`$ and at most $`7-s`$ opposite triples.
Then $`c_v\le12-s`$, forcing $`s\ge7`$. But the point must occur in
an opposite triple, and no common triple contains it.

Now $`|W|=4`$. Let $`p`$ be the number of pairs covered by the
$`s`$ common triples. These pairs occur in the link of each $`v`$,
since each common triple is opposite $`v`$ in a clique. The two
points of $`D_v=N(v)\setminus W`$ account for at most ten link-edge
incidences. They also account for at most $`11-p+1`$, since only
one link edge can use both points. In the opposite triples the bound is
$`7-s+4`$, since at most four triples contain both. Thus
```math
 42\le c_x+c_z+3s,\qquad c_v\le\min(21,23-p)-s.
```
For $`s=1,2,3,4`$ we have $`p=3,5,6,6`$, respectively. The upper
bounds for $`c_x+c_z+3s`$ are then $`41,38,37,38`$. This proves
[the tight overlap conclusion](StarEqualOverlap.lean) that $`s=0`$
and $`c_x=c_z=21`$.

Fix either $`v`$ and take $`C=\{v\}\cup D_v`$. The two points of
$`D_v`$ account for ten incidences in its link and eleven in the
opposite triples. Hence both are universal in the link and all seven
opposite triples use at least one of them. Four use both, giving
$`C\cup\{w\}`$ for every $`w\in W`$. Nine link edges meet $`D_v`$,
leaving two edges in $`W`$. The three remaining opposite triples
must each use one of these two pairs. Each pair can be extended in
only two ways, so one pair $`P_C`$ occurs with both points of
$`D_v`$ and the other pair $`Q_C`$ with one, say $`m`$. Mark
$`M_C=\{v,m\}`$. All four triples of $`D_v\cup P_C`$ already occur
opposite $`v`$, giving the [eighth clique on this side](StarEqualCentre.lean).

The two centres are disjoint and together with $`W`$ exhaust the ten
points. For $`w\in W`$ write $`a_w,b_w`$ for the number of repeated
and exceptional pairs containing it. The two sides give distinct
triples there, so
```math
 6+3a_w+2b_w\le11.
```
Both $`\sum_w a_w`$ and $`\sum_w b_w`$ equal four. Summing therefore
forces equality everywhere, which implies $`a_w=b_w=1`$. This gives
[the two pair partitions](StarEqualPaired.lean). The sixteen resulting
cliques already attain $`R(10)`$, completing the classification.

## Bounded check

The [checker](check_light.py) is independent of the nonadjacency
argument. Run `python3 -I -B check_light.py` from this directory.

* It fixes the centres and marked pairs, constructs all thirty choices
  of the two distinct pairs on the left, and takes their complements
  on the right. Under permutations of the four middle points the
  swapped choices form one orbit of size six and the mixed choices
  one orbit of size twenty-four.
* For a separate completion search, label one high point 6 and its
  six neighbours 0 through 5. The program takes each seven-element
  subset of the twenty possible opposite triples and keeps those
  with eleven shadow pairs. There are 4,500 labelled links and
  eleven representatives under permutations of the six neighbours.
* For each representative the search adds four-sets avoiding 6 in
  increasing order. A choice exceeding the host cap remains impossible
  after further additions, so the search prunes it. At nine points
  942 recursive calls give no completion. At ten points 14,028 calls
  give six completions, three of each type. These counts use a fixed
  representative at the prescribed high point.

For each construction and completion the checker recovers the
centres and marked pairs, rebuilds the family and recomputes all
cliques of its shadow. See the [classification](equality-eleven.md)
for the six representatives and their intersection counts.
