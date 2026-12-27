# The degree range for four-cliques in triples on blocks of six

Let $`H`$ be a simple triple system on $`n=6a+b`$ vertices, where
$`0\le b\lt6`$. A four-clique is a four-set all of whose triples
belong to $`H`$. Fix a nonnegative integer $`D`$ and require every vertex
to belong to at most $`D`$ triples.

**Theorem.** The maximum number of four-cliques equals
```math
 R(n)=15a+\binom b4
```
for every order $`n`$ if and only if **$`D=10`$ or $`D=11`$**.

At $`D=\binom52=10`$ this treats $`s=3,t=4,r=6,i=1`$ in
[Kirsch and Radcliffe, Problem 1(a)](https://arxiv.org/pdf/2207.02336v2#page=19).
The [degree-ten proof](ten.md) gives all four counts from the
[finite reduction](vertex.md) and classifies the optimizers.
As in the [five-vertex case](four.md), the degree interval from the
[general width argument](sharp.md) holds here even though its
sufficient conditions fail. Here we allow one more triple at each vertex
in the degree-ten pair count.

Complete six-sets and a complete remainder attain $`R(n)`$ at cap ten.
At order six all fifteen cliques require every triple, forcing $`D\ge10`$.
At cap twelve, adjoin a seventh point to a complete six-set and complete
a four-clique with three old points. Each chosen old point gains two
triples, giving at least sixteen cliques instead of $`R(7)=15`$.
It remains to prove the upper bound at eleven.

## Deleting six vertices

We may discard triples in no clique. Write $`d(x)`$ for the number
of cliques through $`x`$. If a six-set $`U`$ meets at most fifteen
cliques, delete it and apply induction, since $`R(n)=15+R(n-6)`$.
For $`n\lt6`$ simply count all four-sets. We may thus assume
$`n\ge6`$ and no such six-set exists.

Take any six-set $`U`$ missing $`h\le3`$ triples. Each rules out three
internal four-sets and each pair rules out at most one in common.
There are at most $`15-3h+\binom h2`$ internal cliques.

If $`h_v`$ missing triples contain $`v\in U`$, at most $`1+h_v`$
host triples through $`v`$ leave $`U`$. Count pairs of these triples
with $`v`$ marked. Their union determines at most one four-clique.
Every crossing clique accounts for at least three marked pairs.
With three vertices in $`U`$, each marks a pair containing the outside
vertex. With one or two vertices in $`U`$, choose any one of them.
All three clique triples through it leave $`U`$, giving three pairs.
The number of crossing cliques is therefore at most
```math
 \frac13\sum_{v\in U}\binom{1+h_v}2
 \le h+\frac23\binom h2,
```
since two missing triples share at most two points. Adding the counts
and taking integer parts gives at most $`15,13,12,14`$ cliques meeting
$`U`$ for $`h=0,1,2,3`$, respectively.

We can also delete $`U`$ if exactly the four triples through a fixed
pair $`p,q`$ are missing. There are nine internal cliques. Each of
the other four vertices already lies in nine internal triples. Thus a
crossing clique through such a vertex has just one outsider, and the
two available crossing triples at that vertex determine the clique.
Since the clique cannot contain both $`p,q`$, it uses at least two
of the four vertices. This gives at most two crossing cliques.
The other crossing cliques meet $`U`$ in a subset of $`\{p,q\}`$.
Each of $`p,q`$ lies in six internal triples, leaving at most five
crossing triples through it. Each point therefore gives at most
five link edges for these cliques. Five graph edges support at most
two triangles, so there are at most four further cliques. Again the
total is at most fifteen.

## Links at high points

Call $`x`$ high when $`d(x)\ge7`$. Its neighbours are the points sharing
a triple with it. Its link $`G_x`$ on these points has edge $`ij`$ for
each triple $`xij`$. Each clique through $`x`$ gives a triangle in $`G_x`$.
Every edge lies in such a triangle because we discarded unused triples.

For graphs with at most $`e`$ edges the following triangle bounds suffice.
```math
 \begin{array}{c|rrrrrrrrr}
 e&0&1&2&3&4&5&6&7&8\\ \hline
 T(e)&0&0&0&1&1&2&4&4&5
 \end{array}
```
Delete a vertex of smallest positive degree $`s`$. Then
$`\binom{s+1}2\le e`$, and checking
$`T(e-s)+\binom s2\le T(e)`$ in the table proves the bounds by induction.

We claim every high point has exactly **six neighbours and eleven
incident triples**, with $`d(x)\le8`$. The link has at least seven
triangles. On five points it needs at least nine edges. If complete,
adjoining $`x`$ gives a six-set missing at most three triples. With
nine edges, all seven triangles must give cliques, so the only possible
holes contain the missing pair. Both cases allow deletion. Thus there
are at least six neighbours.

If the minimum link degree is two, remove a point of degree two.
The remaining graph has at most nine edges, no isolated points and
at least six triangles. It must have exactly five points. Indeed, on six
or more points minimum degree one or two gives at most five triangles
by the table. Higher minimum degree forces a cubic graph on six vertices,
with no complete four-set, hence at most two triangles per vertex.
Thus the remaining graph is a complete five-set minus one edge.
The link has eleven edges and at most eight triangles. If all eight
give cliques, the seven on those five points again allow deletion.

Otherwise the link has minimum degree at least three and at most seven
points. Seven points require degrees $`4,3,3,3,3,3,3`$. A complete
four-set is impossible, since the remaining three points would need
at least six further edges. Thus the six points of degree three lie
in at most two triangles each, and the last in at most six. This gives
at most six triangles altogether.

On six points the complement $`J`$ of the link has $`f\ge4`$ edges and
maximum degree at most two. The triangle count of the link is
```math
 20-4f+\sum_v\binom{\deg_J(v)}2
 -\#\{\text{triangles in }J\}.
```
This counts triples avoiding all complement edges by inclusion-exclusion.
The sum is at most $`f`$, so $`f=4`$ and the count is at most eight.
Equality requires four points of complement degree two, giving a
four-cycle and two isolates. This proves the claim.

## A point in eight cliques

If $`d(x)=8`$, its link must be the last equality case, and all eight
triangles give cliques. Thus the host contains two complete five-sets
sharing a triple. Their common triple consists of $`x`$ and the two
isolates of $`J`$.

Each of these three points lies in $`6+6-1=11`$ host triples and exactly
eight cliques. The four other points each belong to four cliques
within their five-set. Further cliques through such a point avoid
the common triple, so they use triangles on the at most five remaining
link edges. Each of the four points therefore lies in at most six
cliques.

Write $`m`$ for the total clique count. The sum of clique degrees on
these seven points is at most $`3\cdot8+4\cdot6=48`$. Hence
```math
 4m\le8n-8,\qquad 8n-8-4R(n)=8b-12a-8-4\binom b4.
```
For $`a\ge1`$ the difference is below four except at $`n=9,10`$.
In either case every clique beyond the ten in the two five-sets
uses at least one of the four other points. At most
$`4\binom{n-7}3`$ use just one, and at most eight further incidences
are available in total. Thus
```math
 2(m-10)\le 8+4\binom{n-7}3.
```
This gives $`m\le14`$ at nine vertices and $`m\le16`$ at ten.

## At most seven cliques per point

Now $`4m\le7n`$, and
```math
 7n-4R(n)=7b-18a-4\binom b4.
```
For $`a\ge1`$ this is less than four except at $`n=10`$, leaving
just $`m=17`$ to exclude. The deficit in clique degrees is then
$`70-4\cdot17=2`$. At most two points are low, meaning that they
lie in fewer than seven cliques. Every point lies in at least five
cliques, so it has at least five neighbours.

**Each high point misses a low point.** Fix a high $`x`$ and let $`Z`$
be the three points outside $`x`$ and its six neighbours. There are
at most $`\lfloor110/3\rfloor=36`$ host triples. Eleven through $`x`$
and the seven opposite $`x`$ in its cliques avoid $`Z`$, so at most
eighteen meet $`Z`$.

If all three points of $`Z`$ were high, the link of each $`z\in Z`$
would have eleven edges on six neighbours. At least four neighbours
lie outside $`Z`$, so at most $`\binom62-\binom42=9`$ link edges
meet $`Z`$. Thus at least two host triples meet $`Z`$ only at $`z`$.
In total at least six triples meet $`Z`$ exactly once, and at most one
lies wholly inside $`Z`$. Counting triple incidences on $`Z`$ gives
```math
 33\le2\cdot18-6+1=31,
```
a contradiction.

**The low points have a common high neighbour.** At least one
high point exists, so the preceding argument gives a low point. This
low point has a high neighbour since it has at least five neighbours. That high
point misses a different low point, so there are exactly two low
points. If they are neighbours, a clique through both supplies a
common high neighbour. Otherwise their neighbourhoods each contain
at least five of the eight high points and must intersect. Either
way a high point misses neither low point. This contradiction
finishes the proof.

## Lean verification

The [degree range](StarEleven.lean) is `triple_six_degree_range`.
The [verifier](verify_suffix.sh) checks its statement with the maximum
expanded as a function of $`n`$, the maximum of sixteen at order ten
and the witness at cap twelve. It audits the axioms and replays
the proof modules. See [degree ten](ten.md) and
[degree eleven](equality-eleven.md) for the equality cases.

The [induction](StarElevenDelete.lean) applies to an arbitrary family
of four-sets whose triples satisfy the degree cap. After each deletion
it keeps exactly the triples of the remaining family.
For $`h\le3`$ the [deletion lemma](StarElevenRemoval.lean) uses the
estimate $`\binom{1+h_v}2\le2h_v`$, hence at most $`2h`$ crossing
members. If any triple is missing, some point belongs to exactly
one or two missing triples. For two or three missing triples, take
a point distinguishing two of them. The estimate at this point is
strict. Together with $`\binom h2\le h`$ this proves strict loss for a
nonempty set of at most three holes. For four holes through a pair,
the [equality argument](equality-eleven.md#removing-complete-six-sets)
rules out six crossing members.

The [link proof](StarElevenDense.lean) takes a different route to
the same structural statement. It finds a point $`y`$ on
[at least five graph triangles](StarElevenFive.lean). Those triangles
may include ones that do not come from the family. Together with
$`y`$, the endpoints of their opposite edges form a
[set](StarElevenFan.lean) of at least five points. If there are just
five, at most two edges leave this set. These allow
[at most one further triangle](StarElevenSupport.lean). Seven members
supported on five link points would already [permit deletion](StarElevenCompact.lean).
Otherwise at least five edges contain $`y`$ and at most six avoid it.
The [latter graph](StarElevenNeighbors.lean) has at most two triangles.
Eight members force both triangles and all six opposite edges.
The two resulting complete four-sets in the link
[give the five-sets](StarElevenLift.lean) sharing a triple.

The [final bound](StarElevenBound.lean) combines
[the degrees on the two five-sets](StarElevenGroup.lean),
[averaging](StarElevenAverage.lean), the [small orders](StarElevenSmall.lean)
and the [ten-point argument](StarElevenTen.lean).

## Finite checks

The written proof is independent of computation. Run
[check_eleven.py](check_eleven.py) with `python3 -I -B check_eleven.py` to
check the deletion estimates, triangle table, dense links and final counts.
The script checks the 1,366 labelled hole patterns used in the deletion
step. It generates graphs by adjoining triangles and labelling new
vertices in order of first appearance. Every link with all its edges
in triangles has such a labelling. With at most eleven edges this
produces 6,012 graphs, including isomorphic repetitions. These are
local checks. The script does not enumerate complete triple systems.
