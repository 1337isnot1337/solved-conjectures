# All private neighbors on a path in a comb-free Hasse diagram

This strengthens the [comb or ladder alternative](../hasse/PROOF.md)
in the [Hasse diagram question](https://igt.centre-mersenne.org/item/10.5802/igt.17.pdf#page=9)
of Davies and Yuditsky, Problem 4.3. A comb $`T_n`$ has a path
of $`n`$ vertices with one new leaf on each. A Hasse diagram
is oriented upwards, so directed paths have no shortcuts.

**Theorem.** Fix $`n\ge2`$. There is an integer $`q=q(n)`$ with
the following property. For any $`m,b\ge1`$, a finite Hasse
diagram of sufficiently high chromatic number containing no
induced $`T_n`$ has the following configuration, possibly after
reversing every arc.

There is a directed path with a segment $`v_1,\ldots,v_m`$
and at least $`L=\max(n^2,m)`$ further steps. Put
$`A_i=N^-(v_i)`$, $`B_i=N^+(v_i)`$ in the whole graph and put

```math
 F_i=B_i\setminus\bigcup_{j=i+2}^{i+L}A_j .
```

* Each $`F_i`$ has more than $`b`$ elements. They are all private
  neighbors of $`v_i`$ with respect to the segment.
* One can assign one of $`q`$ colors to every vertex of these
  sets. Within each color there are all possible arcs from one
  set to the next, and no other edges.
* A single color has at least $`b`$ vertices in every set.

In particular high chromatic number forces an induced comb or a
ladder with the vertices on one rail replaced by independent sets
of **any prescribed size**. Adjacent sets have complete bipartite
links. Each vertex on the other rail is joined to its entire
corresponding set and to none of the others. This still leaves
the unrestricted comb question open.

## Why one direction has many private neighbors

Suppose there are counterexamples of unbounded chromatic number.
Let $`R`$ be the finite Ramsey number for an $`n`$-set in a
pair coloring with $`n^2`$ colors. Put

```math
 q=(R-1)(n-1),\qquad
 K=bq,\qquad r=(4L+2)K,\qquad a=16r .
```

Take a countable disjoint union of such finite graphs. In each
component take a maximal set of vertices whose open neighborhoods
in the whole component have pairwise symmetric differences of
size greater than $`a`$. By the [separation lemma](metric.md#a-separated-set-of-high-chromatic-number)
these chosen sets still induce graphs of unbounded chromatic
number. Use their union $`X`$ for the paths. Keep all other
vertices available as neighbors. Let $`A(x),B(x)`$ be the full
in- and out-neighborhoods.

We use the [ultrafilter construction](../hasse/PROOF.md#choosing-paths)
on the digraph induced on $`X`$. We spell out the change in the
choice of arcs. For any assignment $`C(x)`$ of a set in the
component of $`x`$, disjoint from $`A(x)\cup B(x)`$, put

```math
 I(x)=C(x)\cup A(x),\qquad O(x)=C(x)\cup B(x).
```

Use symmetric difference distance $`d`$, tagging sets by component.
Different components can be put at distance the sum of their orders
plus $`a+1`$. Within a component, $`I(x)\triangle O(x)`$ is the
open neighborhood. Consequently distinct vertices of $`X`$ have
label pairs at distance greater than $`8r`$ in the maximum metric.

Take a vertex ultrafilter $`p`$ on $`X`$ avoiding sets of bounded
chromatic number. There is an arc ultrafilter $`e`$ on the induced
digraph with both marginals $`p`$ avoiding

```math
 d(O(x),I(y))\le r
```

for every one of these assignments. Otherwise some finite list
would cover all arcs on some member of $`p`$, contradicting the
[covering lemma](metric.md#a-covering-lemma) for $`T_n`$.
This is the finite intersection argument in the previous proof.

As there, take an ultrafilter $`u`$ on successor functions such
that choosing $`f`$ by $`u`$, then $`x`$ by $`p`$, gives
$`(x,f(x))`$ with ultrafilter $`e`$. Each finite intersection
of the required arc sets has a $`p`$-large set of tails, where
a successor can be chosen accordingly. Fix sinks. A typical
word of $`s`$ steps uses the nested choices
$`u f_s,\ldots,u f_1,p v_0`$ in that order, with
$`v_i=f_i(v_{i-1})`$. Each contiguous subword has the typical
rule for its own length. Restricting to any finite list of
typical events is legitimate.

As on any directed Hasse path, the $`A_i`$ are disjoint from each
other, and so are the $`B_i`$. A member of $`B_i\cap A_j`$ requires
$`j\ge i+2`$. Suppose typically both

```math
 |F_i|\le K,\qquad
 \left|A_i\setminus\bigcup_{j=i-L}^{i-2}B_j\right|\le K
```

hold wherever the windows fit. Write

```math
 \begin{aligned}
 P_s&=\left(\bigcup_{i=s-L+1}^{s-1} B_i\right)
        \setminus\bigcup_{j=s-L+1}^{s} A_j,
 \\ Q_s&=\left(\bigcup_{j=s+1}^{s+L-1} A_j\right)
        \setminus\bigcup_{i=s}^{s+L-1} B_i .
 \end{aligned}
```

Both sets miss $`A_s\cup B_s`$. They differ in at most $`2LK`$
elements. Indeed, a member of $`P_s`$ from $`B_i`$ that meets
$`A_j`$ by time $`i+L`$ necessarily occurs in $`Q_s`$. At most
$`K`$ exceptions arise per $`i`$, and the reverse argument applies
to $`Q_s`$. Also

```math
 d(P_s\cup B_s,P_{s+1}\cup A_{s+1})\le 2K.
```

The left side of the comparison can lose only elements from the
oldest $`B_{s-L+1}`$ that have still missed every $`A_j`$ through
$`s+1`$. Gains can come only from $`A_{s+1}`$ without a matching
$`B_i`$ in its preceding window. The bounds follow on a longer
typical path and hence hold on the indicated windows by restriction.

Fix the outer future functions at the cut $`s`$ so that
$`d(P_s,Q_s)\le 2LK`$ holds typically for the remaining choices.
The fixed right side gives one function $`C(v_s)`$ with
$`d(P_s,C(v_s))\le2LK`$ typically. Correct invalid assignments
to the empty set off a $`p`$-large set. On typical consecutive
positions the triangle inequality now gives
$`d(O(v_s),I(v_{s+1}))\le 4LK+2K=r`$, a contradiction.

Thus in one direction $`|F_i|>K`$ typically. Reverse the words
and arcs together if necessary. Only the rule for subwords is
needed from now on.

## Grouping simultaneous choices

A rule chooses a vertex $`w_i`$ of $`F_i`$ typically as a function
of some finite window around $`i`$, always with the same offsets.
The window may include earlier positions. Where the choice fails
off a typical set, use any default. Any finite number of rules can
be read on a common window, which can in turn be shifted by any
fixed integer by taking a long enough word.

Every such rule gives a path, meaning $`w_i\to w_{i+1}`$ typically.
Indeed, whether $`w_i\to w_{i+d}`$ holds has a typical answer for
each $`1\le d\lt n`$. The only possible edges between choices
at distinct positions point forward, since a backward arc gives
a bypass from the earlier spine vertex to its chosen neighbor.
The $`F_i`$ are independent and pairwise disjoint. The only edges
from these sets to a segment of at most $`L+1`$ consecutive spine
vertices, using just those positions in the segment, are their own
rungs. These facts follow from no bypass and the definition of
$`F_i`$, as in the [original argument](../hasse/PROOF.md#a-private-vertex-gives-the-comb-or-the-ladder).

If no distance gives an edge, take $`n`$ consecutive positions
with the spine and the chosen leaves. If a distance $`d\ge2`$
gives edges, take the chosen vertices in steps of $`d`$ as the
new spine and the corresponding original vertices as leaves.
Both constructions give an induced comb. For the second, the
selected directed path is chordless, the original positions are
independent, and the span $`(n-1)d`$ is at most $`L`$. This proves
the claim.

For two rules $`f,g`$, let $`D(f,g)`$ be the distance $`d`$ in
$`\{1,\ldots,n-1\}`$ with $`f_i\to g_{i+d}`$ typically, or
$`0`$ if none exists. There is at most one such distance by the
path property for $`g`$ and no bypass. Call the two rules linked
if $`D(f,g)=D(g,f)=1`$. Each rule is linked to itself.

There cannot be $`R`$ pairwise unlinked rules. In an ordered list
of that size color each unordered pair by its two distances in
list order and reverse order. On a homogeneous $`n`$-sublist,
choose a direction in which the common distance is not one.
If it is zero, use the rules in that order, one at each of $`n`$
consecutive positions. The selected neighbors are independent.
If it is $`d\ge 2`$, use them one at a time in that order in steps
of $`d`$. The selected neighbors form a directed path. As before,
either case gives the forbidden comb. Only finitely many typical
conditions are used for either construction.

Take a maximal pairwise unlinked list, say $`f^1,\ldots,f^s`$
with $`s\lt R`$. It can be found just by successively adding rules
until no more qualify. On a typical word **every** $`w\in F_i`$
has at least one index $`j`$ with

```math
 f^j_{i-1}\to w\to f^j_{i+1}.
```

Otherwise choosing the first failing vertex in a fixed order would
be another rule unlinked to the list. Here the finite window for
this new rule is allowed to include all the shifted windows used
to test the condition. This step avoids interchanging a universal
quantifier over choices with the ultrafilter.

## Refining the groups

Give each vertex its first available index $`j`$. Within an index,
edges can only go from one position to the next. In fact, from a
member at $`i`$ to one at $`i+d`$ for $`d\ge2`$ there is already
a directed path through $`f^j_{i+1},\ldots,f^j_{i+d-1}`$.

Within an index draw an auxiliary arc from a vertex to one at
the next position if the real arc is **absent**. There is no
auxiliary path on $`n`$ vertices on any sufficiently long typical
segment, since it would select independent leaves on $`n`$
consecutive positions. Give each vertex the further color equal
to the maximum number of vertices on an auxiliary path ending
there, including the vertex itself. This can be read from just
the previous $`n-1`$ positions together with the current one.
It takes values from $`1`$ through $`n-1`$ and strictly increases
along auxiliary arcs. Thus the joint colors have precisely the
link property claimed.

There are at most $`q`$ colors. One color at a typical position
has at least $`b`$ members because $`|F_i|>bq`$. Take the first
such color. This is a finite-valued rule on a fixed window, so a
single value occurs typically and we can impose it at all $`m`$
positions at once. The indices and further colors are also assigned
by fixed windows, so the assignments agree on all overlaps.
Retaining enough positions at both ends for these tests gives an
actual path with the claimed properties, a contradiction.

## Scope and checks

This is a research continuation of [issue 320](https://github.com/1337isnot1337/solved-conjectures/issues/320).
The [source screen for the path argument](../hasse/AUDIT.md)
applies. On 12 December 2026 I also checked metric shift graphs,
shift subgraphs, induced combs, enlarged ladder rails and Hasse
cover graphs against both branches, issue and PR history,
the arXiv records for the three cited lines of work, Crossref,
DataCite, Hexagon, Palomar, theorem and formal library searches,
and the accessible citation records. No matching statement turned
up. Some author pages, a citation endpoint and an OpenAlex query
were unavailable. The contribution is the bounded-error argument
and the simultaneous partition of private neighbors. A ladder
with replicated vertices on one rail still has all the edges
between consecutive sets. The argument gives no independent
transversal using those sets alone.

The [finite diagnostic](check.py) checks the neighborhood count,
the two window inequalities and the refinement by auxiliary paths.
It tested 49,824 graph and partition choices, 12,788 single-point
incidences and 65,536 link patterns between five pairs of vertices.
Run `python3 check.py` here with assertions enabled. This is a
written argument with author checks, without independent review
or Lean verification.
