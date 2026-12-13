# Forcing a return edge at one end of a path

**Research note, 12 December 2026.** eg12 for Cinna Davis, [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
These are partial written results under self-review. No formal verification
or independent review. The [source screen](SOURCES.md) discusses earlier
results, especially [Prixkuri, §1](https://github.com/Prixkuri/Erdos-64/blob/8d41cb4ca7a4570541980f94cfcc91fdd58533c6/docs/results.en.md#L7-L25).
The aim is an obstruction that applies without a fixed order or maximum
degree. The proof in this note uses no computation.

Let G be a nonempty finite connected simple graph of minimum degree at least
three, diameter D and girth g. Length counts edges. The following hold.

1. If $`g\ge 2D`$, G has a simple cycle of **every even length strictly
   between g and twice g**. In particular it has a power-of-two cycle.
2. For any integer $`2\le h\lt g`$, if G lacks a cycle of length $`2h`$, then
   $`D\ge h-11`$. More precisely a random nonbacktracking h-edge path,
   started at a uniform directed edge, very rarely loses much distance
   between its endpoints. We give a tail bound below.

The first assertion includes graphs with some unique geodesics of length D.
For even girth the assumption in Prixkuri's prescribed-path theorem requires
each half-girth path to have another return of the same length. We use the
same two-exit principle, but allow the cycle completing a path to have
either of two different lengths. The second assertion is useful when h is
close to g. Neither assertion restricts counterexamples enough to settle
the general problem.

## The two-end rule

Fix $`2\le h\lt g`$ and suppose that G has no simple $`2h`$-cycle. For any
ordered pair x, y of distinct vertices, the family of h-edge paths from x
to y either has a common first edge or has a common last edge, provided
the family is nonempty.

Indeed, suppose two such paths differ both at the first and at the last
edge. If they have disjoint interiors they give a $`2h`$-cycle. If they
share an internal vertex w, the two prefixes from x to w are distinct
simple paths. Their union contains a cycle, so the sum of their lengths
is at least g. The same argument at the other end bounds the sum of the
two suffix lengths below by g. This contradicts $`2h\lt 2g`$, irrespective
of the order in which common vertices occur. Thus every two paths agree
at the first or last edge. If two have different first edges, their last
edges agree, and any path with a different last edge would have to agree
with both first edges. This proves the rule.

There is a local version. Let $`g(x)`$ denote the minimum length of a
cycle through x, or infinity if there is none. Each prefix pair above
gives a cycle through x by stopping at the first meeting, and similarly
for y. Thus the same rule holds for a pair with $`g(x)+g(y)>2h`$, even
without the global girth assumption, provided $`2h`$-cycles are absent.

## Extending a path

Take a t-edge path Q of positive length. If Q is on a simple cycle of
length $`t+h`$, the complementary arc of that cycle is an h-edge path
between its ends. By the rule, at one fixed end all these cycles require
the same edge outside Q. Choose a different edge at that end, also
different from the edge of Q. If no such cycle exists, choose any
nonbacktracking extension. The minimum degree permits the choice.

When $`t+1\lt g`$, the new walk is simple, since a repetition in a
nonbacktracking walk of length below g gives a shorter cycle. It cannot
be on a $`(t+h)`$-cycle. Every earlier exclusion concerning a cycle
containing Q continues to hold.

Consequently, beginning with **any edge**, for each $`1\le L\lt g`$ we
can obtain a simple L-edge path containing that edge which lies on no
simple cycle of length at most $`L+h-1`$. At length one the excluded
lengths are at most h, already below g. The extension excludes one more
length at every step. This also works from an arbitrary starting path of
length at most $`g-h`$.

Now assume $`g\ge 2D`$ and $`g\lt 2h\lt 2g`$. Then $`h\ge D+1`$ and
$`D+1\lt g`$, including the case D = 1. Choose the path above with
$`L=D+1`$. A shortest path between its endpoints has length at most D.
Their union contains a simple cycle. The sum of their lengths is at
most $`2D+1\le g+1`$. In fact they must be internally disjoint. At an
internal meeting the two prefixes and the two suffixes give two pairs
of paths. At least one pair is distinct and costs at least g, while the
other costs at least two. This is impossible. Hence the two paths form a
cycle of length at most $`L+D\le L+h-1`$ through the chosen path, a
contradiction. This proves assertion 1. If g is itself a power of two
the shortest cycle suffices. Otherwise the next power is strictly
between g and twice g.

## Counting paths that lie on a cycle

Choose a uniform directed edge of G, then repeatedly choose uniformly
among all continuations except immediate reversal. The uniform directed
edge distribution is stationary. Each new directed edge with tail v
has $`\deg(v)-1`$ possible predecessors, each making that transition with
probability $`1/(\deg(v)-1)`$. The reversed walk has the same law, since
the internal vertices contribute the same factors. No regularity
assumption is needed.

For positive integers L and d with $`d\lt h`$, let A be the event that
this L-edge walk is an arc of a simple $`(L+d)`$-cycle. We claim

```math
\Pr(A)\le 2^{-(h-d-1)/2}.
```

If $`L+d\lt g`$ the event is empty. Otherwise put $`t=L+d-h\ge1`$.
The walk has $`L-t-1=h-d-1`$ t-edge windows with both a preceding and
a following edge. Fix once and for all the forced side and edge from
the two-end rule for each ordered endpoint pair. For missing paths or
identical endpoints take an arbitrary side and an incident edge. On A,
the rest of the cycle outside each t-window has length h. Hence the
preceding edge is prescribed when the forced side is left, and the
following edge when the forced side is right.

Let R and F count windows marked right and left respectively. Expose
the walk forward. At each right mark the conditional probability that
the next edge is prescribed is at most one half, even conditional on
all the preceding successful choices. The mark is known before this
edge is revealed. Multiply the running weight by two for a success and
by zero for a failure, leaving it unchanged at every left mark. The
conditional expected weight cannot increase. The initial weight is
one and every walk in A finishes with weight $`2^R`$. The same
argument exposing the walk backward checks the left marks. The
marks refer to the original ordered windows, whose endpoints are known
when needed in either direction. Thus

```math
\mathbb E[\mathbf 1_A 2^R]\le 1,\qquad
\mathbb E[\mathbf 1_A 2^F]\le 1.
```

Cauchy–Schwarz bounds the expectation of their geometric mean by one.
Since $`R+F=h-d-1`$ deterministically, this proves the claim.

## Distance loss

Take L = h and write X and Y for the endpoints. The walk is a simple
path P. For every positive integer s,

```math
\Pr\bigl(\mathrm{dist}_G(X,Y)\le h-s\bigr)
\le \frac{2^{-(s-1)/2}}{(1-2^{-1/2})^3}.
```

Indeed, suppose a shortest return path Q has length $`j\le h-s`$.
View P and Q both from X to Y. Delete the common initial and final
segments, of lengths a and b. Their total k is strictly less than j,
since a simple path cannot leave and return to the same vertex.
The remaining paths have distinct first edges and distinct last edges.
They cannot meet internally, by the same prefix and suffix argument
as above, since $`h+j\lt2g`$. Thus the middle $`(h-k)`$-edge segment of P
is an arc on a cycle whose complementary length is $`j-k`$.

For each fixed a, b, j the preceding count applies to this segment by
stationarity. Put $`z=2^{-1/2}`$. The probability of this event is
at most $`z^{h-j+k-1}`$. Sum over all k, the $`k+1`$ placements of the
two deleted segments and all $`j\le h-s`$. Extending the geometric
sums gives

```math
z^{s-1}\sum_{k\ge 0}(k+1)z^k\sum_{i\ge 0}z^i
=\frac{z^{s-1}}{(1-z)^3}.
```

At s = 12 this is strictly less than one, since $`(\sqrt2-1)^3>1/16`$.
Some pair therefore has distance at least $`h-11`$. This proves
assertion 2.

An immediate restriction on an Erdős–Gyárfás counterexample is obtained
by taking h to be the largest power of two strictly below its girth.
This does not handle the possibility of arbitrarily large diameter in
a graph with many short cycles.
