# Sharp local tests with two choices in each part

**Research draft, Astra c8-01, 12 December 2026.** Author argument only,
unreviewed and without Lean. [Issue 1883](https://github.com/1337isnot1337/solved-conjectures/issues/1883)
also tracks the **unrestricted** question, which remains open here.
See [Bucić, Korándi and Sudakov, Sections 6 and 7](https://people.math.ethz.ch/~sudakovb/covering-by-monochromatic-trees.pdf)
and [Bradač and Bucić, Section 5](https://arxiv.org/abs/2109.02569).
The two threshold families below are the mechanism of the former
paper's lower bound. The upper bound here concerns restricted local
choices. See also the [source comparison for the different middle range](CHECKS.md).

## Statement

Let $`H`$ be an $`n`$-partite $`n`$-uniform hypergraph, $`n\ge1`$.
Distinguish two vertices in each part, labelled 0 and 1. Edges
may use arbitrarily many other vertices. Suppose every subfamily
of at most

```math
 B_n=\binom{n+1}{\lfloor(n+1)/2\rfloor}
```

edges can be hit by choosing one distinguished vertex per part.
Then $`H`$ has a cover by at most $`n`$ distinguished vertices, with
no restriction on their distribution among parts. This test size
is best possible even if the conclusion permits arbitrary vertices.

The easy bound from enumerating local choices is $`2^n`$. Restricting
the local covers is essential to the argument below. In particular
we do not infer the same bound for arbitrary local transversals.

## A covering recurrence

Write $`Q_n=\{0,1\}^n`$. Associate to an edge the box of choices
disjoint from it. Each coordinate is either fixed to the opposite
bit or free. For an integer $`s\ge-1`$ impose the following assumption.
For any set of at most $`n-s`$ distinguished vertices some edge avoids
the whole set. A negative budget imposes no condition. Allow two
types of objects of unit cost for a cover of the cube, actual boxes
and supplementary singletons at arbitrary words. For $`s\le0`$ any
such singleton can be replaced by an actual box containing it,
by applying the assumption to the word itself.

Let $`W(n,s)`$ count walks of $`n`$ steps of size $`\pm1`$ starting at
height $`s+1`$ and never going below zero. We claim that under the
assumption we can cover the cube at cost at most $`W(n,s)`$.

For $`n=0`$ one singleton suffices. For $`s=-1`$ keep only edges
avoiding both vertices of the last part and project away that part.
The remaining assumption has budget $`n-1`$, so induction with
parameter zero gives a cover by actual projected boxes. Each lifts
over both bits. This costs at most $`W(n-1,0)=W(n,-1)`$.

For $`s\ge0`$ proceed in two stages.

1. Project away the last part without restricting the edges.
   The budget stays $`n-s`$, giving parameter $`s-1`$. Lift the
   inductive cover by picking one preimage edge of each actual
   projected box and one arbitrary lift of each supplementary
   singleton. At least one point of every two-point fibre is now
   covered, since every box has a nonempty last factor.
2. Keep only edges avoiding both distinguished last vertices and
   project again. The new budget is $`n-s-2`$, giving parameter
   $`s+1`$. Each actual box in this second inductive cover lifts
   across both bits. For each supplementary singleton at most one
   point in its fibre is still missing, so one singleton pays for it.

The total cost is bounded by $`W(n-1,s-1)+W(n-1,s+1)=W(n,s)`$,
as required. Projection can identify edges, which only requires
choosing representatives. For the budget assertions one adds
the two excluded vertices to the prescribed set in the restricted
step. When the resulting projected budget is negative there is
nothing to check.

Reflection at the first visit to height $`-1`$ gives

```math
 W(n,s)=
 \sum_{j=\lfloor(n-s-1)/2\rfloor}^{\lfloor(n+s+1)/2\rfloor}\binom nj ,
```

with out-of-range terms zero. Indeed, among walks ending at
nonnegative height, the bad ones correspond to unrestricted walks
from $`-s-3`$ ending at nonnegative height. Subtract their counts
according to the number of up steps and use binomial symmetry.
At $`s=0`$ Pascal's identity gives $`W(n,0)=B_n`$. Thus failure of
the conclusion produces at most $`B_n`$ actual edges whose boxes cover
the cube. They admit no local choice. This proves the upper bound.

## Sharpness

Put $`p=\lfloor(n+1)/2\rfloor`$ and $`q=n+1-p`$. Make one edge for
each $`p`$-set of parts using distinguished zeros there and private
vertices elsewhere. Make a second family indexed by $`q`$-sets using
distinguished ones there and fresh private vertices elsewhere.
The two families have disjoint vertex sets. Within either family
each private vertex can be replaced in a cover by a distinguished
one on its unique edge. Thus the cover number is

```math
 (n-p+1)+(n-q+1)=n+1 .
```

The first family's boxes cover words with at least $`p`$ ones and
the second's cover words with at least $`q`$ zeros. Each first box
alone covers its word of weight exactly $`p`$ with ones on the
index set. Each second box likewise has its private word of weight
$`n-q`$. All $`B_n`$ edges are necessary.

More generally for $`0\le s\le n-1`$ use
$`p=\lfloor(n+1+s)/2\rfloor`$ and $`q=n+1+s-p`$.
The cover number becomes $`n+1-s`$. Each permitted object covers
at most one word in the band from weight $`n-q`$ through $`p`$,
and the band has size $`W(n,s)`$. The intervening layers require
supplementary singletons. This gives equality throughout that range.
For $`s\ge n`$ use only edges whose boxes are singletons, one per
word. For $`s=-1`$ use $`p=\lfloor n/2\rfloor`$ and $`q=n-p`$.
The common boundary layer now supplies the lower bound.
For $`n=1,s=-1`$ just use an edge with neither distinguished vertex.

## Where the argument stops

The second stage uses both the cost of excluding all labels and
the fact that one surviving lift per word is affordable. With three
or more choices excluding two vertices leaves other possibilities.
Restricting every part to two choices without proof loses the
original local hypothesis. Further [working notes](CUTOFF-NOTES.md)
record possible approaches and their gaps.
