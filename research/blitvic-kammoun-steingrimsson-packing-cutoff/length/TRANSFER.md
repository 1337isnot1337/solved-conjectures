# Exact transfers for comparing prescribed packings

[Problem 883](https://github.com/1337isnot1337/solved-conjectures/issues/883)
· [Sharp result for strides up to three](README.md)
· [Transfer checker](transfer.py)

We address the second question in [Blitvić, Kammoun and Steingrímsson,
Part I, Section 7, item 8](https://arxiv.org/pdf/2610.29846v1#page=48).
How many initial counts suffice to test equality forever? Here the strides
are unbounded. The hypotheses concern a walk read off from the two
overlap rank sets.

For an admissible pattern of length $`k`$, overlap $`m`$, stride
$`d=k-m`$, let $`N(j)`$ count permutations with the prescribed pattern
in $`j`$ windows at starts $`1,1+d,\ldots,1+(j-1)d`$, allowing other
occurrences. The sets of pattern values in the overlapping prefix and
suffix are $`P,S`$ respectively. In increasing order they are
$`p_1,\ldots,p_m`$ and $`s_1,\ldots,s_m`$. For $`0\le t\le k`$ set

```math
 A(t)=|P\cap[1,t]|,\qquad B(t)=|S\cap[1,t]|,\qquad
 w(t)=A(t)-B(t).
```

Cut the rank list at **every** zero of $`w`$, including the ends.
Call each resulting interval of ranks a piece. A one-rank piece is
free. Every other piece has a sign, that of the walk at its interior
cuts. When no piece is free, a run is a maximal consecutive list
of pieces of the same sign.

## Conclusions

Compare two admissible diagrams with lengths at most $`K`$. All tests
below count terms beginning with $`N(1)`$.

1. If the numbers of free pieces differ, the sequences differ by
   $`j=3K^K`$ at the latest.
2. If neither diagram has free pieces and both have alternating piece
   signs, the sequences have rational generating functions and
   $`2^K+1`$ terms suffice. The proof also gives a smaller test using
   only reachable states.
3. Suppose neither diagram has free pieces and every run has length
   at most two. There is an effective equality test, including when
   many two-piece runs occur. If each diagram has at most one
   two-piece run, its series is algebraic and a uniform cutoff is
   $`3^{2^{3K+1}}`$. This deliberately coarse bound can be replaced by
   one in the dimensions of two finite systems.

These tests compare two arbitrary sequences in the indicated classes,
including distinct lengths and distinct overlaps. They do not require
that one sequence be geometric. The last bound gives decidability
in its range and is far from a small universal cutoff. The case of
three or more pieces in one run and the comparison at the same
positive number of free pieces are not resolved here.

For example, a diagram in which the walk has one positive excursion
can have arbitrarily large stride. With $`k=2d`$ take consecutive
blocks of ranks $`[1,d]`$ and $`[d+1,2d]`$ in increasing order.
For two positive excursions use the same construction on two groups
of tracks in disjoint rank intervals, with both groups increasing.
In the second example all first entries of tracks occur in the
first half of the pattern and all second entries in the second half.

## Cutting the rank list

By the overlap condition, the $`i`$th and $`(i+1)`$st window chains
are glued by identifying rank $`s_a`$ in the first with rank $`p_a`$
in the second for each $`a`$. Every vertex thus appears on an interval
of windows, once per window in that interval. Ordering these glued
chains counts the desired linear extensions by Part I, Theorem 5.3.
There is no $`p_a=s_a`$. Indeed, the two overlap positions of relative
rank $`a`$ in the pattern differ by $`d`$ and have distinct values.

At a zero of $`w`$ a glued pair lies entirely on one side or the other.
Thus each piece carries its own system of chains with identifications.
The remaining constraints say that the last rank of each piece in each
window precedes the first rank of the next piece in that same window.
The singletons belong to neither rank set, since any singleton
belonging to both would give $`p_a=s_a`$. They give independent vertices
when each piece is considered separately.

For any positive piece, in local rank coordinates $`1,\ldots,l`$,
we have $`A(t)\gt B(t)`$ for $`0\lt t\lt l`$ using the restricted
rank sets. In particular $`p_1=1`$ and the last suffix rank is $`l`$.
Every rank in that piece increases from one window to the next in
the glued order. Indeed, for rank $`t`$ choose
$`a=B(t-1)+1`$. Then $`p_a\le t\le s_a`$, with at least one strict
inequality. Go up to $`s_a`$ in the current window and across to
$`p_a`$ in the next, then up to $`t`$. For a negative piece the
order decreases by reversal of window time.

If there are $`f`$ free pieces, then

```math
 (j!)^f\le N(j)\le k^{k j}(j!)^f.
```

For the lower bound concatenate piece extensions in rank order and
permute the occurrences of each free rank. For the upper bound
assign each glued vertex one of its ranks by a fixed rule. There
are at most $`kj`$ vertices, with exact size fixed by the diagram
and $`j`$. Record the rank word of an extension. For each nonfree
rank the vertices assigned to it occur in a forced order by the
previous paragraph. For each free rank there are at most $`j!`$
possible orders. This proves the bound. Since
$`j!\ge(j/e)^j\gt K^{Kj}`$ at $`j=3K^K`$, conclusion 1 follows.

Two adjacent pieces of opposite signs are completely ordered across
the cut. The maximum of the first and the minimum of the second occur
in the same end window, the last for signs $`+,-`$ and the first for
signs $`-,+`$. It follows that, in the absence of free pieces, the
whole count is the **termwise product** of the run counts. We can
reverse the time of an entire negative run without changing its count.
We work henceforth with positive pieces.

## A finite machine for one piece

Fix a positive piece of size $`l`$. For an order ideal in its system
of $`j`$ window chains, let $`t_i`$ be the length of the used initial
segment of chain $`i`$. An ideal is equivalent to a list with

```math
 0\le t_i\le l,\qquad B(t_i)=A(t_{i+1})\quad(1\le i\lt j).
```

Necessity follows by comparing membership on each overlap. Conversely
these equations give identical membership on every glued pair, and each
window gets an initial segment. This suffices since all order relations
are generated by the chains.

The full windows form a prefix, the empty windows a suffix, and the
active lengths strictly decrease. For instance if both windows are
active and $`t_i\le t_{i+1}`$, then
$`B(t_i)\le B(t_{i+1})\lt A(t_{i+1})`$. The two end claims use the
first prefix and last suffix ranks identified above.

Forget the numbers of full and empty windows, retaining a flag for
whether each kind occurs. Keep the decreasing list of active lengths.
This gives at most $`4\cdot2^{l-1}`$ states. Start with no full or
active windows and the empty-window flag on. Accept when only the
full-window flag is on and the active list is empty.

The following transitions count extensions by adding one vertex.

* Choose whether to start an empty window. If so there must be one,
  and we append one zero to the active list for this move.
* Increment by one the entries of a nonempty consecutive sublist.
  A newly appended zero must be incremented. For each successive
  pair in the sublist the two new ranks must be matched suffix and
  prefix ranks of the same index. Mark a completion if the first
  length reaches $`l`$ and retire that window.
* If a window was started, guess whether more empty windows remain.
  Otherwise keep the old empty-window flag. Keep the full-window
  flag once set. Require the resulting list to satisfy the displayed
  overlap equations, inserting a representative length $`l`$ or
  $`0`$ at the corresponding end for each set flag.

At most one window starts and at most one completes at a step,
since the minima and the maxima are each strictly ordered by time.
The changed ranks are glued copies of one vertex. Any further copy
on an adjacent window would violate the overlap equations if omitted.
The completed and untouched window blocks are interchangeable with
their single representatives for the equations, since equal end
lengths satisfy them. Thus these moves add exactly the available
vertices. Conversely an accepting walk with $`j`$ starts expands into
the true lists for $`j`$ windows, by counting retired windows and
subtracting the number started from $`j`$. The guesses on that walk
are forced by the location of its last start. This gives a bijection
including multiplicities of transitions.

Let $`N_0`$ be the matrix of non-start transitions and $`J`$ the
matrix of start transitions, using row sources. Without starts the
sum of the remaining lengths of active windows decreases strictly.
Hence $`N_0`$ is nilpotent. Put $`W=(I-N_0)^{-1}`$. The piece count
is the start-to-accept entry of $`W(JW)^j`$, so is rational in the
ordinary generating function sense.



## The smaller rational cutoff

Keep only states immediately after a start which is **not** the last
one. Their last active length is 1, their empty-window flag is on,
and the other active lengths form a subset of $`2,\ldots,l-1`$.
Including the full-window flag gives at most $`2^{l-1}`$ such states.

For $`j\ge2`$ the first nonfinal start gives the initial row vector
on this set. A transition between such states consists of any number
of non-start moves followed by a nonfinal start. The terminal column
counts any number of non-start moves, the final start, then any
non-start moves leading to acceptance. Thus the count has the form
$`u T^{j-2}v`$. All entries are computable by finite sums.

For alternating signs take tensor products of these triples. For a
diagram of $`c`$ pieces, the dimension is at most $`2^{k-c}`$.
For two diagrams of dimensions $`D_1,D_2`$ the difference is represented
by a block sum of dimension $`D_1+D_2`$. By Cayley–Hamilton, zero for
$`j=2,\ldots,1+D_1+D_2`$ implies zero for all $`j\ge2`$. Since the
first counts are both one, conclusion 2 follows.

## Two consecutive positive pieces

Interleave walks of their two machines, making one move in one machine
at a time. The only missing relations compare the last rank of window
$`i`$ of the first piece to the first rank of window $`i`$ of the
second. Both kinds of events occur in increasing order of $`i`$.
Thus the correct interleavings are exactly those in which the number
of completions of the first walk minus the number of starts of the
second never goes negative and ends at zero. The walks must both
accept. The common number of these events is the window count.

On pairs of states let $`U,L,N`$ be the matrices for up, down and
neutral moves of this counter. The neutral graph is acyclic. A move
of the first machine without a completion increases the sum of its
active lengths, and a move of the second without a start decreases
the sum of its remaining active lengths. Neither quantity is affected
by a move of the other machine.

Let $`E(z)`$ count all nonnegative walks returning to counter zero
by initial and final states, weighting each up move by $`z`$.
Decompose a nonempty walk by its first move and, for an up move,
its matching first return. Then

```math
 E=I+NE+z\,U E L E .
```

A prescribed pair of initial and final states selects the desired
series. The equation determines the entire matrix recursively since
$`I-N`$ is invertible. Its Jacobian with respect to the entries of
$`E`$ at zero is left multiplication by $`I-N`$, when the right
side is subtracted from the left. Thus it specifies a regular analytic
branch at zero.

If there are additional one-piece runs, take their tensor product
using the earlier formula $`W(JW)^j`$ to obtain a scalar factor
$`aM^j b`$. Include the extra state in the walk. Use $`U\otimes M`$
for up moves and tensor the other moves with the identity. Apply
$`a,b`$ at the corresponding ends. This multiplies the coefficient
of degree $`j`$ by exactly the required factor. In the absence of
a two-piece run one can instead use $`E=I+zM E`$ for the tensor
product of all rational factors. In both descriptions the output
is a linear functional of $`E`$, and its constant coefficient is zero.

## Explicit order of contact

For two diagrams with at most one two-piece run each, let $`q_i`$ be
the resulting matrix dimensions, including the extra rational factors.
Each is at most the product of $`2^{l+1}`$ over its pieces, hence at
most $`2^{3K/2}`$ since each piece has length at least two.

Suppose the two outputs differ, their first differing degree being
$`s`$. Near zero their difference is $`z^s`$ times an analytic unit.
For sufficiently small generic $`\epsilon\ne0`$ the equation
*difference equals* $`\epsilon`$ has $`s`$ distinct solutions near
zero. Indeed, take a local analytic $`s`$th root of the unit and use
the resulting local change of variable. Together with the two matrix
equations these give $`s`$ isolated solutions of a square polynomial
system in $`z`$ and the matrix entries. Isolation follows from local
uniqueness of the branches. The matrix equations have total degrees at
most three, and the output equation is linear. By the [Bézout bound for
isolated zeros](https://people.csail.mit.edu/madhu/ST12/scribe/lect20.pdf#page=2),

```math
 s\le 3^{q_1^2+q_2^2}\le 3^{2^{3K+1}} .
```

This argument requires no assumption about components of the
polynomial system away from the two chosen branches.

## More than one two-piece run

We detail effectiveness since a mere finite number of diagrams for
a fixed length would not by itself give a stopping rule.

For any individual run as above, write its polynomial system as
$`P(z,x)=0`$ and its Jacobian determinant in the unknowns as
$`\Delta`$. Over $`\mathbb Q(z)`$ form the quotient by the equations
$`P=0`$ and $`u\Delta=1`$, with one new indeterminate $`u`$.
At every point over the algebraic closure the Jacobian in $`x,u`$
is invertible. Indeed it is block triangular with diagonal blocks
$`P_x`$ and $`\Delta`$. Thus the quotient is zero-dimensional and
finite as a vector space. It has the chosen power-series solution
over the Laurent series field. In particular its output is algebraic.

The elementary computation is to differentiate with
$`x'=-P_x^{-1}P_z`$ and $`u'=-u^2\Delta'`$ in that finite algebra.
The output and its successive derivatives become linearly dependent
over $`\mathbb Q(z)`$. This is effective, for example by reducing in
a Gröbner basis. Alternatively search for a linear differential
relation with polynomial coefficients together with polynomial
multipliers proving membership in the defining ideal after clearing
denominators. Finite dimensionality guarantees termination.
Extract coefficients to obtain a nonzero polynomial recurrence, valid
from an explicit index. Indeed after grouping by the shift, the
contributions from different orders of differentiation have distinct
degrees in the index. At least one shift has a nonzero coefficient.

For each recurrence, move past the finitely many nonnegative integer
zeros of its leading coefficient, and use the recurrence as a rational
matrix update on a vector of successive terms. An order-zero recurrence
gives an eventually zero sequence. Tensor these updates across runs
to get the termwise product. Take a direct sum for the difference
between two diagrams. This is the usual closure of
[differentiably finite series](https://math.mit.edu/~rstan/pubs/pubfiles/45.pdf)
under termwise product, written in a form giving a stopping test.

More explicitly, if $`v_{n+1}=M(n)v_n`$ and the difference is
$`a v_n`$, form the rows

```math
 a,\quad aM(n),\quad aM(n+1)M(n),\quad\ldots .
```

Use a linear dependence over $`\mathbb Q(n)`$ through at most one more
row than the dimension. This gives a scalar recurrence for the
difference. Clear denominators and increase the starting index until
the leading coefficient never vanishes, checking the discarded initial
terms literally. If the order is $`r`$, a further $`r`$ consecutive
zeros suffice. Taking the maximum of these computable bounds over
the finitely many admissible pairs of length at most $`K`$ in this
class gives a cutoff depending on $`K`$ alone.

## Source boundaries and tests

The rank description and the long chains behind the factorial comparison
are consistent with [Schubr's rank and separator work](https://doi.org/10.5281/zenodo.24793270)
and [He’s factorial and exponential growth theorems](https://worldresearchstate.com/research/papers/WRS-P002427/v/1/paper.pdf#page=3).
He uses finite transfers for strongly connected components and entropy
for their interaction. See also [Chan on periodic P-partitions](https://arxiv.org/abs/1803.05594).
The purpose here is an exact finite-window comparison. The active
lengths implement the boundary conditions, and the completion and
start events give a counter for a pair of components. The resulting
cutoffs allow comparisons beyond the [all-one test](https://worldresearchstate.com/research/papers/WRS-P000407/v/1/paper.pdf#page=8)
and [geometric-sequence criterion](https://github.com/palvimaki/permutation-power-classes).

Run `python3 transfer.py` alongside [the literal enumerator](check.py).
The checker runs the machines with one counter per adjacent pair in
a run, also testing longer runs without claiming decidability for
them. All 1,988 admissible diagrams with no free piece through length
nine matched literal counts at one through four windows. Their longest
runs have lengths one, two, three and four in 1,130, 684, 156 and
18 cases respectively. This exercises 310 different elementary
machines. It does not test the large symbolic bounds. The proof is
written and has no independent review or Lean verification.
