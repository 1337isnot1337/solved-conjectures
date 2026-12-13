# A sharp bound for hierarchies of point clusters

We study the [Erdős–Hammer minimum problem](https://www.erdosproblems.com/838).
Use the notation of the [general lower bound](LOWER.md). All logarithms
are binary. The points are in the plane with distinct abscissas and
no collinear triple. Write $`F`$ for the number of nonempty subsets
in convex position, $`C,U`$ for the counts of nonempty caps and cups
(decreasing and increasing slopes, respectively), and
$`S=\log(CU)`$. Singletons and pairs count as chains of either kind.

Call a point $`q\notin Y`$ **good for** $`Y`$ if it lies above every
line through two points of $`Y`$ or below every such line. The condition
is vacuous for a singleton. Different exterior points can take
different sides. Exterior here simply means outside the set.
The abscissa of $`q`$ may lie anywhere.

Consider a rooted tree of sets with root $`P`$ and singleton leaves.
Each nonleaf is partitioned into at least two and at most $`d`$ children.
Require each point of $`P\setminus Y`$ to be good for the node $`Y`$.
It suffices to check this inside the parent of each node, since
goodness passes to subsets. There is no balance condition.

**Theorem 1.** If $`P`$ admits such a tree, $`N=|P|\ge 2`$ and $`L=\log N`$,
then, uniformly for $`d\ge 2`$,

```math
 \log F(P) \ \ge\ \frac{L^2}{2}
       -O\left(L^{3/2}\sqrt{\log(2dL)}\right).
 \tag{1}
```

In particular, for any arity bound $`d=N^{o(1)}`$ the minimum in this
class has log count $`(1/2+o(1))L^2`$. The matching construction already
exists for $`d=2`$, by [Savova, Theorem 6.2 and the binary construction](https://github.com/NikolSavova/erdos-838-convex-subsets/blob/521592279838/paper/main.pdf).
Her theorem gives the sharper error $`O(L^{3/2})`$ for mirror-decomposable
sets. Those have prescribed signs for mixed triples at every split.
The theorem here includes recursive Horton-separated splits down
to singletons, even when the abscissas of the two children interleave.
Indeed each point of the high child is above all secants of the low
child, and conversely with high and low reversed. More generally the
signs can vary from point to point in a sibling, and there is no
prescription on triples from three different children.
One can, for instance, repeatedly replace the points of arbitrary
templates by small thin copies of other sets, with each copy directed
in its own slope interval avoiding the incident template slopes.

Even for binary trees one may alternate the signs at different splits.
For example, at abscissas $`0,1,\ldots,5`$ take heights
$`0,1,0,1,100,101`$. Split after the first four points, then split that
part after two. The root cross slopes exceed all the internal slopes,
while the four-point part has cross slopes below both pair slopes.
Neither one fixed convention nor its reflection works recursively.
Indeed cuts after one, two or three points have mixed triples of both
signs using the same number of points on the left. So does the cut
after five. The forced cut after four and the forced internal cut
after two need opposite conventions.

The second result below gives an obstruction for **unrestricted**
sets approaching the global lower coefficient. It allows exceptions
to the line condition. Neither result assumes the general limit exists.

## Four chains at a prescribed slope

Give each point $`p`$ of a finite set a real mark $`\theta_p`$ different
from the slopes of all edges incident to $`p`$. Measure the lengths of
the following arms in edges, allowing the trivial arm of length zero.
In each case take the maximum possible length.

| Symbol | Chain | Position of the point | Condition at the point |
| --- | --- | --- | --- |
| $`a`$ | cup | ends there | last slope below the mark |
| $`d'`$ | cap | starts there | first slope below the mark |
| $`c`$ | cap | ends there | last slope above the mark |
| $`b`$ | cup | starts there | first slope above the mark |

Write $`h(p)=a+d'+c+b`$. The two cup arms concatenate and lie strictly
above the marked line through $`p`$ except at $`p`$. The two cap arms
likewise lie below it.

**Lemma 2.** For every integer $`H\ge0`$ at most $`(H+1)2^H`$ points
satisfy $`h(p)\le H`$.

**Proof.** Sweep a threshold upwards from minus infinity to the mark of
each point. Record the path of $`(a,d')`$, computed with this moving
threshold. Both coordinates are nondecreasing, initially zero.
At an incident edge just one coordinate can change, since only one of
an incoming cup and an outgoing cap can use this edge at this point.
Expand jumps into unit steps and encode the steps by bits. Make a
second path for $`(c,b)`$ by sweeping downwards from plus infinity.

Consider two points $`i\lt j`$ in abscissa order. If their edge has
slope below both marks, immediately after passing it in the first
sweep we have

```math
 a_j\ge a_i+1,\qquad d'_i\ge d'_j+1.
```

Indeed the edge extends a cup at $`i`$ and prepends to a cap at $`j`$.
The two source coordinates are unchanged at this edge. These two
vertices on the paths are incomparable, so no one monotone path
contains both. In particular neither word is a prefix of the other.
Above both marks the second sweep gives the same conclusion using
$`c_j\ge c_i+1`$ and $`b_i\ge b_j+1`$.

If the edge is above the mark at $`i`$ and below that at $`j`$,
then $`a_j\ge a_i+1`$ at the final marks. In the opposite mixed case
$`d'_i\ge d'_j+1`$. Thus in either mixed case the first paths have
different endpoints.

Group the points under consideration by the length $`a+d'`$ of the
first word. Within a group, concatenate the two words and pad to
length $`H`$ with zeroes. The preceding alternatives show that these
codes are distinct. There are at most $`H+1`$ groups. This proves the
lemma.

## Counting extensions from a family of clusters

A representative selected from a cluster can have four long arms.
We want to replace it by an arbitrary cup and an arbitrary cap in the
cluster. The turn at a neighboring exterior point might fail if we
move the representative. We use two representatives from the same
cluster in two different samples, keeping the other samples fixed.

**Lemma 3.** Let $`X`$ have maximum chain size at most $`M`$, and contain
$`t\ge2`$ disjoint groups of $`s\ge2`$ points each. For each group, at
most $`B`$ points of the other groups fail to be good for it. Choose
integers $`u,k`$ such that

```math
 1\le u\le t,\qquad
 \frac{(u-1)B}{(t-1)s}\le\frac14,\qquad
 k\ge 1,\qquad k\,2^{k-1}\le u/4.
 \tag{2}
```

Then some group has a subset $`Z`$ such that

```math
 |Z|\ge\frac{s}{4(k+1)^4},\qquad
 S(X)\ge S(Z)+k\log\frac{s}{2M}-\log 3 .
 \tag{3}
```

**Sampling.** Select a uniform subfamily of $`u`$ groups and from each
a uniform independent representative. Delete any group with a
representative of another selected group bad for it. Conditional on
a given group being selected, the expected number of such offending
representatives is at most $`(u-1)B/((t-1)s)`$. Fix a subfamily for which
the expected number of deletions is at most $`u/4`$.

For each possible representative $`p`$ mark it by the slope from $`p`$
to a fixed other member of its own group. General position makes this
a valid mark in the sample. A representative qualifies if its group
survives and it has $`h(p)\ge k`$ in the surviving sample. By Lemma 2,
at most $`k\,2^{k-1}`$ survivors can fail this last condition. Thus some
fixed group $`Y`$ has probability at least $`1/2`$ of qualifying. Reveal
the representatives outside $`Y`$. With probability at least $`1/3`$,
at least $`s/4`$ choices of $`p\in Y`$ qualify, since the mean fraction
is at least $`1/2`$ and the fraction is at most one.

**Substitution.** For each qualifying choice on this event, shorten
its four arms to total length exactly $`k`$ by cutting at the far
ends. Choose $`Z`$ among these points having the same four lengths,
of size at least $`s/(4(k+1)^4)`$. Use the two left arms at the
leftmost point $`p_-`$ of $`Z`$ and the two right arms at its rightmost
point $`p_+`$. The two surviving samples can differ. All exterior arm
vertices come from the fixed exterior representatives, and every one
is good for $`Y`$. By construction every left exterior vertex is to
the left of $`p_-`$ and every right one is to the right of $`p_+`$.
This brackets $`Z`$ even for interleaved groups. The exterior cup vertices
are above their marked line, hence above **every** secant line of
$`Y`$. The exterior cap vertices are below every such line. This gives
$`k`$ distinct exterior vertices.

Insert any cup on $`Z`$ between the two exterior cup arms, in place
of the marked points. To see that the turns are correct, write
$`\sigma`$ for slope. If $`v`$ is the nearest exterior cup vertex on the
left, then for $`z\lt z'`$ in $`Z`$,

```math
 \sigma(v,z)\lt\sigma(v,z')\lt\sigma(z,z').
```

Thus replacing $`p_-`$ by a point farther right preserves any turn at
$`v`$ and gives the required turn into the first internal edge. On
the right, with nearest exterior cup vertex $`w`$,

```math
 \sigma(z,z')\lt\sigma(z,w)\lt\sigma(z',w).
```

Replacing $`p_+`$ by a point farther left preserves the turn at $`w`$.
If the inner cup consists of just $`z`$ and both arms are present,
the line from $`z`$ to any other member of $`Y`$ has slope strictly
between $`\sigma(v,z)`$ and $`\sigma(z,w)`$. The other member exists
even when $`|Z|=1`$. Reversing all vertical inequalities works
independently for any cap on $`Z`$.

**Counting.** Fix all choices by deterministic tie breaking. Restricting
the two output chains to $`Y`$ recovers the two internal chains. Thus for
each successful exterior sample there are $`2^{S(Z)}`$ distinct outputs.
For a fixed pair of chains on $`X`$ to occur, at least $`k`$ of its at
most $`2M`$ vertices must be sampled exterior representatives. Any
specified $`k`$ distinct vertices have probability at most $`s^{-k}`$
of this, by independence across groups and impossibility of drawing
two representatives from one group. A union bound gives probability
at most $`(2M/s)^k`$. This bound is unconditional, before testing success.

Take a $`Z`$ minimizing $`S(Z)`$ among the successful outcomes.
The expected number of outputs, counted as zero on failure, satisfies

```math
 \frac13\,2^{S(Z)}\le 2^{S(X)}(2M/s)^k.
```

This proves (3).

## A restriction on possible extremizers

Let $`f(N)`$ be the unrestricted minimum of $`F`$ over $`N`$ points and let

```math
 c_*=\liminf_{N\to\infty}\frac{\log f(N)}{(\log N)^2}
     =\liminf_{N\to\infty}\frac{\min_{|X|=N}S(X)}{(\log N)^2}.
```

The equality follows from [Theorem 1 of the general bound](LOWER.md).
We will also use a step in its proof. For an arbitrary $`P`$ of size
$`N`$ with $`H=\log F(P)=O(L^2)`$, equation (5) there and its iteration
before restoring the size give a subset $`X\subseteq P`$ with

```math
 \log|X|\ge L-O(\sqrt{L\log L}),\qquad
 S(X)\le H+O(L^{3/2}\sqrt{\log L}).
 \tag{4}
```

The proof of that step uses only $`H=O(L^2)`$ and the bounds on the
counts in subsets of $`P`$. It does not require extremality.

**Theorem 4.** Consider any sequence with $`N=|P|\to\infty`$ and
$`\log F(P)=(c_*+o(1))L^2`$. Suppose each member has disjoint groups
as in Lemma 3, with

```math
 t=N^{\alpha+o(1)},\qquad s=N^{\beta+o(1)},\qquad
 B\le N^{\gamma+o(1)},\qquad 0\lt\beta\lt1.
```

Then

```math
 c_*(1-\beta^2)\ge
 \beta\max\big(0,\alpha-\max(0,\gamma-\beta)\big).
 \tag{5}
```

The same holds assuming $`S(P)=(c_*+o(1))L^2`$, since
$`\log f(N)\le\log F(P)\le S(P)`$.

For example, if $`\alpha=1-\beta`$ and each group has at most
$`s\,N^{o(1)}`$ bad outside points from the other groups, then
$`c_*\ge\beta/(1+\beta)`$.

More precisely, suppose $`c_*\lt1/2`$ and fix
$`c_*/(1-c_*)\lt\beta\lt1`$. Put

```math
 \eta=(1-\beta)\left(1-c_*(1+\beta)/\beta\right)\gt0.
```

In **any** family of disjoint groups of size $`N^{\beta+o(1)}`$,
for each fixed $`0\lt\epsilon\le\eta`$ at most
$`N^{1-\beta-\epsilon+o(1)}`$ groups have at most
$`N^{\beta+\eta-\epsilon}`$ bad points from the other groups.
Indeed restrict to just those groups. The bad-point bounds persist.
Apply (5) on any subsequence where the exponent of their number
converges. Thus in a partition into equal groups, all but a
power-saving fraction must have many bad exterior points.

**Proof.** Set $`\delta=\alpha-\max(0,\gamma-\beta)`$ and assume
$`\delta\gt0`$. Apply (4) **to the union of the groups**, whose size
is $`N^{\alpha+\beta+o(1)}`$. Its log count is bounded by that of
$`P`$, which is also big-O of the square of the logarithm of the
union size. Thus there is a subset $`X`$ of the union satisfying

```math
 |X|=N^{\alpha+\beta+o(1)},\qquad
 S(X)\le(c_*+o(1))L^2.
```

This choice ensures that even groups covering a polynomially small
fraction of $`P`$ can be used. Intersect each group with $`X`$.
Discard intersections of size below $`|X|/(2t)`$, losing at most
half of $`X`$. At least $`|X|/(2s)`$ groups remain. Trim these to size
$`s'=\lfloor |X|/(2t)\rfloor`$. We have $`t'=N^{\alpha+o(1)}`$ groups
of size $`s'=N^{\beta+o(1)}`$, with the same bound $`B`$ on exceptions.

Every chain in $`X`$ provides all its nonempty subsets as chains of the
same kind, so the maximum chain size is $`O(L^2)`$. Choose

```math
 u=1+\left\lfloor\frac{t'-1}{4(1+B/s')}\right\rfloor,
 \qquad k=\lfloor\log u-\log(1+\log u)-3\rfloor.
```

Then (2) holds for these trimmed groups for large $`N`$, and
$`k\ge(\delta-o(1))L`$. The subset in (3) has log size
$`(\beta+o(1))L`$. Consequently
$`S(Z)\ge(c_*-o(1))\beta^2 L^2`$. Substituting in (3) proves (5).

## Proof of Theorem 1

We may assume $`H=\log F(P)\le L^2`$. All subsets have maximum chain
size at most $`M=1+L^2`$, by counting subsets of a chain. The tree
condition is hereditary. Intersect with the subset, discard empty
nodes and contract unary vertices. Goodness is preserved.

Every restricted tree has height at most $`2M^2`$. Follow any path
from the root to a leaf. At each step take a point of the parent
outside the chosen child. It is above all secants of that child or
below them. Choose either sign in a tie. All later points lie in that
child. A subsequence of the positive points with monotone abscissas,
increasing **or decreasing**, is a cup in abscissa order. Indeed the
earliest point of any three is extreme in abscissa and above the
line through the other two. Similarly a monotone subsequence of the
negative points is a cap. Thus for either sign there are at most
$`M^2`$ points, by labeling each with the lengths of the longest
increasing and decreasing subsequences ending there. Earlier and
later points of that sign differ in at least one label.

Write $`A=\log(2dL)`$ and $`r=\lceil\sqrt{LA}\rceil`$. We can take
$`L`$ sufficiently large and $`A/L`$ sufficiently small, since otherwise
(1) follows by increasing the absolute implied constant. Fix
$`t=u=2^r`$. For an arbitrary nonempty $`W\subseteq P`$, write
$`n=|W|`$ and $`\ell=\log n`$. Assume for the moment that
$`\ell\ge r+K A`$ for a sufficiently large absolute $`K`$.

Stop on each branch of its restricted tree at the first node of size
at most $`n/(2t)`$. At any depth fewer than $`2t`$ nodes are larger
than this. By the height bound and the arity bound, the stopped
partition has at most

```math
 R=1+2dt(2M^2+1)
```

parts. Discard parts smaller than $`n/(2R)`$, losing at most half the
points. At least $`t`$ parts remain, since each has size at most
$`n/(2t)`$. Keep $`t`$ and trim each to $`s=\lfloor n/(2R)\rfloor`$,
where $`\log s\ge\ell-r-O(A)`$. They satisfy Lemma 3 with $`B=0`$.

Use the choice of $`k`$ from the proof of Theorem 4 with $`u=2^r`$,
so $`k=r-O(\log L)`$. Since $`\log M=O(\log L)`$, (3) shows that
there is an absolute $`K`$ large enough such that, putting $`D=r+KA`$,
whenever $`\ell\ge D`$ we obtain $`Z\subseteq W`$ with

```math
 \log |Z|\ge\ell-D,\qquad
 S(W)\ge S(Z)+(r-KA)(\ell-D)-2 .
 \tag{6}
```

Here $`K`$ also ensures $`s\ge2`$, and we take $`A/L`$ small enough
that $`r-KA\gt0`$.

Start from $`X`$ given by (4) and set $`\ell_0=\log|X|`$.
For $`J=\lfloor\ell_0/D\rfloor`$ steps, each input has sufficient
size for (6), with log size at least $`\ell_0-(j-1)D`$ at step $`j`$.
Since $`S`$ is nonnegative, summation gives

```math
 \begin{aligned}
 S(X)&\ge(r-KA)\sum_{j=1}^J(\ell_0-jD)-2J
 \\ &\ge \frac{r-KA}{r+KA}\,\frac{\ell_0^2}{2}-O(rL+J)
 \\ &\ge \frac{L^2}{2}-O\left(L^2A/r+rL+L^{3/2}\sqrt{\log L}\right).
 \end{aligned}
```

The middle estimate uses the area under a decreasing linear function,
with error at most $`\ell_0`$ before multiplication. Now (4) and the
choice of $`r`$ give (1).
