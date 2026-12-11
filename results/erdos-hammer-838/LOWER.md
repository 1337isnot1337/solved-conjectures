# A reduction of the Erdős–Hammer problem to counting chains

Let $`F(P)`$ be the number of nonempty subsets in convex position of a
finite planar set $`P`$ in general position. Assume distinct abscissas,
as one may after rotation. Write $`C(P)`$ and $`U(P)`$ for the numbers of
nonempty caps and cups. In increasing order of abscissa the edge slopes
of a cap strictly decrease and those of a cup strictly increase.
Singletons and pairs count in both families. With all logarithms to base
two, put

```math
S(P)=\log C(P)+\log U(P),\qquad
f(N)=\min_{|P|=N} F(P),\qquad m(N)=\min_{|P|=N} S(P).
```

**Theorem.** With $`L=\log N`$, as $`N\to\infty`$,

```math
0\le m(N)-\log f(N)
  =O\big(L^{3/2}\sqrt{\log L}\big).
\tag{1}
```

Thus the limit in [Erdős problem 838](https://www.erdosproblems.com/838)
exists if and only if $`m(N)/L^2`$ converges, and the values would agree.
In particular a universal bound $`S(P)\ge (1/2-o(1))L^2`$ would suffice
for the conjectural coefficient $`1/2`$, in view of
[Savova's upper bound](https://github.com/NikolSavova/erdos-838-convex-subsets/blob/main/paper/main.pdf).
The theorem leaves convergence and the coefficient open.

The comparison is between **minima**. The upper and lower chains of a
convex set determine it, so $`F(P)\le C(P)U(P)`$ pointwise. In the reverse
direction the proof passes to a subset and then restores its size. This
avoids assuming that many independently chosen chains have compatible
endpoints.

The method adapts the path selection and hull joining of
[Hu, Shao and Shen, Section 2, Lemma 2](https://arxiv.org/abs/2611.29344)
to counts. Their ranks measure maximum lengths. Here a logarithmic rank
may fail to increase by one at an edge. We remove those exceptional pairs
by a coloring, and count all the ways a hull join can lose vertices.

## Endpoint counts and a common code

Fix an extremizer $`P`$ for $`f(N)`$, put $`H=\log F(P)`$, and work
inside a nonempty $`X\subseteq P`$. We use only $`H=O(L^2)`$,
which also follows from the elementary construction at the end. Since
every cap or cup is in convex position, $`S(X)\le 2H`$.

For $`p\in X`$ let $`A_p(\theta)`$ count caps in $`X`$ ending at $`p`$
whose last slope is at least $`\theta`$. Let $`B_p(\theta)`$ count
cups ending there whose last slope is at most $`\theta`$. Include the
singleton unconditionally. For $`p<q`$ (in abscissa order) write
$`\theta=\sigma(p,q)`$ for the slope of the joining segment.

As the threshold decreases through $`\theta`$, the contribution to
$`A_q`$ with last edge $`pq`$ is exactly $`A_p(\theta)`$.
Equality of an incoming slope at $`p`$ with $`\theta`$ is impossible.
Similarly $`B_q`$ gains $`B_p(\theta)`$ as the threshold increases
through $`\theta`$. At $`q`$ the counts at equality include these
contributions. In particular,

```math
 A_q(\theta)<2 A_p(\theta)
 \quad\Longrightarrow\quad
 A_q(\theta)>2\big(A_q(\theta)-A_p(\theta)\big).
```

This more than doubles the pre-update count. Hence at each $`q`$ the
inequality on the left occurs for at most $`\log C(X)`$ earlier points.
The analogous cup inequality occurs for at most $`\log U(X)`$. Joining
exceptional pairs of either kind and greedily coloring in abscissa order
uses at most $`1+\lfloor S(X)\rfloor`$ colors. In any one color, **both**
coordinates

```math
 x_p(\theta)=\lfloor\log A_p(\theta)\rfloor,\qquad
 y_p(\theta)=\lfloor\log B_p(\theta)\rfloor
```

strictly increase from $`p`$ to $`q`$ at their joining slope.

As $`\theta`$ decreases the first coordinate is nondecreasing and the
second nonincreasing. Thus all pairs of coordinates of a point occur
on a single unit-step lattice path going right and down from
$`(0,\lceil\log U(X)\rceil)`$ to $`(\lceil\log C(X)\rceil,0)`$.
This includes the values at equality, since a cap update precedes the
loss of the corresponding cups. Fill gaps and extend at the ends
arbitrarily.

Fix an integer $`d\ge1`$. On each vertical or horizontal grid line with
coordinate a multiple of $`d`$ met by a path, record its first vertex
on that line. This uses $`O((1+L^2/d)\log L)`$ bits, since the other
coordinate is at most $`\lceil H\rceil`$. In a largest color, take
a largest class $`T`$ with a common record. Then

```math
 \log(|X|/|T|)=O((1+L^2/d)\log L).
\tag{2}
```

For $`p<q`$ in $`T`$ the increase of each coordinate at the joining
slope is at most $`d`$. Indeed, if a vertical grid line were strictly
between the first coordinates, the common recorded vertex on that line
would force $`y_p(\theta)\ge y_q(\theta)`$. The horizontal argument
interchanges the two coordinates. Removing the floors gives

```math
 \frac{A_q(\theta)}{A_p(\theta)}\le 2^{d+1},\qquad
 \frac{B_q(\theta)}{B_p(\theta)}\le 2^{d+1}.
\tag{3}
```

## Counting the preimages of a hull

Assume $`|T|\ge2`$. Split it into a left and a right half of sizes
differing by at most one. On the left let $`M_-`$ count ordered pairs
of a cap and a cup lying in the half with a common **starting** point.
On the right let $`M_+`$ count such pairs with a common **ending**
point. A pair here need not have a common second endpoint.

In either half write $`a(p),b(p)`$ for the two numbers of chains in
that half with prescribed endpoint $`p`$ of the required kind. Group
points by the two floored logarithms of these numbers. There are at most
$`(1+\lfloor H\rfloor)^2`$ groups. Let $`Y`$ be a largest group, with
bin indices $`i,j`$. Then the pair count $`M`$ on this side satisfies

```math
 M=\sum_p a(p)b(p)\ge |Y|2^{i+j},
 \qquad
 C(Y)U(Y)\le |Y|^2 2^{i+j+2}.
```

The second bound follows by summing over the endpoints in $`Y`$
and allowing all the other vertices in that half. Thus
$`\log M\ge S(Y)-L-2`$. Denote the two choices by $`Y_-,Y_+`$.

Take any of the $`M_- M_+`$ inputs. Replace the two caps by the upper
hull of their union, and the two cups by the lower hull of theirs.
The resulting chains have common leftmost and rightmost points. Every
interior vertex of the cap lies strictly above their chord and every
interior vertex of the cup strictly below it. Consequently their union
is in convex position and determines the two chains uniquely. This also
holds when one or both chains consist of the endpoint pair.

Fix an output. Its upper chain has a unique edge $`ef`$ crossing the cut,
with $`e<f`$, of slope $`\theta`$. The line through this edge supports
both input caps from above. The joined cap retains precisely the left
cap up to $`e`$ and the right cap from $`f`$ onward, together with $`ef`$.
Indeed an edge entering $`e`$ has slope greater than $`\theta`$ and one
leaving $`f`$ has slope less, when present. Thus this concatenation is
a cap, and all omitted points are below the crossing edge.

* Any discarded left tail, including its base $`e`$, has first slope
  less than $`\theta`$ if it is nontrivial. Prepend **any** of the
  $`A_e(\theta)`$ caps in $`X`$ ending there. The result is a cap in
  $`X`$, and cutting at $`e`$ recovers both choices. Thus the number of
  possible tails, including the trivial one, is at most $`C(X)/A_e(\theta)`$.
* The omitted right prefix, including $`f`$, has last slope greater
  than $`\theta`$ if nontrivial. This gives at most $`A_f(\theta)`$
  possible prefixes.

Hence there are at most $`C(X) A_f(\theta)/A_e(\theta)`$ cap inputs
to this output chain. Both endpoints are in $`T`$ and the ratio is
bounded by (3). Applying the reflected argument to cups, with their
own crossing edge, gives

```math
 M_-M_+ \le F(P)\,2^{2d+2} C(X)U(X).
\tag{4}
```

The choices for the two chains can be bounded separately since the
endpoint restrictions can only reduce the number of inputs.

Taking the smaller of $`S(Y_-)`$ and $`S(Y_+)`$, we have proved that
some nonempty $`X'\subseteq X`$ satisfies

```math
 \begin{aligned}
 S(X') &\le \tfrac12(H+S(X))+d+L+3,
 \\ \log (|X|/|X'|)&=O((1+L^2/d)\log L).
 \end{aligned}
\tag{5}
```

For the size estimate use (2), the half-size loss of a factor at most
three and the number of endpoint groups in that half.

## Iteration and restoration of size

Start with $`X_0=P`$. Put $`D=L^{3/2}\sqrt{\log L}`$ and
$`t=\lceil\log L\rceil`$. At step $`i=1,\ldots,t`$ apply (5) with
$`d_i=\lceil D 2^{(t-i)/2}\rceil`$. The total log-size cost is

```math
 O\left(t\log L+\frac{L^2\log L}{D}\sum_{j\ge0}2^{-j/2}\right)
 =O(D/L)=o(L).
```

The same estimate bounds the accumulated loss through the selection
of $`T`$ at any step, so $`|T|\ge2`$ throughout for large $`N`$.
Iterating the first inequality gives

```math
 S(X_t)-H
 \le 2^{-t}H+\sum_{i=1}^t 2^{-(t-i)}(d_i+L+3)=O(D).
```

Write $`n=|X_t|`$ and $`r=\lceil N/n\rceil`$. We restore the original
size at cost $`O(L\log(2r))=O(D)`$ in the log product.

For clarity, an $`r`$-point template with both chain sizes at most
$`h=1+\lceil\log r\rceil`$ is enough. Starting with one point, repeatedly
place two separated copies side by side, the right one high enough
that every cross slope exceeds all internal slopes. A cup meeting
both copies can use only one point in the right copy and a cap only
one in the left. This raises the maximum size by at most one at each
doubling, and deleting surplus points gives the template. With $`r=N`$
this already proves $`H=O(L^2)`$ by counting chains.

At each of the $`r`$ centers put a small copy of $`X_t`$ sheared so all
internal slopes exceed all cross slopes. Choose the common shear first,
above the required finite threshold for the center slopes, then make
the copies so small that the clusters are separated in abscissa,
all mixed triples from distinct clusters retain the orientations of
their centers, and the strict slope inequalities hold. This ensures
general position also for triples using exactly two clusters.
The shear preserves the order of internal slopes.

A cap can use multiple points only in its first occupied cluster, and
a cup only in its last. Picking one representative per cluster gives
a chain on the centers, so at most $`h`$ clusters are occupied. This
is the chain part of the [steep substitution count](COUNT-PROFILE.md)
with no reflection needed here. The cap count of the new set is at most

```math
 C(X_t)\sum_{j=1}^{h}\binom{r}{j} n^{j-1},
```

and the analogous bound holds with $`U(X_t)`$. The sum has logarithm
$`O(L\log(2r))`$ since $`rn\le 2N`$. Delete surplus points to obtain
$`m(N)\le H+O(D)`$, as required.

[Source notes, checks and scope](LOWER-REVIEW.md)
