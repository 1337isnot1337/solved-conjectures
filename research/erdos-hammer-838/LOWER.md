# Counting chains improves the lower bound in the Erdős–Hammer problem

**Source update, 29 December 2026.** [Savova](https://github.com/NikolSavova/erdos-838-convex-subsets) had already given the upper coefficient one half. This file concerns the lower bound. A [26 December research draft](https://github.com/1337isnot1337/solved-conjectures/blob/3aefdf4a449bcfc4e3413ad013384acaa1ed2841/research/erdos-guy-polygon-density/README.md) relates the minimum limiting density at fixed subset size to the total-count constant of Howe, Huffman, Kohlmeyer and Kruer. [Catalogue entry and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hammer-838/README.md).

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

**Theorem 1.** With $`L=\log N`$, as $`N\to\infty`$,

```math
0\le m(N)-\log f(N)
  =O\big(L^{3/2}\sqrt{\log L}\big).
\tag{1}
```

**Lower bound.** The second part proves a two-resolution estimate for
$`S`$. Combining it with (1) yields

```math
 \liminf_{N\to\infty}\frac{\log f(N)}{(\log N)^2}
 \ge \frac{1056250}{4215849}>0.25054 .
```

By (1), the limit in [Erdős problem 838](https://www.erdosproblems.com/838)
exists if and only if $`m(N)/L^2`$ converges, and the values would agree.
In particular a universal bound $`S(P)\ge (1/2-o(1))L^2`$ would suffice
for the conjectural coefficient $`1/2`$, in view of
[Savova's upper bound](https://github.com/NikolSavova/erdos-838-convex-subsets/blob/main/paper/main.pdf).
Convergence and the exact coefficient remain open.

The comparison is between **minima**. The upper and lower chains of a
convex set determine it, so $`F(P)\le C(P)U(P)`$ pointwise. In the reverse
direction the proof passes to a subset and then restores its size. This
avoids assuming that many independently chosen chains have compatible
endpoints.

The proof of (1) adapts the path selection and hull joining of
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

## Improving the lower coefficient by using two resolutions

Here and below put $`c_0=1056250/4215849>0.25054`$.

**Theorem 2.** For every $`N`$-point set $`X`$ as above,

```math
 S(X)\ge c_0 L^2-O(L\log L).
 \tag{6}
```

In particular (1) gives

```math
 \log f(N)\ge c_0 L^2-O\big(L^{3/2}\sqrt{\log L}\big).
```

We prove this by counting descriptions of the endpoint paths. At a
single resolution $`d`$ we could give each point a binary word of
length about $`S(X)/d`$, with at most $`2^{d+O(\log L)}`$ points per
word. This only gives the coefficient $`1/4`$. We will use a fine
resolution $`r`$ and a coarse resolution $`2r`$. The coarse descriptions
overlap. Fine words that have few coarse descriptions will be scarce
enough to improve the coefficient.

### A bound for a group of close paths

Set $`S=S(X)`$. We can assume $`S\le L^2`$ throughout this part.
Use the endpoint counts on the whole of $`X`$, without the exceptional
pair coloring. Reflect the second coordinate of the paths in the
proof of (1), using vertices

```math
 \big(\lfloor\log A_p(\theta)\rfloor,\,
       b-\lfloor\log B_p(\theta)\rfloor\big),
 \qquad b=\lceil\log U(X)\rceil .
```

They now go right and up from the origin to $`(a,b)`$, with
$`a=\lceil\log C(X)\rceil`$. Parameterize each path by the sum $`t`$
of its coordinates. Its first coordinate $`u_p(t)`$ is nondecreasing
and 1-Lipschitz on $`[0,a+b]`$.

Suppose a group of points satisfies
$`|u_p(t)-u_q(t)|\le d`$ for all its pairs and all $`t`$. Fix $`p<q`$
in this group. At their joining slope $`\theta`$ let $`i,j`$ be
the increases from $`p`$ to $`q`$ in the two floored logarithms
(before reflection). Both are nonnegative. If the vertex on the
path of $`p`$ occurs at time $`t_p`$, the one for $`q`$ occurs at
$`t_p+i-j`$. Thus

```math
 u_q(t_p)-u_p(t_p)\ge i-\max(0,i-j)=\min(i,j).
```

So at least one of the two count ratios in (3) is at most $`2^{d+1}`$,
even if the other is large. At each $`q`$, the sweep identities give

```math
 \sum_{p\lt q}\frac{A_p(\sigma(p,q))}{A_q(\sigma(p,q))}
 \le\ln C(X),\qquad
 \sum_{p\lt q}\frac{B_p(\sigma(p,q))}{B_q(\sigma(p,q))}
 \le\ln U(X).
```

Indeed a change from $`v`$ to $`v+w`$ contributes
$`w/(v+w)\le\ln(v+w)-\ln v`$. Apply these estimates at the last
point of the group. Every earlier point in it contributes at least
$`2^{-d-1}`$ in one of the two sums. The group therefore has size at most

```math
 1+ 2^{d+1}S\ln 2 \le 2^{d+O(\log L)}.
 \tag{7}
```

### The fine word

Take a real $`r`$ proportional to $`L`$, to be fixed below. Extend
$`u_p`$ constantly to $`Mr`$, where $`M=\lceil(a+b)/r\rceil`$.
The successive increments of $`\lfloor u_p(jr)/r\rfloor`$ for
$`j=0,\ldots,M`$ form a binary word $`w=w(p)`$ of length $`M`$.
Let $`P_j(w)`$ denote the sum of the first $`j`$ bits, starting at
$`P_0(w)=0`$.

Use the polygonal line through $`(jr,rP_j(w))`$ in the time versus
first-coordinate plane. The path function $`u_p`$ is between zero and
$`r`$ above this line at the sample times. Its excess is monotone
on each sampling interval since the line has slope zero or one.
Thus (7) bounds each fine-word multiplicity by $`2^{r+O(\log L)}`$.
Here $`M=S/r+O(1)`$.

### A coarse description

For a binary block $`z`$ of length eight and an initial state
$`s\in\{0,1\}`$, a binary centre $`h`$ of length eight **covers**
$`(z,s)`$ if

```math
 s+P_j(z)-P_j(h)\in\{0,1\}
 \quad (0\le j\le 8).
 \tag{8}
```

Use a distribution $`\mu`$ on centres of even weight (an even number
of ones), given below. Define

```math
 Q_s(z)=\Pr_{h\sim\mu}\big(h\text{ covers }(z,s)\big),
 \qquad D(z)=16^2 Q_0(z)Q_1(z).
```

All $`D(z)`$ will be positive. For a word of length $`M`$ put

```math
 W(w)=\prod_{i=1}^{M-7}D(w_i\cdots w_{i+7})^{1/16}.
 \tag{9}
```

We claim that

```math
 \sum_{p\in X} W(w(p))\le 2^{M/2+2r+O(\log L)}.
 \tag{10}
```

Assume $`M\ge 15`$, as holds for sufficiently large $`L`$ by
$`N\le 2^{M+r+O(\log L)}`$ from the fine words and our choice
of $`r`$ below. Choose one of the eight starting offsets
$`j=0,\ldots,7`$ uniformly. After $`j`$ initial bits use consecutive
disjoint full blocks of length eight, leaving fewer than eight final
bits. Guess the initial and final bits by independent fair coins.
Select an initial state uniformly in $`\{0,1\}`$ and an independent
centre with law $`\mu`$ for each full block.

A word is accepted if all guesses are correct and (8) holds on
every block, with the final state of one block the initial state of
the next. For each fixed description the accepted points form a
group of the kind in (7) with $`d=2r`$. Indeed concatenate the guessed
bits and the centres in order to make a binary word $`v`$. Starting
at the chosen state $`s`$, we have
$`s+P_i(w)-P_i(v)\in\{0,1\}`$ for every $`i`$, even on the guessed
portions. Thus $`u_p`$ is between zero and $`2r`$ above the line
through $`(ir,r(P_i(v)-s))`$, by the same monotonicity on each
sampling interval.

For a fixed word, offset and initial state, the state required at
every block boundary is determined in advance. It is the initial
state plus the number of ones in the preceding full blocks, reduced
modulo two. This uses the even weight of every centre and the two
possible states. The success probability conditional on the offset
and initial state is therefore the product of the applicable
$`Q_s(z)`$ over the blocks, times $`2^{-e}`$ for $`e`$ guessed bits.
Each block sees both starting states as the initial state ranges over
its two values. The geometric mean over those values is

```math
 2^{-e}\prod_{z}\sqrt{Q_0(z)Q_1(z)}
 =2^{-M/2-e/2}\prod_z D(z)^{1/2},
```

with products over the full blocks at this offset. Taking a further
geometric mean over the eight offsets uses each contiguous block of
length eight exactly once and $`e\le14`$. The arithmetic mean success
probability is at least $`2^{-M/2-7}W(w)`$. Summing over the points
and using the bound for every fixed description proves (10).

### A finite covering certificate

Here are the complete data for $`\mu`$. Each row represents all
distinct words obtained from the given word by reversal, exchanging
zeros and ones, or both. The mass is **per word**, in millionths.
Give unlisted words zero mass.

```text
00000000 61797     00000011 51804     00000101  4998
00000110  9046     00001010  6503     00001100 37976
00001111 49493     00010001   164     00010100  6178
00010111  8001     00011000 13953     00011101  1840
00011110  3694     00100001  1024     00101011  9543
00110011 37643     00110101  2552     00111001  3848
00111010  5507     00111100 43870     01010101  4323
01111110  1109
```

On functions on the 128 seven-bit words define the nonnegative matrix
$`T`$ by

```math
 (Tg)(x_1\cdots x_7)=
 \sum_{a=0}^1 D(x_1\cdots x_7a)^{-4}g(x_2\cdots x_7a).
 \tag{11}
```

The following finite inequalities are checked in
[`check_cover`](check_lower.py) with integers and rational arithmetic.
The 70 distinct centres have total mass one, all 256 values $`D`$
are positive, and a strictly positive vector $`v`$ satisfies

```math
 Tv\le (1603/1000)v,\qquad (1603/1000)^{1000}\le 2^{681}.
 \tag{12}
```

For an independent way to reproduce the certificate, start with
$`v`$ identically one. Repeat the following 80 times, updating all
entries simultaneously with $`x_0=0000000`$ fixed.

```math
 u=Tv,\qquad v(x)\gets 1+\left\lfloor10^8 u(x)/u(x_0)\right\rfloor .
```

Substitute the resulting integer vector into (12) directly. The
iteration just specifies the vector. No assertion about convergence
or floating-point error is needed.

Since $`W(w)^{-64}`$ is the product of the weights in (11) along the
successive windows of $`w`$, summing over all words of length $`M`$ gives

```math
 \sum_w W(w)^{-64}
 =\sum_{x\in\{0,1\}^7}(T^{M-7}\mathbf 1)(x)
 \le 2^{(681/1000)M+O(1)}.
```

Indeed $`\mathbf 1\le v`$ and (12) iterates. The fine multiplicity
bound now gives

```math
 \sum_{p\in X} W(w(p))^{-64}
 \le 2^{r+(681/1000)M+O(\log L)} .
 \tag{13}
```

### Combining the two bounds

Write $`\lambda=1/64`$. Hölder's inequality applied to
$`W^{64/65}W^{-64/65}=1`$ gives

```math
 N^{1+\lambda}\le
 \left(\sum_p W(w(p))\right)
 \left(\sum_p W(w(p))^{-64}\right)^\lambda.
```

By (10) and (13),

```math
 (1+\lambda)L
 \le (2+\lambda)r+
 \left(\tfrac12+\lambda\cdot\tfrac{681}{1000}\right) S/r+O(\log L).
```

Take $`r=(1+\lambda)L/(2(2+\lambda))`$. This proves (6), since

```math
 \frac{(1+\lambda)^2}
 {4(2+\lambda)(1/2+\lambda\cdot 681/1000)}
 =\frac{1056250}{4215849}.
```

The geometric comparison in (1) transfers this gain in the cup–cap
product to the number of convex subsets.

[Source notes, checks and scope](LOWER-REVIEW.md)
