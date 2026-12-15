# Which profiles can occur from a prescribed starting vertex?

[Question and scope](README.md) · [Necessity and covers](radial-profiles.md) ·
[Issue #2446](https://github.com/1337isnot1337/solved-conjectures/issues/2446)

**Theorem.** Fix an integer $`d\ge3`$. Consider finite connected simple
$`d`$-regular graphs of diverging order $`N`$ with a uniform positive
spectral gap for $`I-P`$. On each graph choose a vertex $`x`$ and
write $`d_x(t)`$ for the total variation distance of the rate-one simple
walk from uniform. Set $`q=d-1`$, $`v=(d-2)/d`$. For centers
$`T\to\infty`$, the possible pointwise limit functions of
```math
 z\longmapsto d_x(T+z\sqrt T/v)
```
are exactly
```math
 z\longmapsto \mathbb E\Phi(Y-z),
 \tag{1}
```
where $`\Phi`$ is the standard normal distribution function and $`Y`$
has any law on $`[-\infty,+\infty]`$. Its law is unique.
All of these curves can occur with $`T\sim(\log_q N)/v`$.

If one requires the **exact** centers $`T=(\log_q N)/v`$, the
classification is the same except that $`Y`$ must be nonnegative
(including possible mass at positive infinity).

The [radial profile theorem](radial-profiles.md) proves necessity
and uniqueness. At the exact centers, for any fixed $`u\lt0`$ and
$`r\le\log_q N+u\sqrt T`$ there are at most $`C_d q^r`$ possible
nonbacktracking endpoints. Thus the vertex excess at threshold
$`T^2/N`$ tends uniformly to one, forcing the limiting tail to be
one at negative arguments.

We prove sufficiency by a construction with a distinguished root.
It extends the use of differently stretched subtrees in
[Lubetzky and Sly, Section 2.2](https://arxiv.org/pdf/1003.3515#page=14).
They use two different macroscopic speeds. We prescribe many delays
on the square-root scale, control their fluctuations and use the last
ordinary part of the tree to generate the normal term in (1).
The realization concerns a prescribed start. We impose no transitivity
and make no claim that this start maximizes the distance.

## The graphs

Start with the rooted tree of depth $`n`$ with $`d`$ children at the root
and $`q`$ at each other nonleaf. Use original tree depths as level
labels throughout. Put $`k=\lceil\log_q n\rceil`$ and call the
$`d q^{k-1}`$ subtrees rooted at level $`k`$ branches. Assign to
each branch $`i`$ an integer $`0\le m_i\le 2n^{2/3}`$, to be
chosen later. For large $`n`$ make the following modifications.

* In branch $`i`$, subdivide once every edge from level $`j`$ to
  level $`j+1`$ for $`3k\le j\lt3k+m_i`$. In each inserted layer
  of that branch put a simple $`(d-2)`$-regular graph on its new
  vertices. This is possible since the layer has $`q^{j+1-k}`$
  vertices, more than the degree, and is even when $`d-2`$ is
  odd. For instance use opposite pairs of offsets on a cycle,
  adding the antipodal matching for odd degree.
* On the $`d q^{n-2}`$ parents of leaves choose an auxiliary simple
  $`q^2`$-regular expander with gap bounded below uniformly in $`n`$.
  Such graphs exist for all sufficiently large $`n`$ by
  [Friedman's theorem as in Bordenave, Theorem 1](https://arxiv.org/pdf/1502.04482).
  Indeed $`q^2\ge4`$ and the order times the degree is even.
  At each parent partition its incident auxiliary edges into $`q`$
  groups of $`q`$, assigning one group to each of its leaves.
  For each auxiliary edge join the two leaves assigned to it at
  its ends. The auxiliary edges themselves are not retained.

The resulting graph is simple and $`d`$-regular, of order
$`N=\Theta_d(q^n)`$ uniformly in the assignments.

### Expansion

Let $`g`$ be a real function on the vertices, $`a`$ its mean over
the parents of leaves and $`\mathcal E`$ the sum of squared
differences over unordered graph edges. The auxiliary expander
inequality gives
```math
 \sum_{p\text{ parent of leaves}}(g(p)-a)^2\le C_d\mathcal E.
```
Each auxiliary edge is represented by a path of length three and
each edge is used at most $`q`$ times. This also bounds the sum for
the leaves, by comparing each with its parent.

For the remaining original vertices, first regard subdivided edges
as single tree edges. Their total squared differences are at most
$`2\mathcal E`$. For an original vertex $`x`$ at level $`j\lt n-1`$
follow a uniform random descending path to a parent $`p`$ at level
$`n-1`$. With $`\Delta_l`$ the difference on the path from level
$`l`$ to $`l+1`$, Cauchy–Schwarz gives
```math
 (g(x)-a)^2\le2(g(p)-a)^2+
 2\left(\sum_{s\ge0}q^{-s/2}\right)
 \sum_{l=j}^{n-2} q^{(l-j)/2}\Delta_l^2.
```
Average and sum over $`x`$. Each parent has one ancestor at level
$`j`$ and is reached from it with probability at most
$`q^{-(n-1-j)}`$. Each edge from level $`l`$ is traversed from its
level-$`j`$ ancestor with probability at most $`q^{-(l+1-j)}`$.
The resulting geometric sums over $`j`$ are bounded. Finally compare
each inserted vertex to the child on its subdivided edge. This
bounds the sum of $`(g-a)^2`$ on the entire graph by $`C'_d\mathcal E`$,
proving the required gap by the variational principle.

## Time to reach the bottom

Let $`\tau_b`$ be the first visit to original level $`b`$, where
$`b=n`$ or $`n-k`$. The branch label $`I`$ at the first visit to
level $`2k`$ is uniform by symmetry of the tree above that level.
Conditional on $`I=i`$ the entrance point is uniform on the
corresponding descendants at level $`2k`$.

Until the bottom, the level process in a branch is a birth-death walk
including the inserted levels. At original vertices its outward and
inward rates are $`q/d,1/d`$. At inserted vertices they are $`1/d,1/d`$.
Horizontal moves do not change these rates. From level $`2k`$ the
probability of revisiting level $`k`$ before the bottom is
$`O_d(q^{-k})`$. Indeed, on a line of levels with forward and
backward rates $`a_j,b_j`$, the consecutive increments of a hitting
probability are in ratio $`b_j/a_j`$ by harmonicity. Here the
increments decrease by a factor $`q`$ per original level, with at most
one intervening repetition. The tail sum from level $`2k`$ divided
by the sum from level $`k`$ is therefore $`O_d(q^{-k})`$.
We may reflect at level $`k`$ by suppressing the inward jump there,
at this cost in probability.

For clarity we compute the delays. Count individual edges in the
line of levels, including the subdivisions. For one forward crossing
from state $`j`$ to $`j+1`$, let $`e_j`$ and $`u_j`$ be its mean
and second moment. Independent successive crossings follow from
the strong Markov property. Conditioning on the first jump, or
differentiating the crossing-time Laplace transform
$`a_j/(a_j+s+b_j(1-\mathbb E e^{-s\tau}))`$ where $`\tau`$ is
the preceding crossing time, gives
```math
 e_j=1/a_j+(b_j/a_j)e_{j-1},\qquad
 u_j=2e_j^2+(b_j/a_j)u_{j-1}.
```
At the reflecting endpoint the preceding terms disappear. Both
moments are uniformly bounded because in every two successive
ratios there is a factor at most $`1/q`$ and neither exceeds one.
The initial passage to level $`2k`$ also has mean $`O_d(k)`$ by the
same recurrence with the root rate one.

On an ordinary run the fixed mean is $`1/v`$. On a repeated
subdivided run the two means $`e,e'`$ solve
$`e=d/q+e'/q`$, $`e'=d+e`$, so $`e=2/v`$. Convergence to these
values is geometric per original level. The excess mean per
subdivided level is therefore
```math
 \Delta=d+3/v .
```
The sum of the transient errors on any run is bounded. By the
moment bounds and independence, time from level $`2k`$ to
$`j_i=4k+m_i`$ differs from
$`(j_i-2k)/v+\Delta m_i`$ by $`o_{\Pr}(\sqrt n)`$ uniformly
in the labels, since $`m_i+k=o(n)`$ uniformly.

From $`j_i`$ on, couple to the ordinary biased continuous-time walk
on the integers. The probability of reaching the previously
subdivided portion before level $`b`$ is at most $`q^{-k}`$ by
the same hitting probability calculation. Passage through the
remaining $`b-j_i`$ levels is thus, up to vanishing error, a sum
of independent identically distributed crossing times of mean
$`1/v`$ and variance $`1/v^3`$. For the latter, let the lower
reflecting boundary tend to minus infinity in the two recurrences.
The crossing times increase to the unrestricted one under a common
pair of Poisson clocks, since suppressing downward steps preserves
the order of the walks. The limiting second moment is
$`2q/((q-1)v^2)`$, giving the stated variance.

As $`b-j_i\sim n`$ uniformly, the central limit theorem now gives
```math
 \frac{\tau_b-n/v-\Delta m_i}{\sqrt{n/v^3}}
 \ \Longrightarrow\ \mathcal{N}(0,1)
 \quad\text{conditional on } I=i,
 \tag{2}
```
uniformly over the labels. All discarded $`O_d(k)`$ shifts are
negligible on this scale. Uniformity follows also by taking any
sequence of labels and using continuity of the limiting distribution
to obtain uniform convergence of the distribution functions.

## From passage times to the profile

Let $`x`$ be the root. Before $`\tau_{n-k}`$ the walk is in a set
of stationary mass $`O_d(q^{-k})`$, so
$`d_x(t)\ge\Pr(\tau_{n-k}\gt t)-O_d(q^{-k})`$.
For the other direction discard the event of a return to level
$`k`$ between the first visit to level $`2k`$ and $`\tau_n`$.
Conditional on the branch and the level trajectory through first
arrival at the leaves on the undiscarded event, the arrival is
uniform on that branch's $`q^{n-k}`$ leaves. Indeed each up or down
step sends a uniform layer to a uniform layer, and the horizontal
graphs are regular. Starting from any such leaf distribution, the
gap bound gives distance at most $`C_d q^{k/2} e^{-\gamma s}`$
after time $`s`$ for a fixed $`\gamma\gt0`$. Hence for
$`s=k^2=o(\sqrt n)`$ and $`t\ge s`$,
```math
 \Pr(\tau_{n-k}\gt t)-o(1)\le d_x(t)
 \le\Pr(\tau_n\gt t-s)+o(1).
 \tag{3}
```

For a prescribed law of $`Y`$, assign real numbers $`y_i`$ to the
branches whose empirical laws tend weakly to it on the extended
line, with $`|y_i|\le n^{1/12}`$. For instance use equally spaced
midpoint quantiles clipped at those bounds. Put $`m_0=\lfloor n^{2/3}\rfloor`$
and round
```math
 m_i=m_0+\frac{y_i\sqrt{n/v^3}}{\Delta}
```
to the nearest integer. These assignments lie in the permitted range
eventually. With $`T=n/v+\Delta m_0`$ we have
$`\sqrt T/v\sim\sqrt{n/v^3}`$. At $`t=T+z\sqrt T/v`$ both sides
of (3) consequently tend by (2) to (1), using continuity of
$`y\mapsto\Phi(y-z)`$ on the extended line.
For the exact tree centers and a nonnegative law, use nonnegative
quantiles and $`m_0=0`$. Now $`T=(\log_q N)/v=n/v+O_d(1)`$
has the same limit in (3). This completes the construction.

**Scope.** The upper bound on the class of curves uses only regularity
and expansion, so it applies to transitive graphs too. The examples
prove sharpness on the larger class. They do not give a transitive
example or decide whether all transitive expanders have cutoff.
