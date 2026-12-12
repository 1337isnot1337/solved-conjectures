# A matching inequality for the full profile dual

On a clique of membership types, negative scores must pay for all
positive scores and an extra term on the large ones. We prove

```math
 x^T N x\ \ge\ x^T(P+cV)x,\qquad
 \begin{aligned}
 c&=\sqrt2-1,
 \\ N_{ij}&=(-y_{ij})_+,\qquad P_{ij}=(y_{ij})_+,
 \\ V_{ij}&=(1-8c(1-y_{ij}))_+ .
 \end{aligned} \tag{1}
```

Here $Y$ is symmetric, $`x\ge0`$, and on **every finite list** of
types, allowing repetitions, the sum of $`y_{ij}`$ over unordered
pairs of positions is at most one. In the [profile dual](REDUCTION.md)
the lists must be cliques, so (1) applies after restriction to any
clique, including a single covering set. We need profiles of unbounded
size in this argument.

For score $`0\le p\le1`$, the charge in (1) is

```math
 f(p)=\max\{p,\sqrt2-(1+8c^2)(1-p)\}.
```

It dominates $`\sqrt2(2p-1)_+`$ since $`1+8c^2\lt2\sqrt2`$.
The [short-profile estimate](ENERGY.md) has the same optimal charge
at one, but gives zero at one half. The [two-type example](REDUCTION.md#an-exact-lower-certificate)
with crossing score one, penalties one and two, and masses in ratio
$`\sqrt2:1`$ gives equality in (1).

## Choosing pairs

Write $`C=-Y`$. It suffices to show $`x^TCx\ge c x^TVx`$.
All scores are at most one and the diagonal scores are nonpositive.
The graph of positive $`V_{ij}`$ is triangle-free since each such
score exceeds one half.

Choose a maximum weight fractional matching with edge weights
$`V_{ij}\gt0`$ and vertex capacities $`x_i`$. In other words, assign
nonnegative amounts to edges, with total amount at vertex $i$ at most
$`x_i`$, to maximize the sum of amount times weight. A maximizer exists
by compactness. Discard zero-mass types. If the matching is empty,
$V=0$ on the support and $`x^TCx\ge0`$ follows by taking long lists
of independent types with probabilities proportional to $x$.

Scale $x$ and the matching together so that the total matching amount
is one. Draw an edge $e$ with probability its amount, write $`b_e`$
for the sum of the two endpoint unit vectors, and put

```math
 z=\mathbb E b_e,\qquad r=x-z\ge0,\qquad
 v_e=V_{ij},\qquad s_e=2y_{ij}-1\quad(e=ij).
```

Put $`\lambda=4c-1\in(0,1)`$. The choice of threshold gives

```math
 (1+\lambda)s_e-\lambda=v_e. \tag{2}
```

Three exchanges will be used.

* The support of $r$ contains no positive-weight edge, or we could
  add some of it to the matching. Thus $`r^TVr=0`$.
* For any two drawn edges $e,d$ we have
  $`b_e^TVb_d\le v_e+v_d`$. The positive entries between the two
  endpoint lists are a matching of positions by triangle-freeness.
  Remove a small equal amount from $e$ and $d$ and put this amount
  on each such entry. All capacities are respected, even with a
  repeated type or edge, so the exchange cannot improve the weight.
  Hence $`z^TVz\le2\mathbb E v_e`$ by independent sampling.
* For a drawn $`e=ij`$, let $`S_i,S_j`$ be the sets of residual
  types joined by a positive-weight edge to $i,j$, respectively.
  They are disjoint by triangle-freeness. The sum of the largest
  incident weights into these two sets is at most $`v_e`$, with
  an empty set contributing zero. Otherwise replace a little of
  $e$ by the one or two corresponding edges, using the spare
  capacity on their residual ends.

## Random lists with prescribed means

For this fixed $e$, use the nonempty sets $S$ from the last exchange.
Write $a_S$ for the mass of $r$ on $S$, $`u_S=r|_S/a_S`$ extended by
zero elsewhere, and $m_S$ for the mean incident weight from its
corresponding endpoint under $u_S$. We have

```math
 \sum_S m_S\le v_e,\qquad
 \sum_S a_Sm_S=b_e^TVr,\qquad
 u_S^TCu_S\ge m_S. \tag{3}
```

For the last assertion, if $S$ corresponds to $i$, the three-position
constraint gives $`C_{kl}\ge y_{ik}+y_{il}-1`$ on $`S^2`$, including
the diagonal. Average and use $`2y_{ik}-1\ge V_{ik}`$ there.

Let $`\{a\}`$ denote fractional part and set

```math
 g(a)=a-\{a\}(1-\{a\}),\qquad
 R_e(b)=\sum_S g(ba_S)u_S^TCu_S .
```

Given $`b\ge0`$, form a random list of mean occupancy $br$ as follows.
For each $S$, round $`ba_S`$ to one of its two neighboring integers
with the prescribed mean and sample this many independent types from
$u_S$. The remaining coordinates receive independent Poisson counts
with means $`br_k`$. Use independent choices across groups. If the
rounded count has mean $a$, its second factorial moment is
$`a^2-g(a)`$, by its variance $`\{a\}(1-\{a\})`$. The Poisson
second factorial moment is the square of its mean. Thus the expected
sum of the $C$ entries over unordered pairs in the list equals

```math
 \tfrac12(b^2 M-R_e(b)),\qquad M=r^TCr .
```

The list is finite almost surely, and finite second moments justify
all expectations.

## Two ways to append the list

Write $`\delta_e=b_e^TCr`$, and use a bar for expectation over $e$.
The four-position constraint on $e$ and an independently drawn $d$
gives $`b_e^TCb_d\ge(s_e+s_d)/2`$. Thus

```math
 D=z^TCz-\bar s\ge0 .
```

Append the list with $b=1$ to $e$ alone. The expected score is
$`(1+s_e)/2-\delta_e-(M-R_e(1))/2\le1`$. Averaging gives

```math
 2\bar\delta+M\ge\mathbb E R_e(1)-1+\bar s .
```

Now append the list with $b=2$ to $e,d$ together. Its grouping uses
$e$ only, and its mean is $2r$ for every $e,d$. The expected total
score is $`1-D-4\bar\delta-2M+\mathbb E R_e(2)/2\le1`$, so

```math
 D/2+2\bar\delta+M\ge \mathbb E R_e(2)/4 .
```

Take the first inequality with weight $`\lambda`$ and the second
with weight $`1-\lambda`$. Since $`D\ge0`$, adding the remaining part
of $D$ and then $`\bar s`$, and using (2), yields

```math
 x^TCx\ge\mathbb E\left[
 v_e+\lambda R_e(1)+(1-\lambda)R_e(2)/4\right]. \tag{4}
```

For $a$ nonnegative let $t$ be the distance to the nearest integer.
Then $`0\le t\le1/2`$ and direct substitution gives

```math
 \lambda g(a)+(1-\lambda)g(2a)/4
 =2ca-2ct+t^2\ge2ca-c^2 .
```

The left side is nonnegative. Hence by (3) the two rounding terms in
(4) sum to at least $`\sum_S(2ca_S-c^2)m_S\ge2c b_e^TVr-c^2 v_e`$.
Using $`1-c^2=2c`$ and the exchanges,

```math
 x^TCx\ge 2c(\mathbb E v_e+z^TVr)\ge c x^TVx .
```

This proves (1).

## Scope

This is a local estimate for the
[Erdős–Faudree–Ordman ratio question](RATIO-SOURCES.md). It does not
by itself bound the cost of using the same negative pair in several
covering sets. Written proof by Cinna Davis and GPT-6.3 Astra for
[issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990).
No independent review or Lean verification is claimed.
