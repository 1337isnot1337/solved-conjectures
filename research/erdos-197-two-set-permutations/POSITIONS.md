# How late must the integers appear?

[Problem 197](https://www.erdosproblems.com/197) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/926) · [Earlier results](README.md)

**Partial theorem.** Let two disjoint lists cover a set of positive integers
of logarithmic density one. Use each covered integer once. Suppose neither
list has a three-term arithmetic progression, increasing or decreasing, as
a subsequence. Write $`p(n)`$ for the position of $`n`$ in its own list,
counting from one. Then

```math
\inf_{C\ge1}\ \limsup_{X\to\infty}
  \frac1{\log X}\sum_{\substack{n\le X\\p(n)>Cn}}\frac1n>0 .
\tag{1}
```

The sum runs over covered integers. The positive lower bound may depend
on the lists. In particular at least one list separately satisfies (1),
since the two upper limits are nonincreasing in $`C`$ and subadditive
over the lists.

No matter how large the factor, a positive fraction in upper
logarithmic density appear later than that multiple of their value. The
[earlier lag theorem](BOUNDED-LAG.md) concerned the largest predecessor,
which may be large even when the position is small. It did not give a
uniform positive proportion as the factor increases. The original
[question of Davis, Entringer, Graham and Simmons, p. 89](https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf#page=9)
allows any finite position for each individual integer and requires
coverage of every integer. It remains open in this work.

## 1. Choose a scale with controlled tails

Suppose (1) fails. Write $`B_L`$ for the omitted terms together with
the covered $`n`$ for which $`p(n)>Ln`$. Then the upper logarithmic
densities of $`B_L`$ tend to zero. Define

```math
d_k(L)=2^{-k}|B_L\cap[2^k,2^{k+1})| .
```

The upper Cesàro averages in $`k`$ tend to zero as $`L\to\infty`$,
since each dyadic count is at most twice the sum of the reciprocal
weights of the bad terms in that block. Choose finite increasing
$`L_i\to\infty`$, for integers $`i\ge1`$, giving upper averages below
$`2^{-4i-10}`$. Choose positive integers $`M_i\to\infty`$ so large that
$`4L_i2^{-M_i}\lt 1/i`$.

There are strictly increasing $`k_j`$ such that for every $`i\le j`$

```math
d_{k_j+m}(L_i)\le 2^{-i}
\quad\text{for }m\in[-i,i]\cap\mathbb Z
        \text{ and for }m=-M_i,1-M_i .
\tag{2}
```

For each fixed shift the upper average is unchanged. By Markov's
inequality the upper densities of the forbidden indices for this
finite list of shifts sum to at most
$`\sum_{i\ge1}(2i+3)2^{-3i-10}\lt1`$. Thus at each step we can also
make all the indices in (2) nonnegative.

Set $`N=2^{k_j}`$. At $`x=n/N`$ place a unit mass marked by its
colour and $`p(n)/N`$ if covered, and zero mass otherwise. Give each
lattice point weight $`1/N`$. Use zero mass at nonpositive positions
and compactify the scores by adding infinity. Pass to a vague limit
over bounded spatial windows. Its spatial marginal on the positive
line is Lebesgue measure, since on each fixed dyadic interval the
fraction missing is zero in the limit by (2). Also the mass with
infinite score is zero. Indeed on $`[2^m,2^{m+1})`$ the mass above
$`2^{m+1}L_i`$ is at most $`2^{m-i}`$ for every $`i\ge |m|+1`$.
The score marginal globally on finite scores is dominated by twice
Lebesgue measure, since a position occurs at most twice. This follows
first on bounded spatial windows and then by monotone convergence.
In particular there is no atom at zero.

Put $`b_i=2^{-M_i}`$. The mass in $`(b_i,4b_i)`$ with score greater
than $`1/i`$ is at most $`3b_i2^{-i}`$ by the last two shifts of (2).
These bounds pass to the limit by using open windows, whose omitted
endpoints have zero spatial mass.

## 2. Pass to one real line

Apply the [Fourier limit lemma](FOURIER-LIMIT.md) to the two colours
and rational score intervals, with rational spatial windows. Write
$`\nu_{x,u}`$ for the resulting laws over real positions and the compact
group, with Haar probability in $`u`$. The laws have total mass one
at almost every positive position and group point.

We use three conclusions from
[Sections 1–3 of the bounded-lag proof](BOUNDED-LAG.md).
Here are their hypotheses in this application.

* Strictly monotone monochromatic score triples have zero probability
  on almost every progression, with the three draws independent given
  the positions. Indeed the corresponding separated rational bin counts
  vanish on the lattice. This also holds on the slice of zero group
  step by translation continuity.
* On that slice, two equal scores at adjacent positions cannot have
  a different score at the third position when all colours agree.
  The argument with opposite perturbations in Section 2 uses only the
  full progression prohibition and the absence of atoms in the overall
  score marginal on bounded windows.
* For almost every fixed $`u`$ each colour has purely atomic integrated
  score measure on every bounded real window. Section 3 proves this
  using only the real progression prohibition for the conditional laws
  in that colour.

All score range restrictions in these arguments can be imposed after
the increasing change $`s\mapsto s/(1+s)`$. The former comparison
between score and position is unnecessary for these three conclusions.

For each positive integer $`R`$, almost every $`u`$ satisfies

```math
\int_0^\infty \nu_{x,u}\{s\le R\}\,dx\lt\infty .
\tag{3}
```

The integral averaged over $`u`$ is at most $`2R`$. Also, for almost every
$`u`$,

```math
\frac1{b_i}\int_{b_i}^{4b_i}\nu_{x,u}\{s>1/i\}\,dx\longrightarrow0 ,
\tag{4}
```

because the averages of these expressions are summable. Here $`s`$
always means the original score. Fix one $`u`$ satisfying these and
the preceding conclusions, with scores positive and finite almost surely.

On this line almost every position has its entire law on a common
countable list of colour-score pairs, by exhaustion with bounded windows.
Choose a positive-mass pair whose score $`s(x)`$ has both lower and upper
inclusive tail probabilities at least $`1/4`$. Such pairs exist since
at most half the mass can be lost to the two strict failures. Take
the first eligible pair in a fixed enumeration for measurability.

Use the resulting pairs as labels, dropping null labels. For almost
every monochromatic progression the selected scores are not strictly
monotone and adjacent equal scores force equality throughout.
Indeed the selected triple has positive conditional probability.
By (3) the set where $`s(x)\le R`$ has finite measure for every $`R`$.
By (4) the portion of $`(b_i,4b_i)`$ where $`s(x)>1/i`$ has measure
$`o(b_i)`$. In particular **any fixed finite collection of labels**
occupies a vanishing fraction of these intervals, and also of
$`(b,4b)`$ as $`b\to\infty`$.

## 3. An almost single-colour interval

We need a real-variable observation. Suppose that on a sequence of
copies of $`(1,4)`$, a single colour fills all but $`o(1)`$ measure
and its countably many score labels obey both progression rules
just obtained. Then on each copy some one label fills all but
$`o(1)`$ measure, with the label allowed to vary.

Suppose otherwise and pass to a sequence on which the largest label
has measure bounded away from 3. There are two cases.

**All label masses tend uniformly to zero.** Map each score to its
cumulative probability in the occupied part of this interval.
The resulting normalized score distributions converge to uniform
on $`[0,1]`$. Indeed every jump of the distribution function tends
uniformly to zero. The change is nondecreasing, so strict monotonicity
is still excluded. This is exactly the impossible real-input limit
in [Section 3 of the bounded-lag proof](BOUNDED-LAG.md), after rescaling
to $`(0,1)`$. That contradiction starts from full limiting mass, uniform
limiting score marginal and no strictly monotone triples. It does not
require the individual input marginals to be continuous once uniform
convergence in distribution is known.

**A label has mass bounded below on a subsequence.** Mark its indicator
and the indicator of the remaining occupied part, leaving the missing
positions unmarked. Apply the Fourier limit lemma with real inputs.
The mark probabilities are $`F,1-F`$ on $`(1,4)\times K`$, with $`K`$
connected. The integrals of both are positive. The progression count
of the first mark twice followed by the second vanishes by the
adjacent equality rule. At step zero this gives $`F^2(1-F)=0`$ almost
everywhere. Thus $`F`$ is an indicator.

On almost every group fibre at fixed real position, this indicator
is constant almost everywhere. In fact, write $`A`$ for the set where
it equals one there. If $`A`$ has positive Haar measure, choose a step
$`w`$ for which $`A\cap(A-w)`$ has positive measure, the zero-count
condition holds for almost every start, and translation by $`w`$ is
ergodic. Such a choice exists by averaging the overlap and using
connectedness, as a generic rotation on this compact metrizable
connected abelian group is ergodic. Then $`A\cap(A-w)`$ is forward
invariant modulo null sets, hence conull. This proves the assertion.

So $`F`$ is just the indicator of a set $`A`$ on the interval.
The zero count implies $`D_A\cap(1,4)`$ is contained in $`A`$ up to
null sets, with $`D_A`$ as in the [interval lemma](INTERVAL-DESCENT.md).
Starting at a density point and iterating the interval expansion
from that lemma gives the whole interval. This contradicts the
positive integral of $`1-F`$ and proves the observation.

## 4. Both ends have different labels of each colour

Suppose a colour has only finitely many labels in an initial interval.
Its measure in $`(b_i,4b_i)`$ is $`o(b_i)`$ by Section 2. Similarly,
if a colour has finitely many labels on a tail, its measure in
$`(b,4b)`$ is $`o(b)`$ as $`b\to\infty`$. In either case, by Section 3
after rescaling, a label $`E`$ of the opposite colour fills all but
$`o(b)`$ of the interval, taking $`b=b_i`$ in the first case.

Now $`D_E`$ contains $`(0,b)`$ for each such interval far enough along
the sequence. For every $`0\lt z\lt b`$, take $`b\lt y\lt2b`$. Both
$`y,2y-z`$ lie in $`(b,4b)`$ and all but $`o(b)`$ of these $`y`$ have
both terms in $`E`$, uniformly in $`z`$. Consequently no other label
of this colour can occur with positive measure in $`(0,b)`$.

In the initial-interval case this is impossible, since then only
finitely many labels in total occur in a sufficiently small initial
interval. In the tail case, the opposite colour must have at least
two labels somewhere, since no finite list can fill the tail.
Both occur with positive measure below some fixed bound, a
contradiction for large $`b`$.

The selected labels therefore satisfy both hypotheses of the
[interval lemma](INTERVAL-DESCENT.md), a contradiction proving (1).

## 5. A consequence for finite orders

Let $`X`$ tend to infinity. For each $`X`$, order two disjoint subsets
of $`[1,X]`$ avoiding the same progressions, with total reciprocal
weight $`o(\log X)`$ omitted. For **every** nondecreasing function
$`g:(0,\infty)\to[0,\infty)`$ tending to infinity,

```math
\frac1{\log X}\sum_{n\text{ covered}}\frac{g(p(n)/n)}{n}
\longrightarrow\infty .
```

Indeed if the expression were bounded by $`K`$ along a sequence,
the bad terms in Section 1 with $`p(n)>L_i n`$ would have reciprocal
weight at most $`K\log X/g(L_i)`$. Choose $`L_i`$ large enough to give
the required dyadic averages, allowing a factor $`2`$ for dyadic
normalization and a margin for the omitted terms. For any fixed
$`j`$ and all sufficiently large $`X`$ in the sequence the same finite
union bound gives (2), restricting to complete dyadic blocks.
Discarding a fixed number of blocks at either end accommodates every
shift for $`i\le j`$ and permits $`k_j\to\infty`$. Only the array
chosen for level $`j`$ is used there. Sections 2–4 apply without any
compatibility between arrays, giving a contradiction.

## Scope and checks

The proof uses neither a numerical search nor a formal proof assistant.
It uses the earlier Fourier and order arguments linked above.
In particular it retains their use of Peng's odd ladder comparison
in the real-input contradiction. See the
[earlier source notes](LAG-SOURCES.md) and
[comparison and checks](POSITION-SOURCES.md).
