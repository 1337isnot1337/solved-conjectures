# Many singleton colors in prescribed sets

The central estimate is about an ordinary graph with a family of test sets. The tests need not be neighborhoods. A second family of small sets will be used only for [the deduction with low-degree vertices](APPLICATIONS.md).

A **singleton** in a set is a color appearing there exactly once. An **equal pair** is an unordered pair of distinct vertices having the same color. We count equal pairs only among colored vertices. In particular three vertices of one color give three equal pairs.

## Partial coloring lemma

There are absolute constants $`C,\gamma,\xi>0`$ with the following property for all sufficiently large integers $`Q`$. Let $`F`$ be a finite simple graph of maximum degree at most $`Q`$.

* Each test $`T\in\mathcal T`$ has size between $`C\log Q`$ and $`Q`$. Each vertex occurs in at most $`Q`$ tests.
* Each $`B\in\mathcal B`$ has size at most $`L\le Q`$. Each vertex occurs in at most $`M\le Q`$ of these sets. Assume $`ML^3\le \xi Q^2`$. The second family may be empty. Both families may be indexed with repetitions.

There is a proper partial coloring from $`Q`$ colors such that every $`B`$ has at most one equal pair, and every test $`T`$ has at least

```math
 \#\{\text{uncolored vertices of }T\}+\gamma |T|
```

singletons. Thus **any** completion, even one using additional colors, leaves at least $`\gamma|T|`$ singletons in every test. Each newly colored vertex can destroy at most one.

The proof reserves a few colors for singletons. One color must cover nearly one vertex on average in a full neighborhood, so a much sparser independent sample would cost too much. Local minima give the required coverage and a uniform chance of exactly one hit in a test. After a second coloring stage we remove a small number of vertices to eliminate double collisions.

## One color

Give the vertices independent uniform priorities on $`[0,1]`$. For each $`x`$ draw $`Q-d_F(x)`$ additional independent priorities, private to $`x`$. Select $`x`$ if its priority is at most $`64/Q`$ and smaller than the priorities of all its neighbors and all its private priorities. The selected set $`A`$ is independent. For every $`x`$,

```math
 p_0=\Pr(x\in A)
 =\int_0^{64/Q}(1-t)^Q\,dt
 =\frac{1-(1-64/Q)^{Q+1}}{Q+1}.
```

We claim that with $`\kappa=e^{-36}/16`$, for every set $`T`$ of size $`1\le s\le Q`$,

```math
 \Pr(|A\cap T|=1)\ge\kappa s/Q. \tag{1}
```

Call $`x\in T`$ dense if it has more than $`7Q/8`$ neighbors in $`T`$. If there are at least $`s/8`$ dense vertices, use them as candidates. Otherwise use all of $`T`$. For a candidate $`x`$ impose the following event.

* Its priority is below $`1/Q`$.
* All other priorities in $`T`$ exceed $`17/Q`$.
* All its comparisons outside $`T`$, including its private priorities, exceed $`1/Q`$.

This selects $`x`$. These events for different $`x`$ are disjoint and each has probability at least

```math
 Q^{-1}(1-17/Q)^Q(1-1/Q)^Q\ge Q^{-1}e^{-36}
```

for $`Q\ge34`$, by $`\log(1-z)\ge-2z`$ on $`[0,1/2]`$.

Condition on this event. No neighbor of $`x`$ is selected. For any other $`y\in T\setminus\{x\}`$ nonadjacent to $`x`$, put $`i=|N_F(y)\cap T|`$. Its own priority is uniform above $`17/Q`$. Its $`i`$ comparisons inside $`T`$ have the same distribution. Each remaining comparison is either uniform on $`[0,1]`$ or uniform above $`1/Q`$. All these priorities remain independent, since the conditioning restricts individual coordinates. Dropping the selection cutoff for an upper bound gives probability at most

```math
 \int_{17/Q}^1
 \frac{(1-t)^Q\,dt}{(1-17/Q)^{i+1}(1-1/Q)^{Q-i}}
 =
 \frac1{Q+1}\left(\frac{Q-17}{Q-1}\right)^{Q-i}.
```

This is at most $`1/Q`$, and at most $`e^{-2}/Q`$ when $`y`$ is not dense. If $`x`$ is dense it has at most $`Q/8`$ nonneighbors in the rest of $`T`$. If it is not dense, fewer than $`s/8`$ vertices are dense. In either case the conditional probability of another selection in $`T`$ is at most $`1/8+e^{-2}\lt1/2`$. Summing over the candidates proves (1).

## The first palette

Use the absolute constants

```math
 \eta=\kappa/1000,\qquad c=\eta^2,\qquad
 \gamma=\eta c,\qquad m=\lfloor cQ\rfloor .
```

Throughout, $`Q`$ is sufficiently large. In particular $`(1-\eta)/Q\le p_0\le 1/Q`$ since $`e^{-64}\lt\eta`$, and $`m\ge(1-\eta)cQ`$. All constants in exponential estimates are absolute. We first bound each failure probability separately. At the end we ensure simultaneous success by the local lemma.

Take $`m`$ independent copies $`A_1,\ldots,A_m`$ of the selection rule, one per color. Assign each selected vertex its first selecting color. This is proper.

### Singletons in a test

Fix $`T`$ with $`|T|=s`$. The total count of priorities at most $`64/Q`$ at its vertices over all colors, excluding private priorities, has distribution $`\mathrm{Bin}(ms,64/Q)`$ with mean at most $`64cs`$. By a Chernoff bound it exceeds $`\kappa s/2`$ with probability $`\exp(-\Omega(s))`$.

While at most $`\kappa s/2`$ vertices in the test are already colored, the conditional probability that the next selection meets $`T`$ in exactly one **previously uncolored** vertex and no others is at least $`\kappa s/(2Q)`$. Indeed (1) applies to the whole test, and the probability of hitting any previously colored vertex there is at most $`(\kappa s/2)p_0`$. Each success gives a different singleton. To use this bound without conditioning on the final count, count automatic successes after the threshold on previously colored vertices is exceeded. The resulting sum dominates a binomial variable with parameters $`m,\kappa s/(2Q)`$ by successive coupling with uniform random variables. Except on the raw priority failure above no automatic successes occur. Thus, except with probability $`\exp(-\Omega(s))`$, the first palette gives at least

```math
 \kappa c s/8 =125\gamma s \tag{2}
```

singletons in the test.

### Coverage of a large neighborhood

Fix $`S=N_F(x)`$ of size $`s\ge Q/2`$. Except with probability $`\exp(-\Omega(Q))`$ at least $`(c-5\gamma)s`$ vertices of $`S`$ receive a first-palette color. Here are the details since the selections in one color may be dependent.

Until that many vertices are covered, the number $`Y`$ newly covered at a step has conditional mean at least $`(1-c)(1-\eta)s/Q`$. It is bounded by the count of priorities at most $`64/Q`$ on $`S`$ in this step, so its conditional second moment is at most $`(64+64^2)s/Q`$. Truncate $`Y`$ from above at a fixed integer $`J\ge(64+64^2)/\eta`$. The conditional mean lost is at most $`\mathbb E[Y^2\mid\text{past}]/J`$. The truncated mean is therefore at least $`(1-3\eta)s/Q`$. Once the coverage threshold is reached use the constant $`J`$ in later steps.

The sum of the conditional means is at least $`(1-4\eta)cs`$. Failure of the stated coverage implies a shortfall of at least $`\gamma s`$ from that sum, since then no constant replacements occurred and truncation only decreased the counts. Azuma's inequality for the centered increments, bounded in absolute value by $`J`$, gives the claim.

## The second palette

Independently mark each vertex with probability $`12\gamma`$. Set aside the marked vertices still uncolored. A test of size $`s`$ has at most $`24\gamma s`$ marks except with probability $`\exp(-\Omega(s))`$.

Use $`K=Q-m`$ new colors. The induced graph on the still uncolored, unmarked vertices is the residual graph. At each vertex the number of residual neighbors exceeds $`K-\gamma Q`$ with probability at most $`\exp(-\Omega(Q))`$. For degree below $`Q/2`$ this is immediate. Otherwise, given the first palette with successful neighborhood coverage there, the conditional mean is at most

```math
 (1-12\gamma)(1-c+5\gamma)Q\le(1-c-6\gamma)Q .
```

The marks are independent so the required upper tail follows from Hoeffding's inequality, adding the coverage failure probability.

In each of $`R`$ rounds, every still active residual vertex proposes an independent uniform color from the second palette. It keeps the color and ceases to be active if no neighbor has kept it previously and no active neighbor proposes it in the same round. Take a fixed integer $`R`$ so large that

```math
 (1-\gamma/1024)^R\le\gamma .
```

For each test $`T`$ take as a failure the event that all its vertices have at most $`K-\gamma Q`$ residual neighbors **but** more than $`\gamma s`$ vertices in it remain active at the end, where $`s=|T|`$. Its probability is $`\exp(-\Omega(s))`$.

To prove this, fix the history up to a round, with the required initial degree bounds at $`T`$, and let $`U`$ be the active vertices of $`T`$. Suppose $`|U|>\gamma s`$. First expose the proposals of all active vertices outside $`U`$. At each vertex of $`U`$, at least $`\gamma Q`$ colors were free of earlier assignments on its neighbors. The expected number still avoiding all those outside proposals is at least

```math
 \gamma Q(1-1/K)^Q\ge\gamma Q/16 .
```

Changing one of the at most $`Q`$ relevant proposals changes the count by at most one. By the bounded differences inequality and a union bound, every vertex of $`U`$ retains at least $`\gamma Q/32`$ such colors except with probability $`\exp(-\Omega(Q))`$.

Now expose the independent proposals in $`U`$. Count vertices proposing a retained color that occurs just once among these proposals. Each such vertex succeeds. The conditional expectation of this count is at least

```math
 |U|\frac{\gamma Q}{32K}(1-1/K)^{|U|-1}
 \ge\gamma |U|/512 .
```

Changing one proposal changes the count by at most two, since only the old and new colors can change their singleton contributions. With failure probability $`\exp(-\Omega(|U|))`$, the decrease in active vertices is therefore at least $`\gamma |U|/1024`$. Summing the conditional failure bounds over the fixed number of rounds proves the assertion. This argument does not condition on success in other tests.

## Erasing double collisions

For each vertex $`x`$ let $`P_x`$ comprise all first-palette colors for which its own priority was at most $`64/Q`$ and all $`R`$ of its second-palette proposals, drawn in advance even for unused rounds. Its actual color if assigned belongs to $`P_x`$. Crucially, the sets $`P_x`$ are independent over vertices. They ignore neighbors' priorities, acceptances and the marks.

For $`b_0=65+2R`$, each particular color belongs to $`P_x`$ with probability at most $`b_0/Q`$ and $`\mathbb E|P_x|^2\le b_0^2`$. Indeed $`K\ge Q/2`$ and the size is at most $`R`$ plus a binomial variable with mean at most 64 and variance at most 64.

A certificate specifies two distinct unordered pairs in a common $`B\in\mathcal B`$. Its support consists of the three or four endpoints. It is present if on each pair the two proposal sets intersect. A given certificate is present with probability at most $`b_0^4/Q^2`$. For a single pair, conditioning on one set gives an upper bound of its size times $`b_0/Q`$. Disjoint pairs are independent. For pairs sharing a vertex, condition on its set and square that conditional bound, then use the second moment.

Fix

```math
 \xi=\gamma/(2e b_0^4).
```

A test of size $`s`$ meets the supports of at most $`sML^3`$ possible certificates. Choose a member of the test in the support, then an incident small set, the other endpoint of a pair containing the chosen vertex and the two endpoints of the other pair. This covers intersecting pairs too, and may overcount. For $`r=\lceil\gamma s\rceil`$ the probability that it meets each of $`r`$ present certificates with mutually disjoint supports is at most

```math
 \frac{(sML^3)^r}{r!}
 \left(\frac{b_0^4}{Q^2}\right)^r
 \le\left(\frac{eML^3b_0^4}{\gamma Q^2}\right)^r
 \le 2^{-r}. \tag{3}
```

Disjointness makes the presence events independent. Taking disjoint certificates here allows arbitrary overlap among the original small sets.

## Simultaneous choice and completion of the lemma

Use one bad event per vertex for the residual neighbor bound. Use one per test for the union of failure of (2), excess marks, the second-palette failure with its degree proviso, and the disjoint certificates event in (3). These have probabilities bounded by $`A e^{-a Q}`$ and $`A e^{-a s}`$ respectively, for absolute $`A,a>0`$.

To count dependencies, add cliques on the tests and on the small sets to $`F`$ just for this count. This enlarged graph has degree at most $`Q+2Q^2`$. Each vertex carries its own independent array of priorities, private comparisons, mark and proposals. Root a test at one of its vertices. All variables for either kind of event lie within radius $`R+5`$ of its root. Selection uses neighbors, each proposal round reads at most one more step, and the certificates meeting a test only require the small sets incident with it. At each root there are at most $`Q+1`$ events. Hence an event shares variables with at most $`Q^{O(R+1)}`$ other events. Take $`C`$ sufficiently large and then $`Q`$ sufficiently large. Since $`s\ge C\log Q`$, the symmetric Lovász local lemma gives an outcome with none of these bad events.

Choose an inclusion-maximal collection of present certificates with disjoint supports. Erase all colors on their supports. Every test loses fewer than $`4\gamma s`$ colored vertices by (3). No small set now has two equal pairs, since these would give a present certificate disjoint from the collection. Erasure preserves properness.

Before erasure each test had at least $`125\gamma s`$ singletons in the first palette and at most $`25\gamma s`$ uncolored vertices. The second palette is disjoint from the first. After erasure there are at least $`121\gamma s`$ singletons and at most $`29\gamma s`$ uncolored vertices. This proves the partial coloring lemma.
