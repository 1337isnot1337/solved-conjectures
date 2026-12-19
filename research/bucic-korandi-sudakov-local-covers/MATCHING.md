# A matching with few uncovered vertices at growing rank

This is the quantitative ingredient of the [local cover construction](PARTITIONS.md).
It is a version of the Rödl nibble. We give the argument to track the
dependence on rank and to allow small degrees outside a specified set.
All logarithms are natural.

## Lemma

Let $`y`$ tend to infinity through integers. Set
$`d=\lfloor\sqrt{\log y}\rfloor`$, $`K=d+1`$ and $`L=\lceil\log y\rceil`$.
Suppose a hypergraph with at most $`10y^2`$ vertices has rank at most
$`K`$, maximum degree at most $`4y`$ and pair codegrees at most $`L`$.
Edges are labelled, so repeats count separately. Let $`U`$ be a set
of vertices all of degree $`4y`$. There is a matching leaving
$`o(|U|/d)`$ vertices of $`U`$ uncovered. The error estimate is uniform
and the empty set needs no estimate.

## Independent trials

We will use the following elementary estimate. Suppose a function
$`F`$ of finitely many independent Bernoulli variables of parameters
$`p_j`$ changes by at most $`b_j`$ when only variable $`j`$ changes. Take
$`B\ge\max b_j`$ and $`V\ge\sum_j p_j b_j^2`$, both positive. Then

```math
 \Pr(|F-\mathbb E F|\ge t)
 \le 2\exp\left(-\tfrac14\min\{t^2/V,t/B\}\right) \qquad(t\gt0).
```

Indeed, expose the variables in order and take successive differences
of the conditional expectation of $`F`$. Given the past, difference $`j`$
is the centered Bernoulli variable times a coefficient bounded in
absolute value by $`b_j`$. Its conditional variance is at most
$`p_j b_j^2`$. For $`0\le\theta\le1/B`$, apply
$`e^u\le1+u+u^2`$ on $`[-1,1]`$ to the exponential of either sign of the
scaled difference. Iteration gives a moment bound $`\exp(\theta^2 V)`$.
Use Markov's inequality at $`\theta=\min\{t/(2V),1/(2B)\}`$.

## Rounds and degree targets

Discard empty edges. Put

```math
 a=d^{-3},\qquad T=\lceil 2a^{-1}\log d\rceil,\qquad
 \epsilon=y^{-1/10},\qquad D_0=4y.
```

For $`0\le i\lt T`$ define recursively

```math
 p_i=a/D_i,\qquad q_i=(1-p_i)^{(1+\epsilon)D_i},
 \qquad D_{i+1}=D_i q_i^{K-1}.
```

All $`D_i`$ exceed $`y^{9/10}`$ for sufficiently large $`y`$. Indeed as
long as this holds, $`e^{-3a}\le q_i\le e^{-a}`$, and
$`3aTK=O(d\log d)=o(\log y)`$. This rules out a first violation.

Start with the given hypergraph. In round $`i`$ abbreviate $`D_i,p_i,q_i`$
by $`D,p,q`$. The following requirements will hold except with negligible
probability. All remaining degrees are at most $`(1+\epsilon)D`$, and
all remaining vertices of $`U`$ have degrees at least $`(1-\epsilon)D`$.
Abort if a requirement fails.

* Activate edges independently with probability $`p`$. Add every
  activated edge disjoint from all other activated edges to the matching.
  Remove **all** vertices incident with any activated edge.
* On each vertex of current degree $`m`$ toss an extra independent coin
  with retention probability $`q/(1-p)^m\le1`$. Keep a vertex for the
  next round only if it escaped removal and passed this test. Its
  survival probability is exactly $`q`$.
* Keep an edge of size $`s`$ if all its vertices survive and an additional
  independent test with success probability $`q^{K-s}`$ succeeds. Use
  fresh coins for different labels. No edge is shortened in these rounds.

This indeed builds a matching. Codegrees cannot increase. The last
test treats short edges as though they had extra private vertices.

## Degree estimates

Fix a current vertex $`v`$ of degree $`m`$ and condition on its survival.
This fixes its vertex coin and the activation trials on incident edges.
All other trials remain independent. For any incident edge $`e`$ of size
$`s`$, the conditional probability that it survives is

```math
 q^{K-1}(1-p)^{-b},\qquad 0\le b\le K^2 L .
```

To see this, multiply the vertex retention coins at $`e\setminus\{v\}`$
with the final edge test. The product is $`q^{K-1}`$ divided by
$`(1-p)`$ raised to the sum of degrees on $`e\setminus\{v\}`$.
An edge touching these vertices must be inactive just once, and this
has already been imposed for edges through $`v`$. The excess count
$`b`$ is bounded by the sum of pair codegrees over pairs in $`e`$. This
counts even a label meeting many vertices sufficiently often.

Let $`F`$ be the next degree at $`v`$ under this conditioning. The preceding
formula gives

```math
 0\le\mathbb E F-mq^{K-1}
 \le m q^{K-1}\big((1-p)^{-K^2L}-1\big)
 =o(y^{-1/5}D_{i+1}).
```

Here $`pK^2L\le y^{-9/10}K^2L`$ and $`m\le2D`$. For concentration, there
are at most $`2KD`$ other vertices on edges through $`v`$. Changing an
activation at an edge away from $`v`$ changes at most $`KL`$ indicators
in $`F`$, since each touched vertex is in at most $`L`$ edges through $`v`$.
At most $`4KD^2`$ such trials matter and their parameter is $`p`$. A vertex
coin at another vertex affects at most $`L`$ indicators. The at most
$`2D`$ edge tests each affect one. In the independent trials estimate
we may thus use

```math
 B=KL,\qquad V=10K^3 L^2 D .
```

At $`t=y^{-1/5}D_{i+1}`$ the deviation probability is at most
$`2\exp(-y^{1/3})`$ for large $`y`$, since $`D_{i+1}/D\to1`$ uniformly.
Dropping the conditioning gives the same bound for the joint event of
survival and such a deviation. A union bound over vertices and rounds,
each time conditioning on the history up to that round, applies until
the first abort.

Consequently, except with probability at most
$`20Ty^2\exp(-y^{1/3})`$, along every surviving vertex the ratio of its
degree to its target changes by at most $`2y^{-1/5}`$ in each round.
Since $`2Ty^{-1/5}\lt\epsilon`$, on this event no abort occurs.

## Accounting for uncovered vertices

At a surviving vertex of $`U`$ the probability of loss to its extra coin
in the current round is at most $`1-(1-p)^{2\epsilon D}=O(a\epsilon)`$.
If an incident edge activates and fails to enter the matching, it has
a distinct activated neighbor. Counting ordered pairs starting with an
edge through the vertex bounds the probability of this by
$`4KD^2p^2=4Ka^2`$. The probability of reaching the end still present
without abort is at most $`\prod_{i\lt T}q_i\le d^{-2}`$.

Even if an abort counts as missing every vertex, the probability of
missing any given vertex of $`U`$ is at most

```math
 20Ty^2\exp(-y^{1/3})+O(Ta\epsilon+TKa^2)+d^{-2}=o(1/d).
```

Summing and choosing an outcome at most as bad as the mean proves
the lemma.
