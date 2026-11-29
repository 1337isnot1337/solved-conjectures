# Chord-rich cycles in the Erdős incidence grid

The [geometric-hole examples](DENSE-GEOMETRIC-HOLES.md) have unbounded degree and the hereditary large-hole profile, but do they actually avoid the chord target? No. The standard Erdős point–line grid, even after its stated balancing trim, contains explicit cycles of length proportional to the entire graph and chord fraction proportional to its maximum degree.

## Encoding an alternating cycle by a height walk

Write the grid parameter as $`q`$. Its lines are $`y=ax+b`$ for integer $`1\le a\le q,\ 1\le b\le q^2`$, and its points have integer $`1\le x\le q,\ 1\le y\le2q^2`$. This is the classical [point–line lower-bound construction](https://www.sciencedirect.com/science/article/abs/pii/S0925772123000299). We first ignore the height window and build a cycle using $`s`$ columns and $`s`$ slopes, where $`s\ge8`$ is divisible by four.

Choose a permutation $`p`$ of $`[s]`$. A state $`(x,z)`$ stands for a point $`(x,xp(x)+z)`$ and its matched line $`y=p(x)X+z`$, where $`X`$ is the horizontal coordinate. The state-to-state transition
```math
(x,z)\longrightarrow \big(w,z+x(p(x)-p(w))\big)
```
uses the incidence from the first state's point to the second state's line. A closed state walk with distinct states apart from its final return gives a simple alternating incidence cycle: for each state use its matching edge, as well as the transition incidence. Distinct states have distinct points and distinct lines because $`p`$ is a permutation.

The identity permutation is not suitable: on every transition between different columns, the potential $`z+x^2/2`$ increases by $`(x-w)^2/2`$. In particular there is no nontrivial directed cycle with that matching. The construction below deliberately gives both signs.

Pair the columns $`(u_j,v_j)=(2j-1,2j)`$ for $`1\le j\le s/2`$. On odd pairs let $`p`$ be the identity; on even pairs swap the two entries. The two-transition loop $`u_j\to v_j\to u_j`$ changes height by
```math
\delta_j=(u_j-v_j)(p(u_j)-p(v_j))=(-1)^{j+1}.
```
Thus repetitions of an odd loop visit consecutive heights upwards and repetitions of an even loop visit them downwards.

## A simple closed walk

Start at $`(u_1,0)`$. In pair $`j`$ repeat its loop $`N_j`$ times, then take the bridge $`u_j\to u_{j+1}`$ (cyclically). Let
```math
c_j=u_j(p(u_j)-p(u_{j+1})),\qquad C_0=\sum_{j=1}^{s/2}c_j.
```
Set $`N_j=N=30s^2`$ except in the last pair, where $`N_{s/2}=N+C_0`$. The pair count is even, and the final drift is negative, so the bridge drifts cancel exactly. Also $`\sum_j|c_j|\le3s^2`$: every non-wrap bridge has slope difference at most three, and the wrap contributes at most $`s^2`$. All repetition counts are positive. Within a pair the successive heights of each of its columns are strictly monotone. Different pairs use disjoint columns. Hence there is no state repetition except the required closure.

The heights used at a column form an integer interval $`I_x`$. Starting heights on odd pairs differ from zero by at most $`3s^2`$ and those on even pairs differ from $`N`$ by at most $`3s^2`$. This follows by summing bridge drifts and cancelling the equal up and down repetitions before each pair. The last downward block ends at height $`-c_{s/2}`$ before the final bridge. Including the one-step offset to the other column of a pair, of absolute value at most $`s`$, gives
```math
[4s^2,N-4s^2]\cap\mathbb Z\ \subseteq I_x
\ \subseteq [-4s^2,N+4s^2]\cap\mathbb Z.
```

## Counting edges on the cycle support

For every ordered pair of columns $`x,w`$, if $`5s^2\le z\le N-5s^2`$ then the point from state $`(x,z)`$ and the line from state $`(w,z+x(p(x)-p(w)))`$ are both on the support. Indeed the height shift has absolute value at most $`s^2`$. These are distinct incidences for distinct triples $`(x,w,z)`$. Thus the support contains at least $`20s^4`$ edges. The number of states is at most $`s(38s^2+1)\le39s^3`$ and at least $`20s^3`$. The alternating cycle has two vertices per state. Its chord fraction is strictly greater than $`s/4-1`$, since
```math
\frac{e(G[V(C)])}{|V(C)|}-1
\ge \frac{20s^4}{78s^3}-1 > s/4-1.
```
In particular it meets the full $`1`$ chord-fraction target when $`s\ge8`$. No numerical search is needed to produce the route.

## Embedding after the balancing trim

For $`q\ge80`$ take $`s=4\lfloor q/40\rfloor`$, so $`q/20\le s\le q/10`$, and translate all heights by $`\lfloor q^2/2\rfloor`$. Intercepts now lie between $`\lfloor q^2/2\rfloor-4s^2`$ and $`\lfloor q^2/2\rfloor+34s^2`$, hence are in $`[1,q^2]`$. Point heights are in that range plus a nonnegative term $`xp(x)\le s^2`$. They satisfy $`qx+1\le y\le x+q^2`$ at each used column, so every such point is incident with all $`q`$ available slopes in the original grid.

The balancing trim keeps the $`q^3`$ highest-degree points. It cannot discard a degree-$`q`$ point: across the original grid exactly
```math
\sum_{x=1}^q(q^2-(q-1)x)=(q^3+q)/2\le q^3
```
points have degree $`q`$. The cycle and every induced edge on its support therefore survive any ties in that trim. Its length is $`\Theta(q^3)`$ and its chord fraction is $`\Omega(q)`$ as $`q\to\infty`$. This does not make a claim about arbitrary additional vertex deletions or arbitrary real point–line arrangements.

The geometric construction is consequently an obstruction to inferring a density bound from holes alone, **not** a candidate counterexample to the [Hamburger–Szegedy conjecture](https://www.erdosproblems.com/642). The general conjecture remains open.
