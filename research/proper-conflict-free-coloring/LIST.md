# The list extension of proper h-conflict-free coloring

[Cranston, DS25 v3, Section 5.3, after Conjecture 47](https://www.combinatorics.org/ojs/index.php/eljc/article/download/ds25/pdf/#page=33) asks for the sharp bound with arbitrary lists. There need not be a split of the color universe giving two prescribed palette sizes at every vertex. We replace the [common-palette argument](PROOF.md) by one random process using individual lists.

**Theorem.** There are absolute $`b,\gamma,C>0`$ such that for every finite simple graph of sufficiently large maximum degree $`\Delta`$ both statements hold.

1. For any integer $`1\le h\le b\sqrt\Delta`$ and arbitrary lists of size $`h\Delta+1`$, there is a proper coloring from the lists giving each vertex $`v`$ at least $`\min\{h,d(v)\}`$ singleton colors in its open neighborhood.
2. For arbitrary lists of size $`\Delta+1`$ there is a proper coloring from the lists giving at least $`\gamma d(v)`$ singleton colors in the open neighborhood of every $`v`$ with $`d(v)\ge C\log\Delta`$.

The first assertion includes each fixed positive $`h`$ for all sufficiently large $`\Delta`$. Equal lists give the ordinary problem. The second assertion is a list strengthening of the minimum-degree conclusion in [Applications](APPLICATIONS.md).

## Partial list coloring lemma

The [partial coloring lemma](PROOF.md#partial-coloring-lemma) holds with arbitrary lists of size $`Q`$, with possibly different absolute constants. More explicitly, take a graph $`F`$ of maximum degree at most $`Q`$ and lists $`A_x`$ of size $`Q`$. For all sufficiently large $`Q`$, suppose

* tests $`T`$ have sizes $`C\log Q\le |T|\le Q`$, with each vertex in at most $`Q`$ tests,
* small sets $`B'`$ have sizes at most $`L\le Q`$, each vertex is in at most $`M\le Q`$ of them and $`ML^4\le\xi Q^2`$.

Here $`C,\xi>0`$ are absolute. There is a proper partial coloring from the lists such that every small set contains at most one equal pair and each test has at least

```math
 \#\{\text{uncolored vertices in }T\}+\gamma|T|
```

singleton colors, for an absolute $`\gamma>0`$. An equal pair consists of two distinct vertices colored alike.

### Outline

* The [first trial and later rounds](PROCESS.md) leave few holes. At a flexible vertex the number of available colors has an extra term late in the process.
* [Comparison with random injections](BLOCKS.md) gives a constant fraction of singletons quite late in any test with few flexible vertices.
* We bound how many of these singletons survive. When there are many flexible vertices we start tracking earlier but benefit from their extra available colors. In both cases we can afford all remaining holes and erasures.

## Survival

Use the [process parameters](PROCESS.md#parameters-and-two-kinds-of-vertices). Fix a test $`T`$ of size $`s`$. Write $`f`$ for its fraction of flexible vertices. Use the schedule, first-trial and availability estimates of [the process](PROCESS.md) for the test, its two kinds of vertices and the neighborhoods of its vertices. The probability of any such failure is $`e^{-\Omega(s)}`$. In particular (2) there gives at least $`Qg_x(t)`$ available colors for each proposal of $`x\in T`$ at a round with upper endpoint $`t`$.

If $`f\ge1/100`$, start just after the first trial, at $`t_0=1`$, with at least $`\alpha s/4`$ singleton colors. Otherwise start at $`t_0=p`$ with at least $`s/20`$ by [(3)](BLOCKS.md). Include failure of the corresponding starting bound in the $`e^{-\Omega(s)}`$ exceptions. Fix the history to this point and the whole schedule, subject to the indicated initial and starting estimates. The available-color bound holds for every continuation. No condition is imposed on future proposals.

Track the colors that are singletons at the starting time. Delete a tracked color on any subsequent proposal of that color inside $`T`$, even if the proposal is discarded. A remaining color is certainly still a singleton. Expose the subsequent proposals in round order, breaking ties by a fixed ordering. Inside a round there is no update to availability until all proposals are made.

For the $`i`$-th subsequent proposal in $`T`$, at vertex $`x`$ in the round with upper endpoint $`t`$, put

```math
 u_i=\frac{1}{Qg_x(t)} .
```

Write $`W_i`$ for the number still tracked after $`i`$ proposals in $`T`$. The conditional probability of losing one given all the preceding exposures is at most $`u_i W_{i-1}`$. Let $`Z_i`$ be the change in $`W`$ minus its conditional expectation. Thus $`|Z_i|\le 1`$ and

```math
 W_i\ge (1-u_i)W_{i-1}+Z_i .
```

There are $`m\le s`$ steps. The factors $`u_i`$ are determined by the schedule and the graph. Iterating and applying Azuma to $`\sum_i Z_i\prod_{j>i}(1-u_j)`$ gives

```math
 W_m\ge W_0\prod_{i=1}^m(1-u_i)-\varepsilon s \tag{5}
```

except with probability $`e^{-\Omega(s)}`$. Proposals outside the test can be included with zero martingale increments. Since $`u_i\le 2/(\varepsilon Q)`$ and $`s\le Q`$, the product is at least $`\exp(-\sum_i u_i-o(1))`$ uniformly as $`Q`$ grows with the constants fixed.

### Few flexible vertices

For $`t_0=p`$ use $`g_x(t)\ge(1-3\alpha)t`$ everywhere. At most $`(1+\varepsilon^2)ws`$ test vertices propose in the interval $`(t-w,t]`$. By the upper endpoint choice,

```math
 \sum_i u_i \le
 \frac{1+\varepsilon^2}{1-3\alpha}\int_\varepsilon^p\frac{dt}{t}
 \le \log(p/\varepsilon)+o_a(1)
```

where the last error tends to zero as $`a`$ tends to zero, since $`\alpha\log(1/\varepsilon)\to0`$. For small $`a`$ and then large $`Q`$ the product in (5) is at least $`\varepsilon/(2p)`$. Thus $`W_0`$ times the product is at least $`250\varepsilon s`$.

### Many flexible vertices

For $`t_0=1`$, each round has at most $`(f+\varepsilon^2)ws`$ flexible test vertices and at most $`(1-f+\varepsilon^2)ws`$ rigid ones. For flexible vertices at $`t\le1/2`$ we have $`g_x(t)\ge(1-3\alpha)(t+\lambda)`$. Again bounding the sum by integrals gives

```math
 \sum_i u_i\le
 \frac{(1-f+\varepsilon^2)\log(1/\varepsilon)
 +(f+\varepsilon^2)\big(\log 2+
 \log((1/2+\lambda)/(\varepsilon+\lambda))\big)}
 {1-3\alpha}.
```

The expression in parentheses multiplying $`f+\varepsilon^2`$ is at most $`\log(2/\lambda)\le0.004\log(1/\varepsilon)`$ since $`\lambda=\alpha^3`$ and $`\varepsilon=\alpha^{1000}`$. Thus for $`f\ge1/100`$ and small $`a`$ the whole bound is at most $`0.992\log(1/\varepsilon)`$. The initial count times the product in (5) is at least

```math
 (\alpha s/8)\varepsilon^{0.992}
 =(\alpha^{-7}/8)\varepsilon s
 \ge 250\varepsilon s .
```

In both cases at least $`249\varepsilon s`$ singletons survive except with probability $`e^{-\Omega(s)}`$. Before any erasures the process also leaves at most $`3\varepsilon s`$ holes, with the same form of failure bound.

## Erasures

Choose a constant integer $`J`$ with $`(1-\varepsilon/2)^J\le\varepsilon^2`$. At every vertex $`x`$ pre-sample a set $`P_x`$ consisting of its first-trial draw and its first $`J`$ later tape entries, including unused draws. These sets are independent over vertices. Each has size at most $`b_0=J+1`$, and contains any given color with probability at most $`b_0/Q`$.

Erase the colors of vertices whose later proposal needed more than $`J`$ draws. On the availability conditions used above each such failure has conditional probability at most $`\varepsilon^2`$ given the previous exposures. For the specified test, at most $`\varepsilon s`$ such erasures are needed, with failure probability $`e^{-\Omega(s)}`$, by Azuma's inequality on the centered indicators. Here one exposes the tapes in round order, conditioning on the first trial and schedule but not on singleton survival. All remaining colors belong to their respective sets $`P_x`$.

Apply the [disjoint certificate estimate](PROOF.md#erasing-double-collisions) with $`\varepsilon`$ in place of the parameter there and

```math
 \xi=\frac{\varepsilon}{2 e b_0^4}.
```

Indeed the two pairs of a certificate have intersecting proposal sets on each pair with probability at most $`b_0^4/Q^2`$, including when they share a vertex, by conditioning on the shared set. No common palette was used in this estimate. The event that our test meets the supports of $`\lceil\varepsilon s\rceil`$ present certificates with disjoint supports has probability at most $`2^{-\lceil\varepsilon s\rceil}`$. This estimate is unconditional.

## Simultaneous choice

Take one bad event per test for any of the following outcomes.

* Fewer than $`249\varepsilon s`$ singletons or more than $`3\varepsilon s`$ holes before erasures.
* More than $`\varepsilon s`$ erasures for long tapes.
* The disjoint certificate event above.

Each probability is at most $`e^{-\Omega(s)}`$. The events use only the actual process and the proposal sets. In particular they do not use the ideal injections or the comparison coupling.

For counting dependencies only, add clique edges on tests and small sets. This gives maximum degree at most $`Q+2Q^2`$. Each vertex has an independent array including its first trial, time and tape. The first trial uses one neighborhood. A later round uses at most two further graph steps for previous colors and competing proposals. Testing certificates requires only small sets meeting the test. Thus each event uses arrays within a fixed radius of a chosen member of its test. At most $`Q`$ events have any given chosen member. The number of events sharing variables with a given one is polynomial in $`Q`$ with absolute exponent. The symmetric Lovász local lemma now applies for $`s\ge C\log Q`$ with large enough absolute $`C`$, and $`Q`$ sufficiently large.

In a successful outcome, after the long-tape erasures, erase all vertices on an inclusion-maximal collection of disjoint present certificate supports. As in the [common-palette proof](PROOF.md#simultaneous-choice-and-completion-of-the-lemma), no small set retains two equal pairs, and fewer than $`4\varepsilon s`$ more positions per test are affected. One erasure loses at most one singleton. Each test has at least $`244\varepsilon s`$ singletons and at most $`8\varepsilon s`$ holes. This proves the partial list coloring lemma with $`\gamma=\varepsilon`$.

## Deductions

For the second theorem assertion take $`Q=\Delta`$, using the large neighborhoods as tests, as in [Theorem 1](APPLICATIONS.md). Use any $`Q`$ colors of each list in the lemma and the full lists in the greedy completion. At most $`Q`$ colors are forbidden by colored neighbors. Each new assignment destroys at most one existing singleton per incident test.

For the first assertion take $`Q=h\Delta`$ and use exactly the [auxiliary graph, small sets and tests](APPLICATIONS.md#the-auxiliary-graph) of Theorem 2 there, with the new constants. The conditions on $`L`$ and $`\Delta L^4`$ hold as before by choosing $`b`$ small. Use any $`Q`$ colors per list at the partial step. In the completion of the high-degree vertices inequality (4) of that proof bounds the number of forbidden colors by $`Q`$, including at most $`h`$ per incident small set. On the low-degree vertices the designation and protection argument also forbids at most $`Q`$ colors per step. Each vertex has its own list of $`Q+1`$ colors, so both completions go through unchanged. This proves both assertions.

[Source, scope and checks](LIST-AUDIT.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1832)
