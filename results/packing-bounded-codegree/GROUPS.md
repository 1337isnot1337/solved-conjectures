# The large-order range with common neighbors

Here we prove [Theorem 1](PROOF.md) for $`n\ge 2D^5`$. We give a modification of the repository's proof of [Allen–Böttcher–Skokan–Sudakov's triangle-free packing question](https://github.com/1337isnot1337/solved-conjectures/issues/1455). We use the following precise version of that argument.

- [P, main proof](https://github.com/1337isnot1337/solved-conjectures/blob/be454a8d3bb770575fd87cf1db951fccd922e254/research/abss-triangle-free-packing/PROOF.md), including the definitions and recurrences of Sections 2–6.
- [C, one-round concentration](https://github.com/1337isnot1337/solved-conjectures/blob/be454a8d3bb770575fd87cf1db951fccd922e254/research/abss-triangle-free-packing/CONCENTRATION.md).
- [M, fractional matching and completion](https://github.com/1337isnot1337/solved-conjectures/blob/be454a8d3bb770575fd87cf1db951fccd922e254/research/abss-triangle-free-packing/COMPLETION.md).

We adopt **P's notation in this file**. Its row graph $`H`$ is the graph with bounded triple intersections, its $`d`$ is our $`D`$, and its forbidden graph $`F`$ has maximum degree at most $`10^{-14} n\log d/d`$. The latter satisfies the original bound in P. All asymptotics hold for fixed $`t`$ as $`d`$ tends to infinity.

## 1. Which edges require control

For each vertex $`x`$ of the row graph let $`a(x,y)`$ count common neighbors of $`x,y`$ in the original graph. Then

```math
 \sum_{y\in N(x)}\binom{a(x,y)}2\le t\binom d2 .
```

Indeed a pair of distinct neighbors of $`x`$ and $`x`$ itself have at most $`t`$ common neighbors. Call an edge exceptional if $`a(x,y)>d^{3/4}`$. At each vertex there are $`O_t(d^{1/2})`$ exceptional edges.

Use the groups, parameters, probability distributions, acceptances and weight updates of P unchanged. In particular

```math
 B=d^3,\quad K=d^{1/10000},\quad
 \rho=d^{-0.01},\quad\theta=d^{-1/8},\quad
 L=d^{0.02},\quad\eta=d^{-0.19},\quad q=10^{-12}\log d/d .
```

All edges participate in the process. The only changes to the statistics in P, Section 5, are to track $`D_{xy}`$ only on nonexceptional edges and to sum only over nonexceptional edges in $`J_{Ai}`$, keeping its original denominator. The latter change can only decrease its initial value.

## 2. Correcting the edge product

The first product estimate in P, Section 4, now only concerns a nonexceptional edge $`xy`$. Given the state, its two cell survival events $`S_{xi},S_{yj}`$ depend on independent proposal variables except at common neighbors. For each common proposer $`z`$ put $`a=a_{zi}`$, $`b=a_{zj}`$ and let $`v`$ be the conditional probability, given that $`z`$ proposes, of a label forbidden to both cells. The factor this proposer contributes to the ratio of joint to separate survival probabilities is

```math
 \frac{1-\theta(a+b-v)}{(1-\theta a)(1-\theta b)}
 \le 1+\frac{\theta v}{(1-\theta)^2},
 \qquad v\le \min(a,b)\le L/d .
```

Consequently the product of ratios is at most

```math
 \exp(O(\theta L d^{-1/4}))=1+O(\theta^2L).
```

The removal correction in that estimate still applies. Each specified object is removed with probability at least $`\theta-\theta^2(1+L)`$. Failure of either cell through a proposal different from the one witnessing removal costs at most $`2\theta^2L`$ in joint probability by independence of the proposals, dropping any acceptance requirement for this upper bound. The witness itself costs at most $`2\theta L/d`$ for a specified row or $`64\theta K/(\rho B)`$ for a specified label, because each vertex has at most one neighbor in any one group. Simultaneous removal of two objects costs at most $`\theta^2+32\theta K/(\rho B)`$. Thus for the two or three objects specified in P, the probability of joint survival lost to removals is at least $`s\theta-O(\theta^2 L)`$, where $`s`$ is the number of objects. Dividing by the separate survival probabilities, whose product is at most one, and omitting the deterministic cutoffs for an upper bound, gives the required factor $`1-s\theta+O(\theta^2L)`$.

The second product in P involves two labels at the same row. Its proof already uses the joint survival probability at every neighbor and applies unchanged. All first-moment estimates in P, Section 3, use just one cell at a time. In the potential upper estimate on survival, $`g(w)/w`$ is decreasing and $`g(w)\ge0`$ at every retained weight, so the same upper bound applies if the next update cuts the entry off.

## 3. Rejections around a vertex

In C, Section 3, take $`U=N_R(x)`$. The proposal count and the collision estimate are unchanged, since the members of $`U`$ lie in distinct groups. For conflicting proposals involving a neighbor outside $`U`$, expose the proposals outside $`U`$ as in C. This also works for a directed cut from $`U_1`$ to $`U_2`$, for any disjoint subsets of $`U`$, by exposing $`U_2`$ and counting conflicts at proposers in $`U_1`$.

In detail, for a fixed such cut the number of incidences from the source side to proposers on the exposed side is at most $`2\theta d^2`$ except with probability $`\exp(-\Omega(\theta d))`$. This is the weighted independent-indicator bound in C, since the incidence weights are at most $`d`$ and sum to at most $`d^2`$. On a good exposure, the source conflict indicators are independent and their conditional mean sum is at most $`2\theta^2 d L=2d^{0.77}`$. This uses the bound $`\theta L/d`$ per exposed incidence. The same argument works for the cut from $`U`$ to all its outside neighbors.

Give the members of $`U`$ distinct binary names of length $`\lceil\log_2 d\rceil`$. Take both directions of each bit cut and also the outside cut. Each possible conflict at a proposer in $`U`$ is included. By Chernoff's inequality each of these $`O(\log d)`$ counts is at most $`d^{0.78}`$ except with probability $`\exp(-\Omega(d^{0.78}))`$ plus the exposure failure probability. Their sum is $`o(d^{0.79})`$. This proves the same $`4d^{0.79}`$ rejection bound as in C, with the required failure probability.

The other parts of C hold for the modified statistics. In Section 1 the bounds are sums of absolute influences of proposals, and dropping the terms of a fixed edge set preserves every counting bound used there. In Section 2 independence of the closed-neighborhood tuples comes from mutual distance at least three **within the group**. Edges between neighbors in different groups do not affect this fact. Sections 4 and 5 use only the numbers of terms, the rejection estimates and the dependency radius. These bounds are unchanged. In particular all the recurrences in P, Section 5, hold simultaneously with the stated errors for the modified statistics.

## 4. Paying for exceptional edges

The upper bounds for the new $`D_{xy}`$ and $`J_{Ai}`$ in P, Section 6, follow by their original recurrences. We must still control the contributions of all edges to the row and column potential losses. For each row $`x`$ and label $`i`$ the exceptional part of $`h_{xi}`$ is at most

```math
 O_t(d^{1/2})L/d=O_t(d^{-0.48}).
```

Thus either normalized loss sum in P, before multiplying by $`2\theta/\log K`$, gets an additional term at most $`O_t(Kd^{-0.48})=o(p^2 d q)`$, where $`p\ge\rho/2`$. This bound is pointwise before averaging, so also applies to a fixed column across its group. We can use $`321p^2dq`$ and $`161p^2dq`$ for the two sums in place of $`320p^2dq`$ and $`160p^2dq`$. The potential lower bound $`0.995`$ remains valid since $`642dq/\log K=642\cdot 10^{-8}`$ and $`T\eta/p_T=o(1)`$ in P's notation.

Nothing else in the induction depends on the edge products. The column-product bound, fractional matching and final completion in M use the entire remaining graph, with no triangle restriction. The cross edges between groups are still matchings and all remaining degree tests included exceptional edges. Hence the completed bijection avoids every conflict.
