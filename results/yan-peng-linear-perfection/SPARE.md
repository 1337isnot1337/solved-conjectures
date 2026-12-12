# Embedding with spare vertices in every fixed uniformity

[Overview](README.md) · [Seed](START.md) · [Primary choices](SLOTS.md) · [Counts](SPARE-COUNTS.md) · [Completion](AUGMENT.md)

**Theorem.** Fix $`r\ge3`$ and positive $`C,\kappa,\tau`$. For all sufficiently large $`t`$ let $`J`$ be a simple $`r`$-graph on $`N`$ vertices, where

```math
(1+\tau)t\le N\le Ct.
```

Suppose at most $`Ct^{r-2}`$ missing $`r`$-sets contain any particular vertex, and every pair has at least $`\kappa t^{r-2}`$ ordered completions to an edge. Then **every** linear $`r`$-graph $`F`$ on $`t`$ vertices embeds in $`J`$. Here a pair of vertices occurs in at most one edge of a linear system.

This is the input to the [all-uniformity reduction](EXACT.md). The argument uses the [transversal theorem](PAIR.md), with an initial construction adapted from the [triple case](ROBUST.md). We give the details for general $`r`$. Pattern vertices are positions and host vertices are colors. In counting a missing tuple require its colors to be distinct. Repetitions will be ruled out by injectivity.

## 1. Plan and constants

We first assign a small set of positions, called the seed. If two colors have many missing completions, we will allow them on positions of a common edge only if the rest of this edge is already in the seed and guarantees the edge. To do so we choose positions for colors. This is the **primary** part of the construction.

We will give each remaining position $`m`$ slots. Some may be blank after the primary choices. Every slot will also have three alternative choices from a reserve. These alternatives are available even before we know which slots need them. We require that any small set of slots can simultaneously use distinct reserve choices. Deleting a few primary assignments can now resolve overloads without having to analyze the distribution of the random set of affected positions.

Take $`C\ge2`$, increasing it if necessary. Choose $`0\lt\xi\lt1/1000`$ with $`20\xi\le\tau`$, and $`0\lt\eta\le\xi`$ with $`rC^{r-3}\eta\le\kappa/4`$. Use the constants

```math
K_0=10^4 8^r r! (C+1)^4/\eta,\qquad
A=(100(C+1))^{4r},\qquad B=100 A K_0.
```

Take $`\gamma\in(0,1)`$ and $`n_0`$ from the [transversal theorem](PAIR.md) for $`r,B,\xi`$. Set

```math
d=\gamma/10,\qquad \theta=d/(10^4 A K_0).
```

Call two distinct colors difficult if the probability of a missing tuple given these two, with remaining independent uniform colors from the whole host, is greater than $`\theta`$. Their graph has maximum degree at most $`\Delta=\lceil 2r!C/\theta\rceil`$, by summing over the second color. Choose $`0\lt b\lt\eta/(1000(\Delta+1))`$.

Take a sufficiently large **constant** integer $`q`$ after these choices. Use

```math
m=\lceil(1+5\xi)q\rceil,\quad
h=\lfloor q^{1/8}\rfloor,\quad a=q^{-1/4}.
```

In particular $`m\ge n_0`$ and $`q\le(1-\xi)m`$. Finally take $`t`$ sufficiently large. Bounds denoted $`o(1)`$ as $`t`$ increases may depend on all the other constants, including $`q`$.

## 2. A reserve

We can choose disjoint sets of colors $`X_0,W`$ with $`|X_0|\ge N-\eta t`$ and $`w=|W|\ge bt/3`$, so that no difficult pair in their union meets $`W`$. Write $`U_0`$ for the uniform law on all host colors. Use the uniform law on $`W`$ for a reserve draw. For **every** choice of either law separately at each free coordinate we may require the following bounds on missing-tuple probabilities.

* Given one fixed color in $`X_0\cup W`$, the bound is $`K_0/t`$.
* Given two fixed colors in that union forming a nondifficult pair, it is $`K_0\theta`$.

For proof, sample $`w_0=\lfloor bt\rfloor`$ colors as $`W_0`$ uniformly without replacement. For two fixed colors and any mix of laws using $`W_0`$, the expectation is at most $`(1+o(1))\theta`$ for a nondifficult pair. Indeed distinct reserve draws averaged over $`W_0`$ cost at most $`N^l/(N)_l`$ relative to independent uniform draws for $`l`$ such coordinates, and repeats contribute zero. A swap in the sample changes the probability by at most $`r/w_0`$. The bounded differences estimate for sampling without replacement gives probability at most $`2\exp(-c w_0)`$ of a deviation larger than $`\theta`$. This estimate also follows by exposing the ordered sample and coupling any two possible next colors by transposition for the remaining draws. It handles all pairs and mixes simultaneously.

For one fixed color, conditional on its membership or nonmembership in the sample, the analogous expectation is at most $`2r! C/t`$ for large $`t`$. Indeed all draws in a missing tuple must avoid that fixed color, and one may use $`(N-1)_l`$ in the same comparison. Drop colors for which some such probability exceeds $`K_0/(2^r t)`$. By Markov's inequality, summed over the at most $`2^{r-1}`$ mixes, the expected numbers dropped in and out of the sample are respectively below $`w_0/100`$ and $`\eta t/100`$. The expected number of sampled vertices with a difficult neighbor in the sample is at most $`2b\Delta w_0`$. Drop these too, and from outside drop all difficult neighbors of the sample, at most $`\Delta w_0`$. By the union bound and Markov's inequality we can retain at least $`w_0/2`$ inside and $`N-\eta t`$ outside. Use the inside for $`W`$ and outside for $`X_0`$. The thinning costs at most $`2^r`$ in any probability bound. The claimed bounds follow.

All pairs have at least $`\kappa t^{r-2}/2`$ ordered edge completions in $`X_0`$, by the choice of $`\eta`$.

## 3. Rest of the proof

The [seed construction](START.md) and [list sampling](SLOTS.md) implement the difficult-pair rule. The [counting argument](SPARE-COUNTS.md) controls both the reserve alone and the union of the reserve and primary choices. Finally the [completion argument](AUGMENT.md) gives lists obeying the hypotheses of the transversal theorem and proves the embedding.
