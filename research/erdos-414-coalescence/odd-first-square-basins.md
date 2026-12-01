# Counting odd starts by their first square

For each positive odd $s$, let $B_s$ consist of the odd starting integers whose **first** square on the trajectory of $h(n)=n+\tau(n)$ is $s^2$. Include $s^2$ itself. Its size $b_s$ is computable using only integers up to $s^2$. These sets are disjoint. For an integer $Y$ put

```math
 P(Y)=\lceil Y^2/2\rceil-\sum_{s\le Y,\ s\text{ odd}} b_s,
 \qquad B=\min_{q>1}(2^q-1)/(q-1)=2.98820\ldots .
```

Thus $P(Y)$ counts odd starts up to $Y^2$ that have still avoided squares on leaving that range. It counts both later hits and permanent avoidance. The distinction matters for coalescence. The identity $h(2u)=2h(u)$ holds for odd $u$. If an orbit from an odd start $n$ never meets a square, its double stays $2\pmod4$ forever, giving the explicit disjoint pair $(n,2n)$. [Szczupak, §1](https://doi.org/10.5281/zenodo.22757690)

## A sufficient finite-count criterion for the parity obstruction

If $P(Y)=o(Y^2/(\log Y)^B)$ along any unbounded sequence of integer cutoffs, every odd orbit hits an odd square. Indeed a permanently odd orbit crosses $[Y^2/2,Y^2]$ in $\gg Y^2/(\log Y)^B$ steps for every sufficiently large $Y$, by the uniform passage bound. For example, start the estimate at the first point beyond $Y^2/2$, whose overshoot is $Y^{o(1)}$, and use a subinterval of length $Y^2/4$. Every one of these distinct starting points belongs to the count $P(Y)$. [Passage bound](orbit-passage.md)

The **full coalescence conjecture** is equivalent to the conjunction of the following two assertions.

1. All pairs of starts divisible by four coalesce.
2. Every odd start eventually reaches an odd square.

Necessity of the second follows from the disjoint doubled path. For sufficiency, an odd start reaches an odd square and then an even integer. From $2u$ with $u$ odd, doubling the odd trajectory from $u$ takes it to twice its first odd square, whose successor is divisible by four. Thus every starting value eventually reaches a multiple of four. The first assertion now gives the desired merger for every pair. In particular the first assertion together with the displayed smallness condition on $P(Y)$ suffices for the full problem.

## What a large unabsorbed count would force

Suppose every odd orbit does reach a square. At least one of the following must then hold:

- There are infinitely many odd $s$ with $b_s\gg s^2/(\log s)^B$, using a single positive constant along that sequence.
- The pending count satisfies $P(Y)=o(Y^2/(\log Y)^{B-1})$ as $Y\to\infty$.

To prove this, first note that **only $O(\log Y)$ distinct future squares** can be the first square of a start counted in $P(Y)$. Choose an integer cut $z$ between $Y^2+Y/4$ and $Y^2+Y/2$ at which $O(\log Y)$ edges cross from below $z$ to at least $z$. Such a cut exists by averaging. Each source contributes to at most $\tau(n)$ cuts, and all contributing sources are in $[Y^2,Y^2+Y]$ for large $Y$ by the maximal divisor bound. Shiu's bound on this interval gives a total $O(Y\log Y)$. There is no square between $Y^2$ and the cut. Every path from a counted start to a finite first square beyond $Y^2$ crosses the cut. Paths using the same endpoint share the remainder of their route. [Li's crossing lemma](https://arxiv.org/abs/2606.17926) · [Shiu's Theorem 1](https://doi.org/10.1515/crll.1980.313.161)

If any such receiving square has $s>2Y$, its trajectory traverses a subinterval of $[s^2/2,s^2]$ of length $s^2/4$ before absorption. Every vertex in that passage belongs to $B_s$. The passage bound gives $b_s\gg s^2/(\log s)^B$ with an absolute constant. If the first alternative fails, $b_s=o(s^2/(\log s)^B)$, so all receiving roots for large $Y$ lie between $Y$ and $2Y$. Their total mass is at most $O(\log Y)\max_{Y\lt s\le2Y,\ s\text{ odd}}b_s=o(Y^2/(\log Y)^{B-1})$. This proves the dichotomy. The two exponents in this note differ by one because unresolved starts can leave through several crossing endpoints.

## A lower bound on genuinely old arrivals

Even without a size assumption, universal escape from odd starts implies

```math
 \limsup_{s\to\infty,\ s\text{ odd}}
 \frac{\#\{n\in B_s:n\lt(s-1)^2\}}{s}\ge1 .
```

In particular, arbitrarily large odd squares must receive at least $(1-o(1))s$ distinct starts from below the previous square before those starts hit any other square. If $b_s/s$ is unbounded, this is immediate since $[(s-1)^2,s^2]$ has exactly $s$ odd integers. Otherwise assume $b_s\le M s$ for all large odd $s$. If a start at or below $Y^2$ first hits $s^2$ for $s>Y$, then $s\le2Y$ for large $Y$ by the far-root passage estimate. In fact $s-Y\ll_M(\log Y)^B$. For $s>Y$ the distance $D=s^2-Y^2$ is at least $Y$; the path crosses a subinterval of $[Y^2,s^2]$ of length $D/4$ after passing its midpoint, with entry overshoot $s^{o(1)}$. Hence $b_s\gg D/(\log s)^B$, proving the root-distance claim.

The odd starts up to $Y^2$ whose finite first root is beyond $Y$ now number $O_M(Y(\log Y)^B)$. Under universal escape this bounds the entire $P(Y)$. Subtracting the resulting first-square counts at $Y$ and $Y+H$ gives, for $(\log Y)^B=o(H)$ and $H\le Y$ with integer endpoints,

```math
 \sum_{Y\lt s\le Y+H,\ s\text{ odd}} b_s
       =YH+H^2/2+O_M(Y(\log Y)^B).
```

The sum of $s$ over these same odd roots is $YH/2+H^2/4+O(Y)$. Subtract at most this much for the starts in each final square interval. The remaining old arrivals have weighted average at least $1-o(1)$ when their counts are divided by $s$, proving the claim even in each such root window under the linear size bound.

Conversely, suppose that for some $0<\eta<1$ and every sufficiently large odd $s$, at most $(1-\eta)s$ members of $B_s$ are below $(s-1)^2$. Then $b_s\le(2-\eta)s$. The count of later **finite** hits from below $Y^2$ is still $O(Y(\log Y)^B)$ by the root-distance argument, which made no use of universal escape. The odd starts that never hit a square therefore number at least $(\eta/4-o(1))Y^2$ up to $Y^2$. Each supplies a disjoint pair with its double. No such upper bound on the actual old arrival counts is known here.

## Exact finite check

At $Y=8192$ the first-square basins through that cutoff contain 33,529,846 of the 33,554,432 odd starts, leaving $P(Y)=24,586$. The basin of $6931^2$ contains 633,055 odd starts. These count the first odd square even if the full trajectory would visit others later. To reproduce the counts, initialize mass one at each odd integer up to $Y^2$, scan upwards, retain the accumulated mass at each square, and otherwise pass it to $h(n)$ if that target is still in range. Direct forward iteration from every odd start confirmed all individual basin counts at cutoffs 21, 41 and 81. Among the 325 odd roots between 4096 and 8192 with an ancestor below the previous square in this forest, $P(s)$ ranged from 1 to 167, with median 20. The finite counts do not give an asymptotic estimate for $P(Y)$.
