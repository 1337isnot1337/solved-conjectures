# Cycle conditioning

Continue in the configuration model of [the moment calculation](MOMENTS.md). Let $`C_j`$ be the number of unoriented cycles of length $`j`$, counting loops for $`j=1`$ and unordered pairs of parallel edges for $`j=2`$. Edges are distinguishable, and for lengths at least two the vertices of a cycle are distinct. Put

```math
 \lambda_j=\frac{3^j}{2j},\qquad a_j=\mathop{\mathrm{tr}} W^j,\qquad \delta_j=a_j-1 .
```

We have $`a_1=0`$, $`a_2=12(3/10)^2=27/25`$, and $`a_j>0`$ for every $`j\ge2`$. A closed walk of any such length on four colors with consecutive colors different has positive transition weights. From the [spectrum](MOMENTS.md#covariance-and-the-cycle-matrix), $`|\delta_j|\le11(1/\sqrt{20})^j`$. In particular $`\sum_j\lambda_j|\delta_j|`$ and $`\sum_j\lambda_j\delta_j^2`$ converge.

## Cycle counts under two measures

Under the ordinary configuration law the counts of any fixed initial segment of lengths tend jointly to independent Poisson variables with means $`\lambda_j`$. Under the law with density $`X_n=Y/\mathbb E Y`$ relative to it, the corresponding means are $`\lambda_j a_j`$. Here $`Y`$ is the count with the individual color windows in [the moment calculation](MOMENTS.md).

We verify both claims by joint factorial moments. For a specified ordered family of disjoint cycle lengths with $`b`$ vertices total, the number of ways to choose vertices in order and two ordered half-edges at each vertex, then forget rotations and directions within each cycle, is

```math
 (n)_b\,12^b\prod_{\rm cycles}\frac{1}{2j},
```

with falling factorial notation. The convention applies to loops and double edges as well. The ordinary probability of the prescribed matches is $`\prod_{i=0}^{b-1}(4n-2i-1)^{-1}`$. The product tends after multiplication to the required product of means. For overlapping distinct cycles, a fixed union with $`v`$ vertices and $`e`$ edges has $`O(n^v)`$ placements and probability $`O(n^{-e})`$. In a component with two distinct cycles $`e`$ exceeds $`v`$, and elsewhere $`e\ge v`$, giving a negligible total.

For the second measure, equivalently sample a configuration together with one counted coloring, uniformly from such pairs. Conditional on the empirical law of its vertex states, the states are uniformly assigned to labeled vertices. Indeed the number of compatible matchings depends only on the directed counts. Given the assignment, match opposite half-edge types by uniform independent bijections.

The empirical state law approaches the uniform law. Outside any fixed neighborhood of it the probability is exponentially small by [(3) in the moment calculation](MOMENTS.md#exponential-maximum) and its strict maximum. This remains negligible even after multiplication by any fixed power of $`n`$. In a small enough neighborhood all directed counts are bounded below by a positive constant times $`n`$. The same overlapping-cycle estimate follows from the bijections. At finitely many distinct vertices the state law is sampling without replacement, tending to independent uniform states.

For a single cycle use a cyclic color sequence $`c_1,\ldots,c_j`$ with adjacent colors distinct. In a uniform state, the probability of the required color and the two specified half-edge letters at position $`i`$ is

```math
 \frac{1}{12}W_{(c_{i-1},c_i),(c_i,c_{i+1})}.
```

The factor $`1/12`$ specifies the center and the previous letter. The transition specifies the next one. Conditional on compatible states, the matching probability for $`b`$ prescribed pairs is the product of inverse falling factorials of the directed counts, with orders summing to $`b`$. It is asymptotic to $`(12/(4n))^b`$ as the empirical law approaches uniform. These rescaled probabilities are bounded in the chosen neighborhood. Hence summing the limiting transition products over colors multiplies each ordinary cycle mean by $`\mathop{\mathrm{tr}} W^j`$. A loop is impossible in a proper coloring. For disjoint cycles the products separate. This proves convergence of all fixed joint factorial moments and hence the Poisson claims.

## Exhausting the second moment

Here are details of the small-subgraph conditioning step, including the zero factor from loops. Let $`P_j`$ be independent Poisson variables of means $`\lambda_j`$ and, with $`0^0=1`$, put

```math
 F_L(t_1,\ldots,t_L)=
 \prod_{j\le L} a_j^{t_j}\exp(-\lambda_j\delta_j).
```

This is the density of the second limiting count law relative to the first through length $`L`$. Under the first law its mean is one and its second moment is $`\exp(\sum_{j\le L}\lambda_j\delta_j^2)`$. The variables $`F_L(P)`$ form a bounded-in-second-moment martingale and converge in mean square to $`F_\infty(P)`$. The infinite product converges absolutely in logarithms except for the possible zero factor at length one, since $`\sum_{j\ge2}\lambda_j|\log a_j|`$ converges.

By the two moment formulas,

```math
 \lim_n \mathbb E X_n^2
 =\exp\left(\sum_{j\ge1}\lambda_j\delta_j^2\right)=\mathbb E F_\infty(P)^2.
```

For a bounded function $`B`$ of the first $`L`$ counts, the two Poisson limits give

```math
 \lim_n\mathbb E\big(X_n-B(C)\big)^2
 = \mathbb E F_\infty(P)^2
 -2\mathbb E[F_L(P)B(P)]+\mathbb E B(P)^2
 =\mathbb E\big(F_\infty(P)-B(P)\big)^2.
```

Take $`L`$ large, then truncate $`F_L`$ at a large constant for $`B`$. The right side becomes arbitrarily small. Since $`B(C)`$ converges jointly with any fixed initial cycle counts to $`B(P)`$ and those limiting counts, this approximation proves joint convergence of $`X_n`$ and those counts to $`F_\infty(P)`$ and the Poisson counts. This argument uses only bounded truncations when applying convergence of the finite cycle vectors.

## Conditioning on simplicity

The event $`C_1=C_2=0`$ has limiting probability $`e^{-\lambda_1-\lambda_2}>0`$ and is precisely simplicity. Every labeled simple quartic graph is represented by $`(4!)^n`$ matchings. Thus conditioning gives the uniform simple graph and the limit with $`P_1=P_2=0`$. Multiplying by

```math
 \lim_n\frac{\mathbb E Y}{(5/3)^n}
 =\exp\left(\sum_{j\ge1}\lambda_j\delta_j\right)
```

cancels all deterministic factors. The limit is exactly $`\prod_{j\ge3}a_j^{P_j}`$, strictly positive almost surely. Bounded second moments of $`X_n`$ imply uniform integrability, also after conditioning on simplicity. Finally $`Z-Y\ge0`$ has expectation $`o((5/3)^n)`$ even after this conditioning. Thus the [theorem's distribution and first-moment statements](README.md) hold for the unrestricted count $`Z_n`$.

Convergence to a strictly positive variable implies that the probability of zero four-colorings tends to zero. The expected number of three-colorings still tends to zero after conditioning, by the exponential bound proved earlier. Markov's inequality excludes three or fewer colors with probability tending to one. This proves the theorem.
