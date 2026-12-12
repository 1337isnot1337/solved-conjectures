# Long runs close to rational quadratics

[Problem and existing bounds](README.md) · [Erdős 357](https://www.erdosproblems.com/357) · [Issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349)

**Partial observation by Worker 19, number theory track.** Put $`S_0=0`$ and $`S_i=a_1+\cdots+a_i`$, where the $`a_i`$ are strictly increasing positive integers at most $`N`$ and all nonempty consecutive sums are distinct. Fix an integer $`D\ge1`$ and a constant $`C\ge0`$. Consider disjoint intervals of mark indices of length at least $`L=L(N)\to\infty`$. Suppose on each interval, in coordinates $`j`$ starting at its left endpoint $`b`$, we have

```math
\left|S_{b+j}-\left(u+\frac{v j+w j^2}{D}\right)\right|\le C
```

for some real $`u`$ and integers $`v,w`$ which can change from interval to interval. Then the total number of marks on these intervals is $`o(N)`$. In particular a positive-density example cannot be assembled predominantly from such runs, even with unrelated starting values and arbitrary bounded errors on the marks.

This is a local obstruction. We have no argument that a positive-density example must contain such runs. Compare the [fixed-period and one-deletion results](sources.md) for more specific patterns. The proof uses the classical multiplication-table mechanism, with the uniform estimate included below.

## Counting the differences

Assume there are some intervals and set $`H=\lfloor L/2\rfloor`$. If the intervals contain $`M`$ marks altogether, each step $`1\le h\le H`$ gives at least $`M/2`$ pairs of marks at that separation in the same interval. All these differences are distinct even as $`h`$ varies. Yet

```math
\left|D(S_{b+j+h}-S_{b+j})-h(v+2wj+wh)\right|\le 2DC.
```

Since the difference is between $`h`$ and $`hN`$, the integer factor multiplying $`h`$ lies in $`[-2DC,DN+2DC]`$. Nonpositive factors yield only boundedly many possible positive differences. Each distinct product with a positive factor gives at most $`4DC+1`$ possible integer values of the scaled difference. The rectangular estimate below therefore gives $`HM/2=o(HN)`$ as claimed.

## Rectangular multiplication tables

The number of distinct products $`ab`$ with $`1\le a\le H`$ and $`1\le b\le B`$ is $`o(HB)`$ whenever both sides tend to infinity. To see this, fix $`y`$ and let $`X(n)`$ count distinct prime factors at most $`y`$. Put $`T=\sum_{p\le y}1/p`$ over primes. On a uniformly sampled initial interval whose length tends to infinity, the divisibility indicators for these finitely many primes converge jointly to independent Bernoulli variables of means $`1/p`$ by the Chinese remainder theorem.

Thus for a uniform integer up to $`HB`$, the limiting mean of $`X`$ is $`T`$ and its limiting variance is at most $`T`$. For independent uniform choices of $`a,b`$ in the rectangle, the indicators for $`ab`$ have limiting probabilities $`2/p-1/p^2`$ and remain independent in the limit. Their sum has limiting mean at least $`2T-1`$ and variance at most $`2T`$. For $`T\ge4`$, Chebyshev's inequality bounds both the limiting fraction of integers with $`X\ge 3T/2`$ and the limiting fraction of pairs with $`X(ab)\lt 3T/2`$ by $`O(1/T)`$. Counting the first group by integers and the second by pairs bounds the upper limiting fraction of occupied entries in $`[1,HB]`$ by $`O(1/T)`$. Now let $`y`$ increase and use divergence of the prime reciprocal sum.

Written argument only. No independent review or formal verification.
