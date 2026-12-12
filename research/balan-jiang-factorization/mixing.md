# Orthogonal products of depth proportional to the squared logarithm

Here is the mixing estimate used in the [path construction](paths.md). Each step only mixes pairs. A single product controls exponentially many prescribed pairs at once. The sets must be fixed independently of that product.

**Lemma.** Let $`N=2^p`$ and fix $`0\lt\delta\lt1`$. There are positive constants $`C_1,c`$ depending only on $`\delta`$. Each step independently takes a uniform signed permutation, applies the orthogonal transformation

```math
 (a,b)\longmapsto ((a+b)/\sqrt2,(a-b)/\sqrt2)
```

on consecutive pairs, then takes another independent uniform signed permutation. Let $`U`$ be the product in time order of $`m=\lceil C_1p^2\rceil`$ steps. Given any two subsets of the real Euclidean unit ball with at most $`\exp(cN)`$ members each, with probability tending to one,

```math
 |\langle Ux,y\rangle|\le\delta
 \qquad\text{for every pair from the two sets}.
```

The failure probability bound is uniform in the sets. The proof first controls trajectories starting from flat vectors. A Gram matrix estimate then gives a conclusion for **all** inputs, including ones chosen after seeing the matrices.

## Counting large coordinates along a trajectory

Write $`U_t`$ for the product through step $`t`$, starting with $`U_0=I`$. A flat test of size $`s`$ has $`s`$ nonzero entries, each $`\pm1/\sqrt{s}`$. For any start time $`i\in\{0,\ldots,m-1\}`$ and flat test $`v`$ follow $`x_t=U_t U_i^T v`$ for $`0\le t\lt m`$. We go both forwards and backwards from $`i`$. The inverse steps have the same law, since the pair transformation is symmetric and the two signed permutations are independent.

For any dyadic $`1\le r\le N/256`$ let $`M_r(x)`$ count entries of modulus at least $`1/\sqrt r`$. With probability tending to one, simultaneously for all those $`r`$, all dyadic $`1\le s\le N/256`$, start times and flat tests,

```math
 \sum_{t=0}^{m-1} M_r(x_t)
 \le C\big(r+s+mr\sqrt{r/N}\big).
 \tag{1}
```

Here and below $`C`$ denotes absolute constants.

To prove this, consider one direction of time and one step starting from a unit vector $`x`$. The pairs of inputs form a uniform perfect matching. Call a pair a collision if both moduli exceed $`1/(8\sqrt r)`$, and let $`Z`$ count these collisions. Put

```math
 \Phi_r(x)=\sum_j\min(4r x_j^2,1).
```

For the output $`x'`$ we have

```math
 \Phi_r(x')-\Phi_r(x)\ge \tfrac12 M_r(x)-3Z .
 \tag{2}
```

Indeed, scale both entries of a pair by $`2\sqrt r`$, and write their moduli as $`a\ge b`$. On a noncollision $`b\le1/4`$. If $`a\ge2`$, both outputs have modulus greater than one and the gain is at least $`15/16`$. Otherwise the gain is still nonnegative. This is immediate by conservation of squared norm if neither output exceeds the cap. If the larger output exceeds one then $`a+b>\sqrt2`$, so $`(a-b)/\sqrt2\ge b`$, and the two capped squares pay for the input. A collision can lose at most two and contributes at most two to $`M_r`$. This proves (2).

At most $`64r\le N/4`$ input positions are eligible for a collision. Conditionally on the trajectory so far,

```math
 \mathbb E\binom Zl \le \frac1{l!}\left(\frac{C r^2}{N}\right)^l .
```

In fact a fixed collection of $`l`$ disjoint pairs occurs with probability $`1/((N-1)(N-3)\cdots(N-2l+1))`$. Use $`2l\le64r`$ and at most $`(64r)^{2l}/l!`$ candidate collections. Larger $`l`$ give zero. Expanding $`(1+(e^\theta-1))^Z`$ therefore bounds the conditional exponential moment by $`\exp(C(e^\theta-1)r^2/N)`$. Multiply these bounds by successive conditioning over at most $`m`$ steps.

With $`\theta=\tfrac12\log(N/r)`$, Markov's inequality gives, except with probability at most $`\exp(-10s\log(eN/s))`$,

```math
 \sum Z\le C\left(mr\sqrt{r/N}+
 \frac{s\log(eN/s)}{\log(N/r)}\right).
```

The quotient is $`O(r+s)`$. For $`r\le s`$ compare logarithms, and for $`r>s`$ use monotonicity of $`u\log(eN/u)`$ on $`(0,N]`$. There are $`2^s\binom Ns\le(2eN/s)^s`$ tests of size $`s`$. The union over both directions, all tests, times and scales has failure probability tending to zero. Finally $`0\le\Phi_r\le4r`$. Sum (2) separately in the two directions and allow up to $`r`$ large entries at each final time. This gives (1).

## Flat tests and arbitrary inputs

For a unit vector $`x`$ write $`|x|_{(j)}`$ for the decreasing list of moduli, $`h_s(x)`$ for the Euclidean norm on the first $`s`$ ranks, and

```math
 g_s(x)=\frac1{\sqrt s}\sum_{j=1}^s |x|_{(j)} .
```

This last quantity is the maximum inner product with a flat test of size $`s`$. For any trajectory starting at such a test, (1) gives

```math
 \sum_{t=0}^{m-1} g_s(x_t)
 \le C\left(\sqrt m + m(s/N)^{1/6}\right).
 \tag{3}
```

To see this, coordinates smaller than $`16/\sqrt N`$ contribute at most $`16m\sqrt{s/N}`$. Group the others into dyadic ranges from $`1/\sqrt r`$ to $`\sqrt{2/r}`$ for $`r\le N/256`$. Their contribution is at most

```math
 C\sum_r \frac{\min\{ms,mr,r+s+mr\sqrt{r/N}\}}{\sqrt{sr}} .
```

For $`r\le s`$, the portion from $`r+s`$ is bounded by $`C\sum_{r\le s}\min(mr,s)/\sqrt{sr}=O(\sqrt m)`$ by splitting at $`s/m`$. The last term costs $`O(m\sqrt{s/N})`$ by a geometric sum. For $`r>s`$ the first portion uses $`\min(ms,r)`$ and splits at $`ms`$, again giving $`O(\sqrt m)`$. For the last term put $`a=s/N`$, $`u=r/N`$. It costs at most

```math
 Cm\sum_{u>a}\min\{\sqrt{a/u},u/\sqrt a\}
 =O(m a^{1/6})
```

by splitting at $`u=a^{2/3}`$.

Choose **any** flat tests $`v_t`$ of size $`s`$ at the different times and form the Gram matrix of $`U_t^T v_t`$. The absolute row sum in row $`i`$ is bounded by the left side of (3) for the trajectory starting at $`v_i`$. Hence the operator norm is bounded by the right side. This argument needs no union bound over the sequences of tests. For arbitrary unit $`x`$ take a maximizing test at each time. The squared operator norm of the matrix with rows $`v_t^T U_t`$ is the norm of that Gram matrix. Consequently

```math
 \frac1m\sum_{t=0}^{m-1} g_s(U_t x)^2
 \le C\left(m^{-1/2}+(s/N)^{1/6}\right).
```

For dyadic $`K`$ we have $`h_K(z)^2\le2\sum_{s\le K}g_s(z)^2`$ over dyadic scales, by bounding ranks $`s+1`$ through $`2s`$ by the mean of the first $`s`$ moduli and including the first rank separately. Thus simultaneously for all $`\|x\|_2\le1`$,

```math
 \frac1m\sum_{t=0}^{m-1} h_K(U_t x)^2
 \le C\left((p+1)/\sqrt m+(K/N)^{1/6}\right).
 \tag{4}
```

Take $`K`$ the largest power of two at most $`c_0N`$. Choose $`c_0\le1/256`$ sufficiently small and $`C_1`$ sufficiently large that the right side is at most $`\delta^2/16`$.

## A cut with independent signs

Realize each step as an extra independent diagonal sign matrix followed by an independent step of the original law. This has the same distribution. For every input of norm at most one, (4) supplies a time before an extra diagonal at which the top $`K`$ norm is at most $`\delta/4`$.

For a **fixed** time and pair $`x,y`$, condition on everything except the diagonal there. The input to that diagonal and the test transported back through the remaining steps are then fixed. If the top $`K`$ norm of the input is at most $`\delta/4`$, those coordinates contribute at most $`\delta/4`$ in absolute value. On the remaining coordinates the sum of squares of the sign coefficients is at most $`1/K`$. The probability of an absolute inner product above $`\delta`$ together with this top-norm condition is at most $`2\exp(-\delta^2 K/8)`$ by $`\cosh(t)\le e^{t^2/2}`$.

Sum this probability over the $`m`$ possible times and all pairs. The sum tends to zero for sufficiently small $`c`$. Add the failure probability of (4) only once. This proves the lemma.
