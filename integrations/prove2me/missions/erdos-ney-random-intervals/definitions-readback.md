# D1 · Independent reading of the definitions

All indices are natural numbers starting at zero. The parameters $`p,q`$ are real, and $`u`$ is a function from the naturals to the reals. The definitions themselves impose no bounds or ordering on these parameters.

## Draws and updates

A draw $`\omega`$ is an array with one entry in the closed real interval $`[0,1]`$ for each pair (row, site) in $`\mathbb N^2`$. Its law is the infinite product of unit-interval volume measures. Each coordinate is uniform with total mass one, and the coordinates are independent.

Write $`W_t(i)`$ for the Boolean color at site $`i`$ and time $`t`$, with true meaning white. At time zero, $`W_0(i)`$ is true exactly when $`\omega(0,i)<u(i)`$. For every $`t,i`$, set $`x=W_t(i)`$, $`y=W_t(i+1)`$, and $`z=\omega(t+1,i)`$. The updates are simultaneous, with both colors read at time $`t`$. The new color is
```math
 W_{t+1}(i)=
 \begin{cases}
 y & z\lt q,
 \\ x\lor y & z\ge q\ \text{and}\ z\lt p,
 \\ x & z\ge q\ \text{and}\ z\ge p .
 \end{cases}
```
The first test takes precedence for every ordering of $`p,q`$. Equality fails each strict test, including the initialization test.

The natural number $`\mathrm{changeCount}(p,q,u,\omega,t)`$ counts the indices $`0\le s<t`$ for which $`W_{s+1}(0)\ne W_s(0)`$. This counts changes of the color of $`[0,1)`$ through the update into time $`t`$, excluding initialization. At $`t=0`$ the count is zero.

## Real-valued quantities

The retention factor is $`\rho=\mathrm{retention}(p,q)=(p-q)/(p(1-q))`$. For real $`r`$ and natural $`n,k`$, the binomial mass is
```math
 M_r(n,k)=\binom nk r^k(1-r)^{n\mathbin{\dot-} k},
```
where the natural binomial coefficient is cast to a real, and the exponent uses natural subtraction truncated at zero. The coefficient is zero for $`k>n`$. A zeroth power is one, including $`0^0`$.

For every $`i,j\in\mathbb N`$, the race quantity is
```math
 R_{p,q}(i,j)=\sum_{n=0}^{\infty}
 M_q(i+n,i)\,q\left(\sum_{0\le k\lt j} M_p(i+n+1,k)\right).
```
For probability parameters and $`j\ge1`$, this describes the event that the $`(i+1)`$st success in a sequence of independent $`q`$-trials occurs strictly before the $`j`$th success in an independent sequence of $`p`$-trials. The first $`i+n`$ trials in the first sequence contain $`i`$ successes and $`n`$ failures, followed by success on trial $`i+n+1`$. The second sequence must have fewer than $`j`$ successes through that same trial, excluding a tie. At $`j=0`$ the inner sum is empty and the race quantity is zero.

Put $`b_k=\rho u(k)`$. For each natural $`i`$, the gap weight is
```math
 G_i=\sum_{d=0}^{\infty}
 b_i b_{i+d+1}
 \left(\prod_{i\lt k\lt i+d+1}(1-b_k)\right)
 R_{p,q}(i,i+d+1).
```
The right endpoint $`j=i+d+1`$ runs once over every integer strictly above $`i`$. The product omits both endpoints and equals one for adjacent endpoints. The gap sum at natural $`t`$ is $`\sum_{1\le i\le t}G_i`$, zero when $`t=0`$. Only the left endpoint is restricted to $`[1,t]`$. There is no upper cutoff on $`j`$ and no division by $`t`$.

The critical value is
```math
 \mathrm{critical}(p,q)=\frac{1}{\rho\log(p/q)}.
```
Both infinite sums above use the real-valued Lean total sum, with value zero for a nonsummable family. Division by zero gives zero. The real logarithm is natural, with $`\log 0=0`$ and $`\log x=\log |x|`$ for negative $`x`$.

## Eventual profile

For any $`u`$ as above and real $`a,c`$, the predicate $`\mathrm{HasLogLogProfile}(u,a,c)`$ means that there exist a real $`B\ge0`$ and a natural $`N`$ such that every natural $`i\ge N`$ satisfies
```math
 \left|\, i\,u(i) -
 \bigl(a\log(\log i)+c\log(\log(\log i))\bigr)\,\right|\le B.
```
Here $`i`$ is cast to a real. One fixed bound applies to the entire tail of the scaled sequence $`i\,u(i)`$. The predicate places no constraint on the finite prefix below $`N`$.
