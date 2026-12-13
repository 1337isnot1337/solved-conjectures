# How far can finitely many Poisson correlations force gaps?

Use the [ordered interval tests and density normalization](PROOF.md#the-statement). For $`k\ge2`$ let $`G_k`$ be the infimum of the limsup of consecutive gaps over sequences with Poissonian correlations through order $`k`$.

**Theorem.** Every $`G_k`$ is finite, and

```math
 \left\lceil\frac{k}{2}\right\rceil
 \le G_k
 \le \frac{k}{2}+O\!\left(\sqrt{k\log k}\right).
```

The upper bound permits a different sequence for each $`k`$. The lower bound rules out one bounded-gap sequence working for all orders. For order three the [direct construction](PROOF.md) gives the explicit bound three.

The lower bound comes from sliding a single test interval. For the upper bound we must make **all** intervals of a given length contain a point. Dividing the line into independent nonempty cells loses a factor of two in the maximum gap. Instead we remove empty runs one at a time in overlapping windows, preserving the desired moments at every step.

## 1. A necessary moment inequality

Suppose a sequence satisfying the tests has limsup gap strictly less than $`a`$. For the first $`N`$ points let $`X_N(t)`$ count those in $`(t,t+a]`$. For $`0\le j\le k`$,

```math
 \frac1N\int_{-a}^{\gamma_N} (X_N(t))_j\,dt
 \longrightarrow a^j.
```

Here $`(x)_j`$ denotes the falling factorial, with $`(x)_0=1`$. The constant case uses the density normalization. For positive $`j`$ expand over distinct ordered points. A tuple contributes the length of the set of left endpoints covering it. As a function of the differences $`u_2,\ldots,u_j`$ from the first point this is

```math
 \left(a-\max(0,u_2,\ldots,u_j)+\min(0,u_2,\ldots,u_j)\right)_+ .
```

For $`j=1`$ it is $`a`$. Otherwise this is continuous with compact support. Approximation from both sides by rectangle step functions allows the correlation tests to be used. Its integral is $`a^j`$ by first integrating the possible position of the first point in a length-$`a`$ interval, then those of the remaining points.

All but a bounded length of the integration domain has $`X_N(t)\ge1`$, since only a fixed initial segment can have gaps at least $`a`$. Let $`X`$ be Poisson with mean $`a`$ and put $`m=\lfloor(k-1)/2\rfloor`$. For every polynomial $`g`$ of degree at most $`m`$, the preceding moments imply

```math
 \mathbb E[(X-1)g(X)^2]\ge0 .
```

Indeed the integrand evaluated on counts is negative only possibly at zero, where it is a fixed constant, and its degree is at most $`k`$.

For completeness define the monic Charlier polynomials by

```math
 e^{-az}(1+z)^x=\sum_{j\ge0} C_j(x)\frac{z^j}{j!}.
```

Taking the expectation of the product of two generating functions at $`X`$ gives $`e^{azw}`$. Hence $`C_j`$ are orthogonal with squared norms $`j!a^j`$. Differentiation gives

```math
 xC_j=C_{j+1}+(j+a)C_j+aj C_{j-1}
```

with the last term zero at $`j=0`$. In the orthonormal basis through degree $`m`$ the compressed multiplication-by-$`x`$ matrix $`J`$ is tridiagonal with diagonal $`j+a`$ and off-diagonal $`\sqrt{a(j+1)}`$ between indices $`j,j+1`$. Expanding by the last row shows that its characteristic polynomial obeys the same monic recurrence, so $`\det(xI-J)=C_{m+1}(x)`$. The moment inequality says $`J-I`$ is positive semidefinite. Evaluating the generating function at $`x=1`$ gives

```math
 0\le\det(J-I)=(-1)^{m+1}C_{m+1}(1)=a^m(a-m-1).
```

Thus $`a\ge m+1=\lceil k/2\rceil`$. Taking $`a`$ arbitrarily close to the limsup from above proves the lower bound.

## 2. Small corrections on one run

In the rest of the proof take $`K=k+1`$ sufficiently large, and set

```math
 r=K,\qquad \lambda=K/2+8\sqrt{K\log K},\qquad \delta=\lambda/r .
```

Divide the line into cells of length $`\delta`$. The reference law on the counts of any finite set of cells is independent Poisson of mean $`\delta`$ per cell. Write $`\pi_r`$ for this law on $`r`$ cells. We will forbid $`r`$ consecutive zero counts.

We use the [interpolation lemma](INTERPOLATION.md). It gives positive integers $`n_1\lt\cdots\lt n_K`$ and coefficients $`b_i`$ with

```math
 p(0)=\sum_{i=1}^K b_i p(n_i)\quad(\deg p\le k),
 \qquad |b_i|\frac{n_i!}{\lambda^{n_i}}\le\frac1{10r}.
```

Let $`\nu_n`$ be the multinomial count law obtained by putting $`n`$ balls independently into $`r`$ equally likely cells. It is also $`\pi_r`$ conditioned on total $`n`$. Form the signed measure

```math
 \sigma=-\nu_0+\sum_{i=1}^K b_i\nu_{n_i}.
```

For any polynomial $`P`$ of total degree at most $`k`$ in the counts its expectation under $`\nu_n`$ is a polynomial of degree at most $`k`$ in $`n`$. For a product of falling factorials of total order $`j`$ this is $`(n)_j/r^j`$ by labelling the balls, and these products span. Thus $`\sigma`$ annihilates all such polynomials, including constants.

Put $`c(z)=\pi_r(0)\sigma(z)/\pi_r(z)`$ for count vectors $`z`$. The Poisson total has mean $`\lambda`$. The lemma gives

```math
 c(0)=-1,\qquad |c(z)|\le 1/(10r)\quad(z\ne0).
```

In fact at total $`n_i`$ the ratio is $`b_i n_i!/\lambda^{n_i}`$, and at every other positive total it vanishes.

## 3. Overlapping runs

Take any finite block of $`B\ge r`$ cells. Write $`\pi_B`$ for the reference law, $`I_i=\{i,\ldots,i+r-1\}`$ for each run, and $`y^{(i)}`$ for $`y`$ with that run set to zero. Recursively define densities relative to $`\pi_B`$ by $`f_0=1`$ and, in increasing order of starting index,

```math
 f_i(y)=f_{i-1}(y)+c(y_{I_i}) f_{i-1}(y^{(i)}),
 \qquad 1\le i\le B-r+1.
```

At fixed counts outside $`I_i`$ the added measure in the run is a scalar multiple of $`\sigma`$. This preserves all moments of total degree at most $`k`$, including mass. The densities are bounded for each finite block by the recursion.

We now check positivity, since a signed correction by itself gives no such guarantee. Call $`y`$ admissible through $`i`$ if each of the first $`i`$ runs contains some positive count. Put $`s=1/(4r)`$. We claim that $`f_i`$ vanishes off admissible vectors and on admissible ones is positive with

```math
 1-s\le f_i(y)/f_{i-1}(y)\le1+s .
```

A previous empty run remains empty after zeroing more coordinates. If the new run is empty, $`c(0)=-1`$ cancels the old value. These observations give the vanishing by induction.

For admissible $`y`$ the correction is zero if $`y^{(i)}`$ already failed an earlier test. Otherwise put $`j=\max(0,i-r)`$. The density $`f_j`$ depends only on cells strictly before $`i`$, hence is the same on both vectors. By the induction hypothesis the two subsequent products of at most $`r-1`$ ratios satisfy

```math
 \frac{f_{i-1}(y^{(i)})}{f_{i-1}(y)}
 \le \left(\frac{1+s}{1-s}\right)^{r-1}
 \le e^{2s(r-1)/(1-s)}
 \le e^{2/3}\lt 5/2.
```

Multiplying by $`1/(10r)`$ gives the claimed step bound. This proves the induction. We therefore have a probability law on every finite block with no empty run, retaining the prescribed joint moments.

One further uniform estimate will be useful. For each cell and each count value exceeding $`n_K`$, the probability of that count is exactly its original Poisson probability. At a step involving the cell the correction is supported at totals at most $`n_K`$. At all other steps it has mass zero at each fixed outside vector. Thus, for fixed $`k`$, all single-cell moments of any fixed order are bounded independently of block length.

## 4. A single infinite sequence

In a block with this count law, place conditionally independent uniform points in each cell, independently across cells given the counts. The joint factorial moments proved above imply that the expected counting measure of ordered distinct $`j`$-tuples inside the block is Lebesgue product measure for $`1\le j\le k`$. Indeed a cell used $`h`$ times contributes a factor $`(y_i)_h/\delta^h`$ to the conditional density. The expected product of these factors is one by moment preservation.

Concatenate independent blocks with lengths $`B_m=r+m`$ cells for $`m=1,2,\ldots`$. Add a single point at each block's left endpoint. Almost surely all points are distinct and no sampled point is on a cell boundary. Consecutive occupied cells inside a block have indices differing by at most $`r`$, and the first and last $`r`$ cells each contain a point. The extra boundary points thus give the global gap bound $`(r+1)\delta`$.

Here are details ensuring that neither the joins nor the order of taking prefixes affects the correlations. Fix $`j\le k`$ and rational bounded test intervals, allowing the one-point count. Choose a constant $`D`$ large enough that a tuple anchored in one cell can only use cells at distance at most $`D`$. Count all qualifying tuples of sampled points inside block $`m`$ whose anchor cell is farther than $`D`$ cells from either end. Denote this count by $`Z_m`$. By the factorial measure calculation,

```math
 \mathbb E Z_m=\delta B_m\prod_{\ell=2}^j |I_\ell|+O(1),
 \qquad \mathbb E Z_m^2=O(B_m^2).
```

For the second bound the contribution of any anchor cell is at most the $`j`$-th power of the number of points in its fixed neighborhood. The uniform single-cell moment bounds through order $`2j`$ and the inequality $`(\sum_{i=1}^d a_i)^h\le d^{h-1}\sum_{i=1}^d a_i^h`$ for nonnegative numbers give a uniform second moment per anchor cell, even including boundary points. Cauchy–Schwarz now gives the displayed bound.

Put $`S_m=\sum_{i\le m}B_i`$, of order $`m^2`$. The $`Z_m`$ are independent and $`\sum_m \mathop{\mathrm{Var}}(Z_m)/S_m^2\lt\infty`$. The convergence theorem for independent centered variables with summable variances and Kronecker's lemma give

```math
 \sum_{i\le m}(Z_i-\mathbb E Z_i)=o(S_m)
 \quad\text{almost surely}.
```

The total contribution of omitted anchors near either end of block $`m`$, allowing points of neighboring blocks and the added endpoints, has uniformly bounded second moment by the same neighborhood estimate. By Chebyshev's inequality and Borel–Cantelli it is $`o(m)`$ almost surely, hence its sum is $`o(S_m)`$. This also bounds the error of cutting off the last block at its right endpoint. The first $`m`$ complete blocks therefore have tuple counts divided by $`\delta S_m`$ converging to the required product, including the limit one for the number of points.

Since $`S_{m+1}/S_m\to1`$, monotonicity of prefix tuple counts between consecutive block ends gives the limits for all prefixes of points. The one-point result and the same squeeze on positions give $`\gamma_N/N\to1`$. Intersect the probability-one events over the countably many rational tests, then squeeze arbitrary bounded intervals from inside and outside by rational intervals. Thus one realization works for all tests at once.

Finally

```math
 (r+1)\delta=\left(1+\frac1K\right)
 \left(\frac K2+8\sqrt{K\log K}\right)
 =k/2+O(\sqrt{k\log k}).
```

This proves the upper bound for all sufficiently large orders. For each smaller order a sequence satisfying any larger order suffices for finiteness.
