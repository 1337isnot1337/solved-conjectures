# The whole sumset curve

[Pikhurko, Problem 11](https://pikhurko.github.io/E/Pikhurko06dm.pdf#page=9) asks whether the ratio below converges for every fixed $`c\gt0`$. This includes densities above the quasi-Sidon range, where some loss of sums is necessary.

**Theorem.** Let $`s(k,N)`$ be the maximum number of sums of a $`k`$-element subset of $`[1,N]`$. For $`k/\sqrt N\to c\gt0`$ we have
```math
 \lim_{N\to\infty}\frac{s(k,N)}N=
 \sup_{\rho}\int_0^2
 \min\left(1,\frac{c^2}{2}(\rho*\rho)(x)\right)\,dx .
```
The supremum ranges over probability densities on $`[0,1]`$, extended by zero. Denote it by $`S(c)`$. Since $`\int \rho*\rho=1`$, changing $`c`$ to $`c'`$ changes this supremum by at most $`|c^2-(c')^2|/2`$.

## Upper estimate by interpolation

For any $`A\subseteq[1,N]`$ of size $`k`$, shift it down by one to $`A'`$. Let $`\rho`$ have height $`N/k`$ on each interval $`[a/N,(a+1)/N)`$ for $`a\in A'`$ and vanish elsewhere. Write $`r_s`$ for the number of ordered representations of $`s`$ in $`A'+A'`$. The function
```math
 \frac{k^2}{2N}(\rho*\rho)(x)
```
linearly interpolates the values $`r_s/2`$ at $`(s+1)/N`$ for $`0\le s\le 2N-2`$, with zero endpoint values. Since $`x\mapsto\min(1,x)`$ is concave, the integral after capping is at least the trapezoidal sum of the capped values. Hence
```math
 S(k/\sqrt N)\ge \frac1N\sum_s\min(1,r_s/2)
 \ge \frac{|A+A|-k/2}{N}.
```
Only a sum represented by a diagonal pair alone can lose $`1/2`$ in the last inequality. This proves the desired upper bound by continuity.

## Lower estimate by retaining the capped counts

It suffices to use step densities $`\rho`$ of height $`Lw_i`$ on equal intervals of length $`1/L`$. Indeed averages on increasingly fine equal intervals converge in $`L^1`$ by continuous approximation and contractivity of averaging. For probability densities $`u,v`$ we have $`\|u*u-v*v\|_1\le2\|u-v\|_1`$, and the cap is 1-Lipschitz.

Use the [random placement and edge deletions](packing.md) with this $`L,w`$ and the **new** multiplicity cap
```math
 g=\left\lceil\frac{t^2}{Lc^2}\right\rceil .
```
Write $`e_0=\binom t2(n^2-o(Q))`$ for the number of edges before deletion. For any $`0\le s\le 2LQ-2`$ the exact triangular weights in the placement calculation give
```math
 \mathbb E(Z_s\mid U)
 =\frac{e_0}{LQ}(\rho*\rho)\left(\frac{s+1}{LQ}\right).
```
Indeed at $`s=k_0Q+r`$ the convolution interpolates between $`L(w*w)_{k_0-1}`$ and $`L(w*w)_{k_0}`$ with weights $`(Q-1-r)/Q`$ and $`(r+1)/Q`$.

The conditional variance is still $`O(t^3)`$. The function $`z\mapsto\min(g,z)`$ is 1-Lipschitz, so the expected count retained after capping is at least $`\min(g,\mathbb E(Z_s\mid U))-O(t^{3/2})`$ at each sum. The deletion for extra common buckets costs $`o_{t,B}(Q)`$ edges in expectation. Do the random boundary deletion last, losing at most $`2LQg/B`$ in expectation. Some graph therefore has
```math
 \begin{aligned}
 \frac{|E|}{LQg}\ge{}
 &\frac1{LQ}\sum_{s=0}^{2LQ-2}
 \min\left(1,\frac{e_0}{LQg}(\rho*\rho)
       \left(\frac{s+1}{LQ}\right)\right)
 \\ &-O(t^{3/2}/g)-o_{t,B}(1)-2/B .
 \end{aligned}
```
Here $`L,c`$ are fixed. First choose $`t,B`$ large and then $`Q`$ sufficiently large. The coefficient $`e_0/(LQg)`$ is arbitrarily close to $`c^2/2`$ and the Riemann sum gives the desired integral to arbitrary accuracy. All incidence conditions are unchanged, since they hold after the common-bucket deletion independently of the cap.

Finally apply [the lifting lemma](lifting.md) and fit $`LQP`$ to $`N`$ from below as in the [count for quasi-Sidon sets](packing.md#lifting-and-counting). The number of distinct sums divided by $`N`$ is at least $`|E|F^2/N=(1+o(1))|E|/(LQg)`$ for the fixed graph. The number of formal points divided by $`\sqrt N`$ approaches $`tn/\sqrt{LQg}`$, which can be made arbitrarily close to $`c`$. Choose a diagonal sequence with errors tending to zero. If the resulting set has fewer than $`k`$ points, add arbitrary unused points. Any excess over $`k`$ is $`o(\sqrt N)`$, so removing it costs only $`o(N)`$ sums. This proves the lower bound, and hence the limit formula.
