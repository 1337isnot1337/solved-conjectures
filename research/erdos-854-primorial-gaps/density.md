# Almost all gaps at almost all primorials

Fix $`0<\rho<1/2`$. Implied constants may depend on $`\rho`$.

For the gap set $`D_k`$ and its maximum $`M_k`$ in the [problem statement](README.md), the following convergence holds in natural density,

```math
\frac{2|D_k|}{M_k}\longrightarrow 1.
```

More precisely, for each fixed $`0<\delta<1`$, the count in $`K\le k\le2K`$ with $`2|D_k|<(1-\delta)M_k`$ is

```math
\ll_\delta \frac{\sqrt{M_{2K}}}{(\log K)^{1/2-\rho}}
\ll_\delta \frac{K}{(\log K)^{1/2-\rho}\log\log K}. \tag{9}
```

The result leaves open whether $`|D_k|\gg M_k`$ holds **at every sufficiently large index**.

## Removing expensive endpoints

Start with an arbitrary cover at level $`j`$ of $`[1,N]`$, for example from a gap of length at least $`N+1`$. Use $`S,B_q,b_q,L(x)`$ from the [transfer proof](transfer.md), with $`L=\log N`$ and $`z=\sqrt N/L^{1/2+\rho}`$. The upper sieve in a progression gives $`|B_q|\ll N/(qL)`$ for $`z\le q\le N^{3/5}`$. Indeed the progression has length at least of order $`N^{2/5}`$, and one may sieve just by primes below $`N^{1/10}`$ after parametrizing it. For larger primes $`|B_q|\le1+N^{2/5}`$. Since $`b_q\le |B_q|`$ and $`\sum_q b_q\le N`$, we get

```math
\sum_{x\in S} L(x)=\sum_q b_q|B_q|
\ll \frac{N^2}{L^2}\sum_{q\ge z,\ q\ {\rm prime}}\frac1{q^2}
+N^{7/5}
\ll\frac{N^2}{zL^3}.
```

Here $`\sum_{q\ge z,\ q\ {\rm prime}}q^{-2}\ll1/(z\log z)`$ by the prime number theorem. Delete all $`x`$ with $`L(x)>N/(zL)`$. This removes $`O(N/L^2)`$ elements from $`S`$.

By the [difference theorem](almost-all.md), all but $`o(N)`$ even $`d\in[1,N]`$ occur as differences of two remaining positions. Their combined cost is at most $`2N/(zL)`$. The repair argument therefore gives

```math
|D_{j+r}\cap[1,N]|\ge (1-o(1))N/2,
\qquad r=\left\lceil C\sqrt N/(\log N)^{1/2-\rho}\right\rceil
```

with a sufficiently large constant $`C`$ and a uniform error. More primes can always be added by persistence.

## Transferring to the original index

Group the indices in $`[K,2K]`$ into nonempty blocks $`A\le M_k<(1+\delta/4)A`$ with $`A`$ a power of $`1+\delta/4`$. Each block is an interval by monotonicity. At its first index $`j`$, use $`N=\lfloor A\rfloor-1`$ in the last estimate. After at most $`r`$ indices the comparison $`2|D_k|\ge(1-\delta)M_k`$ holds for the rest of this block when $`K`$ is sufficiently large in terms of $`\delta`$.

Throughout these blocks $`\log A\asymp\log K`$, using $`p_{k+1}-1\le M_k\ll k^2/(\log\log k)^2`$ as in [the growth estimates](consequences.md). Summing $`r`$ costs a geometric sum in $`\sqrt A`$ plus $`O_\delta(\log K)`$ for rounding. This proves (9). Summation over dyadic intervals gives the convergence in natural density, since $`2|D_k|\le M_k`$.
