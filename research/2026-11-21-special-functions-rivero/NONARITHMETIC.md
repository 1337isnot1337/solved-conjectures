# A nonarithmetic obstruction to exponential-functional tail equivalence

**Research candidate for [issue #195](https://github.com/1337isnot1337/solved-conjectures/issues/195), 12 December 2026.** This is the argument developed by the worker 30 analysis team and coordinator. Independent proof review, the full priority search, and confirmation of the intended generality remain incomplete. No Lean verification or catalogue claim.

[Rivero (2012), equation (3)](https://www.numdam.org/item/AIHPB_2012__48_4_1081_0.pdf#page=3) suggests that for a Lévy process drifting to negative infinity, with

```math
I=\int_0^\infty e^{\xi_s}\,ds,\qquad M=\sup_{s>0}\xi_s,
```

one should have $`\mathbb P(\log I>t)\sim c\,\mathbb P(M>t)`$ for some finite positive constant as real $t$ tends to infinity. See also [Minchev–Savov, equation (3.50)](https://arxiv.org/pdf/2510.19114v2) with the opposite sign convention.

The [previous example](SCOPE.md) used a lattice maximum. Here the jumps have a density. A fixed fraction of the upper tail of the maximum can still lie in an interval so short that the exponential functional puts negligible mass in the corresponding interval.

## Construction

Take an unkilled rate-one compound Poisson process starting at zero with no linear drift term. For integers $k\ge1$ let

```math
m_k=2^{k^2},\qquad d_k=e^{-3m_k},\qquad p_k=2^{-k}e^{-m_k}/32.
```

With probability $p_k$ a jump $J$ is uniform on $`[m_k,m_k+d_k]`$. Put the remaining mass uniformly on $[-5,-4]$. Thus the jump law is absolutely continuous and has unbounded positive support. The process is nonarithmetic since even its one-jump component has a density. Write

```math
q=\mathbb E e^J\le e^{-4}+\frac{e}{32}\sum_{k\ge1}2^{-k}\lt\frac18.
```

The mean jump is finite and negative by Jensen's inequality. The strong law gives negative linear escape and hence $I$ is finite almost surely.

## Concentration of the maximum

Write $S_n$ for the sum of the first $n$ jumps, with $S_0=0$. Set $B(t)=\mathbb P(M>t)$. Since $M=\sup_{n\ge0} S_n$, the union bound gives $`B(0)\le\sum_{n\ge1}q^n=q/(1-q)\lt1`$. Put $a=\mathbb P(M=0)>0$. A first jump in the interval indexed by $k$ followed by an independent future maximum of zero gives

```math
B(m_k)-B(m_k+d_k)\ge a p_k.
```

To compare this loss with the whole tail, let $H_k$ be the union of the positive intervals indexed by $j\ge k$. Then

```math
b_k=\mathbb E[e^J\mathbf 1_{\{J\in H_k\}}]\le (e/32)\,2^{1-k}.
```

Among the first $n$ jumps the contribution to $`\mathbb E e^{S_n}`$ from paths using at least one such interval is at most $n b_k q^{n-1}$, by independence and summation over the marked position. On all other paths, for $k\ge2$, crossing $m_k$ requires at least $`N_k=\lceil m_k/(m_{k-1}+1)\rceil\ge 2^{2k-2}`$ jumps. Applying the exponential Markov bound at each time and summing gives

```math
B(m_k)\le e^{-m_k}
\left(\frac{b_k}{(1-q)^2}+\frac{q^{N_k}}{1-q}\right)
\le C p_k
```

for a constant $C$ independent of $k$. In particular the relative loss is bounded away from zero.

## Smoothing of the integral

The first holding time $T$ is a mean-one exponential independent of the first jump and the process after it. Thus $`I\stackrel{d}{=}T+e^J I'`$ with an independent copy $I'$. Convolution bounds the density of $I$ by one. For $A(t)=\mathbb P(\log I>t)$ this yields

```math
0\le A(m_k)-A(m_k+d_k)
\le e^{m_k}(e^{d_k}-1)
\le 2e^{-2m_k}=o(p_k).
```

If $A(t)=cB(t)+o(B(t))$ with $c>0$, the errors at both endpoints would be $o(p_k)$ by monotonicity and the upper bound on $B(m_k)$. Subtracting would give a loss of at least $c a p_k+o(p_k)$, a contradiction.

This argument concerns the broad conjectured equivalence, including a nonarithmetic restriction. It does not challenge the positive theorems under Cramér, subexponential or convolution-equivalence hypotheses. The construction still uses compound Poisson holding times and very narrow, widely separated jump intervals. It does not treat a formulation excluding compound Poisson processes or imposing additional tail regularity.
