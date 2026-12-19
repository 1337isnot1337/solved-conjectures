# Erdős and Graham's factorial-sum divisibility problem

**11 December 2026. Partial result on [Erdős #404](https://www.erdosproblems.com/404).** [Issue #1143](https://github.com/1337isnot1337/solved-conjectures/issues/1143) remains open. Written proof, author checks only. No independent mathematical review or Lean verification.

For fixed smallest index $`a`$ let $`f(a,p)`$ be the supremum of the valuations at $`p`$ of finite sums of distinct factorials beginning with $`a!`$. For all sufficiently large primes $`p`$ and every $`1\le a\le p/2`$, the [proposed bound](fixed-start.md) is

```math
 f(a,p)\ge \exp\left(c\,\frac{(\log p)^2}{\log\log p}\right)
```

for an absolute $`c>0`$. In particular $`f(1,p)`$ grows faster than every fixed power of $`p`$. The argument uses a [Hankel determinant estimate](hankel.md) to show that short runs of consecutive products cover every residue by subset sums. It gives no prime with $`f(1,p)=\infty`$.

A second [density theorem](integer-levels.md) gives a multiplier $`A_p=p^{H/3}`$ with $`H=\lfloor c_0\log p/\log\log p\rfloor`$. For each sufficiently large prime, the density of starts satisfying

```math
 f(a,p)-v_p(a!)\ge\lfloor A_p\log_p a\rfloor
```

equals the Haar measure of all p-adic starts admitting exact cancellation. The exceptional proportion is $`p^{-1+o(1)}`$ as $`p`$ grows. This uses a [recursive estimate on the Fourier coefficients of the tail](tail-estimate.md).

[Proof checks](review.md) include a small exact-arithmetic script. [Prior work and scope](sources.md) include the correction to the earlier density claim.

## Background from 28 November

The remaining notes are from [the earlier session](https://github.com/1337isnot1337/solved-conjectures/issues/1143#issuecomment-7245018752). See the December sources above for the updated literature search.

## Statement and sources

[Erdős Problem #404](https://www.erdosproblems.com/404), from [ErGr80, p. 79]. For which $a\ge1$ and primes $p$ is there a finite bound on the $k$ with $p^k\mid a_1!+\cdots+a_n!$ for some $a=a_1<\cdots<a_n$? Write $f(a,p)$ for the largest such $k$. The third question: **is there a prime $p$ and an infinite sequence $a_1<a_2<\cdots$ such that, if $`p^{m_k}`$ exactly divides $`\sum_{i\le k}a_i!`$, then $`m_k\to\infty`$?** Known: Lin [Li76] gives $f(2,2)\le254$. The forum thread reports $f(2,2)=254$, $f(1,3)$, $f(1,5)$ and $f(1,7)$ all at least $20000$, and finite values such as $f(700,3)=363$. A heuristic of Tao suggests $f(1,5)=\infty$. No proof claims were found (screened 2026-11-28).

## Reformulations

1. **Compactness.** The third question holds iff $f(a,p)=\infty$ for some $a,p$, iff $`\sum_{n\in S}n!=0`$ in $`\mathbb Z_p`$ for some infinite $S\subseteq\mathbb N$. Partial sums tend to $0$ $p$-adically exactly when $m_k\to\infty$. Given finite witnesses for every $k$, a pointwise-convergent subsequence in $`\{0,1\}^{\mathbb N}`$ gives the infinite set, because $n!\equiv0\pmod{p^k}$ for all large $n$.
2. **Completeness criterion.** If every element of $`p^{v_p(a!)}\mathbb Z_p`$ is a sum $`\sum_{n\in S}n!`$ over some $S\subseteq(a,\infty)$, then $f(a,p)=\infty$: represent $-a!$. A finite representation is impossible, since a sum of positive integers is not $0$, so any representation is infinite. By contrast, if $p\mid a+1$ then every $n>a$ has $v_p(n!)>v_p(a!)$, so $f(a,p)=v_p(a!)$. The values $f(700,3)=363$ and $f(3,3)=3$ show that the answer depends on the starting point.

## Block structure (checked)

For $n=mp+i$ with $0\le i\le p-1$, $`v_p(n!)=V_m:=m+v_p(m!)`$, and $`n!=(mp)!\,\Pi_m(i)`$ with $`\Pi_m(i)=\prod_{l=1}^{i}(mp+l)`$ a $p$-adic unit. Moreover:

- $`V_{m+1}-V_m=1+v_p(m+1)`$, so valuations skip $v_p(m+1)$ levels after block $m$;
- $`\Pi_m(i)\equiv i!\pmod p`$;
- if $p^s\mid m+1$, then $mp\equiv-p\pmod{p^{s+1}}$, so $`\Pi_m(i)\equiv\prod_{l=1}^{i}(l-p)\pmod{p^{s+1}}`$, independent of $m$.

Let $`W_m=(mp)!/p^{V_m}`$ and let $`\sigma_m=\sum_{i\in I_m}\Pi_m(i)`$ be the contribution of the chosen set $I_m$ in block $m$. Then $`\sum_{n\in S}n!=\sum_m p^{V_m}W_m\sigma_m`$. The total is $0$ iff every partial sum $`T_m=\sum_{m'\le m}p^{V_{m'}}W_{m'}\sigma_{m'}`$ satisfies $`T_m\equiv0\pmod{p^{V_{m+1}}}`$. With carries $`c_m=T_{m-1}/p^{V_m}`$ the condition reads $`c_m+W_m\sigma_m\equiv0\pmod{p^{1+v_p(m+1)}}`$.

Ordinary blocks ($p\nmid m+1$) need only one residue mod $p$, which is reachable whenever the subset sums of $`\{i!\bmod p: 0\le i<p\}`$ cover $`\mathbb Z/p`$. The obstruction is the block before a multiple of $p^{s+1}$, where $s+1$ digits must vanish at once; one block cannot do this once $2^p<p^{s+1}$. A counting heuristic says that leftover freedom in about $(s+1)\log p/(p\log2-\log p)$ preceding blocks should suffice. Proving this for every $s$ needs an equidistribution or structure statement for the products $\Pi_m(i)$ modulo high powers of $p$.

**Telescoping identities.** $n!+(n+1)!=n!(n+2)$ and $n!+(n+1)!+(n+2)!=n!(n+2)^2$. Runs of consecutive integers in $S$ therefore contribute $`n!\,P_k(n)`$ with $P_1=n+2$, $P_2=(n+2)^2$, $P_3=(n+2)(n^2+5n+5)$. A run ending at a multiple of $p^K$ produces a controllable high-valuation piece; for example the run $x,x+1,x+2$ with $x+2=(m+1)p$ sums to $`x!\,(x+2)^2`$.

## What remains

Find one prime $p$ and start $a$, or all large $p$, for which an invariant ("the reachable carries cover all residues needed at the next jump") survives every level. A computer can check such an invariant at small depth, but a proof must handle jumps of every size.
