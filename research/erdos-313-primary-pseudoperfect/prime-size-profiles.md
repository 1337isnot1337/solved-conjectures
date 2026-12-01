# Counting from the sizes of successive primes

Let $X\le n\le2X$ be an exact solution and write its factors as $p_1<\cdots<p_k$. A large next prime constrains the preceding one through the real reciprocal equation. Combined with the divisibility conditions this gives a saving over the square-root count that is faster than every power of $\log X$ for a class allowing arbitrarily many factors.

**Theorem.** The number of solutions in $[X,2X]$ satisfying $p_{i+1}\le p_i^2$ for every $1\le i<k$ is at most

```math
 \sqrt X\exp\big(-c\sqrt{\log X\log\log X}\big)
```

for an absolute $c>0$ and sufficiently large $X$. Larger jumps are allowed by the more general test below. This is an upper bound on a route to the original conjecture and gives no finiteness assertion.

Set $P_i=2^{\lfloor\log_2 p_i\rfloor}$, $w_i=\log P_i$, $S_i=\sum_{j\le i}w_j$ and $S_0=0$. Set $P_{k+1}=P_k$. When $S_k\ge\tfrac12\log X$ let $r$ be the first index with $S_r\ge\tfrac12\log X$. Define

```math
 E_r=\sum_{j=1}^r \max\{0,w_{j+1}-2w_j\}.
```

For every fixed $0<\eta<1/2$, the same bound with a constant $c_\eta>0$ holds for all solutions with $E_r\le(1/2-\eta)w_r$. Values with no such crossing index can be included. In this criterion the prime sizes after $r+1$ are unrestricted. It concerns the entire ordered support and uses no hypothesis about inheritance.

## How many choices can a prefix allow?

Fix the dyadic sizes. At an ordered prefix of product $D$, write $\delta=1-\sum_{p\mid D}1/p$. For a next prime $p\in[P_j,2P_j)$ that can lead to a full solution, one has

```math
 0<\delta-1/p\le(k+1)/P_{j+1}.
```

For the last prime the remaining term is $1/n$, which also satisfies this bound with the stipulated $P_{k+1}$. Over $[P_j,2P_j)$ the range of admissible $p$ has diameter at most $4(k+1)P_j^2/P_{j+1}$ because $|1/u-1/v|=|u-v|/(uv)$. The number of choices is bounded by a constant times

```math
 (k+1)\min\{P_j,\max(1,P_j^2/P_{j+1})\}.
```

This counts all possible integers in the interval. Multiplying along the first $i$ levels bounds the number of possible ordered prefixes by

```math
 \exp\big(S_i-w_{i+1}+w_1+E_i+O(i\log(2k))\big).
```

Indeed the saving at one level is $\min(w_j,w_{j+1}-w_j)$, and these telescope apart from the positive excesses $E_i$. Also $p_1\le k+1$ by bounding each reciprocal in the original equation by $1/p_1$.

For each such prefix $D$, all solutions divisible by $D$ lie in one class modulo $D^2$. There are at most $1+X\exp(-2S_i)$ possible solutions from that prefix. Pick $i=r-1$ or $r$ so that $S_i$ is closest to $\tfrac12\log X$. The distance is at most $w_r/2$, $w_{i+1}\ge w_r$, and $E_i\le E_r$. The count for this entire profile is therefore

```math
 \ll \sqrt X\exp\big(-w_r/2+E_r+O(k\log(2k))\big).
```

Here $w_r\ge\log X/(2k)$ by monotonicity. The empty prefix, if needed, has its usual single choice. [Square-modulus spacing proof](full-support-count.md)

## Summing profiles and the large-factor tail

Take $K=\lfloor\gamma\sqrt{\log X/\log\log X}\rfloor$ with a sufficiently small positive constant $\gamma$ depending on $\eta$. For $k\le K$, the lower bound $S_k>\log n-k\log2$ ensures there is a crossing. There are at most $(C\log X)^k$ profiles of length $k$. Under the stated excess bound the negative contribution $-\eta\log X/(2k)$ dominates the profile count and the $O(k\log(2k))$ error. Summing these lengths gives the claimed exponential saving. In the special case $p_{j+1}\le p_j^2$ the dyadic rounding gives $E_r\le k\log4$. This error is absorbed in exactly the same way, using the term $-\log X/(4k)$.

For completeness, the discarded solutions with $k>K$ have the same saving without any jump restriction. Put $L=1+\lceil\log(2X)/\log2\rceil$. Ordered prime growth gives $L$-dense divisors, so $n$ admits a factorization into two numbers between $\sqrt X/L$ and $L\sqrt{2X}$. At least one factor has $\omega(d)\ge t=\lfloor K/2\rfloor$. For $Y=L\sqrt{2X}$, counting $t$ different prime divisors and applying Mertens's bound gives

```math
 \#\{d\le Y:\omega(d)\ge t\}
 \le \frac{Y}{t!}\left(\sum_{p\le Y}\frac1p\right)^t
 \le Y\left(\frac{C\log\log Y}{t}\right)^t .
```

Each eligible $d$ belongs to at most $1+L^2$ solutions in the segment. Since $\log(t/(C\log\log Y))$ is asymptotic to $\tfrac12\log\log X$, this proves the required tail estimate, including any solutions having no crossing. [Divisor coverage lemma](full-support-count.md)

At an individual jump, if the preceding prefix has numerator $a=A(D)$, the new numerator is $a'=ap-D$. The inequalities for the neighboring reciprocal deficits give $p_{j+1}/p_j^2\le(k+1)a/a'$: indeed $p_{j+1}\le(k+1)Dp_j/a'$ and $D/p_j<a$. Thus the uncovered profiles require significant decreases of integer numerators to account for their large jumps. The present argument places no sufficient upper bound on the cumulative decreases for every true solution. [Definition of the residual and full problem](README.md)
