# The frequency of positive density peaks of primitive sets

Let $`E=\{n_1\lt n_2\lt\cdots\}`$ be a sequence of positive integers. Write $`M(x)=|E\cap[1,x]|`$. Say that $`E`$ is admissible if some primitive set $`A`$ of positive integers satisfies $`A(2^n)\ge\delta 2^n`$ for every $`n\in E`$, for some $`\delta>0`$. Primitive means that distinct members never divide one another. This is the prescribed-scale question on [p. 101 of Erdős's 1980 survey](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=13) and in [Erdős Problem 892](https://www.erdosproblems.com/892).

The [transport theorem](transport.md) applies to arbitrary $`E`$. Here we obtain an analytic test depending only on the growth of $`M`$ under a spacing hypothesis. All logarithms in this paper are natural unless a base is indicated.

## Counting theorem

Suppose that for a constant $`c_0>0`$ and every sufficiently large $`i`$,

```math
 n_{i+1}-n_i\ \ge\ c_0 n_i/i. \tag{S}
```

In particular this holds for eventually nondecreasing gaps, by comparison with the average of earlier gaps. For large integers $`j`$ put

```math
 h_j=\min_{\substack{H\in\mathbb N\\2^j\le\log H\lt 2^{j+1}}}
 \frac{2\log(H/M(H))}{\sqrt{\log H}\,\log\log H}.
```

**Theorem.** Under (S), $`E`$ is admissible if and only if for some constant $`C\ge0`$,

```math
 \sum_j \exp\big(-\tfrac12(h_j+C)^2\big)\lt\infty. \tag{1}
```

Finitely many initial indices are omitted. The shift by an arbitrary fixed constant is part of the criterion.

**Sharp example.** For any fixed $`a\ge0`$ take, for all large $`i`$,

```math
 n_i=\left\lfloor i\exp\left(
 a\sqrt{\log i\,\log\log\log i}\ \log\log i
 \right)\right\rfloor .
```

This sequence is admissible exactly for $`a\ge 1/\sqrt2`$, **including equality**. To check this, write $`F(t)=a\sqrt{t\log\log t}\log t`$. For $`a>0`$, $`F`$ is eventually increasing with $`F'(t)=O(F(t)/t)`$, so (S) follows by taking differences, even after flooring. For $`a=0`$ the sequence is consecutive. For $`t=\log H`$ and $`s=\log M(H)`$, comparison between consecutive terms gives $`t=s+F(s)+O(1)`$. Hence

```math
 \log(H/M(H))=F(t)+O(1+F(t)^2/t).
```

After normalization the error is $`o(1)`$. Thus $`h_j=2a\sqrt{\log j}+o(1)`$. The terms in (1) are $`j^{-2a^2+o(1)}`$. At equality take, for instance, $`C=2`$, giving an eventual upper bound $`j^{-1}\exp(-\sqrt{\log j})`$, which is summable.

## Sufficiency

Write $`\Omega(b;y)=\sum_{p\le y}v_p(b)`$ for the number of prime factors up to $`y`$ with multiplicity, and $`\Omega(b)`$ for the total. We use two estimates.

* For $`2\le y\le Q`$, $`0<z\le 1`$, the [elementary moment estimate](../../docs/research-results/erdos-primitive-sequence/prescribed-scales.md#counts-of-small-prime-factors) with its [uniform constants](../../docs/research-results/erdos-primitive-sequence/prescribed-scales.md#exponent-sets-of-full-counting-dimension) gives

```math
 Q^{-1}\sum_{b\le Q} z^{\Omega(b;y)}\ll (\log y)^{z-1}. \tag{2}
```

For $`2\le y\lt3`$ the trivial bound suffices.

* Assume (1). By the [simultaneous prime-factor bounds](prime-factors.md), for some constants $`\beta>0`$, $`D`$, $`B>L`$, and $`j_0`$, each sufficiently large $`n`$ has a set $`S_n`$ of at least $`\beta 2^n`$ odd integers $`b\in(2^{n-1},2^n]`$ with the following properties. Put $`T=\log n`$. Then

```math
 \Omega(b)\ge T+B\sqrt T,\qquad
 |\Omega(b;2^m)-\log m|\le D\sqrt T\quad (1\le m\le n).
 \tag{3}
```

Also for every $`m\le n`$ with $`2^j\le \log m\lt 2^{j+1}`$ and $`j\ge j_0`$,

```math
 \Omega(b;2^m)\le\log m+(h_j+L)\sqrt{\log m}. \tag{4}
```

Only integer $`m`$ are required.

Keep all sufficiently large indices $`n\in E`$. From each $`S_n`$ remove all multiples of elements of the earlier retained blocks, even of elements subsequently discarded. We estimate the loss divided by $`2^n`$.

**Distant blocks.** Suppose $`m,n\in E`$, $`2m\le n`$, $`x\in S_m`$, $`b\in S_n`$ and $`b=xq`$. With $`t=\log m`$, $`2^j\le t\lt 2^{j+1}`$, equations (3) and (4) imply

```math
 q\le Q=2^{n-m+1},\qquad
 \Omega(q;2^m)\le (h_j+L-B)\sqrt t .
```

Indeed all prime factors of $`x`$ are counted at $`2^m`$. Apply (2) with $`y=2^m`$ and $`z=1/\sqrt t`$. The fraction of $`b`$ lost to this $`m`$ is bounded by twice the fraction of possible $`q`$ up to $`Q`$, since there are at most $`2^m`$ choices of $`x`$. Thus it is

```math
 \ll \exp\big(-t+\sqrt t+\tfrac12(h_j+L-B)\sqrt t\log t\big)
 \le \frac{1}{M(m)}
 \exp\big(\sqrt t-\tfrac12(B-L)\sqrt t\log t\big).
```

This is summable over $`m\in E`$. In fact $`M(n_i)=i`$ and $`n_i\ge i`$, and the exponential factor eventually decays faster than $`(\log i)^{-2}`$. By starting sufficiently late the total loss here is at most $`\beta/4`$, uniformly in $`n`$.

**Nearby blocks.** Suppose $`n/2\lt m\lt n`$, and write $`d=n-m`$. Now (3) at $`y=2^d`$ gives $`\Omega(q;y)\le 2D\sqrt T`$. Applying (2) with $`z=1/\sqrt T`$, $`Q=2^{d+1}`$, gives loss

```math
 \ll d^{-1}\exp\big(\sqrt T+D\sqrt T\log T\big).
```

By (S), the points of $`E\cap(n/2,n]`$ have consecutive gaps at least $`c_0 n/(2M(n))`$. Counting back from $`n`$, the sum of $`1/d`$ is at most $`O((1+T)M(n)/n)`$. But $`h_j\to\infty`$ by (1), and $`M(n)/n\le\exp(-h_j\sqrt T\log T/2)`$ for the block containing $`T`$. So this second total loss is $`o(1)`$.

The union of the surviving blocks is primitive. There is no proper divisibility within a single half-open dyadic interval, and the removals handle distinct blocks. At least $`\beta 2^n/2`$ integers survive at each retained scale after moving the starting point far enough. All are odd and exceed 2, so adjoining 2 handles all finitely many earlier cutoffs.

## Necessity

We give the argument in [The divisor obstruction](divisor-obstruction.md). At a scale where (1) would fail, select a typical member of the primitive set and multiply it by one prime from each of several separated ranges. A second moment estimate measures how much probability the resulting products occupy in a common model of random prime valuations. Across sufficiently separated scales two such events force divisibility between distinct members of the primitive set. Controlling their overlap gives (1).
