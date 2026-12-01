# A localized counting bound for the segmented numbers

Write $`A(x)`$ for the number of segmented numbers at most $`x`$ and $`b=\log 2`$. For every sufficiently large integer $`X`$, some real $`t`$ satisfies

```math
X\le t\le X^2/\log X,\qquad
A(t)>\frac{t}{b\,(\log t-\log\log t+3)}.
```

In particular arbitrarily large indices satisfy $`a_k\le b k(\log k+3)`$. This is a pointwise guarantee *somewhere* in each specified interval. It leaves open the behavior at an arbitrary index, including Andrews's full asymptotic. The proof uses only the consecutive-sum coverage of the sequence. The same result holds for any increasing sequence of positive integers whose consecutive sums cover all sufficiently large integers.

Porubský proves $`\limsup A(t)/\pi(t)\ge 1/\log 2`$ in Proposition 2 on p. 406. His argument sums the length-by-length estimate of Meijer up to $`\sqrt{2x}`$ and assumes a fixed deficit below the limiting constant. His proof already locates a witness with a fixed deficit between $`\sqrt{x/2}`$ and $`x`$ for large $`x`$. The cutoff below moves the upper endpoint from order $`X^2`$ to $`X^2/\log X`$ and retains the positive second-order correction. These refinements do not appear in his stated results. [Porubský, pp. 403–408](https://resolver.kb.nl/resolve?urn=KBKWG02:022195001:pdf#page=411) · [Numbered entry and discussion](https://www.erdosproblems.com/forum/thread/359)

## Counting by the number of terms above a cutoff

Let $`T\ge2`$ and $`X\ge1`$ be integers and put $`s=A(X)`$. Then

```math
TX\le \frac{s(s+1)}2+\sum_{h=1}^{T-1} A(TX/h).
```

Every integer in $`[1,TX]`$ is covered. At most $`s(s+1)/2`$ blocks lie wholly to the left of the cut after term $`s`$. For every other block let $`h`$ be its number of terms greater than $`X`$. Since these terms alone have sum greater than $`hX`$, necessarily $`h\le T-1`$. If the block starts to the right of the cut, its first term is at most $`TX/h`$ and determines the block for this fixed $`h`$. This gives at most $`A(TX/h)-s`$ possibilities. If the block crosses the cut, its last index is exactly $`s+h`$ and there are at most $`s`$ choices of its first index. Adding cancels $`s`$ and proves the inequality. For eventual coverage subtract the fixed number of missing integers from the left.

## Choice of scale

Set $`L=\log X`$, $`T=\lfloor X/L\rfloor`$, $`V=\log(TX)=2L-\log L+o(1)`$, and $`g(v)=v-\log v+3`$. Suppose the asserted bound for $`A(t)`$ fails throughout $`[X,TX]`$, so that $`A(t)\le t/[b g(\log t)]`$ on that interval. On dividing the counting inequality by $`TX`$, the initial-prefix term is at most

```math
\frac{1+o(1)}{2b^2 L}.
```

The remaining normalized sum is at most $`1/b`$ times the sum of $`1/[h g(V-\log h)]`$ over $`1\le h\le T-1`$. As a function of real $`h\in[1,T]`$, this summand decreases for large $`X`$: the logarithmic derivative of the denominator with respect to $`\log h`$ is $`1-g'(v)/g(v)>0`$. Bound the sum by its first term plus its integral. This gives

```math
\sum_{h=1}^{T-1}\frac{1}{h g(V-\log h)}
\le \frac1{g(V)}+\int_L^V\frac{dv}{v-\log v+3}
=b+\frac{-1-b}{2L}+o(1/L).
```

For the expansion, replace the integrand by $`1/v+(\log v-3)/v^2+O((\log v)^2/v^3)`$. The first integral gives $`b-(\log L)/(2L)+o(1/L)`$. For the second integral replace the upper limit by $`2L`$ at a cost $`o(1/L)`$; it equals $`(\log L-2-b)/(2L)`$. The first discrete term contributes $`1/(2L)+o(1/L)`$.

It follows that

```math
1\le 1+\frac{1/b-1-b}{2bL}+o(1/L).
```

The coefficient is negative since $`1/\log 2<1+\log 2`$. This contradiction proves the localized bound. A fixed finite set of missed integers would cost only $`O(1/(TX))`$. Finally take $`k=A(t)`$ at a witness. The bound gives $`t<b k g(\log t)`$ and $`\log k>\log t-\log\log t-\log b+o(1)`$. Since $`b<1`$, for large $`t`$ this yields $`a_k\le t<b k(\log k+3)`$.

## A density consequence without regularity assumptions

Write $`d=\limsup_{t\to\infty} A(t)/t`$ and $`C=\liminf_{x\to\infty} A(x)/\sqrt x`$. If $`C`$ is finite, the same counting inequality at a sequence attaining this liminf gives, for each fixed integer $`T\ge2`$,

```math
1\le\frac{C^2}{2T}+d\sum_{h=1}^{T-1}\frac1h.
```

In particular a zero upper density forces $`A(x)/\sqrt{x}\to\infty`$. More quantitatively, along any sequence with $`A(X)\le K\sqrt X`$, the maximum of $`A(t)/t`$ for $`X\le t\le TX`$ is at least $`(1-K^2/(2T)-o(1))/\sum_{h<T}1/h`$. Near-minimal square-root counts therefore require a later interval with positive density when $`T>K^2/2`$. This implication does not establish zero density for the segmented numbers.
