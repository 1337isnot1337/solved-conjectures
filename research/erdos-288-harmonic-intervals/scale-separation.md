# Superpolynomial scale separation for two harmonic intervals

Let $[a,b]$ and $[c,d]$ be disjoint positive integer intervals, in increasing order, whose reciprocal sums add to a positive integer. Put $L=d-c+1$. Along any such solutions with $b\to\infty$,

```math
L\log d\sim b,\qquad
\log d\gg \frac{(\log b)^{3/2}}{\sqrt{\log\log b}},\qquad
L\ll \frac{b\sqrt{\log\log b}}{(\log b)^{3/2}}.
```

In particular the upper interval's entire contribution is smaller than every fixed negative power of $b$. The estimates allow its length and the target integer to vary.

The question is [Erdős–Graham #288](https://www.erdosproblems.com/288). Nayak's Theorems 4.1 and 4.2 give $L\lt b$ and prove that every upper denominator divides $\Lambda_b=\mathrm{lcm}(1,\ldots,b)$. His logarithmic prime forcing and height pinning already give $L\log d\sim b$ **if** $L=o(b/\log b)$. The following uses large-prime-factor theorems to force that hypothesis for every disjoint solution and then locates the two scales more precisely. [Nayak's manuscript](https://drive.google.com/file/d/1xPjdOaIAuM9qoAhc9JXTzGLpzybF8arc/view). [Discussion and earlier contributions](https://www.erdosproblems.com/forum/thread/288).

## Forcing the height asymptotic

By Shorey's gap bound, a run of $b$-smooth consecutive integers above the first integer having a prime factor exceeding $b$ has length $O(b\log\log\log b/(\log b\log\log b))$. If the run starts before that first integer, the gap immediately to the right of $b$ is $O(b^{0.525})$ by the Baker–Harman–Pintz prime gap bound. Indeed the first integer with a prime factor above $b$ is the next prime. Thus $L=o(b/\log b)$ by the divisor property. Both the gap statement and the prime gap estimate are recorded in sections 1.1–1.2 of [Shorey and Tijdeman](https://pub.math.leidenuniv.nl/~tijdemanr/shoretij.pdf).

Here is a direct verification of the resulting height asymptotic. The upper harmonic sum is at most $L/c=o(1)$. Hence the lower sum is at least $1-o(1)$, and comparison with the logarithmic integral gives $a\le(e^{-1}+o(1))b$. Fix an integer $K\ge3$. For any prime $b/K\lt p\le b$, the lower block contains a multiple of $p$: for $p>b/2$ use $p$ itself, and otherwise use the fact that the block has length exceeding $b/2$. For large $b$ we have $p^2>b$. The contribution of the lower multiples of $p$, after multiplication by $p$, is a nonempty sum of distinct reciprocals of integers at most $K$. Its positive numerator and denominator are bounded in terms of $K$, so it does not vanish modulo $p$. Integrality forces a multiple of $p$ in the upper interval. By the prime number theorem,

```math
L\log d\ge\sum_{b/K\lt p\le b}\log p=(1-1/K+o(1))b.
```

For the reverse bound, the product of the upper entries divides their LCM times $(L-1)!$. Indeed after removing one entry of greatest valuation at each prime, the remaining multiples of any prime power $q$ number at most $\lfloor(L-1)/q\rfloor$. The LCM divides $\Lambda_b$, so the product's logarithm is at most $(1+o(1))b+O(L\log b)=(1+o(1))b$. Replacing every logarithm by $\log d$ costs at most $L\log(d/c)=o(b)$ because $d/c\le1+L/b$. Now let $K$ tend to infinity. In particular $\log d/\log b\to\infty$.

## Improving the scale using Sander's theorem

Write $x=c$ and $k=L$. Sander's short-interval theorem, in the form in section 1.1 of [Shorey and Tijdeman](https://pub.math.leidenuniv.nl/~tijdemanr/shoretij.pdf), gives absolute positive constants $s,t$ such that, for sufficiently large $k$ and

```math
k^2\le x\le \exp\left(s(\log k)^{3/2}/\sqrt{\log\log k}\right),
```

the product of $k$ consecutive integers starting at $x$ has largest prime factor

```math
P\gg k\exp\left(t(\log k)^3/(\log x)^2\right).
```

Suppose $\log d\le\eta(\log b)^{3/2}/\sqrt{\log\log b}$ on a sequence of solutions, with $\eta>0$ a sufficiently small fixed constant. From $L\log d\sim b$ we get $\log k\sim\log b$ and $\log(b/k)=\log\log d+o(1)\le 2\log\log b$. We also have $\log x\sim\log d$ since $d/c\le2$. The superpolynomial separation already proved gives $x\ge k^2$. Choosing $\eta\lt s/2$ puts $x$ in the stated range. The upper entries are $b$-smooth, so $P\le b$. Taking logarithms in Sander's bound would give

```math
2\log\log b\ge\log(b/k)\ge (t/\eta^2+o(1))\log\log b.
```

Taking $\eta$ still smaller gives a contradiction. The bound on $L$ follows from the height asymptotic. Since $L\lt b$, the contribution of the upper block is at most $L/c=b^{-A}o(1)$ for each fixed $A$. This reduces every possible large solution to an exceptionally close lower harmonic sum. Finiteness remains open.
