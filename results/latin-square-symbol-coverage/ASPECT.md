# Covering every symbol with a prescribed number of rows

OpenAI Codex and Cinna Davis, 27 December 2026.

Let $`b_n(a)`$ be the least $b$ such that in every Latin square of order $n$ one can choose $a$ rows and $b$ columns whose intersections contain every symbol. We prescribe the **number** of rows. Both sets of labels may be chosen after seeing the square.

**Corollary.** Suppose $a\to\infty$ and $a=o(n)$. Put $q=n/a$ and $h=\min(a,q)$. Using natural logarithms,

```math
\log h-3\log\log h
< \frac{a b_n(a)}n
\le \log h+\log\log h+O(1).
```

In particular $`b_n(a)\sim(n/a)\log\min(a,n/a)`$ throughout this range. If $a=\lfloor n^\alpha\rfloor$ for fixed $`0<\alpha<1`$, this gives $`b_n(a)\sim\min(\alpha,1-\alpha)n^{1-\alpha}\log n`$.

## Lower bound

Take $b=\lfloor q(\log h-3\log\log h)\rfloor$, which is positive for large $n$ since $h\to\infty$. We have $b/n\le(\log h)/a=o(1)$ and $b\ge q$ eventually. With $\lambda=ab/n$,

```math
ne^{-\lambda}\ge(n/h)(\log h)^3.
```

On the other hand,

```math
\begin{aligned}
\frac1n\log\left(\binom na\binom nb\right)
&\le \frac{\log(eq)}q+\frac{\log h}{a}\log(ea)
\\ &=O\left(\frac{(\log h)^2}h\right).
\end{aligned}
```

The last step uses that $\log(ex)/x$ decreases for $x\ge1$. Thus the sharper estimate in the prescribed-dimensions theorem applies. Some square misses at least one symbol in every such rectangle, so $`b_n(a)>b`$. This implies the strict lower bound even with the floor.

## Upper bound

When $a\le q$, fix $a$ rows and start with $\lceil q\log a\rceil$ random columns. The expected number of misses is at most $n/a=q$. Some choice has at most this many, and we can add one column per miss. This gives $`b_n(a)/q\le\log a+1+1/q`$.

When $`a>q`$, keep some of the allowed rows in reserve. Start with

```math
a_0=a-\lceil a/\log q\rceil,\qquad
b_0=\left\lceil\frac n{a_0}\log(q\log q)\right\rceil .
```

Here $`a_0`$ is positive and $`b_0/n=o(1)`$ since $`a>q\to\infty`$. Take $`a_0`$ rows and choose $`b_0`$ columns at random. Some choice misses at most $`n\exp(-a_0b_0/n)\le a/\log q`$ symbols. Add a row containing each miss in a chosen column, then increase to exactly $a$ rows if needed. Since $`a/a_0=1+O(1/\log q)`$,

```math
b_n(a)/q\le b_0/q\le\log q+\log\log q+O(1).
```

Together the two choices prove the claimed bound.

## A refinement for equal sides

The same counting estimate improves the lower side of the square result. For any fixed $`\varepsilon>0`$ and all sufficiently large $n$,

```math
\frac{s(n)^2}{n}>
\frac12\log n-\left(\frac32+\varepsilon\right)\log\log n .
```

Write $T$ for the right-hand side and take $a=b=\lfloor\sqrt{nT}\rfloor$. The logarithm of the number of rectangles is $O(\sqrt n(\log n)^{3/2})$, while $ne^{-a^2/n}\ge\sqrt n(\log n)^{3/2+\varepsilon}$. The prescribed-dimensions theorem forces $`s(n)>a`$. This argument only needs one orientation. The proof of the cover result uses the simultaneous bound in three orientations.
