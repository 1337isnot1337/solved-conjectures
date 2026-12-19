# Proof of Bevan’s two-coin asymptotic

The argument is NHLOCAL’s, developed with OpenAI ChatGPT (GPT-6.2). This exposition follows the contributor’s Lean proof, [`BevanTwoCoin.lean`](../../lean/Conjectures/BevanTwoCoin.lean), step by step.

## Statement

For $n\ge 0$, call a finite set $A$ of positive integers a *two-coin set* for $n$ if every integer $j$ with $0\le j\le n$ can be written as $j=a+b$ with $`a,b\in A\cup\{0\}`$. Repetition is allowed, so $a=b$ is permitted, and $b=0$ covers payments with a single coin. Let $a(n)$ be the least value of $\sum_{x\in A}x$ over all two-coin sets for $n$. This is the sequence [A165885](https://oeis.org/A165885): “minimum sum of a set of positive integers such that every positive integer $\le n$ is the sum of 1 or 2 elements of the set”, with $a(0)=0$.

**Theorem.** As $n\to\infty$,

```math
\frac{a(n)}{n^{4/3}}\longrightarrow \frac34\sqrt[3]{2}.
```

The sequence $a$ is nondecreasing, because a two-coin set for $n$ is a two-coin set for every smaller $n$. The proof first works at the arguments $n=4m^9$ and then interpolates.

## Upper bound

For integers $r,s\ge 1$ let

```math
G_{r,s}=\{1,2,\dots,r-1\}\cup\{r,2r,\dots,sr\}.
```

Every $j\le rs$ equals $(j \bmod r)+r\lfloor j/r\rfloor$, and both summands lie in $`G_{r,s}\cup\{0\}`$. So $G_{r,s}$ is a two-coin set for $rs$. Its sum is at most $\frac{r(r-1)}2+\frac{rs(s+1)}2$, since the two parts may overlap only at $r$. This is Bevan’s construction from the OEIS entry.

Take $r=2m^6$ and $s=2m^3$, so that $rs=4m^9$. Then

```math
a(4m^9)\le \frac{r^2+rs(s+1)}2 = 6m^{12}+2m^9 \le 6m^{12}+3m^9 \qquad (m\ge 1).
```

## Three estimates for any two-coin set

Fix $n$, a two-coin set $A$ for $n$ with sum $S$, and a threshold $T\ge 0$. Put $`A_0=A\cup\{0\}`$ and split it into

```math
\mathrm{Small}=\{x\in A_0: x\le T\},\qquad \mathrm{Large}=\{x\in A_0: x>T\}.
```

Let $K=\lvert\mathrm{Small}\rvert$, $L=\lvert\mathrm{Large}\rvert$ and $H=\sum_{x\in\mathrm{Large}}x$.

**(a) Weighted counting.** For each $1\le j\le n$ choose one representation $j=a+b$ with $a,b\in A_0$. Charge the ordered pair $(a,b)$ as follows.

- If $a,b\le T$, then $j\le 2T$.
- If one of them is small and the other, say $b$, is large, then $j\le T+b$. Charge $b$ to the ordered pair (small, large).
- If both are large, then $j\le n$. Charge $n$ to the ordered pair.

In every case $j\le 2T+(\text{charge of the chosen pair})$. Different $j$ use different ordered pairs, because the pair determines its sum. Summing over $j$, the pairs (small, large) contribute at most $\sum_{a\in\mathrm{Small}}\sum_{b\in\mathrm{Large}}b=KH$, and the pairs (large, large) contribute at most $nL^2$. Hence

```math
\frac{n(n+1)}2\le 2Tn+KH+nL^2.
```

**(b) Small elements.** $\mathrm{Small}$ consists of $K$ distinct nonnegative integers, so its sum is at least $0+1+\dots+(K-1)$. The two parts of $A_0$ partition it, so

```math
\frac{K(K-1)}2+H\le S.
```

**(c) Large elements.** Every large element exceeds $T$, so $TL\le H\le S$.

## Lower bound at $n=4m^9$

Let $m\ge 1000$, $n=4m^9$, $T=m^8$, and let $A$ be an optimal two-coin set, so $S=a(n)$. We show

```math
6m^{12}\le a(4m^9)+1000\,m^{11}.
```

Suppose instead that $S<6m^{12}-1000m^{11}$, so in particular $S<6m^{12}$.

**Step 1.** By (c), $L\le S/m^8<6m^4$, so $L^2\le 36m^8$.

**Step 2.** Insert this and $2T\le 3m^8$ into (a), doubled: $n(n+1)\le 2n(3m^8+36m^8)+2KH$. With $n=4m^9$ this gives

```math
16m^{18}\le 312\,m^{17}+2KH .
```

**Step 3.** $K\ge m^6$. Otherwise $KH\le KS\le m^6 S<6m^{18}$ because $H\le S$, and then $16m^{18}<312m^{17}+12m^{18}$, which is false for $m\ge 1000$.

**Step 4.** By (b), $2H\le 2S+K-K^2$. Multiplying by $K>0$ and combining with step 2,

```math
16m^{18}-312m^{17}\le 2KH\le 2SK+K^2-K^3 .
```

**Step 5.** The cubic inequality $K^3+16m^{18}\ge 12m^{12}K$ holds for all $K\ge 0$, because $K^3-12m^{12}K+16m^{18}=(K-2m^6)^2(K+4m^6)$. Adding it to step 4 gives

```math
12m^{12}K\le 2SK+K^2+312m^{17}.
```

**Step 6.** Divide by $K$, using $K\ge m^6$ from step 3 and $K\le 2S/K+1\le 2S/m^6+1$ from (b): this yields $12m^{12}\le 2S+K+312m^{11}$, and $K\le 12m^6+1\le m^{11}$. So $6m^{12}\le S+157m^{11}$, contradicting the assumption.

The Lean proof carries out steps 1 to 6 as one integer inequality, `lower_algebra`, with the constant 1000 for convenience.

## Interpolation

Write $f(n)=a(n)$. For $n\ge 1$ let $u=(n/4)^{1/9}$ and $m=\lfloor u\rfloor$, so that $4m^9\le n\le 4(m+1)^9$ and $n^{4/3}=4^{4/3}u^{12}$. Since $f$ is nondecreasing, the two bounds give, for $m\ge 1000$,

```math
\frac{6m^{12}-1000m^{11}}{u^{12}}\le \frac{f(n)}{u^{12}}\le \frac{6(m+1)^{12}+3(m+1)^9}{u^{12}} .
```

Both $m/u$ and $(m+1)/u$ tend to $1$, and $1/u\to 0$. So $f(n)/u^{12}\to 6$, and therefore

```math
\frac{a(n)}{n^{4/3}}=\frac{f(n)}{4^{4/3}u^{12}}\longrightarrow \frac{6}{4^{4/3}}=\frac34\sqrt[3]{2}.
```

The last equality is $6\cdot 4^{-4/3}=6\cdot 2^{-8/3}=\frac34\cdot 2^{1/3}$.

## Remarks

- For an optimal set at $n=4m^9$, steps 3 and 6 show that the number $K$ of elements up to $m^8$, counting 0, lies between $m^6$ and $12m^6+1$. So it has order $n^{2/3}$, like Bevan’s construction.
- Martin Fuller’s 2025 OEIS comment gives a slightly better upper-bound family; it has the same leading term.
- The Lean proof formalizes the definition of $a(n)$ as a minimum over all finite sets of positive integers, its attainment, the covering construction, the lower bound, and the real limit. See [AUDIT.md](AUDIT.md) for the statement match and the port.
