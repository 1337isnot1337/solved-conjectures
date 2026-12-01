# Bounding full supports by discarding atypical divisors

Let $A(I)$ count all primary pseudoperfect numbers in an interval $I$. For every fixed $b\ge0$, uniformly for $I\subset[2,X]$ of length $H\ge X/(\log X)^b$, the following bound holds as $X$ tends to infinity:

```math
 A(I)\ll_b
 \sqrt{\frac{H\log\log X}{\log\log\log X}} .
```

In particular this holds for the full interval $[2,X]$ (with an immaterial endpoint adjustment). Yi Yu's December 1 short-interval paper gives $O(1+\sqrt{H\log X}/\log\log X)$ using the maximum possible number of prime factors of an integer up to $X$. We use that paper's bound at a lower cutoff and prove a tail estimate for the omitted solutions. This argument counts full prime supports of arbitrary shape and imposes no inheritance assumption. [Research note and proof of the cutoff estimate](https://doi.org/10.5281/zenodo.24720979)

**Tail estimate.** For any fixed $b,A\ge0$ there exists $C=C(b,A)$ such that the number of primary pseudoperfect $n\in I$ with $\omega(n)>C\log\log X$ is

```math
 \ll_{b,A} 1+\frac{\sqrt H}{(\log X)^A}.
```

Here $\omega$ counts distinct prime factors. We give the details because discarding atypical integers from an unrestricted count up to $X$ would lose the square-root scale.

Two facts from the cited note are needed. All primary pseudoperfect multiples of a fixed squarefree $d$ occupy one residue class modulo $d^2$: for $p\mid d$ we have $(d/p)(n/d)\equiv-1\pmod p$, which determines $n/d$ modulo $d$ by CRT. Also the divisors of $n$ have no successive ratio exceeding $K=1+\omega(n)$. Indeed the next ordered prime $p$ after a partial product $d$ satisfies $p\le Kd$ by comparing the remaining reciprocal sum with the positive deficit of denominator $d$. Multiplying the earlier divisors by $p$ then preserves multiplicative coverage by intervals of ratio $K$, inductively starting at 1. Both facts apply even when $n$ has unusually many factors.

Take $L=1+\log X/\log 2$, an upper bound for $K$. First restrict to a dyadic segment $y<n\le2y$ intersecting $I$, and write $J=\min(H,2y)$. There is a divisor $r$ between $\sqrt n$ and $L\sqrt n$. Its complement $n/r$ lies between $\sqrt n/L$ and $\sqrt n$. As the factors are coprime, at least one of them, say $d$, has $\omega(d)>(C/2)\log\log X$. Thus

```math
 \sqrt y/L\le d\le L\sqrt{2y}.
```

For each such $d$ the spacing bound counts at most $1+J/d^2\le1+2L^2$ possible $n$ in the segment and interval combined. For $Y\ge2$ we have

```math
 \sum_{d\le Y}2^{\omega(d)}
 =\sum_{d\le Y}\sum_{a\mid d}\mu^2(a)
 \le Y\sum_{a\le Y}\frac1a
 \le Y(1+\log Y).
```

At $Y=L\sqrt{2y}$, the number of candidate divisors is consequently at most $O(L\sqrt y\log X/(\log X)^{C\log(2)/2})$. Summing the spacing bound over candidates and the dyadic segments gives $O(\sqrt X(\log X)^{4-C\log(2)/2})$, using the geometric sum of $\sqrt y$. Since $\sqrt X\le\sqrt H(\log X)^{b/2}$, increasing $C$ in terms of $b,A$ proves the tail estimate.

For the remaining solutions use the cited note's bound $O(1+\sqrt{KH/\log(2K)})$ with known divisor 1 and $K=1+\lceil C\log\log X\rceil$. Adding the tail proves the assertion for all solutions.

The formal similarity to a known estimate for Giuga numbers needs care. Luca, Pomerance and Shparlinski's stronger square-root bound invokes the additional Carmichael divisibilities $p-1\mid n-1$ to gain a factor in the spacing modulus. These divisibilities fail even for the primary pseudoperfect number 6 at $p=3$. The estimate above uses only the two facts established for primary pseudoperfect numbers. It gives an upper count and leaves infinitude open. [Luca–Pomerance–Shparlinski, §§1–2](https://math.dartmouth.edu/~carlp/PDF/LPSIJMM1.pdf)
