# Large-order witnesses near rational multiples of powers of two

**Conditional theorem.** Assume GRH for Dedekind zeta functions. Let $K=\lfloor\log n/\log2\rfloor$. For every sufficiently large integer $n$ admitting a relation

```math
dn=a2^t+b,\qquad
a,d\ge1,\quad b\ne0,\quad t\ge0,\qquad
\max(a,\lvert b\rvert,d)\le H=\exp(\sqrt K/1000)
```

in integers, there is a prime $K/10<p\le K$ at which 2 is a primitive root and $p\nmid n$. Consequently some $1\le k\le p-1$ makes $p$ a proper divisor of $n-2^k$. The threshold in this statement is uniform in all four parameters.

This excludes whole growing neighborhoods on **both** sides of every sufficiently large power of two. For example all integers $n=2^t+b$ with $0<\lvert b\rvert\le\exp(\sqrt{t-1}/1000)$ are excluded for large $t$. The center itself is even. More generally, the rational slope, denominator and signed error in the displayed relation can all vary with $n$.

## The two densities

Write $A=0.3739558\ldots$ for Artin's constant. Under GRH the primes having primitive root 2 have density $A$ among primes. The subfamily congruent to 1 modulo 5 has density $\alpha=4A/19$, and the other residue classes together have density $\beta=15A/19$. In Moree's Theorem 2 use $a=1,f=5,g=2,h=1$: the quadratic discriminant is 8, its correction factor is 1, and the factor at 5 relative to $A$ is $(1-1/5)/(1-1/20)$ before division by 4. Both applications concern fixed progressions. [Moree, Theorems 1–3](https://arxiv.org/pdf/0707.3062)

Assume for a contradiction that all primes of primitive root 2 in $(K/10,K]$ divide $n$. Discard primes dividing $10ab$, of total logarithmic weight $O(1+\log H)$. Write $t=5s+j$ with $0\le j\le4$ and reduce the nonzero rational number

```math
z=\frac{-b}{2^j a}=U/V,\qquad V>0.
```

We have $\lvert U\rvert\le H$ and $V\le16H$. For each remaining prime $p$ we have $z\equiv(2^s)^5$ modulo $p$.

## When the rational number is not a fifth power

The splitting field $L=\mathbb Q(\zeta_5,z^{1/5})$ has degree 20. Indeed, some prime valuation of $z$ is not divisible by 5 (the sign is itself a fifth power). Passing to $\mathbb Q(\zeta_5)$ multiplies that valuation by a divisor of 4, so $z$ is still not a fifth power. Over a field containing the fifth roots of unity, adjoining its fifth root then gives degree 5: the extension is normal and its nontrivial Galois group embeds in the group of fifth roots of unity.

Put $W=UV^4$. Its fifth root generates the same relative extension. The relative field discriminant divides the polynomial discriminant of $X^5-W$. The tower formula, the cyclotomic discriminant 125 and $\lvert W\rvert\le16^4H^5$ give

```math
\lvert\Delta_L\rvert\le125^5(5^5\lvert W\rvert^4)^4,
\qquad \log\lvert\Delta_L\rvert\le80\log H+O(1).
```

For every remaining prime congruent to 1 modulo 5, the polynomial splits into distinct linear factors modulo $p$, and $p$ splits completely in $L$. Indeed $p$ is coprime to $5UV$, and Frobenius fixes the fifth roots of unity and every root of $X^5-W$. Each such prime supplies 20 prime ideals of norm $p$.

Give each rational prime $p\le K$ the nonnegative weight $(1-p/K)\log p$. Partial summation from the fixed density above shows that the retained primitive-root primes congruent to 1 modulo 5 in our band have total weight

```math
\left(\alpha\frac{(1-1/10)^2}{2}+o(1)\right)K .
```

The discarded logarithmic weight is $o(K)$ uniformly. In the opposite direction, the total weight of all completely split primes up to $K$ is at most $\psi_L^{(1)}(K)/(20K)$, where the smoothed ideal sum counts each prime ideal power of norm $m\le K$ with weight $(K-m)$ times its von Mangoldt weight. By the explicit GRH bound of Grenié and Molteni, Theorem 1.1, this upper bound is at most

```math
\frac K{40}
+\frac{0.5375}{20}\sqrt K\log\lvert\Delta_L\rvert
+O(\sqrt K+\log\lvert\Delta_L\rvert+\log K).
```

The omitted constants are absolute since the degree is 20. This is at most $(0.025+0.00215+o(1))K$, whereas the lower coefficient exceeds 0.0318. The contradiction is uniform even as the field varies with the input. [Grenié–Molteni, Theorem 1.1](https://arxiv.org/pdf/1312.4465)

## When the rational number is a fifth power

Write $z=(u/v)^5$ in lowest terms with $v>0$. Then $\lvert u\rvert\le H^{1/5}$ and $v\le(16H)^{1/5}$. At every retained primitive-root prime not congruent to 1 modulo 5 the fifth-power map is injective on the units. Hence $p$ divides the integer $v2^s-u$. This integer is nonzero, since equality would imply $dn=0$.

Their product has logarithm $(0.9\beta+o(1))K$ by partial summation, with $0.9\beta>0.265$. On the other hand $2^t\le dn+\lvert b\rvert\le H(n+1)$, giving

```math
\log\lvert v2^s-u\rvert\le\frac{\log 2}{5}K+O(1+\log H).
```

The coefficient on the right is below 0.139. This also contradicts divisibility. Thus the prime $p$ in the theorem exists. Since $p\nmid n$ and 2 generates the units, some $1\le k\le p-1$ gives $n\equiv2^k$ modulo $p$. We have $n-2^k\ge n/2>p$.

**Remaining gap.** General integers need not have a relation at this height. In a dyadic block $[X,2X]$, fixing $a,b,d,t$ determines at most one $n$, and the height bound gives $O(H^3\log X)$ possible relations with $H=\exp(O(\sqrt{\log X}))$. This is $X^{o(1)}$. The argument supplies a pointwise witness on its full stated domain, with GRH as an explicit hypothesis. The arbitrary-integer case of the 105 problem stays open.
