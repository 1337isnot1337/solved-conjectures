# What the starting points must reveal about the steps

[A strict improvement of the Katz–Tao exponent](strict.md) uses a different argument. See the [explicit gap](gap.md) and [author audit](audit.md). The full arithmetic Kakeya problem remains open.

[Long progressions with arbitrary positive real steps](long.md) gives a separate lower bound for the union, including a version with missing terms. For example, when the length is the fourth root of the number of steps, the exponent in the union size is at least seven eighths up to a vanishing loss. See the [audit](long-audit.md) and [finite checks](long_check.py).

For each positive integer $`d\le N`$, choose an arbitrary integer $`a_d`$ and put

```math
 S=\{a_d+jd:1\le d\le N,\quad 0\le j\lt L\}.
```

[Bourgain's question as recorded by Green and Ruzsa, (1.1)](https://arxiv.org/pdf/1712.02108#page=4) asks whether for every fixed $`\eta,\epsilon>0`$, length $`L=\lceil N^\eta\rceil`$ forces $`|S|\ge N^{1-\epsilon}`$ for all sufficiently large $`N`$. The limit inferior is what matters here. This question is weaker than their Conjecture 1, in which one first sends $`N`$ to infinity at **fixed** length.

**Research result, December 11, 2026.** The two estimates below give the desired conclusion when the first digits of the starts reveal little extra information about subsequent digits of the steps. They give necessary conditions on every choice of witnesses to a counterexample. The general question remains open. [Sources and scope](sources.md) · [Issue 1381](https://github.com/1337isnot1337/solved-conjectures/issues/1381).

## Residue classes

Use natural logarithms throughout. For a discrete variable $`X`$ write $`H(X)`$ for Shannon entropy. The quantity $`I(X;Y\mid Z)=H(X\mid Z)-H(X\mid Y,Z)`$ measures the additional information about $`X`$ supplied by $`Y`$ after observing $`Z`$.

Let $`D`$ be uniform on $`1,\ldots,N`$ and let $`A=a_D`$. Choose any divisibility chain

```math
 1=m_0\mid m_1\mid\cdots\mid m_r,\qquad
 m_r\ge N,\qquad q_i=m_i/m_{i-1}\ge2.
```

Set $`D_i=D\bmod m_i`$ and $`A_i=A\bmod m_i`$, using least nonnegative residues. No coprimality between successive quotients is needed. Put

```math
 B(q)=\sum_{e\mid q}\frac{\varphi(e)}e,\qquad
 E=\sum_{i=1}^r I(D_i;A_{i-1}\mid D_{i-1}).
```

**Proposition 1.** With $`S_j=\{a_d+jd:1\le d\le N\}`$,

```math
 \log |S|\ \ge\ \frac1L\sum_{j=0}^{L-1}\log |S_j|
 \ \ge\ \log N-E-\sum_{i=1}^r\log\left(B(q_i)+\frac{q_i-1}{L}\right).
```

In particular, for prime quotients at most $`L`$ the cost after $`E`$ is at most $`r\log 3`$. If each such prime divides $`L`$, it is at most $`r\log 2`$.

### Proof

Fix a layer $`i`$, abbreviate $`q=q_i`$ and $`m=m_{i-1}`$, and condition on any positive-probability value of $`(D_{i-1},A_{i-1})`$. In this conditional space write $`U=\lfloor D/m\rfloor\bmod q`$, $`V=\lfloor A/m\rfloor\bmod q`$. The new digit of $`A+jD`$ is $`Z_j=V+jU\bmod q`$ up to translation by a carry determined by the conditioning and $`j`$.

Write $`w(u)=\Pr(U=u)`$ and $`z_j(z)=\Pr(Z_j=z)`$. Jensen's inequality gives

```math
 H(U)-\frac1L\sum_j H(Z_j)
 =\frac1L\sum_j\mathbb E\log\frac{z_j(Z_j)}{w(U)}
 \le\log\left(\frac1L\sum_j\mathbb E\frac{z_j(Z_j)}{w(U)}\right).
```

To bound the last average, take an independent copy $`(U',V')`$ in this conditional space. For each fixed outcome $`(u',v')`$ of that copy, sum over the possible $`u`$ of the first copy, using the conditional distribution of $`V`$ given $`U=u`$. The factor $`w(u)`$ cancels. The term $`u=u'`$ contributes at most one. For every other $`u`$ and every value $`v`$, equality of the projected values requires

```math
 (u-u')j\equiv v'-v\pmod q.
```

This holds on at most one residue class modulo $`q/\gcd(u-u',q)`$. Its relative frequency is at most $`\gcd(u-u',q)/q+1/L`$, with the last summand unnecessary if $`q`$ divides $`L`$. Summing, including the diagonal, and using

```math
 \frac1q\sum_{h\bmod q}\gcd(h,q)
 =\frac1q\sum_{h\bmod q}\sum_{e\mid\gcd(h,q)}\varphi(e)
 =B(q)
```

proves the one-digit estimate. This argument permits arbitrary dependence of $`U`$ and $`V`$.

For fixed $`j`$ apply the chain rule to $`(A+jD)\bmod m_r`$. At each digit, conditioning on the two input prefixes can only decrease entropy compared with conditioning on the output prefix, a function of them. Average the one-digit bounds. The surviving input entropy is

```math
 \sum_i H(D_i\mid D_{i-1},A_{i-1})=H(D_r)-E=\log N-E.
```

The support of each output has at most $`|S_j|`$ elements, as required.

## Ordinary binary prefixes

There is a version starting with the *leading* digits. Write $`n=\lceil\log_2(N+1)\rceil`$, $`x=D/2^n`$, and let $`y`$ be the fractional part of $`A/(L2^n)`$. Choose any partition $`0=b_0\lt b_1\lt\cdots\lt b_r=n`$ with $`Q_i=2^{b_i-b_{i-1}}\le L`$. Put

```math
 X_i=\lfloor 2^{b_i}x\rfloor,\qquad Y_i=\lfloor 2^{b_i}y\rfloor,\qquad
 E_{\rm real}=\sum_i I(X_i;Y_{i-1}\mid X_{i-1}).
```

**Proposition 2.** For $`L\ge2`$,

```math
 \log |S|\ \ge\ \log N-E_{\rm real}-\log 2
 -\sum_i\log\bigl(3(8+4\log Q_i)\bigr).
```

### Proof

Use $`P_j=y+(j/L)x`$ and its leading digits $`P_{j,i}=\lfloor 2^{b_i}P_j\rfloor`$. Given an integer in $`S_j`$, the fractional part of $`P_j`$ is determined. Since $`0\le P_j\lt 2`$, $`P_{j,r}`$ takes at most $`2|S_j|`$ values.

Condition on a parent square, i.e. fixed $`(X_{i-1},Y_{i-1})`$. Write $`Q=Q_i`$. Repeat the Jensen argument with $`U=X_i`$ and $`Z_j=P_{j,i}`$. For two samples whose horizontal child indices differ by $`h\ge2`$ in absolute value, their horizontal separation is at least $`(h-1)2^{-b_i}`$. Coincidence in the projected child bin requires

```math
 \left|(y-y')+\frac jL(x-x')\right|\lt 2^{-b_i}.
```

As a condition on $`j/L`$ this describes an interval of length at most $`2/(h-1)`$. Its frequency is at most $`2/(h-1)+1/L`$. At most three child indices have distance at most one. Summing over the other indices gives at most

```math
 3+4\sum_{h=1}^{Q-2}\frac1h+\frac QL\le 8+4\log Q
```

in total, with an empty sum interpreted as zero. Thus the average conditional entropy of $`P_{j,i}`$ is at least that of $`X_i`$ minus $`\log(8+4\log Q)`$.

At the parent scale $`P_{j,i-1}`$ has at most three possible values given the parent square, since its rescaled projection has length at most two. Consequently

```math
 H(P_{j,i}\mid P_{j,i-1})
 \ge H(P_{j,i}\mid X_{i-1},Y_{i-1})-\log 3.
```

Sum over layers and average over $`j`$ as in Proposition 1. Now $`X_r=D`$, which proves the bound.

## Consequences and limitation

For fixed $`\eta>0`$ one may use boundedly many blocks in either proposition. For example take powers of two with block length at most $`\lfloor\log_2 L\rfloor`$, using full blocks until the last. Then $`B(2^s)=1+s/2`$. Both estimates cost only $`O_\eta(\log\log N)`$ beyond the respective information sum.

In particular a set of size at most $`N^{1-\epsilon}`$ forces **both** sums to exceed $`\epsilon\log N-O_\eta(\log\log N)`$, for every bounded-length choice of these partitions. An information sum of $`o(\log N)`$ for even one chain suffices for the desired lower bound. For instance, if congruence of steps modulo each parent modulus forces the corresponding starts into at most $`T`$ residue classes there, the cost $`E`$ is at most $`r\log T`$. With $`T=N^{o(1)}`$ this proves the desired estimate for that class of witnesses. The same conclusion holds for the leading digits when at most $`T`$ vertical parent bins occur above each horizontal parent bin.

These are only necessary tests for a counterexample. For $`N=p^2`$, $`D`$ uniform on $`1,\ldots,p^2`$ and $`A=\lfloor(D\bmod p^2)/p\rfloor`$, the chain $`1,p,p^2`$ loses $`\log p`$ even though $`A+D`$ takes at least $`p^2-1`$ values. The excluded step $`p^2`$ aside, the map $`d\mapsto d+\lfloor d/p\rfloor`$ is strictly increasing. A proof for arbitrary starts must recover information lost by conditioning on both input prefixes or find a different obstruction.
