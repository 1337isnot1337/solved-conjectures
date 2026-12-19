# Scalar estimates for small defects

We prove the two estimates (S2) and (S9) in the [small-defect argument](SMALL-DEFECTS.md). Throughout, $n\ge181$ and $1\le M\le m(n)$. All checks in the bounded ranges are explained in the [verification guide](VERIFICATION.md#coefficient-and-discrepancy-bounds).

## Coefficient ratios

Recall $Q_j(X)=D(X)(X/(1-X))^j$. The [integer checker](edge_bounds.py) verifies (S2) for $181\le n\lt65536$ by prefix sums. We now prove it beyond this range.

For either partition series and $s\ge32768$ we have

```math
D_s\le\frac{13}{\sqrt s}\sum_{b=0}^{s-1}D_b.
\tag{B1}
```

Count partitions of $s$ with at least $\sqrt s/12$ distinct sizes by deleting one part of any such size. The remaining partition determines the deleted size and hence the original partition. Deletion preserves both classes. This accounts for a factor $12/\sqrt s$.

To bound the rest, mark each distinct size with a factor $y=1/100$, even when counting ordinary partitions with repetitions. At $t=1/(4\sqrt s)$,

```math
\begin{aligned}
\log\prod_{k\ge1}
\frac{1-(1-y)e^{-tk}}{1-e^{-tk}}
&=\sum_{j\ge1}\frac{1-(1-y)^j}{j(e^{tj}-1)}
\\ &\le t^{-1}\left(y(1+\log100)+1/100\right).
\end{aligned}
```

Use $jy$ for the numerator through $j=100$ and one thereafter. Multiplying the product by $`e^{ts}y^{-\sqrt s/12}`$ bounds the number of partitions with fewer distinct sizes, and gives at most $`e^{0.9\sqrt s}`$. On the other hand the first $`b=\lfloor\sqrt{2(s-1)}\rfloor`$ positive odd integers sum to $b^2$. By complementation at least $2^{b-1}$ subsets have sum at most $s-1$. Thus the cumulative count for either class is at least $`2^{b-1}\ge e^{0.97\sqrt s-1.4}`$. The ratio is at most $1/\sqrt s$ on the indicated range, proving (B1).

Write $T=\sqrt n\ge256$ and consider $Q_{j-1}(n)$ for $1\le j\le M\le3T/2$. In the convolution with $D_s$, the terms with $s\ge n/2$ are at most $`(13\sqrt2/T)Q_j(n)`$ by (B1), since the extra factor $X/(1-X)$ takes a preceding partial sum. For $s\lt n/2$ and $j>1$ the ratio of the two coefficients of the powers of $X/(1-X)$ at degree $n-s$ is

```math
\frac{\binom{n-s-1}{j-2}}{\binom{n-s-1}{j-1}}
=\frac{j-1}{n-s-j+1}\le\frac{3.1}T.
```

For $j=1$ the numerator coefficient is zero here. The two factors add to less than $1/10$, proving (S2).

## Evaluating the discrepancy bound

Use $N=n-M+1$ as in (S7). For any real $b\ge M$ put $x=n/b$. For $1\le h\le M$ and $0\le s\le n$,

```math
e^{s/x}(1-s/n)^{M-h}
\le e^{b-M} e^h (1-h/M)^{M-h}.
\tag{B2}
```

Indeed bound $e^{(b-M)s/n}$ by $e^{b-M}$ and maximize the remaining factor at $s/n=h/M$.

For given $h$, sum $e^{-s/x}N_h(\pi)$ over all types with parts in $[2,h]$ and arbitrary size $s$. By (D1) of the [derangement estimates](DERANGEMENTS.md) with the product restricted to this interval, the answer is at most $H_h(x)J_h(x)$, where

```math
\begin{aligned}
H_h(x)&=\prod_{j=2}^h(1+x/j),
\\ J_h(x)&=\sum_{a=0}^h [z^a]\prod_{j=2}^h(1-x z^j/j)^{-1}.
\end{aligned}
```

In fact the unmarked geometric factor is $`1+1/(e^{j/x}-1)\le1+x/j`$, and after factoring it out the marked series has ratio $`z^j/(e^{j/x}-1)`$ bounded coefficientwise by $xz^j/j$.

### Degrees 181 through 3600

Set $b=M$, and put $`T_h=\sum_{s=0}^{2h-1}\sum_{i=0}^h A(s,i)`$ using (D1) including the empty type. In (S8), apply (B2) to the first term and bound $(1-s/n)^{M-h}$ by one for the reflection term. Dropping the upper limit on part sizes in that latter term gives

```math
\mathcal E\le
\sum_{h=1}^M\frac{(M)_h}{N^h}
\left(
 e^h(1-h/M)^{M-h}H_h(x)J_h(x)+hT_h
\right).
\tag{B3}
```

The integer checker verifies (S9) with this upper bound, replacing $x$ by $\lceil n/M\rceil$ in $H_h,J_h$ and $e$ by $68/25$. For the lower bound it suffices to use the distinct-odd series since its coefficients are no larger than the ordinary partition numbers.

### Larger degrees

Now $n>3600$. Put $T=\sqrt n$, $b=\max(M,T/4)$ and $x=n/b\ge40$. We show

```math
\mathcal E\le U(n,M):=9\exp\left(b-M+\frac54\sqrt{x}\right).
\tag{B4}
```

Bound $J_h(x)$ by evaluating the product at $z=x^{-1/2}$ and multiplying by $x^{h/2}$. The factor for $j=2$ is two, and the sum of the ratios for $j\ge3$ is at most $1/(3(\sqrt x-1))$. Hence $J_h(x)\le(9/4)x^{h/2}$. Also

```math
(M)_h e^h(1-h/M)^{M-h}\le M^h h!e^h/h^h\le M^h e h.
```

The first inequality uses that the probability of exactly $h$ successes in $M$ trials with success probability $h/M$ is at most one. The second follows by bounding $\log(h!)$ by $\log h$ plus the integral of $\log t$ from one to $h$.

Bound the multiplier for the two kinds of charges in (S8) by $1+h$, apply (B2), and put $`z=M\sqrt{x}/N\le40/(39\sqrt{x})`$. Since $`H_h(x)=\binom{x+h}h/(x+1)`$, extending the sum to infinity gives

```math
\begin{aligned}
e^{M-b}\mathcal E
&\le \frac{9e}{4(x+1)}
\sum_{h\ge1}h(h+1)\binom{x+h}h z^h
\\ &=\frac{9e}{4}\left((x+2)z^2+2z(1-z)\right)(1-z)^{-x-3}.
\end{aligned}
```

Differentiate the binomial series twice to obtain the identity. The prefactor is at most nine, using $z\le0.163$, $xz^2\le(40/39)^2$ and $e\lt2.72$. Finally

```math
-(x+3)\log(1-z)
\le (x+3)z\left(1+\frac{z}{2(1-z)}\right)
\le\tfrac54\sqrt{x}.
```

This proves (B4).

## Lower bound for the main term

In (B4), $U(n,M)$ decreases with $M$ for fixed $n$. It is therefore enough to prove for each $1\le j\le m(n)$, using the smaller distinct-odd series,

```math
\frac25\frac{Q_j(n)}{\binom nj}\ge \frac23+U(n,j).
\tag{B5}
```

For $n>3600$ we have

```math
\frac{Q_j(n)}{\binom nj}
=\frac jn\sum_{s=0}^{n-j}D_s
\prod_{i=1}^{j-1}\left(1-\frac{s}{n-i}\right).
\tag{B6}
```

It follows that multiplying the ratio by $n$ gives a nondecreasing function of $n$ for fixed $j$. For $3601\le n\lt65536$ the [integer checker](edge_bounds.py) verifies (B5) on the intervals $k^2\le n\lt(k+1)^2$. It uses (B6) at the left endpoint for the product sum, and the right endpoint to bound $n$ in the denominator and $U$ from above.

It remains to prove (B5) when $T=\sqrt n\ge256$. Choose a constant $0<c\le1$ and take the first $\lfloor cT\rfloor$ odd integers. At least $2^{cT-2}$ subsets have sum $s\le c^2 n/2$ by complementation. All these sums are at most $n-j$. For each, using $`\log(1-y)\ge-y/(1-y)`$, the product in (B6) is at least

```math
\exp\left(-\frac{js}{n-j-s}\right)
\ge
\exp\left(-\frac{c^2 j}{2-c^2-3/T}\right).
```

Here is the resulting comparison. The last two columns bound the ratio in (B6) from below and the exponent in (B4) from above, respectively. The endpoints may be used in either adjacent row.

| Range of $j$ | $c$ | Lower bound on the ratio | Upper bound on $\log(U(n,j)/9)$ |
| :--- | ---: | :--- | :--- |
| $1\le j\le T/4$ | $1$ | $`e^{0.69T-1.02j}/(4T^2)`$ | $`T/4-j+2.5\sqrt T`$ |
| $T/4\le j\le T/2$ | $0.7$ | $`e^{0.32T}/(16T)`$ | $`2.5\sqrt T`$ |
| $T/2\le j\le T$ | $0.5$ | $`e^{0.20T}/(8T)`$ | $`1.77\sqrt T`$ |
| $T\le j\le3T/2$ | $0.4$ | $`e^{0.14T}/(4T)`$ | $`1.25\sqrt T`$ |

For example, the last exponent on the left uses $`0.4\log2-0.24/(2-0.16-3/256)>0.14`$. In the second row $`0.7\log2-0.245/(2-0.49-3/256)>0.32`$. The table proves (B5) directly. More explicitly, after subtracting the upper exponent from the logarithm of the lower bound, the four differences are bounded below by

```math
\begin{aligned}
&0.435T-2.5\sqrt T-\log(4T^2),
\\ &0.32T-2.5\sqrt T-\log(16T),
\\ &0.20T-1.77\sqrt T-\log(8T),
\\ &0.14T-1.25\sqrt T-\log(4T).
\end{aligned}
```

All four functions increase for $T\ge256$ and exceed four there. Since $(2/5)e^4>9+2/3$, (B5) follows. This completes (S9) and the [small-defect estimate](SMALL-DEFECTS.md).
