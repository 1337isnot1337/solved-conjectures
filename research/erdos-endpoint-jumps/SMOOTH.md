# The rate of approach to 3/32

[Four-uniform construction](FOUR.md) · [Endpoint project](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1383)

**Proposition.** For the cycles $`G_n`$ of the four-uniform proof, let $`V_n`$ be the maximum of the edge polynomial at total mass four. Then

```math
V_n=1+\frac{1}{36n^6}+\frac{1}{18n^7}+O(n^{-8}).
```

In particular $`V_n-V_{n+1}\sim 1/(6n^7)`$. Thus $`3/32`$ is a **smooth non-jump** in the sense of [Liu and Pikhurko, Problem 6.1, p. 21](https://arxiv.org/pdf/2605.25914#page=21). The normalized Lagrangians $`3V_n/32`$ decrease strictly to $`3/32`$ after deleting a finite prefix, and consecutive excesses have ratio tending to one.

This strengthens the rate in [the original proof](FOUR.md). It leaves open a right interval at this endpoint and the general approximation question of Liu and Pikhurko.

## Lower bound

Use the weights of [the cycle test](FOUR.md#strict-gain-on-the-cycle) with $`h=2/(3n^2)`$ in place of $`1/(2n^2)`$, retaining $`u=h/4`$. All other formulas are unchanged, including the vanishing of the two lists of squares. In particular

```math
x=1/n+h(1/2-2/n),\qquad y=1/n+h/2.
```

The resulting excess is exactly

```math
u\left((h-u)xy-\frac{3+h}{4}h^2\right)
=\frac1{36n^6}+\frac1{18n^7}-\frac{37}{324n^8}-\frac1{27n^9}.
```

## Every maximum has small distinguished weights

Use the normalization, notation and estimates (1)–(4) from [the four-uniform proof](FOUR.md). The arguments through (2) apply to arbitrary sets $`T_i`$. The cycle here has $`t_i=a_{i+1}+a_{i+2}`$ with indices modulo $`n`$. At any maximizer, write $`d=x+y`$, $`m=xy`$, $`h=1-A`$, $`s=U/(U+V_0)`$ and $`\alpha=d-h`$. These are the rescaled variables there. In particular $`0\lt d\le9/8`$. The estimates give

```math
0\lt h\lt4m/3,\qquad 0\lt s\lt4m/9,\qquad
E_1=\sum_i a_i(b_i-\beta)^2=O(m^2),\qquad
E_2=\sum_i b_i(t_i-\alpha)^2=O(m^3).
```

Here $`\beta=y-h/2`$. For the energies use (2), with $`W=1+3s`$ bounded and $`hm=O(m^2)`$.

Call an index small if $`b_i\lt L=y^2/(3d)`$. By the calculation of $`Z`$ there, $`\beta-L\ge y/4`$. In fact $`h/(2y)\le2x/3\le (3/4)(1-y/d)`$. Hence

```math
\sum_{b_i\lt L}a_i\le16E_1/y^2=O(d^2). \qquad (5)
```

No two consecutive indices are small. Suppose otherwise. If there is a non-small index, choose the non-small $`i`$ immediately before a run of at least two small ones. If all are small, $`E_1\ge A Z^2`$ and one can choose $`i`$ with $`(t_i-\alpha)^2`$ minimum, just as in the proof of (3). In either case, with $`Z=\beta-L`$, we get

```math
E_1\ge t_i Z^2,\qquad E_2\ge L(t_i-\alpha)^2.
```

These are exactly the two inputs to (3). The contradiction from (3) and (4) uses no further ordering assumption.

There are therefore at least $`n/2`$ non-small indices. Summing their $`b_i`$ gives $`ny^2/d=O(1)`$, since $`B\le7/6`$. In particular $`y=o(1)`$. On every non-small index we have

```math
|t_i-\alpha|\le\sqrt{E_2/L}
=O\left(m^{3/2}\sqrt{d}/y\right)=O(d^2\sqrt{y}).
```

Thus $`t_i=d(1+o(1))`$ uniformly on these indices since $`h=O(dy)`$ and $`d`$ is bounded. But $`\sum_i t_i=2A\le2`$. This proves $`d=O(1/n)`$.

## Recovering the second term

We need accuracy beyond the estimate on individual $`t_i`$. By Cauchy–Schwarz,

```math
\sum_{b_i\ge L} |t_i-\alpha|
\le \sqrt{nE_2/L}=O(\sqrt n\,d^2\sqrt y)=O(n^{-2}).
```

If $`i`$ is small, $`i-1`$ is non-small and $`t_i\ge t_{i-1}-a_i`$. So (5) shows that the sum of all positive parts $`(\alpha-t_i)_+`$ is $`O(n^{-2})`$. Consequently

```math
n(d-h)\le2A+O(n^{-2}),\qquad
d\le 2/n+h+O(n^{-3}),\qquad
m\le d^2/4\le n^{-2}+h/n+O(n^{-4}).
```

The expression for the maximum before (1), together with $`q\ell^3\le1`$ and $`t-1\le7sm/4`$ from the distinguished-edge estimate, gives

```math
V_n-1\le s\left((h-s)m-\frac34h^2\right)+O(m^4).
```

Indeed we discard the nonnegative energies and the loss from the second cubic. The term $`s(1-s)(t-1)m`$ is $`O(m^4)`$. If $`h\le s`$, the last display gives $`V_n-1=O(n^{-8})`$, contradicting the lower bound for large $`n`$. We can therefore substitute the upper bound on $`m`$.

Put $`H=n^2 h`$ and $`S=n^2 s`$, both bounded. We obtain

```math
n^6(V_n-1)\le
\frac1{36}-(S-1/6)^2-\frac34 S(H-2/3)^2
+\frac{SH(H-S)}{n}+O(n^{-2}).
```

Comparison with the lower bound first gives $`S\to1/6`$ and $`H\to2/3`$. The numerator of the correction equals $`1/18`$ there. Its difference from $`1/18`$ is bounded by a constant times $`|S-1/6|+|H-2/3|`$ by boundedness. Since $`S`$ is now bounded below away from zero, the two negative squares absorb this error divided by $`n`$, up to $`O(n^{-2})`$. The lower bound matches both coefficients. Subtracting successive expansions gives the stated difference. $`\square`$

## Checks and limits

I used the [rational checker](four_check.py) to evaluate the changed test on the simple edge lists for sizes 4 through 10 and 12, 15, 20, 28, 33, 42, 51 and 60, and separately checked the exact lower polynomial and completion of the two squares by symbolic expansion. These are cross-checks of the hand proof. They do not compute the global optimizer. The smoothness assertion is specific to these cycles. No independent review, formal verification or refereeing is claimed.

The [earlier search](SOURCES.md) was supplemented on 11 December 2026 by the preprint number, the term “smooth non-jump”, both endpoint problem numbers, the four-uniform ratio and the current author and repository searches. I read Liu and Pikhurko's definition and checked the seven citing titles returned for their paper. I found no earlier determination of this rate. Some forward queries were rate-limited, including OpenAlex, and some individual sources were unavailable. This is a bounded search.
