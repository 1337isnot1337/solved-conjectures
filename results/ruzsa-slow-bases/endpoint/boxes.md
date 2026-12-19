# A shared precision budget for all digit carries

**Research lemma for [Ruzsa's endpoint](https://github.com/1337isnot1337/solved-conjectures/issues/1533).** The [previous rotation estimate](../fields.md) pays a power of the logarithm of the frequency cutoff for each coordinate. Here the total cost is exponential in the dimension plus the number of bits of absolute accuracy. This is a sparse grid estimate. It suffices even when the dimension and precision are both small constant multiples of the logarithm of the row count.

## A random rotation estimate

Write $`e(x)=\exp(2\pi\mathrm i x)`$. Take primes $`p_1,\ldots,p_m`$, allowing repetitions, and set $`G=\prod_i\mathbb Z/p_i\mathbb Z`$. A box is a product of cyclic intervals, possibly empty or full. Suppose $`I`$ is a set of $N$ integers, pairwise distinct modulo each $`p_i`$. Let $v$ be uniform on $G$. For every integer $`L\ge 8m+8`$ with $`\min_i p_i\gt2^{L+4}`$ we have

```math
\sup_{Q\ \mathrm{box}}
\left|\#\{a\in I: av\in Q\}-N\frac{\#Q}{\#G}\right|
\le N\,2^{-L/2+C m}+Z(v),
\qquad
\mathbb E Z\le 2^{C(L+m)}\sqrt N
```

for an absolute constant $C$, with $`Z\ge0`$. Translations of all the points are already allowed by the supremum. One can use arbitrary coordinate projections by taking the unused intervals to be full.

### Univariate bounds

Use normalized Fourier coefficients. On a cyclic interval $J$ of length $l$ in a prime cycle of size $p$, give its points the coordinates $`0,\ldots,l-1`$ in order. Set

```math
r(x)=\min(x+1,l-x)
```

on those coordinates and zero off the interval. For $`k=0,\ldots,L`$ set $`w_k=p2^{-k}`$ and $`f_k=\min(1,\max(0,r/w_k-1))`$. With $`f_{-1}=0`$ use the nonnegative decomposition

```math
1_J=\sum_{k=0}^{L+1}u_k,\qquad
u_k=f_k-f_{k-1}\quad(0\le k\le L),\qquad
u_{L+1}=1_J-f_L.
```

The last, discontinuous term will only enter through a majorant. For $`t=0`$ use $`b_0=1`$. For $`1\le t\le L+1`$ majorize the tail $`1_J-f_{t-1}`$ by $`b_t`$, the maximum of two trapezoids about the endpoint residues. Each is one within cyclic distance $`2w_{t-1}`$, decreases linearly to zero at distance $`4w_{t-1}`$ and is zero farther away. For the empty interval take the positive-index majorants to be zero.

For $`a_k=u_k`$ with $`k\le L`$, or $`a_k=b_k`$ with $`k\le L+1`$, both the mean and every Fourier coefficient satisfy

```math
|\widehat a_k(\xi)|\le
W_k(\xi)=C_1\min\left(2^{-k},\frac{2^k}{\max(1,|\xi|_p)^2}\right),
\qquad \sum_{\xi\bmod p}W_k(\xi)\le C_2 .
```

Here $`|\xi|_p`$ is distance to zero in the cycle. Indeed each function is bounded by one and supported on $`O(p2^{-k})`$ points. The piecewise linear interpolation used to define it has boundedly many changes of slope and slopes $`O(2^k/p)`$. Consequently the sum of absolute cyclic second differences of its samples is $`O(2^k/p)`$. This also holds at the wrap since the small ramps vanish at the ends of the original interval, and the majorants use cyclic distance. At nonzero frequency divide by $`|1-e(\xi/p)|^2\gg |\xi|_p^2/p^2`$. Summing the two bounds on either side of $`2^k`$ proves the claim.

### Truncating a product

For a box $`Q=\prod J_i`$ let $P$ be the sum of products of the $`u_{k_i}`$ over $`\sum k_i\le L`$. Then

```math
0\le1_Q-P\le B,\qquad
B=\sum_{t_1+\cdots+t_m=L+1}\prod_i b_{t_i}.
```

Indeed every omitted tuple dominates at least one nonnegative tuple $t$ in the last sum coordinate by coordinate. Summing all terms that dominate that $t$ gives a product of tails. The normalized mean of $B$ is at most

```math
\binom{L+m}{m-1}C_1^m2^{-L-1}\le 2^{-L/2+O(m)} .
```

For the last inequality bound the coefficient of degree $`L+1`$ in $`(1-x)^{-m}`$ by evaluating at $`x=2^{-1/2}`$.

Both $P$ and $B$ have Fourier coefficients dominated by a **common envelope independent of the endpoints**. Sum the products $`\prod_i W_{k_i}(\xi_i)`$ over all tuples with total at most $`L+1`$. Its total mass is at most

```math
\binom{L+1+m}{m}C_2^m\le2^{O(L+m)}.
```

For each nonzero character $`\chi`$ of $G$,

```math
\mathbb E_v\left|\sum_{a\in I}\chi(av)\right|^2=N
```

since two distinct indices give orthogonal functions of $v$ by the hypothesis on differences. Take $`Z(v)`$ to be twice the sum of the envelope times the moduli of these character sums over nonzero characters. Cauchy–Schwarz gives the asserted expectation. Fourier inversion on $P$ and $`P+B`$ sandwiches the box count with error at most $`Z+N\mathbb E_G B`$, proving the estimate.

## Simultaneous form for the rows

Use the [row ranges and progressions](../fields.md) of the two-sided bounds. Let $`T=j^\tau`$ and allow $`m\le C_0\kappa\log_2 j`$, with $`C_0`$ fixed and positive constants $`\kappa\le\tau`$ sufficiently small. As there, row moduli are comparable to $j$, row periods and all legal prime exponent tuples have only $`(\log j)^{O(1)}`$ possibilities per geometric epoch, and the primes grow faster than every power of $j$. The period bound here includes the size of a combined period. The estimate gives absolute error at most $`R_{\min}/T`$ for every subinterval of every legal progression on a tail of epochs.

To see this, take a common upper value of $T$ for the epoch and its two neighbors. Choose $`L=C_3\lceil\log_2 T\rceil`$ with a fixed sufficiently large $`C_3`$ depending only on $`C_0`$ and the absolute constants above. Then $`N2^{-L/2+C m}\le 2R_{\min}/T^5`$ and the mean bound is $`T^{O_{C_0}(1)}\sqrt j`$. Check prefixes on a grid of step $`\max(1,\lfloor R_{\min}/T^3\rfloor)`$ along each residue progression in the row range. These prefixes meet the distinctness condition. Summing Markov's inequality at threshold $`R_{\min}/T^2`$ over the $`O(T^3)(\log j)^{O(1)}`$ tests costs at most

```math
j^{-1/2+O_{C_0}(\tau)+o(1)} .
```

Take $`\tau`$ small enough that this is at most $`j^{-1/4}`$. The coordinate rotations for distinct primes and positions are independently uniform at birth, and their relevant subtuples have exactly the law used above. Summability over geometric epochs suffices, even though successive tests need not be independent. Extend to arbitrary prefixes by the grid error, then take differences. Translated boxes require no further union bound.

At the [digit carry step](../extended.md), the number of lists of carries and solutions and the products of periods are bounded by $`2^{O(m)}j^{o(1)}`$ when there are $`O(\log\log j)`$ field groups with at most $`(\log j)^{O(1)}`$ labels each and the usual fixed arity for elementary changes. With $`\kappa`$ sufficiently small compared with $`\tau`$ the sum of rotation errors is $`o(R_{\min})`$. Thus this step can use order $`\log j`$ digits. The bound by itself gives no control on how many of the solutions use the **same** pair of random variables.
