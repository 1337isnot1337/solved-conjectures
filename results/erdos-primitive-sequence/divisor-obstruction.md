# The divisor obstruction

We prove necessity in the [counting theorem](counting-test.md). Write $`M(H)=|E\cap[1,H]|`$ and suppose the consecutive exponents obey

```math
 n_{i+1}-n_i\ge c_0 n_i/i
```

for large $`i`$. Suppose that $`A`$ is primitive and $`A(2^m)\ge\delta 2^m`$ for all $`m\in E`$, with $`0<\delta\le1`$. Let $`h_j`$ be the minimum in the counting theorem. All logarithms except $`\log_2`$ are natural. The constants below may depend on $`\delta`$ and $`c_0`$.

We use a **single** family of independent prime valuations $`G_p`$ with $`\Pr(G_p\ge r)=p^{-r}`$ for integers $`r\ge0`$. For integer $`H`$ define

```math
 Z_H=\prod_{p\le 2^H}p^{G_p},\qquad
 \Pr(Z_H=v)=\frac{c_H}{v},\qquad
 c_H=\prod_{p\le 2^H}(1-1/p)\asymp H^{-1},
 \tag{5}
```

where the formula for $`v`$ applies to positive integers supported on the displayed primes. The estimate is Mertens' product theorem. We will force $`Z_H`$ to have the form $`xr`$ with $`x\in A`$ large and $`r`$ made only of very large primes. At a smaller cutoff below those primes the corresponding random integer must divide $`x`$. This prevents too many such events from occurring together.

## Selecting exponents

It suffices to work with the large indices $`j`$ for which $`h=h_j\le 2\sqrt{\log(j+1)}`$, since the other terms in (1) of the counting theorem are summable even at shift zero. Choose a minimizing integer $`H_0`$ in the definition of $`h`$ and put $`t_0=\log H_0`$. Thus

```math
 \log(H_0/M(H_0))=\tfrac12 h\sqrt{t_0}\log t_0.
```

Starting at $`H_0`$, replace $`H`$ by $`\lfloor H/2\rfloor`$ while $`M(H/2)>3M(H)/4`$. Each step increases $`M(H)/H`$ by a factor greater than $`3/2`$. Hence we stop after $`O(1+h\sqrt{t_0}\log t_0)`$ steps, with $`t=\log H=t_0-O(1+h\sqrt{t_0}\log t_0)`$. In particular $`2^{j-1}\le t\lt2^{j+1}`$ for large $`j`$. Put

```math
 F=E\cap(H/2,H],\qquad M=|F|,\qquad \rho=M/H.
```

Since $`M\ge M(H)/4`$, we have

```math
 \log(1/\rho)\le \tfrac12(h+1)\sqrt t\log t. \tag{6}
```

Indeed the density increased before the last restriction and $`h(\sqrt{t_0}\log t_0/(\sqrt t\log t)-1)=o(1)`$ by the bound on $`h`$. The spacing hypothesis gives separation at least $`c_0 H/(2M(H))\ge c_0/(8\rho)`$ between consecutive points of $`F`$.

For each $`m\in F`$ keep

```math
 A_m=\{x\in A:(\delta/2)2^m\lt x\le 2^m,\quad
              \Omega(x)\le t+B_0\sqrt t\}.
```

With $`B_0`$ fixed sufficiently large, $`|A_m|\ge(\delta/4)2^m`$. This follows from Erdős–Kac since $`\log\log(2^m)=t+O(1)`$ uniformly here. The sets $`A_m`$ need not be disjoint.

## A distribution on products

Let

```math
 k=\lceil(h+3)\sqrt t\rceil,\qquad
 \varepsilon=\frac1{h+10},\qquad
 w=\frac{(1-2\varepsilon)t}{k},\qquad \lambda=k/t .
```

Divide $`[\varepsilon t,(1-\varepsilon)t)`$ into $`k`$ consecutive intervals of length $`w`$. For $`1\le l\le k`$ let $`P_l`$ consist of the primes with $`\log\log p`$ in interval $`l`$. Independently select one $`p_l\in P_l`$ with probabilities $`1/(p_l W_l)`$, where $`W_l=\sum_{p\in P_l}1/p=w+O(1)`$ by Mertens' estimate. Set $`r=\prod_l p_l`$. We have $`w\to\infty`$ and

```math
 \log r\le k e^{(1-\varepsilon)t}=o(H),
 \qquad \log p_l\ge e^{\varepsilon t}.
 \tag{7}
```

Here $`\varepsilon t`$ dominates $`\log(1/\rho)+\log k`$ by (6).

Take $`m`$ uniform in $`F`$, independently of $`r`$. Choose $`x`$ uniformly in $`[1,2^m]\cap\mathbb N`$, retaining only outcomes with $`x\in A_m`$. Let $`\nu(v)`$ be the resulting **unnormalized** probability of $`xr=v`$, so that $`\sum_v\nu(v)\ge\delta/4`$. All the prime factors of $`v`$ are at most $`2^H`$ by (7). Let $`\mathcal E_j`$ be the event that $`Z_H`$ belongs to the support of $`\nu`$. Cauchy–Schwarz and (5) give

```math
 \Pr(\mathcal E_j)\ge
 \frac{(\delta/4)^2}{c_H^{-1}\sum_v v\nu(v)^2}.
 \tag{8}
```

We will prove

```math
 H\sum_v v\nu(v)^2\le
 \exp\big(\tfrac12 h^2+O(h+1)\big). \tag{9}
```

## Two representations of the same product

Take an independent copy $`(m',r')`$ of $`(m,r)`$. Write $`g=\gcd(r,r')`$, $`r=ga`$, $`r'=gb`$ and $`l_0=\Omega(g)`$. These products are squarefree, and $`l_0`$ counts exactly the intervals in which the two primes agree. In the expansion of the left side of (9), equality $`xr=x'r'`$ forces

```math
 x=bu,\quad x'=au,\quad v=gabu,\qquad
 u\le U=\min(2^m/b,2^{m'}/a).
```

By (7) we have $`2^{H/3}\le U\le2^H`$ for all large $`j`$. Each retained representation satisfies $`\Omega(v)\le t+B_0\sqrt t+k`$, whereas $`\Omega(v)=2k-l_0+\Omega(u)`$. Consequently the indicator of retention is bounded by

```math
 \exp\big(\lambda(t+B_0\sqrt t-k+l_0-\Omega(u))\big).
```

Applying [the uniform moment bound](../../docs/research-results/erdos-primitive-sequence/prescribed-scales.md#exponent-sets-of-full-counting-dimension) with cutoff $`U`$ and $`z=e^{-\lambda}`$ gives

```math
 \sum_{u\le U}u e^{-\lambda\Omega(u)}
 \ll U^2\exp\big((e^{-\lambda}-1)t\big),
```

since $`\log\log U=t+O(1)`$. Also

```math
 \frac{abU^2}{2^{m+m'}}=2^{-|m-m'+\log_2(r/r')|}.
```

Using the probabilities $`2^{-m}`$ and $`2^{-m'}`$ in the two representations, we get

```math
 H\sum_v v\nu(v)^2
 \ll H \exp\big(\lambda(t+B_0\sqrt t-k)+(e^{-\lambda}-1)t\big)
 \ \mathbb E\left[g e^{\lambda l_0}2^{-|m-m'+\log_2(r/r')|}\right].
 \tag{10}
```

The exponent outside the expectation is

```math
 -\frac{k^2}{2t}+O(h+1),
 \tag{11}
```

by Taylor expansion, since $`\lambda=k/t`$ and $`k^3/t^2=o(1)`$. Retaining the upper bound on $`\Omega(x)`$ is what gives this saving.

## Estimating the expectation

Fix $`m,r`$. We first sum over $`m'\in F`$ without dividing by $`M`$. For any real $`z`$,

```math
 \sum_{m'\in F}2^{-|z-m'|}\ll1. \tag{12}
```

We need the following stronger estimate after averaging over just one varying prime in $`r'`$. For every $`l`$ and real $`z`$,

```math
 \frac1{W_l}\sum_{p\in P_l}\frac1p
 \sum_{m'\in F}2^{-|z-\log_2 p-m'|}\ll \rho .
 \tag{13}
```

To see it, cover the interval defining $`P_l`$ by at most $`w+2`$ unit intervals $`[s,s+1)`$ with integer $`s\ge\varepsilon t-1`$. In one such interval $`\log_2 p`$ ranges over an interval of length $`O(e^s)`$. For any integer $`d`$, restrict to $`d\le z-\log_2 p-m'\lt d+1`$. There are at most $`O(1+\rho e^s)`$ choices of $`m'`$ by the separation of $`F`$. For each one, $`\log_2 p`$ lies in an interval of length at most one, where the sum of $`1/p`$ is $`O(e^{-s})`$ by Chebyshev's prime-counting bound on a factor-two interval. This gives $`O(\rho+e^{-s})=O(\rho)`$ before applying the factor $`O(2^{-|d|})`$, by (6) and (7). Sum over $`d`$ and the unit intervals and divide by $`W_l\asymp w`$.

On the event $`r'\ne r`$ let $`i`$ be the first interval with $`p'_i\ne p_i`$. The intervals before $`i`$ must match and each contributes $`e^\lambda/W_l`$ after averaging its factor in $`g e^{\lambda l_0}`$. At $`i`$ this factor is one. Drop the mismatch restriction only after setting its factor to one and use (13), conditioning on all other primes. In later intervals the average of the factor is at most $`1+e^\lambda/W_l`$. Thus the expectation over $`r'`$, summed over $`m'`$, on this event is bounded by

```math
 \ll \rho\sum_{i=1}^k
 \left(\prod_{l\lt i}\frac{e^\lambda}{W_l}\right)
 \left(\prod_{l>i}\left(1+\frac{e^\lambda}{W_l}\right)\right)
 \ll \rho\exp\left(\sum_{l=1}^k\frac{e^\lambda}{W_l}\right).
```

The sum of the initial products is bounded by a geometric series since $`\min W_l\to\infty`$. On the remaining event $`r'=r`$, use (12). Its contribution is

```math
 \ll \prod_{l=1}^k\frac{e^\lambda}{W_l}=o(\rho).
```

Indeed $`\log W_l=\tfrac12\log t-O(\log(h+3))`$ uniformly. Thus $`\sum_l(\log W_l-\lambda)`$ exceeds $`\tfrac12(h+1)\sqrt t\log t`$ by a quantity tending to infinity, since $`(h+3)\log(h+3)=o(\log t)`$. Apply (6).

Finally

```math
 \sum_{l=1}^k\frac{e^\lambda}{W_l}
 =\frac{k^2}{(1-2\varepsilon)t}\big(1+O(\lambda+1/w)\big)
 =\frac{k^2}{t}+O(h+1).
```

Here the loss $`O(\varepsilon k^2/t)`$ is $`O(h+1)`$ by our choice of $`\varepsilon`$. Dividing by $`M=\rho H`$ proves that the expectation in (10) is at most $`H^{-1}\exp(k^2/t+O(h+1))`$. Combined with (11) and $`k^2/t=h^2+O(h+1)`$, this proves (9).

## Summing across scales

Write $`H_j,t_j,\varepsilon_j`$ for the selected parameters. If $`i\lt j`$ and $`\varepsilon_j t_j>t_i`$, then every prime of $`r_j`$ exceeds $`2^{H_i}`$ by (7). When both events occur, the common prime valuations in (5) imply

```math
 x_i\mid Z_{H_i}\mid x_j.
```

Indeed $`Z_{H_i}`$ divides $`Z_{H_j}=x_jr_j`$ and is coprime to $`r_j`$. For large indices the divisibility is proper since $`H_j>H_i^{10}`$, $`x_i\le 2^{H_i}`$ and $`x_j>(\delta/2)2^{H_j/2}`$. This contradicts primitivity.

In any outcome with at least one event let $`i`$ be the first index where it occurs. Every later occurrence satisfies $`h_j+10\ge t_j/t_i\ge 2^{j-i-2}`$. Hence the sum of $`1/(h_j+10)`$ over occurring indices is uniformly bounded by a geometric series and a constant. Taking expectations and using (8)–(9) proves, for some constant $`K`$,

```math
 \sum_j \frac{\exp(-h_j^2/2-K(h_j+1))}{h_j+10}\lt\infty
```

over the indices under consideration. Enlarging the shift $`C`$ in (1) absorbs the linear term and the denominator. The omitted indices contribute a convergent series, as noted at the start. This proves necessity.
