# Lower bound from equal counts

In the [notation of the proof](README.md), write $P_x,P_y$ for the laws of the independent Bernoulli sums $X,Y$, and $B$ for the binomial law with parameters $n,p$. Thus $`\mathbb E X=\mathbb E Y=t`$ and $`V=np(1-p)`$. We use the identities and the count interpretation in [Goyal's rank-two reduction](https://raw.githubusercontent.com/dvgyl/math-and-theory/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex).

```math
M=\sum_j\frac{P_x(j)P_y(j)}{B(j)},\qquad
N\le\sum_j\frac{P_x(j)^2}{B(j)}.
\tag{5}
```

To see this, each row first makes a Bernoulli choice with parameter $x_i$, then chooses a column according to $`y/t`$ on success and $`(\mathbf1-y)/(n-t)`$ otherwise. Given $X=j$, the probability of distinct columns is $`j!(n-j)!\,P_y(j)/(t^j(n-t)^{n-j})`$. Dividing by $d_n$ gives the first formula.

The conditional law of the vector of column occupancies depends only on the number of successes. Replacing the success parameters by the common value $p$ changes the law of $X$ to $B$ and the occupancy law to the uniform multinomial $`\pi(\alpha)=d_n/\alpha!`$. If the original occupancy probabilities are $`\mu(\alpha)`$, then $`N=\sum_\alpha\mu(\alpha)^2/\pi(\alpha)`$ by the Fischer norm formula. The output likelihood ratio is the conditional expectation of the input likelihood ratio $`P_x/B`$ under the uniform model. Jensen's inequality gives (5).

## Two elementary mass estimates

**Central probability.** If $Z$ is any sum of independent Bernoulli variables with integer mean $m$ and variance $s$, then

```math
\Pr(Z=m)\ge\frac1{\sqrt{2\pi(s+2/11)}}.
\tag{6}
```

At fixed mean and number of trials minimize $`\Pr(Z=m)\sqrt{s+2/11}`$ over the Bernoulli parameters. The central probability is positive because the support is an integer interval. When two parameters vary at fixed sum, both the probability and the variance are affine in their squared difference. The variance has nonzero slope. The logarithm of the objective is therefore strictly concave in that squared difference. Two unequal interior coordinates cannot occur at a minimum. Apart from deterministic trials, the law at a minimum is consequently binomial.

If $s=0$, the claim is immediate. Otherwise the remaining binomial has an integral mean $a$ and $a+b$ trials, with $`a,b\ge1`$ and $`s=ab/(a+b)`$. The central mass is $`\exp(r_{a+b}-r_a-r_b)/\sqrt{2\pi s}`$, with $r_j$ the [Stirling remainders](gram.md). For $`s\ge1`$ we have

```math
\exp(2(r_a+r_b-r_{a+b}))\le\exp(1/(6s))
\le 1+(e^{1/6}-1)/s<1+2/(11s).
```

For $`s<1`$ take $a=1$ by symmetry and put $u=1/b$. Then

```math
2(r_1+r_b-r_{b+1})
\le \frac{1+u}6-\frac{2u}{12+13u}
\le \frac16+\left(\frac16-\frac2{25}\right)u
< \log\frac{13} {11}+u\log\frac{15}{13}
\le\log\left(1+\frac{2}{11s}\right).
```

The last step is the chord bound for the logarithm. This proves (6).

**Binomial peak.** Suppose $`w\ge427/500`$. Then $`V>4/5`$ and

```math
\max_j B(j)\le \frac{103}{100\sqrt{2\pi V}}.
\tag{7}
```

Indeed, if $`t\le1`$ then $`\sum x_i^2\le t^2`$, so $`\rho_x\le t(n-1)/(n-t)\le t`$, and likewise for $y$. Thus $`t\ge w`$ in all cases, and $`V=t(1-t/n)>4/5`$ since $`t\le n/2`$, $`n\ge16`$. For $j=0$, use $`B(0)\sqrt{2\pi V}\le e^{-t}\sqrt{2\pi t}`$, which decreases from a value less than $103/100$ at $t=427/500$. Also $`B(n)\le B(0)`$.

For $`k,l\ge1`$ with $k+l=n$, the maximum of $`B(k)\sqrt{2\pi V}`$ over all $p$ occurs at $`p=(k+1/2)/(n+1)`$. Its value is $`H(k)H(l)/L(n)`$, where

```math
H(k)=\frac{\sqrt{2\pi}}{k!}\left(\frac{k+1/2}{e}\right)^{k+1/2},
\qquad
L(n)=\frac{\sqrt{2\pi}}{n!\sqrt n}\left(\frac{n+1}{e}\right)^{n+1}.
```

The function $H$ decreases on positive integers because $`\log(H(k+1)/H(k))`$ is the average of $`\log x`$ on $`[k+1/2,k+3/2]`$ minus $`\log(k+1)`$. Hence $`H(k)\le H(1)<103/100`$. Take $`l\ge n/2`$ by symmetry. Using $`\log(1+z)\le z-z^2/(2(1+z))`$ and $`\log(1+z)\ge2z/(2+z)`$ for nonnegative $z$, together with the Stirling bounds, gives

```math
\log H(l)\le\frac1{8l}\le\frac1{4n},\qquad
\log L(n)\ge\frac1{2n+1}-\frac1{12n}\ge\frac1{4n}.
```

This proves (7). Applying (6) to $Z=X+n-Y$ and (7) to the denominator of (5) gives (2) of the main proof.

## When the counts concentrate

Suppose $`w\ge427/500`$ and $`S\le1/10`$. Let $j$ be a nearest integer to $t$ and $`\delta=|j-t|`$. Every integer-valued variable of mean $t$ has variance at least $`\delta(1-\delta)`$, by taking expectations of $`(X-\lfloor t\rfloor)(X-\lceil t\rceil)\ge0`$. Thus $`2\delta(1-\delta)\le S`$ and $`\delta<3/50`$. In particular $`1\le j<n`$. The two probabilities of missing $j$ sum to at most $`S+2\delta^2<11/100`$, using the second moments about $j$. Hence

```math
M\ge\frac{P_x(j)P_y(j)}{B(j)}>\frac{89}{100B(j)}.
```

For a reduced vector $x$, the ratio $P_x/B$ attains its maximum at one of the integers adjacent to $t$, including $t$ itself when integral. For a deterministic sum this is immediate. Otherwise let $k,l$ count ones and zeros, and set $a=t-k$, $b=n-t-l$. On its support the shifted binomial law gives

```math
\frac{P_x(i+1)/B(i+1)}{P_x(i)/B(i)}
=\frac{1-(i-t)/b}{1-(i-t)/(n-t)}
 \frac{1+(i+1-t)/t}{1+(i+1-t)/a}.
```

This is at least one for $`i\le t-1`$ and at most one for $`i\ge t`$, wherever both consecutive masses are positive. If there is a second adjacent integer $h$, then $`B(h)/B(j)\ge1/2`$. Indeed, for $`t>j`$ the binomial ratio is at least $`j/(j+1)`$, and for $`t<j`$ it is at least $`(n-j)/(n-j+1)`$. Since $`P_x(h)<11/100`$, we obtain

```math
N\le\max_i P_x(i)/B(i)\le1/B(j).
```

Finally (7) gives $`B(j)<1/2`$, so $`M^2>N`$ as claimed.
