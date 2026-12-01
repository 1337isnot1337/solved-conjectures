# A density-zero set of least indices for perfect powers

For $m\ge1$ write $A_m$ for all finite factorial sums whose least index is exactly $m$. There is no bound on the largest index or the number of terms. All logarithms are natural.

**Theorem.** Fix $0<\varepsilon<1$. For a set of $m$ of natural density one, there is one prime $p=p(m)$ and one positive integer $e=e(m)$ such that $v_p(S)=e$ for every $S\in A_m$, and $e$ is coprime to every prime up to $(1-\varepsilon)\log\log m$. In particular, for each fixed $k\ge2$, the set of $m$ for which any member of $A_m$ is a $`k`$th power has natural density zero.

## The local calculation

Take an integer $t\ge3$ and a prime $p$ dividing $m+t$, with $p>t$. For a subset of offsets $`J\subseteq\{1,\dots,t-1\}`$, define the integer

```math
B_{t,J}=1+\sum_{j\in J}(-1)^j\frac{(t-1)!}{(t-1-j)!}.
```

For $S\in A_m$ use the offsets of its chosen terms strictly between $m$ and $m+t$ for $J$. Terms with offset at least $t$ vanish modulo $p$ after dividing by $m!$. Substitution of $m\equiv-t\pmod p$ in the remaining rising products gives $S/m!\equiv B_{t,J}\pmod p$. This is the polynomial remainder identity of Anand. Every nonconstant term of $B_{t,J}$ is divisible by $t-1$, hence $B_{t,J}\ne0$. Summing the absolute values gives $|B_{t,J}|\le 3(t-1)!$ by the reciprocal-factorial series. [Anand, November 2026](https://doi.org/10.5281/zenodo.24332379)

Consequently, if $p>3(t-1)!$ and $p^2>m+t$, then every $S\in A_m$ satisfies

```math
v_p(S)=v_p(m!)=\frac{m+t}{p}-1 .
```

The last equality uses $0<t<p$ and Legendre's formula. Offset $t=2$ is genuinely different, since $`B_{2,\{1\}}=0`$.

## Many indices have such a prime

Work on $X\le m<2X$. Set $K=(1-\varepsilon/2)\log\log X$ and let $L$ be the product of the primes at most $K$. The prime number theorem gives $\log L=(1+o(1))K$, so eventually $L\le (\log X)^{1-\varepsilon/3}$. Put $x=\lfloor m/L\rfloor+2$ and $h(x)=\lfloor(\log x)^{\varepsilon/8}\rfloor$.

Corollary 6 of Matomäki and Radziwiłł, applied with $u=3/2$, says that the proportion of $x^{2/3}$-smooth integers in $[x,x+h(x)]$ approaches $\rho(3/2)<1$ outside a set of starting points of density zero. Thus for almost every such integer $x$ there is a $v$ in this interval with a prime divisor $p>x^{2/3}$. The statement for integer starts also follows from the real-start form by taking starts in $[x,x+1)$, shortening the interval by two and using that changing the endpoints loses at most two integers. The smoothness cutoff at a real start at least $x$ is at least $x^{2/3}$. As $X/L\to\infty$ and each $x$ has at most $L$ preimages, only $o(X)$ choices of $m$ are lost. [Matomäki and Radziwiłł, Corollary 6](https://annals.math.princeton.edu/wp-content/uploads/annals-v183-n3-p06-p.pdf)

Set $t=Lv-m$. Then $L<t\le L(2+h(x))$. In particular $t\ge3$ eventually, and $t\log t=o(\log X)$. Hence $3(t-1)!=X^{o(1)}<p$. Also $x^{4/3}>3X$ eventually, so $p^2>Lv$, and $p>L$. The local calculation applies with

```math
e=L(v/p)-1\equiv -1\pmod L.
```

Here $e\ge L-1>0$. Every prime up to $(1-\varepsilon)\log\log m$ divides $L$ for large $X$. This proves the claimed obstruction on each dyadic interval. Summing the exceptional estimates over dyadic intervals proves natural density zero globally. A $`k`$th power would have every prime valuation divisible by $k$.

**Limit.** The quantifier here concerns the least index. For example, all sums $1+n!$ have the same least index. Exceptional indices and powers with only large prime divisors in their exponents still require other arguments.
