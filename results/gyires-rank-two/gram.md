# Upper bound for the Gram permanent

Use the [notation of the proof](README.md). We show for any centered real vector $z$ of squared length $n$ that, if $`n\ge16`$ and $`0<Q<1`$, then

```math
N=\sum_{j=0}^n\binom nj^{-1}e_j(z)^2Q^j
\le\frac{31}{25\sqrt{1-Q^2}}.
```

## Two values suffice

At a maximum on the centered sphere, let $P(u)=\prod_i(u-z_i)$ have $r$ distinct roots. If $`r\ge3`$, write $P=DR$ where $R$ is the monic product of the distinct linear factors. Then $`D(R\pm\epsilon)`$ have only real roots for small positive $`\epsilon`$ since the roots of $R$ are simple. The leading three coefficients agree with those of $P$, so both root lists are admissible. The coefficient list of $P$ is their midpoint and they are distinct. But $N$ is a strictly convex quadratic in the nonleading coefficients, giving a contradiction.

There must therefore be two values. Write their multiplicities as $`k\le l`$, $k+l=n$. Up to sign the values are $`\sqrt{l/k}`$ and $`-\sqrt{k/l}`$. Set $`p'=k/n`$, $`v=kl/n`$ and

```math
a=(1-p')(1-Q),\qquad b=p'(1-Q).
```

The matrix $`J+Qzz^T/n`$ is constant on the four resulting blocks. If each row independently chooses a column with these probabilities, the numbers crossing between the blocks in the two directions have independent laws $`U\sim{\rm Bin}(k,a)`$ and $`W\sim{\rm Bin}(l,b)`$. Distinct choices require $U=W$. Conditional on this event the chance of all columns being distinct is $`d_k d_l`$, by uniform choices inside each block. At $Q=0$ that chance before conditioning is $d_n$, so

```math
N=\frac{\Pr(U=W)}{\binom nk(p')^k(1-p')^l}.
\tag{3}
```

For $k=1$, direct expansion of the two terms gives, with $`r=(n-2)/(n-1)`$,

```math
N=\left(1+\frac Q{n-1}\right)^{n-2}(1-rQ+Q^2)
\le e^{rQ}(1-rQ+Q^2)\le e^{Q^2}.
```

The last step uses $`1+u\le e^u`$. Maximizing $`(1-Q^2)e^{2Q^2}`$ gives $`e/2<(31/25)^2`$.

## Fourier estimate

Suppose $`k\ge2`$. Then $`v\ge 7/4`$. By [Robbins's Stirling bounds](https://doi.org/10.2307/2308012), writing $`m!=\sqrt{2\pi m}(m/e)^m e^{r_m}`$ with $`1/(12m+1)<r_m<1/(12m)`$, the denominator in (3) is at least

```math
(2\pi v)^{-1/2}\exp(-1/(12v)).
```

The total variance of $U-W$ is $`s=v(1-Q^2)`$. Each Bernoulli variable of parameter $b'$ contributes a characteristic function of modulus

```math
\sqrt{1-2b'(1-b')(1-\cos\theta)}\le
\exp(-b'(1-b')(1-\cos\theta)).
```

Fourier inversion at zero therefore gives $`\Pr(U=W)\le e^{-s} I_0(s)`$, where

```math
I_0(s)=\frac1{2\pi}\int_{-\pi}^{\pi}e^{s\cos\theta}\,d\theta
=\sum_{j=0}^\infty\frac{(s/2)^{2j}}{(j!)^2}.
```

We show $`\sqrt{2\pi s}e^{-s}I_0(s)<59/50`$. Together with $`(59/50)e^{1/21}<31/25`$ this proves the bound.

## One-variable maximum

Let $`I_1=I_0'`$. The series gives $`I_0''+I_0'/s=I_0`$. The logarithmic derivative of the function to be bounded is

```math
g(s)=I_1(s)/I_0(s)-1+1/(2s).
```

At each zero $`g'(s)=-1/(4s^2)<0`$, so there is at most one. Put $`a_0=789/1000`$, $`b_0=79/100`$. The series gives $`g(a_0)>0>g(b_0)`$, locating the global maximum between them. Throughout this interval,

```math
\sqrt{2\pi s}e^{-s}I_0(s)
\le \sqrt{(44/7)b_0}\,e^{-a_0}I_0(b_0)<59/50.
```

For the rational checks use the terms $`j=0,\ldots,9`$ of $`I_\nu(s)=\sum_{j\ge0}(s/2)^{2j+\nu}/(j!(j+\nu)!)`$ for $`\nu=0,1`$. The omitted sum is at most the last included term divided by 399 by the consecutive ratios. [The exact checker](constants.py) also uses the exponential series through degree 24 and a geometric bound on its remainder.
