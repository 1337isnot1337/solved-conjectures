# A first row of positive limiting proportion

Use the notation of the [main proof](PROOF.md). We establish (6) when $`L/n\to\alpha\gt0`$, $`m=n-L\to\infty`$. Take $`0\lt T\le1`$ fixed and $`z=re^{\mathrm i\theta}`$, $`r=e^{-T/n}`$. In this document the arc is $`\delta/n\le|\theta|\le\pi`$ for fixed $`\delta\gt0`$. We may use positive $`\theta`$ by symmetry.

## Uniform phases

For fixed $`d\gt0`$ there exists $`\rho_d\lt1`$ such that for all sufficiently large $`N`$,

```math
 \left|\frac1N\sum_{j=1}^N e^{\mathrm i j\theta}\right|
 =\frac{|\sin(N\theta/2)|}{N\sin(\theta/2)}
 \le\rho_d\qquad (d/N\le\theta\le\pi).
 \tag{7}
```

Indeed for $`N\theta\to\infty`$ use $`\sin(\theta/2)\ge\theta/\pi`$. If $`N\theta`$ stays bounded, on any subsequence with $`N\theta\to v\ge d`$ the limit is $`|\sin(v/2)|/(v/2)\lt1`$. This precludes a sequence tending to one. In particular a positive fraction, depending only on $`d`$, of these $`j`$ have $`|\sin(j\theta/2)|`$ bounded below by a positive constant. This follows by summing $`\sin^2(j\theta/2)=(1-\cos(j\theta))/2`$.

## Balanced Gaussian binomials

Fix $`\epsilon\gt0`$ and take $`\epsilon n\le L\le(1-\epsilon)n`$. Write

```math
 G(q)=\prod_{j=L+1}^n(1-q^j)\bigg/\prod_{j=1}^{n-L}(1-q^j).
```

Uniformly on the arc,

```math
 |G(z)|/G(r)\le(n+1)e^{-c_{\epsilon,\delta}n}
 \tag{8}
```

with $`c_{\epsilon,\delta}\gt0`$ independent of $`T`$. Here are details of the conditioning step.

The generating function for the sum of an $`L`$-subset of $`\{1,\ldots,n\}`$ is $`q^{L(L+1)/2}G(q)`$, as follows by splitting subsets according to whether they contain $`n`$ and verifying the resulting recurrence in the product. Give subset $`J`$ weight $`r^{\sum_{j\in J}j}`$. Its law is obtained by conditioning independent Bernoulli variables $`Y_j`$ with odds $`y r^j`$ on $`N=\sum Y_j=L`$, for any $`y\gt0`$.

One can take $`y`$ so that $`\Pr(N=L)\ge 1/(n+1)`$ and all success probabilities $`p_j`$ stay in $`[b,1-b]`$ for $`b=b(\epsilon)\gt0`$. In fact write $`E_s`$ for the elementary symmetric polynomial of degree $`s`$ in $`r,r^2,\ldots,r^n`$. The probabilities are proportional to $`y^sE_s`$, a log-concave sequence by Newton’s inequalities. Take $`y=E_{L-1}/E_L`$ so that $`L-1,L`$ are modes. Counting extensions of each $`(L-1)`$-subset and using $`e^{-1}\le r^j\le1`$ gives

```math
 e^{-1}(n-L+1)/L\le E_L/E_{L-1}\le(n-L+1)/L.
```

This proves both bounds.

Now the left side of (8) is the modulus of the characteristic function of $`\sum jY_j`$ under this conditioning. Before dividing by $`\Pr(N=L)`$, Fourier inversion for $`N`$ bounds the modulus by

```math
 \sup_{v\in\mathbb R}\prod_{j=1}^n |1-p_j+p_j e^{\mathrm i(v+j\theta)}|
 \le \sup_v\exp\left(-2b^2\sum_{j=1}^n\sin^2((v+j\theta)/2)\right).
```

The squared modulus of each factor is $`1-4p_j(1-p_j)\sin^2((v+j\theta)/2)`$. The sum of squared sines is at least $`n(1-\rho_\delta)/2`$ by (7) for every $`v`$. This gives (8).

## Applying the bound for $`0\lt\alpha\lt1`$

Write

```math
 R_j=\log\frac{|1-z^j|}{1-r^j}
 =\tfrac12\log\left(1+\frac{\sin^2(j\theta/2)}{\sinh^2(Tj/(2n))}\right)\ge0.
```

For $`j\le n`$, $`R_j\le\log(Cn/(Tj))`$ since $`1-r^j\ge Tj/(2n)`$. Relative to the baseline hooks $`1,\ldots,L`$, the actual first-row hook set has gained say $`b_0`$ elements greater than $`L`$ and lost just as many elements. Its sum increased by $`m`$. Replacing the largest $`b_0`$ baseline elements by the smallest $`b_0`$ elements above $`L`$ would already increase the sum by $`b_0^2`$. Thus $`b_0\le\sqrt m`$.

The set $`S`$ in (2) differs from $`\{L+1,\ldots,n\}`$ by just these exchanges in reverse. Also $`|F_\nu(z)|/F_\nu(r)\le1`$. From (2),

```math
 Q_\lambda(\theta)\le\frac{|G(z)|}{G(r)}
                    \exp\big(\sqrt m\log(Cn/T)\big).
```

For any fixed $`T`$ the added logarithm is $`o(n)`$. We can take $`\epsilon=\tfrac12\min(\alpha,1-\alpha)`$ in (8), so the right side is at most $`e^{-cn}`$ eventually with $`c\gt0`$ independent of $`T`$. This implies (6) by reducing $`c`$ to absorb the factor $`n`$.

## Thin diagrams, $`\alpha=1`$

Here $`m=o(n)`$ and all $`s\in S`$ exceed $`n-2m`$. Fix a small $`\xi\gt0`$ to be chosen independently of $`T`$. Let $`P_j(q)=1+\cdots+q^{j-1}`$ and $`A_j=|P_j(z)|/P_j(r)`$.

For $`\delta/n\le\theta\le\xi/m`$, every $`A_j`$ with $`1\le j\le m`$ is at least $`1-\xi`$ by the triangle inequality applied to the deviation from one. For every $`s\in S`$, eventually $`s\ge n/2`$ and

```math
 A_s\le\rho\lt1,\qquad A_s\le C/(n\theta).
```

For the first inequality the probability weights $`r^i/P_s(r)`$, $`0\le i\lt s`$, contain a uniform component of weight at least $`e^{-1}`$. Apply (7) with $`d=\delta/2`$. For the second use $`|1-z^s|\le2`$, $`|1-z|\ge 2\sqrt r\sin(\theta/2)`$ and $`P_s(r)\ge s/e`$. Both constants are independent of $`T`$. Choose $`\xi`$ so $`\rho/(1-\xi)=\rho_1\lt1`$. Using (2) with the geometric sums and $`|F_\nu(z)|\le F_\nu(r)`$ gives

```math
 Q_\lambda(\theta)\le \min(\rho_1,C_1/(n\theta))^m.
```

Its integral over this interval is $`O(\rho_1^m/n)`$ by splitting at $`C_1/(n\rho_1)`$ and integrating the power, since $`m\ge2`$ eventually.

For $`\xi/m\le\theta\le\pi`$ we return to the factors $`1-z^j`$. By (2),

```math
 \log Q_\lambda(\theta)
 \le \sum_{s\in S}R_s-\sum_{j=1}^m R_j
 \le O_T(m)-c_\xi m\log(n/m).
```

Indeed the first sum uses $`s\ge n/2`$. By (7) with $`N=m`$ and $`d=\xi`$ a positive fraction of the second sum has absolute sine bounded below while $`\sinh(Tj/(2n))\le C m/n`$. This proves the bound. Because $`m\to\infty`$ and $`n/m\to\infty`$,

```math
 \frac{m+\log n}{m\log(n/m)}
 =\frac1{\log(n/m)}+\frac1m+\frac{\log m}{m\log(n/m)}
 \longrightarrow0.
```

Thus eventually $`Q_\lambda(\theta)\le e^{-m}/n`$ on this last arc. Together the two integrals give (6) without a restriction on the speed at which $`m`$ grows.
