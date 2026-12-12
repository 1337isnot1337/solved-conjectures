# Width estimates for the wider interval

Here we finish [(T1)](BAND-OUTER.md). Write $`p=L/n`$, $`s=nt\in[0.85,5]`$, $`x=n\theta\ge6.28`$. Use $`R_j`$ as in [(F1)](FREQUENCIES.md) and put $`B(u)=\log\coth(u/2)`$, $`K(z)=\tfrac12\log(1+z^2)`$. In particular $`R_j\le B(jt)`$.

## A line of length at least 0.8n

Use $`q=m/n=1-p\le0.2`$ here. The [first-row cancellation](PROOF.md) and nonnegative coefficients for the smaller diagram $`\nu`$ give

```math
 \Gamma\ge\sum_{j=1}^m R_j-\sum_{i=1}^m R_{L+i-\nu_i}
 \ge\sum_{j=1}^m R_j-mB(0.8s)-1/3.
 \tag{V1}
```

Indeed $`-B'(u)=1/\sinh u\le1/u`$, and all the arguments in the second sum are at least $`t(L-m)`$. In replacing $`L+i-\nu_i`$ by $`L`$, the increases in the upper bounds due to shorter lengths cost at most $`\sum_i\nu_i/(L-m)=q/(1-2q)\le1/3`$ in total.

Set $`Y=m\theta=qx`$. In the routine `long_line` of [the checker](check_band.py) use intervals $`[l,S]`$ for $`s`$ of length $`0.05`$ from $`0.85`$ to five. For (V1) take $`C=B(0.8l)+1/81`$ as the loss per cell.

### Short arc with Y at most four

Split at $`Y=3`$. Use the following lower bounds for $`x`$ and upper bounds for $`Y`$ respectively,

```math
 (x_0,Y_1)=(6.28,3),\quad (15,4).
```

The sine and hyperbolic sine products give

```math
 R_j\ge K(x/s)-
 (j/m)^2\left(\log\frac{Y_1/2}{\sin(Y_1/2)}+
 \frac{(0.2S)^2}{24}\right).
```

This follows from the log loss argument of (T4), dropping the prefactor $`z^2/(1+z^2)\le1`$ on the loss. The average of $`(j/m)^2`$ is at most $`0.353`$ for $`m\ge27`$. Also the derivative of $`K(x/S)`$ in $`\log x`$ exceeds $`0.6`$. Therefore

```math
 \Gamma/m\ge J+0.6\log(x/x_0),\quad
 J=K(x_0/S)-0.353
 \left(\log\frac{Y_1/2}{\sin(Y_1/2)}+\frac{(0.2S)^2}{24}\right)-C .
```

Integrating the weight $`1+x/l`$ times this exponential bound from $`x_0`$ to infinity costs at most

```math
 e^{-mJ}\left(\frac{x_0}{0.6m-1}+\frac{x_0^2}{l(0.6m-2)}\right)
```

before the common prefactor.

### Remaining angles for s at least two

Take $`Y\in[Y_0,Y_1]`$ with successive endpoints $`4,7,12,\infty`$. Concavity of the log in the squared sine gives

```math
 R_j\ge \sin^2(j\theta/2) B(sqj/m).
```

Writing $`d=0.2S/\sinh(0.2S)`$, the derivative $`-uB'(u)=u/\sinh u`$ gives

```math
 B(sqj/m)\ge B(0.2S)+d\log(0.2/q)+d\log(m/j).
```

Put

```math
 r=\frac1{54}+\frac1{54\sin(Y_0/54)}.
```

For $`0\le u\le1`$ we have

```math
 \frac1m\sum_{j\le um}\sin^2(j\theta/2)
 \ge\tfrac12\max(0,u-r).
```

In fact the sum of cosines up to $`k=\lfloor um\rfloor`$ equals
$`\sin((k+1/2)\theta)/(2\sin(\theta/2))-1/2`$. The floor loss and this upper bound give the claim using $`\theta\ge Y_0/m`$ and the increase of $`m\sin(Y_0/(2m))`$ for $`m\ge27`$. Take $`u=1`$ for the unweighted sum, and integrate with $`du/u`$ for the log weights. Thus

```math
 \begin{aligned}
 J&=\tfrac12[(1-r)B(0.2S)+d(1-r+r\log r)]-C,
 \\ \Gamma/m&\ge J+0.3\log(0.2/q),
 \end{aligned}
```

since $`(1-r)d/2\gt0.3`$. For finite $`Y_1`$ integrate $`1+x/l`$ from $`Y_0/q`$ to $`Y_1/q`$. In the final range use the total weight $`\pi n+4n^2/l`$ from [(T1)](BAND-OUTER.md). The increase at small $`q`$ is at most proportional to $`q^{-2}`$, which is covered by the log gain since $`0.3m\gt2`$. Use $`q=0.2`$ in the resulting bounds.

### Remaining angles for s at most two

We use the centered comparison of [the first long-row argument](WIDTHS.md), now at $`\tau=2/n`$, $`w=\tau-\mathrm i\theta`$. The centered modulus there divided by $`F(1)`$ dominates the required modulus by (F1) before normalization. For the Gaussian binomial of size $`n`$ choosing $`m`$ use (W1)–(W2). The bounds on its two parameters are

```math
 C_{\mathrm{geom}}\le\frac{\cosh(1)}{n\sin(2/m)}\le0.774q,
 \qquad E=\sinh(2)/2\lt1.814
```

by $`Y\ge4`$ and $`m\ge27`$. Set $`A=\gamma q`$ with $`\gamma=2\sqrt{0.2/q}`$. We have

```math
 1+2AC_{\mathrm{geom}}+A^2 E\le e^{1.78q}.
```

To check, use the quadratic Taylor lower bound on the right. Cancel one on both sides, divide by $`q`$ and use the negative discriminant for the resulting quadratic in $`\sqrt{q/0.2}`$, as in the program.

The lower diagram costs at most $`\exp(4mq^2/72)`$ by its variance bound at size $`m`$. For each exchanged pair $`b\le L\lt a'`$ in (F5) use

```math
 \frac{a'|\sinh(bw/2)|}{b|\sinh(a'w/2)|}
 \le\frac{\cosh(p)}{b/n}.
```

There are at most $`\sqrt m`$ pairs and $`\sum\log(L/b)\le1/3`$ by (V1). Arguing as in (W4), with $`\cosh(p)/p`$ decreasing for $`p\le1`$, gives

```math
 \begin{aligned}
 \frac{\Gamma+1/3}{m}&\ge
 -4\log(0.8)+\log2+\tfrac12\log(0.2/q)-0.89
 \\ &\quad
 -\frac{\log(2\pi m)/2+0.12/m}{m}
 -\frac{\log(\cosh(0.8)/0.8)}{\sqrt m}
 -\frac{4(0.2)^2}{72}
 \\ &\gt 0.495+\tfrac12\log(0.2/q).
 \end{aligned}
```

This uses $`-p\log(p)/q\ge-4\log(0.8)`$. Use the total weight as before at $`q=0.2`$.

In all three bounds take $`0.8\sqrt{m/12}`$ for the common prefactor by (M2). The checker verifies $`27J\gt3`$ where applicable, so even with a factor $`m^{5/2}`$ the exponential majorants decrease from $`m=27`$. The largest combined bound in the computation is below $`0.227`$. This suffices for (T1).

## Both dimensions at most 0.02n

Here $`n\ge2500`$, and we need only $`\theta\le X/\sqrt n`$ with $`X=1.25`$. The required targets in the first two columns of [the table](BAND-OUTER.md) are below $`0.006n`$. We successively delete longest rows or columns, using the same angle and tilt throughout. Let $`M`$ be the current size and $`a`$ the greater of the current width and height. Stop when $`M\le0.9n`$ or $`a\theta\le6.25`$.

### Stopping with a small angle on each hook scale

Suppose $`M\gt0.9n`$ and $`a\theta\le6.25`$. By (M2) applied at size $`M`$,

```math
 \frac{\theta^2}M\sum_{h\ \mathrm{current}} h^2
 \le\frac{6.25^2}{3}+X^2\left(\frac43+\frac1{7500}\right).
```

Before any deletion use also $`x^2(0.02^2/3+4/(3\cdot2500)+1/(3\cdot2500^2))`$ for this bound. Thus (T4) bounds the sum of the current hook terms below. For the integer terms use (T2) with the original $`n`$, since shortening a sum of nonnegative terms can only decrease it.

Here are the details of `short_lines`. With no deletion take $`x`$ ranges with endpoints $`6.28,25,100,\infty`$. In the first two take the finite upper endpoint for the second moment and the ratio in (T2). For the third use the first bound above and the ratio at most one. After any deletion we have $`x\gt6.25/0.02`$ by the first step and use the same bounds as for the third range, with the lower bound for the hook sum multiplied by $`0.9`$ for the possible change of size. In every case use steps of $`0.01`$ in $`s`$, the lower endpoint for the denominator and the ratio in (T2), and the lower bound for $`x/s`$ in (T3)–(T4). This gives more than $`0.01n`$ for the remaining negative log modulus.

### Gain from each deletion

Suppose neither stopping condition holds. Write $`P=a/n\le0.02`$ and $`v=a/M`$. We have $`a\gt5\sqrt n`$, so $`n\gt62500`$ and $`a\gt1250`$. We prove

```math
 \Gamma_{\mathrm{current}}-\Gamma_{\mathrm{next}}\ge0.1a.
```

Transpose to make the chosen line the first row. Apply (F5)–(F6) at the actual tilt. For the Gaussian part choosing $`a`$ from $`M`$, use (W1)–(W2) with $`A=k\sqrt v`$. On $`l\le s\le S`$,

```math
 C_{\mathrm{geom}}\le c v,\qquad
 c=\frac{2\cosh(S/2)}{0.999\cdot6.25},\qquad E\le\sinh(S)/S.
```

Indeed $`a\theta\gt6.25`$ and $`\sin(\theta/2)/(\theta/2)\gt0.999`$. Thus the Gaussian contribution divided by $`a`$ is at least

```math
 \frac12\log(1/P)+\frac12\log(0.9)+1-v+\log k
 -kc\sqrt v-\frac{k^2\sinh S}{2S}
 -\frac{\log(2\pi a)/2+0.12/a}{a}
```

using $`v\le P/0.9`$ and $`\log(1+u)\le u`$.

Let $`d`$ be the number of exchanges for this deletion, $`w=d/\sqrt n\le1`$ and $`B_0=B(4sP/5)`$. Interpolate as in (F7), from $`\nu_i=d`$ to $`a`$ in the current smaller diagram. In the first case $`a+i-\nu_i\ge a-\sqrt n\ge4a/5`$. In the second use $`B(s/n)\le\log(1+2n/s)`$. The sum of the second weights is at most $`n(1-w^2)/(a-\sqrt n)`$. Thus the exchange loss per deleted cell is at most

```math
 \frac{wB_0}{5}+
 \frac{1-w^2}{20}\big(\log(1+50/(sP^2))-B_0\big)
 \le \frac{B_0}{5}+\frac{\log 2}{20}.
```

For the first inequality use $`n\ge25/P^2`$ and that $`(\log(1+2n/s)-B_0)/n`$ decreases from this lower endpoint. Indeed the numerator there exceeds one. For the second use $`\log(1+50/(sP^2))\le 3B_0+\log 2`$ and $`2w+1-w^2\le2`$. Both comparisons follow from

```math
 \log\frac{2.5}{sP}\le B_0\le
 \log\left(\frac{2.5}{sP}(1+(2sP/5)^2/3)\right).
```

For example $`P^3s^3+50s^2P\lt2(2.5)^3`$ implies the required upper comparison. The program checks the scalar bounds using $`P\le0.02`$, with $`(l,S,k)=(0.85,2.5,0.5),(2.5,5,0.25)`$. After collecting the logs the coefficient of $`\log(1/P)`$ in the net gain is $`0.3`$. At $`P=0.02`$ the two resulting lower bounds exceed $`0.80`$ and $`0.13`$. This proves the claim.

If the size falls to at most $`0.9n`$, at least $`0.1n`$ cells have been deleted and the remaining negative log modulus is nonnegative by coefficient positivity. This gives at least $`0.01n`$ in total. Every other stopping case was handled above.

[Wider interval](BAND.md) · [Outer calculation](BAND-OUTER.md) · [Checker](check_band.py)
