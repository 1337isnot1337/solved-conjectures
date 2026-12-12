# Bounding the outer integral for arbitrary diagrams

We prove [(M3)](MIDDLE.md). As there, $`n\ge79`$, $`L\ge\lambda'_1`$, $`m=n-L\ge27`$ and $`0\le nt\le0.85`$. Write $`p=L/n`$, $`x=n\theta`$ with $`6.28\le x\le\pi n`$, and $`\rho=1/n`$.

For $`p\ge0.78`$ we give a [direct integral estimate](WIDTHS.md) below $`0.09`$. Otherwise take the first applicable line of this table.

| Upper bound $`P`$ for $`p`$ | Lower bound $`N`$ for $`n`$ | $`X`$ |
| --- | --- | --- |
| 0.36 | 79 | 1.74 |
| 0.46 | 79 | 2.1 |
| 0.666 | 79 | 3.5 |
| 0.68 | 80 | 3.5 |
| 0.70 | 84 | 3.5 |
| 0.72 | 90 | 3.5 |
| 0.74 | 96 | 3.5 |
| 0.76 | 103 | 3.5 |
| 0.78 | 112 | 3.5 |

The size cutoffs use $`n\ge27/(1-p)`$. Put $`B=-\log|\phi_t(\theta)|`$, with value $`+\infty`$ at zeros. Our bounds are

| Range | Lower bound on $`B`$ |
| --- | --- |
| $`\theta\le X/\sqrt n,\ x\le10`$ | $`9+1.5\log(n/79)`$ |
| $`\theta\le X/\sqrt n,\ x\ge10`$ | $`12.5+3\log(n/79)`$ |
| $`\theta\ge X/\sqrt n,\ \theta\le2.94`$ | $`18.4+4.5\log(n/79)`$ |
| $`\theta\ge X/\sqrt n,\ \theta\ge2.94`$ | $`15.9+4.5\log(n/79)`$ |

This table suffices. In each range bound $`|\phi_t|`$ by the indicated exponential. In the first two use the weight $`x^2`$ and integrate from $`6.28`$ to $`10`$ and from zero to $`3.5\sqrt n`$ respectively. In the third use the weight $`4n^2\sin^2(x/(2n))`$ on the whole interval from zero to $`\pi n`$. Its integral is $`2\pi n^3`$. In the fourth range use $`4n^2`$ on the interval of length $`(\pi-2.94)n`$. With $`\sigma_0/n\le\sqrt{n/36}`$ the remaining powers of $`n`$ cancel, so [the checker](check_middle.py) evaluates these four bounds at $`n=79`$ in `totals`.

## A comparison at another radius

We may use any $`s\ge0.85`$. Put $`\tau=s/n`$, $`r=e^{-\tau}`$ and $`z=re^{\mathrm i\theta}`$. Then

```math
 B\ge\Gamma-s^2n/72,\qquad
 \Gamma=-\log|\phi_\tau(\theta)|=\sum_h R_h-\sum_{j=1}^n R_j,
 \quad R_j=\log\frac{|1-z^j|}{1-r^j}.
 \tag{F1}
```

Indeed the modulus of $`e^{Dw/2}F(e^{-w})`$ at $`w=u-\mathrm i\theta`$ increases weakly with $`u\ge0`$. Each unit-circle root contributes a constant times $`|\sinh((w-\mathrm i\alpha)/2)|`$, with squared modulus of the hyperbolic sine equal to $`\sinh^2(u/2)+\sin^2((\theta+\alpha)/2)`$. On the real axis the log of the centered expression has derivative zero at zero and second derivative $`V(u)\le V_0`$. Thus the change of normalization costs at most $`\tau^2 V_0/2\le s^2n/72`$. We also use the comparison before normalization in [the width argument](WIDTHS.md).

For harmonic $`\ell\ge1`$ set

```math
 u=\ell s,\quad y=u\rho,\quad
 a=\sinh^2(y/2),\quad b=|\sin(\ell\theta/2)|,\quad
 v=\frac{b^2}{a+b^2},\quad
 A=\frac{y}{e^y-1},\quad D_y=A+y/2.
```

The harmonic contribution to $`\sum_{j=1}^n R_j/n`$, in units of $`1/(\ell u)`$, is

```math
 T=y\sum_{j=1}^n e^{-jy}(1-\cos(j\ell\theta))
 \le D_y v-e^{-u}A(1-\sqrt{1-v}),\qquad T\le1 .
 \tag{F2}
```

The infinite sum gives $`D_y v`$. The infinite tail starting at $`n+1`$ is bounded below by retaining the real-radius term and subtracting the complex modulus. This gives the first bound by geometric summation, since $`|1/(e^{y-\mathrm i\ell\theta}-1)|=(A/y)\sqrt{1-v}`$. The second follows from the [individual estimate in (O1)](OUTER-ARCS.md).

## Large angles

For $`\theta\ge X/\sqrt n`$ we take $`s=0.85`$. Let $`H(w)=\sum_h w^h`$. In the same units the harmonic of $`\sum_h R_h/n`$ is $`y(H(r^\ell)-\Re H(z^\ell))`$. By [(H1)](COMPARISON.md),

```math
 yH(r^\ell)\ge A\sum_{i=0}^2 e^{-iy}(1-e^{-u p_i}),
```

where $`(p_0,p_1,p_2)=(P,P,1-2P)`$ for $`P\lt1/2`$ and $`(P,1-P,0)`$ otherwise. Here $`i`$ in the sum is an integer row index.

To see why the real cap $`nP`$ works, first apply (H1) with the integer cap $`\lfloor nP\rfloor`$. For $`P\lt1/2`$ the number of full rows is two. Through the increase from $`\lfloor nP\rfloor`$ to $`nP`$ the full length $`w`$ and the remainder $`b'=n-2w`$ satisfy $`w\ge b'+2`$, since $`3(0.36n-1)-n\ge2`$. The derivative of the geometric sum with respect to $`w`$ has the sign of $`e^{-yw}+e^{-y(w+1)}-2e^{-y(b'+2)}\le0`$. For the other caps there is one full row, and $`w\ge n-w+1`$ gives the same conclusion.

By [(H2)](COMPARISON.md), in the same units a lower bound on the hook harmonic is

```math
 v\max\left(0,\,yH(r^\ell)-\frac{y(1+a)}{4(a+b^2)}\right).
 \tag{F3}
```

Here are the precise enclosure rules in `harmonic_bound`. Let $`\theta\in[l,h]`$ and set $`w=\min(1/N,h^2/X^2)`$, so $`\rho\le w`$. Evaluate $`y,a,A,D_y`$ at $`\rho=w`$, marking these bounds with a star. This gives upper bounds except for $`A`$, which decreases, so the cap formula evaluated there gives a lower bound $`H_*`$ for $`yH(r^\ell)`$.

Take $`b_0`$ a lower bound for $`b`$. Bound $`\rho/b^2`$ above by $`W`$ using the smaller available bound among

```math
 w/b_0^2\quad (b_0\gt0),\qquad
 \left(\frac{h}{X\sin(\ell h/2)}\right)^2\quad(\ell h\le5).
```

The second uses $`\rho\le\theta^2/X^2`$ and decreasing sinc on the first lobe. Since $`a/\rho`$ increases, $`v\ge v_0=1/(1+Wa_*/w)`$. The subtracted term in (F3) is at most

```math
 G=\frac{1+a_*}{4}\min(uW,1/b_0)
```

by $`a\ge y^2/4`$ and $`y/(y^2+4b^2)\le1/(4b)`$. Ignore the second option if $`b_0=0`$. Thus with $`Z=\max(0,H_*-G)-D_*`$ a lower bound on the **difference** of the harmonics is

```math
 \max\left(-1,\,\min(Z,v_0 Z)+e^{-u}A_*(1-\sqrt{1-v_0})\right).
```

Compute $`1-v_0=(Wa_*/w)v_0`$. If neither option for $`W`$ is available just use $`-1`$ by (F2).

There is a useful choice when the angle is near a rational multiple of $`2\pi`$. For any integer $`d\ge2`$ the entire sum of the difference harmonics with $`d\mid\ell`$, **including the divisors** $`1/(\ell u)`$, is

```math
 \frac{-\log|\phi_{d\tau}(d\theta)|}{dn}\ge0.
```

This follows by expanding the logarithms at radius $`r^d`$. Thus we may drop this entire subsum, even if some of its terms have negative lower bounds.

Take the first $`K=64`$ harmonics, either all or omitting multiples of any single $`d=2,\ldots,9`$. Sum the bounds divided by $`\ell u`$ and subtract $`1/(sK)`$ for the tail by (F2). If dropping multiples of $`d`$, add back $`1/(sd(K+d))`$ by lower integral comparison on $`\sum_{j\gt K/d}(dj)^{-2}`$. Use the largest of the nine resulting bounds on $`\Gamma/n`$.

The routine `high_case` bisects each angle range until (F1) gives the required lower bound throughout. A target $`c+d\log(n/79)`$ for $`B`$ is tested after division by $`n`$ at $`n=N`$, since the quotient decreases for $`n\ge79`$. This finishes both large-angle bounds.

## Moderate angles

Now $`\theta\le X/\sqrt n`$. For $`p\lt0.04`$ use [the small-width argument](WIDTHS.md). Otherwise we use either a bound from the sum of squared hooks or a Gaussian binomial. The interval computation chooses which bound to use separately in each box.

### Quadratic bound

Use $`s=0.85`$. We have

```math
 \sum_{j=1}^n R_j/n\le1.48,\qquad
 R_j\ge K_x(1-(j\theta/5.4)^2),\qquad
 K_x=\tfrac12\log(1+(x/s)^2).
 \tag{F4}
```

For the first inequality take the [bound (O1)](OUTER-ARCS.md), weakened to $`\pi^2/(6s)`$, and subtract the two geometric tails in (F2) at $`\ell=1,2`$. For both we have $`A\ge0.989`$ and $`\sqrt{1-v}\le0.14`$, using $`x\ge6.28`$, $`\theta\le3.5/\sqrt{79}`$ and the ratio in (F8) below. The numerical comparison is in `constants`.

For the second, only $`j\theta\le5.4`$ needs attention. Set $`w=j\theta/2`$. The quotient inside the square in

```math
 R_j=\frac12\log\left(1+\frac{\sin^2 w}{\sinh^2(ws/x)}\right)
```

is in modulus at least $`(x/s)(\sin w/w)\exp(-(ws/x)^2/6)`$ by the hyperbolic sine product. Multiplying the argument inside the square by a factor in $`(0,1]`$ decreases the half logarithm by at most the absolute log of the factor. The sine product shows $`-\log(\sin w/w)/w^2`$ is increasing through $`2.7`$. At $`2.7`$ the combined log loss is less than $`K_x`$ by $`x\ge6.28`$, which proves the quadratic bound throughout.

Substitution of [(M2)](MIDDLE.md) gives the routine `short_hooks`. For a box with $`p\in[p_-,p_+]`$, $`x\in[x_-,x_+]`$ and $`n\ge N`$, use $`p_+`$ in the leading square, $`p_-`$ in the term divided by $`n`$ and set $`n=N`$ in that upper bound. For the prefactor use $`K_{x_-}`$ and for the squared angle use $`x_+^2`$. We use the resulting bound only if positive.

### A Gaussian binomial with a correction for missing hooks

Use the ordered set $`S=\{L+i-\nu_i:1\le i\le m\}`$ from [first-row cancellation](PROOF.md). The Gaussian binomial $`G={n\brack m}_q`$ has the same first-row numerator comparison except that its numerator set is $`[L+1,n]`$ and its denominator set is $`[1,m]`$. More precisely,

```math
 F_\lambda(q)=F_\nu(q)G(q)
 \frac{\prod_{b\in S,\ b\le L}(1-q^b)}
      {\prod_{a\in[L+1,n]\setminus S}(1-q^a)}.
 \tag{F5}
```

Let $`d=\#(S\cap[1,L])`$, so $`\nu_i\ge d`$ for $`i\le d`$ and $`d\le\sqrt m`$. By nonnegativity of the coefficients of $`F_\nu`$ and $`R_a\ge0`$,

```math
 \Gamma\ge\Gamma_G-\sum_{i=1}^d M((L+i-\nu_i)/n),
 \qquad M(w)=\log\coth(sw/2).
 \tag{F6}
```

Here $`\Gamma_G=-\log(|G(z)|/G(r))`$ in (F1), since $`R_b\le M(b/n)`$.

The routine `exchange` bounds this loss divided by $`n`$. Let $`p\ge p_-`$, $`Q=1-p_-`$, $`r_0=\sqrt{Q/N}`$ and $`h=p_--r_0`$. Do not use the bound unless $`h\gt0`$. Set

```math
 M_0=M(h),\quad
 Z=\max(1,\log(1+2N/s)-M_0).
```

Put $`A_0=r_0M_0`$ and $`B_0=QZ/(hN)`$. Our upper bound on the normalized loss is the maximum on $`[0,1]`$ of

```math
 A_0 w+B_0(1-w^2).
 \tag{F7}
```

Indeed interpolate by convexity in each $`\nu_i`$ between $`d`$ and $`L`$. At the first endpoint the cost is at most $`M_0`$. At the other it is at most $`M(1/n)\le\log(1+2n/s)`$.

The total coefficient of the second endpoints is at most $`(m-d^2)/(L-d)`$ in the interpolation to $`L`$. For $`w=d/\sqrt{Qn}`$ this is at most $`Q(1-w^2)/h`$. Also $`(\log(1+2n/s)-M_0)/n\le Z/N`$, by $`\log(n/N)\le n/N-1`$. These observations prove (F7) for this interpolation. Its maximum equals $`A_0`$ if $`A_0\ge2B_0`$, and otherwise $`B_0+A_0^2/(4B_0)`$. If a bound is unusable we may always decline to use the whole estimate.

### Bounding the Gaussian part

For $`\ell,u,y,a,b,A,D_y,v`$ as in (F2), write

```math
 c=e^{-up},\quad d=e^{-u(1-p)},\quad
 J=(1-ce^{\mathrm i\ell p x})(1-de^{\mathrm i\ell(1-p)x}),
 \quad T_c=(e^{y-\mathrm i\ell\theta}-1)^{-1}.
```

The letters $`c,d`$ now denote exponentials. By expanding the log of the Gaussian binomial and summing a geometric progression, its contribution at $`\ell`$ to $`\Gamma_G/n`$, in units of $`1/(\ell u)`$, is

```math
 Y=A(1-c)(1-d)-y\Re(T_cJ).
```

Let $`\eta=\sqrt{1-v}`$, so $`y|T_c|=A\eta`$ and $`y\Re T_c=D_y\eta^2-y/2`$. For $`\theta\le\Theta=X/\sqrt N`$, $`x\ge x_-`$ and $`\ell\Theta\lt 2\pi`$, use

```math
 \eta\le z_0=\frac{r_1}{\sqrt{1+r_1^2}},\quad
 r_1=\frac{s}{x_-}\frac{\sinh(w)}w\frac{v_1}{\sin v_1},
 \quad w=\frac{u}{2N},\qquad v_1=\frac{\ell\Theta}{2}.
 \tag{F8}
```

Indeed $`\sqrt a/b`$ is bounded by $`r_1`$ by monotonicity of the two ratios. Since $`A\le1\le D_y`$,

```math
 \begin{aligned}
 Y&\ge D_y(1-\eta^2)-A(c+d-cd)-A\eta(c+d+cd)
 \\ &\ge(1-c)(1-d)-z_0^2-z_0(c+d+cd).
 \end{aligned}
```

The first inequality splits off the constant term one of $`J`$ and bounds the rest in modulus.

For $`\ell\le3`$ use also the following when $`c+d\lt1`$. We have $`\Re J\ge(1-c)(1-d)`$, by applying

```math
 cd|1-e^{\mathrm i(A_1+A_2)}|^2
 \le(c+d)(c|1-e^{\mathrm i A_1}|^2+d|1-e^{\mathrm i A_2}|^2)
```

to the two phases. This follows by triangle and Cauchy–Schwarz inequalities. Since $`\ell\Theta\lt\pi`$, direct calculation gives $`0\le y\Im T_c\le(y/2)\cot(\ell\theta/2)\le s/x_-`$. Thus

```math
 Y\ge(1-c)(1-d)
   -(1+w^2/3)z_0^2(1+c)(1+d)
   -\frac{s}{x_-}\max(0,-\Im J).
```

Here $`D_y\le1+w^2/3`$. The estimate combines the $`y/2`$ part of $`-y\Re T_c`$ with $`A`$ in the positive term. The program encloses $`-\Im J`$ by its three sine terms over the whole box.

In all these bounds, $`cd=e^{-u}`$ is fixed and $`c+d`$ is at most the sum obtained by putting $`p=\min(p_-,1-p_+)`$, by convexity and symmetry. The code uses this replacement in the parts outside $`-\Im J`$. For the tail we have $`Y\ge-2(c+d)`$ by $`\eta\le1`$ in the first inequality. After keeping $`K`$ harmonics, subtract at most $`2(e^{-Ksp}+e^{-Ks(1-p)})/(sK)`$ with the same replacement for $`p`$.

### Enclosing the boxes

The routine `moderate_case` uses $`p`$ and $`1/x`$ as coordinates, starting with the first three distinct values of $`X`$ and splitting the second coordinate at $`1/10`$. On a box as above use

```math
 N=\max(79,27/(1-p_-),(x_-/X)^2).
```

As in the large-angle check, divide the target by $`n`$ and evaluate the quotient at $`N`$. Try (F4), then (F5)–(F8) with $`s=1.8,1.4,2.1,1.1`$, accepting any bound which suffices in (F1). For the Gaussian comparison the checker keeps $`K\ge12`$ terms ensuring $`K\Theta\lt5`$. It uses the sine refinement only for bounded $`x`$. For a box touching $`1/x=0`$ use the bounds requiring only $`x_-`$. Subdivide if necessary and verify both pieces.

This proves the table apart from [the two extreme width arguments](WIDTHS.md).

[Middle interval](MIDDLE.md) · [Computer check](check_middle.py) · [Tracking issue #1709](https://github.com/1337isnot1337/solved-conjectures/issues/1709)
