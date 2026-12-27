# When does t-Wright convexity imply Jensen convexity?

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3609)

Let $`I\subseteq\mathbb R`$ be an interval of positive length and $`t\in(0,1)`$. A function $`f:I\to\mathbb R`$ is *$`t`$-Wright convex* if

```math
f(tx+(1-t)y)+f((1-t)x+ty)\le f(x)+f(y)\qquad\text{for all }x,y\in I. \tag{1}
```

It is *Jensen convex* if this holds for $`t=1/2`$. No regularity of $`f`$ is assumed.

> **Theorem.** For $`t\in(0,1)`$ the following are equivalent.
>
> 1. Every $`t`$-Wright convex function $`f:I\to\mathbb R`$ is Jensen convex.
> 2. The number $`t`$ is algebraic, and every complex conjugate $`t_i`$ of $`t`$ satisfies $`|t_i-\tfrac12|\lt\tfrac12`$.

The conjugates of $`t`$ are the complex zeros of its minimal polynomial over $`\mathbb Q`$, including $`t`$ itself. Maksa, Nikodem and Páles (1991) proved that 1 implies 2, and that 1 holds for rational $`t`$ and for some other algebraic $`t`$. New here is that 2 implies 1 in general. We prove both directions.

**The condition in terms of $`\omega=t/(1-t)`$.** We have $`\omega\gt0`$. For a complex number $`\tau\ne1`$,

```math
\mathrm{Re}\,\frac{\tau}{1-\tau}=\frac{\mathrm{Re}\,\tau-|\tau|^2}{|1-\tau|^2},
\qquad |\tau-\tfrac12|^2=\tfrac14-(\mathrm{Re}\,\tau-|\tau|^2). \tag{2}
```

If $`t`$ is algebraic, then the conjugates of $`\omega`$ are the numbers $`\omega_i=t_i/(1-t_i)`$. So condition 2 says that $`\omega`$ is algebraic and all its conjugates have positive real part.

## 1. Condition 2 implies condition 1

Write $`\Delta_hf(x)=f(x+h)-f(x)`$. For a function $`f:I\to\mathbb R`$ let $`R_f`$ be the set of all real $`\rho\gt0`$ such that

```math
\Delta_{\rho h}\Delta_hf(x)=f(x+\rho h+h)-f(x+\rho h)-f(x+h)+f(x)\ge0
```

for all $`h\gt0`$ and $`x`$ with $`x,x+\rho h+h\in I`$.

**Lemma 1.** *(a) $`f`$ is $`t`$-Wright convex if and only if $`\omega=t/(1-t)\in R_f`$. In particular, $`f`$ is Jensen convex if and only if $`1\in R_f`$.*

*(b) If $`\rho,\rho'\in R_f`$, then $`\rho+\rho'\in R_f`$ and $`1/\rho\in R_f`$.*

*(c) If $`\rho\in R_f`$ and $`c`$ is a positive rational number, then $`c\rho\in R_f`$.*

*Proof.* (a) Condition (1) is symmetric in $`x`$ and $`y`$ and trivial for $`x=y`$. For $`x\lt y`$ put $`h=(1-t)(y-x)`$. Then $`\omega h=t(y-x)`$ and $`x+\omega h+h=y`$, so (1) says $`\Delta_{\omega h}\Delta_hf(x)\ge0`$.

(b) The first claim follows from

```math
\Delta_{(\rho+\rho')h}\Delta_hf(x)=\Delta_{\rho h}\Delta_hf(x)+\Delta_{\rho'h}\Delta_hf(x+\rho h),
```

where all points lie between $`x`$ and $`x+(\rho+\rho')h+h`$. For the second claim put $`h'=\rho h`$. Then $`\Delta_{\rho h}\Delta_h=\Delta_{h'/\rho}\Delta_{h'}`$, because the operators commute.

(c) By (b), $`m\rho\in R_f`$ for every positive integer $`m`$. For positive integers $`m,n`$ we get successively $`m\rho`$, $`1/(m\rho)`$, $`n/(m\rho)`$, $`m\rho/n\in R_f`$. $`\square`$

The next lemma is the classical continued fraction for Hurwitz polynomials (Routh, Hurwitz, Stieltjes, Wall). We include a proof to make clear that the coefficients are rational. For a real polynomial $`p`$ of degree $`n`$ let $`g_p`$ be the sum of its terms of degrees $`n,n-2,n-4,\dots`$ and $`h_p=p-g_p`$ the sum of its terms of degrees $`n-1,n-3,\dots`$.

**Lemma 2.** *Let $`p`$ be a polynomial of degree $`n\ge1`$ with rational coefficients and positive leading coefficient, all of whose complex zeros have negative real part. Then all coefficients of $`p`$ are positive, and there are positive rational numbers $`c_1,\dots,c_n`$ with*

```math
\frac{g_p(z)}{h_p(z)}=c_1z+\cfrac{1}{c_2z+\cfrac{1}{\ddots+\cfrac{1}{c_nz}}}
```

*as rational functions.*

*Proof.* Over $`\mathbb R`$, $`p`$ is a positive constant times a product of factors $`z+a`$ with $`a\gt0`$ and $`z^2+bz+c`$ with $`b,c\gt0`$. So all coefficients are positive.

We use induction on $`n`$. If $`n=1`$ and $`p=a_0z+a_1`$, then $`g_p/h_p=(a_0/a_1)z`$. Let $`n\ge2`$, let $`a_0,a_1\gt0`$ be the coefficients of $`z^n`$ and $`z^{n-1}`$, and $`c_1=a_0/a_1`$. For real $`\lambda`$ let

```math
p_\lambda=(g_p-\lambda zh_p)+h_p .
```

If $`y`$ is real, then $`i^{-n}\bigl(g_p(iy)-\lambda\,iy\,h_p(iy)\bigr)`$ is real and $`i^{-n}h_p(iy)`$ is purely imaginary. So $`p_\lambda(iy)=0`$ implies $`h_p(iy)=0`$ and $`g_p(iy)=0`$, hence $`p(iy)=0`$, which is impossible. Thus no $`p_\lambda`$ has a zero on the imaginary axis. For $`0\le\lambda\lt c_1`$ the polynomial $`p_\lambda`$ has degree $`n`$, its zeros depend continuously on $`\lambda`$, and for $`\lambda=0`$ they all have negative real part. So all zeros of $`p_\lambda`$ have negative real part for $`0\le\lambda\lt c_1`$. The polynomial $`q=p_{c_1}`$ has degree $`n-1`$ and leading coefficient $`a_1`$. By Hurwitz's theorem each of its zeros is a limit of zeros of $`p_\lambda`$ as $`\lambda\to c_1`$, so its real part is at most 0, and it is not 0. Therefore $`q`$ satisfies the assumptions of the lemma. Moreover $`g_q=h_p`$ and $`h_q=g_p-c_1zh_p`$, so

```math
\frac{g_p}{h_p}=c_1z+\frac{h_q}{g_q}=c_1z+\frac{1}{g_q/h_q}.
```

The induction hypothesis for $`q`$ completes the proof. $`\square`$

**Proof that 2 implies 1.** Let $`m`$ be the minimal polynomial of $`\omega`$ over $`\mathbb Q`$ and $`n`$ its degree. By (2) all zeros of $`m`$ have positive real part. So $`p(z)=(-1)^nm(-z)`$ satisfies the assumptions of Lemma 2. Since $`p(-z)=(-1)^n\bigl(g_p(z)-h_p(z)\bigr)`$ and $`p(-\omega)=0`$, we have $`g_p(\omega)=h_p(\omega)`$. This number is positive, because $`h_p`$ is not zero and has nonnegative coefficients. By Lemma 2,

```math
1=\frac{g_p(\omega)}{h_p(\omega)}=c_1\omega+\cfrac{1}{c_2\omega+\cfrac{1}{\ddots+\cfrac{1}{c_n\omega}}} \tag{3}
```

with positive rational numbers $`c_i`$. All denominators in (3) are positive.

Let $`f`$ be $`t`$-Wright convex. Then $`\omega\in R_f`$ by Lemma 1(a). Evaluate (3) from the inside. By Lemma 1(c), $`c_n\omega\in R_f`$. If a partial value $`r`$ is in $`R_f`$, then so are $`1/r`$ and $`c_j\omega+1/r`$ by Lemma 1. After $`n`$ steps we get $`1\in R_f`$. So $`f`$ is Jensen convex. $`\square`$

## 2. Condition 1 implies condition 2

Suppose that condition 2 fails. We first choose a complex number $`\tau`$ and a field homomorphism $`\varphi_0:\mathbb Q(t)\to\mathbb C`$ with $`\varphi_0(t)=\tau`$ and

```math
\mathrm{Re}\,\tau\le|\tau|^2. \tag{4}
```

If $`t`$ is algebraic, we take for $`\tau`$ a conjugate $`t_i`$ with $`|t_i-\tfrac12|\ge\tfrac12`$, and (4) holds by (2). If $`t`$ is transcendental, we take $`\tau=-\pi`$, which is transcendental.

The map $`\varphi_0`$ extends to a field homomorphism $`\varphi:\mathbb R\to\mathbb C`$. Indeed, let $`X`$ be a transcendence basis of $`\mathbb R`$ over $`\mathbb Q(t)`$. The field $`\mathbb C`$ has a transcendence basis over $`\varphi_0(\mathbb Q(t))`$ of the cardinality of the continuum, so $`X`$ can be mapped injectively into it. This extends $`\varphi_0`$ to $`\mathbb Q(t)(X)`$, and then to the algebraic extension $`\mathbb R`$, because $`\mathbb C`$ is algebraically closed.

Let $`f(x)=-|\varphi(x)|^2`$ for $`x\in I`$. Since $`\varphi`$ is additive, for all $`a,b\gt0`$

```math
\Delta_a\Delta_bf(x)=-2\,\mathrm{Re}\bigl(\varphi(a)\overline{\varphi(b)}\bigr).
```

For $`k\gt0`$ this gives, with $`a=tk`$ and $`b=(1-t)k`$,

```math
\Delta_{tk}\Delta_{(1-t)k}f(x)=-2|\varphi(k)|^2\,\mathrm{Re}\bigl(\tau(1-\overline\tau)\bigr)=2|\varphi(k)|^2\bigl(|\tau|^2-\mathrm{Re}\,\tau\bigr)\ge0
```

by (4). So $`f`$ is $`t`$-Wright convex by Lemma 1(a). But $`\Delta_h\Delta_hf(x)=-2|\varphi(h)|^2\lt0`$ for all $`h\gt0`$, since $`\varphi`$ is injective. So $`f`$ is not Jensen convex. $`\blacksquare`$

## 3. Examples and remarks

**Degree one and two.** For rational $`t`$ condition 2 holds. For $`t=1/2+\sqrt d/n`$ with a nonsquare positive integer $`d`$ and $`\sqrt d/n\lt1/2`$, the conjugate is $`1/2-\sqrt d/n`$, and condition 2 holds. For $`t=\sqrt2-1`$ the conjugate $`-1-\sqrt2`$ is outside the disc, and condition 2 fails.

**An explicit chain.** Let $`\omega`$ be a zero of $`z^2-bz+c`$ with rational $`b,c\gt0`$. Then $`p=z^2+bz+c`$, and (3) reads

```math
1=\frac{\omega}{b}+\cfrac{1}{\frac{b}{c}\,\omega}.
```

**The condition does not depend on the interval.** Both parts of the proof work for every interval of positive length.

**Two steps.** By Lemma 1, the theorem can be stated for two positive step sizes $`a,b`$. The inequality $`\Delta_{ah}\Delta_{bh}f\ge0`$ for all $`h\gt0`$ implies $`\Delta_h\Delta_hf\ge0`$ for all $`h\gt0`$ if and only if $`a/b`$ is algebraic and all its conjugates have positive real part.

**$`t`$-convexity.** A $`t`$-convex function is $`t`$-Wright convex. The converse holds for all functions on $`I`$ exactly when $`t`$ is rational. For rational $`t`$ it follows from the theorem, because Jensen convex functions are $`\lambda`$-convex for all rational $`\lambda\in(0,1)`$. If $`t`$ is irrational, there is an additive function $`a:\mathbb R\to\mathbb R`$ with $`a(1)=0`$ and $`a(t)\ne0`$. Then $`a`$ and $`-a`$ are $`t`$-Wright convex. If both were $`t`$-convex on $`I`$, then $`a(ty+(1-t)x)=ta(y)+(1-t)a(x)`$ for $`x,y\in I`$. With $`y=x+r`$ and a small rational $`r\gt0`$ this gives $`a(tr)=ta(r)=0`$, while $`a(tr)=ra(t)\ne0`$.
