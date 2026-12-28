# Duren's Tauberian estimate for the coefficients of univalent functions

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`S`$ be the class of univalent functions $`f(z)=z+a_2z^2+\cdots`$ in the unit disc $`\mathbb D`$, and let $`k(z)=z(1-z)^{-2}=\sum nz^n`$ be the Koebe function. Suppose that $`f\in S`$ and

```math
(1-r)^2f(r)=\lambda+O\bigl((1-r)^\delta\bigr)\qquad(r\to1-),\qquad \lambda\ne0,\ \delta\gt0 .
\tag{1}
```

[Duren (1974)](https://doi.org/10.1112/jlms/s2-8.2.279) proved that then $`a_n/n=\lambda+O(1/\log n)`$. [Problem 6.31 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=129) asks to what extent this estimate can be improved.

**Theorem 1.** If $`f\in S`$ satisfies (1), then

```math
\frac{a_n}n=\lambda+O\bigl(n^{-\sigma}\bigr),\qquad \sigma=\tfrac12\min(\delta,1) .
```

**Theorem 2.** For every $`\delta\gt0`$ there is a function in $`S`$ that satisfies (1) with some $`\lambda\ne0`$, but for which $`a_n/n-\lambda`$ is not $`O\bigl(n^{-\sigma}(\log n)^{-3}\bigr)`$.

So the error is a power of $`n`$, and the exponent $`\sigma`$ is best possible for each $`\delta`$. In particular the exponent does not increase if $`\delta`$ grows beyond $`1`$.

In Sections 1 to 3 the letter $`C`$ stands for positive numbers that depend only on $`f`$, $`\lambda`$ and $`\delta`$, and $`d=\min(\delta,1)=2\sigma`$. The values may change from line to line. The same holds for constants in $`O`$.

## 1. Three known facts

Let $`F\in S`$.

* **Growth theorem.** $`|\zeta|(1+|\zeta|)^{-2}\le|F(\zeta)|\le|\zeta|(1-|\zeta|)^{-2}`$, and $`|F'(\zeta)|\le(1+|\zeta|)(1-|\zeta|)^{-3}`$.
* **Bazilevich's theorem.** Suppose that $`(1-x)^2|F(x)|\to\alpha\gt0`$ as $`x\to1-`$. Write $`\log(F(\zeta)/k(\zeta))=2\sum_{n\ge1}c_n\zeta^n`$. Then $`\sum n|c_n|^2\le\frac12\log\frac1\alpha`$.
* **First Lebedev–Milin inequality.** If $`\exp\bigl(\sum_{n\ge1}A_n\zeta^n\bigr)=\sum_{n\ge0}D_n\zeta^n`$, then $`\sum_{n\ge0}|D_n|^2\le\exp\bigl(\sum_{n\ge1}n|A_n|^2\bigr)`$.

The last two are stated in Section 4 of [Duren's survey (1977)](https://www.ams.org/journals/bull/1977-83-05/S0002-9904-1977-14324-3/), and Bazilevich's theorem is in Section 5.6 of his book *Univalent Functions*. There $`\alpha`$ is the Hayman index of $`F`$ and $`1`$ is its direction of maximal growth, because by Hayman's theorem the limit of $`(1-x)^2|F(xe^{i\theta})|`$ is positive for at most one direction, and there it is the index.

## 2. The index of the Koebe transforms

Let $`f`$ satisfy (1). For $`0\le\rho\lt1`$ put $`s=1-\rho`$ and

```math
F_\rho(\zeta)=\frac{f\bigl(\frac{\zeta+\rho}{1+\rho\zeta}\bigr)-f(\rho)}{(1-\rho^2)f'(\rho)}\in S .
```

For $`z=\frac{x+\rho}{1+\rho x}`$ we have $`1-z=\frac{s(1-x)}{1+\rho x}`$. So (1) gives

```math
\lim_{x\to1-}(1-x)^2F_\rho(x)=\alpha_\rho:=\frac{\lambda(1+\rho)^2}{s^2(1-\rho^2)f'(\rho)} .
\tag{2}
```

By the growth theorem $`|\alpha_\rho|\le1`$. Write $`\alpha_\rho=e^{-h-i\tau}`$ with $`h=h(\rho)\ge0`$ and $`-\pi\lt\tau\le\pi`$.

**Lemma 1.** $`h(\rho)\le Cs^d`$ and $`|\tau(\rho)|\le Cs^{d/2}`$ for $`0\le\rho\lt1`$. Moreover $`(1-\rho^2)|f'(\rho)|\le Cs^{-2}`$.

*Proof.* By (2) and the bound for $`|f'|`$ we have $`e^h=\frac{s^2(1-\rho^2)|f'(\rho)|}{|\lambda|(1+\rho)^2}\le\frac1{|\lambda|}`$. This proves the last claim. It also shows that $`h`$ is bounded, so we may assume that $`s`$ is small.

Take $`x=-\frac12`$. Then $`1-z=\frac{3s}{1+s}`$, and (1) gives

```math
f(z)-f(\rho)=\lambda s^{-2}\Bigl(\frac{(1+s)^2}9-1+O(s^\delta)\Bigr)=-\frac{8\lambda}{9s^2}\bigl(1+O(s^d)\bigr) .
```

We divide by $`(1-\rho^2)f'(\rho)`$ and use (2) and $`(1+\rho)^2=4+O(s)`$. Since $`k(-\frac12)=-\frac29`$, this gives

```math
F_\rho(-\tfrac12)=k(-\tfrac12)\,\alpha_\rho\,\bigl(1+O(s^d)\bigr) .
\tag{3}
```

By the growth theorem $`|F_\rho(-\frac12)|\ge\frac29=|k(-\frac12)|`$. Hence $`e^h=|\alpha_\rho|^{-1}\le1+O(s^d)`$, and $`h\le Cs^d`$.

Let $`g=\log(F_\rho/k)=2\sum c_n\zeta^n`$. By Bazilevich's theorem and the Cauchy–Schwarz inequality

```math
|g(-\tfrac12)|\le2\Bigl(\sum n|c_n|^2\Bigr)^{1/2}\Bigl(\sum\frac{4^{-n}}n\Bigr)^{1/2}\le C\sqrt h .
```

By (3) the number $`e^{g(-1/2)}`$ equals $`e^{-h-i\tau}(1+O(s^d))`$. So $`\tau`$ differs from a multiple of $`2\pi`$ by at most $`C\sqrt h+Cs^d\le Cs^{d/2}`$. For small $`s`$ this is the claim. $`\square`$

## 3. Proof of Theorem 1

**Comparison with the Koebe function.** Let $`\zeta=\frac{z-\rho}{1-\rho z}`$. Since $`(z-\rho)(1-\rho z)=s^2z-\rho(1-z)^2`$ and $`(1-\rho z)-(z-\rho)=(1+\rho)(1-z)`$, we have

```math
k(\zeta)=\frac{(z-\rho)(1-\rho z)}{(1+\rho)^2(1-z)^2}=\frac{s^2k(z)-\rho}{(1+\rho)^2} .
```

Put $`E_\rho=F_\rho/k-1=e^{g}-1`$, with $`g`$ as above. Then $`f(z)=f(\rho)+(1-\rho^2)f'(\rho)\,k(\zeta)(1+E_\rho(\zeta))`$. By (2) the coefficient of $`k(z)`$ in $`(1-\rho^2)f'(\rho)k(\zeta)`$ is $`\lambda/\alpha_\rho`$. We differentiate and get

```math
f'(z)-\frac\lambda{\alpha_\rho}k'(z)=(1-\rho^2)f'(\rho)\,\frac{d\zeta}{dz}\,\bigl(k'(\zeta)E_\rho(\zeta)+k(\zeta)E_\rho'(\zeta)\bigr) .
\tag{4}
```

**Integrals of $`E_\rho`$.** For $`0\lt w\le1`$ let $`A_w=\{1-w\le|\zeta|\lt1\}`$. We claim that

```math
\iint_{A_w}|E_\rho|\,dA\le Cw\,h^{1/2},\qquad \iint_{A_w}|E_\rho'|\,dA\le Cw^{1/2}h^{1/2} .
\tag{5}
```

Let $`e^g=\sum D_n\zeta^n`$. Here $`D_0=1`$. The Lebedev–Milin inequality with $`A_n=2c_n`$ and Bazilevich's theorem give $`\sum|D_n|^2\le e^{2h}`$. So the mean value of $`|e^g|^2`$ on each circle $`|\zeta|=t\lt1`$ is at most $`e^{2h}\le C`$, and that of $`|E_\rho|^2`$ is at most $`e^{2h}-1\le Ch`$. The first estimate follows from the Cauchy–Schwarz inequality, since $`A_w`$ has area at most $`2\pi w`$. For the second one we use $`E_\rho'=g'e^g`$ and

```math
\iint_{\mathbb D}|g'|^2dA=4\pi\sum n|c_n|^2\le2\pi h,\qquad \iint_{A_w}|e^g|^2dA\le Cw .
```

**Reduction to an area integral.** Let $`n\ge4`$ and $`B=\{1-\frac2n\lt|z|\lt1-\frac1n\}`$. For $`1-\frac2n\lt r\lt1-\frac1n`$

```math
n(a_n-\lambda n)r^{n-1}=\frac1{2\pi}\int_0^{2\pi}(f'-\lambda k')(re^{i\theta})e^{-i(n-1)\theta}d\theta .
```

Here $`r^{n-1}`$ is bounded below by a positive constant and $`r\ge\frac12`$. We integrate over $`r`$ and get

```math
|a_n-\lambda n|\le C\iint_B|f'-\lambda k'|\,dA .
\tag{6}
```

**Dyadic pieces.** For $`j\ge1`$ let $`B_j=\{z\in B:2^{j-1}/n\le|1-z|\lt2^j/n\}`$. These sets cover $`B`$, because $`|1-z|\ge1-|z|\gt1/n`$ in $`B`$. Only $`j`$ with $`2^{j-1}/n\lt2`$ matter. The area of $`B_j`$ is at most $`C2^jn^{-2}`$. Put

```math
s_j=\min(2^j/n,1),\quad \rho_j=1-s_j,\quad h_j=h(\rho_j),\quad \alpha_j=\alpha_{\rho_j},\quad \zeta_j(z)=\frac{z-\rho_j}{1-\rho_jz} .
```

So $`2^j/(4n)\lt s_j\le2^j/n`$. By Lemma 1, $`h_j\le Cs_j^{2\sigma}`$ and $`|1/\alpha_j-1|\le Cs_j^\sigma`$. We write

```math
f'-\lambda k'=\lambda\Bigl(\frac1{\alpha_j}-1\Bigr)k'+\Bigl(f'-\frac\lambda{\alpha_j}k'\Bigr) .
```

*First term.* On $`B_j`$ we have $`|k'(z)|=|1+z||1-z|^{-3}\le C(n/2^j)^3`$. So its integral over $`B_j`$ is at most

```math
C\,(2^j/n)^\sigma\,(n/2^j)^3\,2^jn^{-2}=C\,2^{-j(2-\sigma)}\,n^{1-\sigma} .
```

*Second term.* Let $`z\in B_j`$. Then $`1-\rho_jz=s_j+\rho_j(1-z)`$ and $`\mathrm{Re}(1-z)\gt0`$, so $`s_j\le|1-\rho_jz|\le Cs_j`$. We draw three conclusions.

* $`|d\zeta_j/dz|=(1-\rho_j^2)|1-\rho_jz|^{-2}`$ lies between $`1/(Cs_j)`$ and $`2/s_j`$.
* $`|1-\zeta_j|=(1+\rho_j)|1-z||1-\rho_jz|^{-1}\ge1/C`$. Hence $`|k(\zeta_j)|`$ and $`|k'(\zeta_j)|`$ are at most $`C`$.
* $`1-|\zeta_j|^2=(1-\rho_j^2)(1-|z|^2)|1-\rho_jz|^{-2}\le C/(ns_j)\le C2^{-j}`$. So $`\zeta_j(B_j)\subset A_w`$ with $`w=\min(1,C2^{-j})`$.

We use (4) with $`\rho=\rho_j`$, the bound $`(1-\rho_j^2)|f'(\rho_j)|\le Cs_j^{-2}`$ of Lemma 1, and the substitution $`\zeta=\zeta_j(z)`$. This and (5) give

```math
\iint_{B_j}\Bigl|f'-\frac\lambda{\alpha_j}k'\Bigr|dA\le Cs_j^{-2}\cdot s_j\iint_{A_w}\bigl(|E_{\rho_j}|+|E'_{\rho_j}|\bigr)dA\le Cs_j^{-1}2^{-j/2}h_j^{1/2}\le C2^{-j/2}s_j^{\sigma-1} .
```

Since $`\sigma\lt1`$ and $`s_j\ge2^j/(4n)`$, the right side is at most $`C\,2^{-j(3/2-\sigma)}\,n^{1-\sigma}`$.

*Sum.* As $`\sigma\le\frac12`$, both bounds can be summed over $`j\ge1`$. With (6) we get $`|a_n-\lambda n|\le Cn^{1-\sigma}`$. $`\square`$

## 4. A family of univalent functions

We use the variable $`H=1/(1-z)`$. It maps $`\mathbb D`$ onto the half-plane $`P=\{\mathrm{Re}\,H\gt\frac12\}`$, the point $`z=0`$ to $`H=1`$, and $`k(z)=H^2-H`$. Powers and logarithms of $`H`$ are the principal ones in $`\{\mathrm{Re}\,H\gt0\}`$.

Let $`0\lt\sigma\le\frac12`$. Put $`\chi=1`$ if $`\sigma\lt\frac12`$ and $`\chi=0`$ if $`\sigma=\frac12`$. Let $`0\lt\eta\le\frac1{32}`$ with $`8\eta^2\le\sin\pi\sigma`$. Let $`v`$ be analytic in $`\{\mathrm{Re}\,H\gt0\}`$, real on $`(0,\infty)`$, with

```math
|v(H)|\le\eta|H|^{1-\sigma},\qquad |v'(H)|\le\eta|H|^{-\sigma} .
\tag{7}
```

Put

```math
T(H)=H+\chi H^{1-2\sigma},\qquad q(H)=T(H)+iv(H) .
```

**Lemma 2.** For $`H_1,H_2\in P`$ we have $`|q(H_1)-q(H_2)|\ge\frac12|H_1-H_2|`$ and $`|q(H_1)+q(H_2)|\ge\frac1{64}`$.

*Proof.* We have $`|H|\gt\frac12`$ in $`P`$. So $`|v'|\le2\eta\le\frac1{16}`$ there. Since $`\mathrm{Re}\,H^{-2\sigma}\gt0`$ if $`\sigma\lt\frac12`$, we get $`\mathrm{Re}\,q'\ge\frac12`$ in the convex set $`P`$. This proves the first claim.

Suppose that $`|q(H_1)+q(H_2)|\lt c`$ with $`c=\frac1{64}`$. Put $`H=H_1`$ and $`H^*=\overline{H_2}\in P`$. Since $`T`$ and $`v`$ are real on the positive axis, $`\overline{q(H_2)}=T(H^*)-iv(H^*)`$. So $`q(H_1)+q(H_2)`$ has the real part $`\mathrm{Re}\,T(H)+\mathrm{Re}\,T(H^*)-\mathrm{Im}\,v(H)+\mathrm{Im}\,v(H^*)`$ and the imaginary part $`\mathrm{Im}\,T(H)-\mathrm{Im}\,T(H^*)+\mathrm{Re}\,v(H)+\mathrm{Re}\,v(H^*)`$. Let $`\Sigma=\mathrm{Re}\,T(H)+\mathrm{Re}\,T(H^*)`$ and $`\Delta=H-H^*`$. Then

```math
\Sigma\le|v(H)-v(H^*)|+c,\qquad |\mathrm{Im}\,T(H)-\mathrm{Im}\,T(H^*)|\le|v(H)|+|v(H^*)|+c .
\tag{8}
```

Both $`\mathrm{Re}\,H`$ and $`\mathrm{Re}\,H^{1-2\sigma}`$ are positive in $`P`$. So $`|\mathrm{Re}\,\Delta|\le\mathrm{Re}\,H+\mathrm{Re}\,H^*\le\Sigma`$. Next, $`T(H)-T(H^*)=(1+\theta)\Delta`$, where $`\theta`$ is the mean of $`\chi(1-2\sigma)w^{-2\sigma}`$ over the segment from $`H^*`$ to $`H`$. Hence $`\mathrm{Re}\,\theta\ge0`$ and $`|\theta|\le2`$, and therefore

```math
|\mathrm{Im}\,\Delta|\le|\mathrm{Im}\,T(H)-\mathrm{Im}\,T(H^*)|+2|\mathrm{Re}\,\Delta| .
```

Altogether $`|\Delta|\le3\Sigma+|v(H)|+|v(H^*)|+c`$.

The estimates that follow are symmetric in $`H`$ and $`H^*`$, so let $`|H|\ge|H^*|`$. From $`|v'|\le2\eta`$ and (8) we get $`\Sigma\le2\eta|\Delta|+c`$. So $`|\Delta|\le6\eta|\Delta|+2\eta|H|^{1-\sigma}+4c`$, and as $`6\eta\le\frac12`$

```math
|\Delta|\le4\eta|H|^{1-\sigma}+8c\le(8\eta+16c)|H|\le\tfrac12|H| .
```

Here we used $`|H|\gt\frac12`$ and $`2^\sigma\le2`$. Thus $`|w|\ge\frac12|H|`$ on the segment, and $`|v'(w)|\le2\eta|H|^{-\sigma}`$ there. We insert this in (8):

```math
\Sigma\le2\eta|H|^{-\sigma}\bigl(4\eta|H|^{1-\sigma}+8c\bigr)+c\le8\eta^2|H|^{1-2\sigma}+2c .
```

On the other hand $`\Sigma\ge\mathrm{Re}\,H+\mathrm{Re}\,H^*+\chi\,\mathrm{Re}\,H^{1-2\sigma}\gt1+\chi\sin(\pi\sigma)|H|^{1-2\sigma}`$, because $`|\arg H|\lt\frac\pi2`$ and $`\cos\bigl((1-2\sigma)\frac\pi2\bigr)=\sin\pi\sigma`$. If $`\chi=1`$, then $`8\eta^2\le\sin\pi\sigma`$ gives a contradiction. If $`\chi=0`$, then $`\sigma=\frac12`$ and the upper bound is $`8\eta^2+2c\lt1`$, again a contradiction. $`\square`$

**Lemma 3.** Let $`m\ge0`$ be an integer. If $`b\gt0`$ is large enough, then

```math
\Phi(H)=q(H)^2-G(H),\qquad G(H)=q(1)^2\Bigl(\frac{1+b}{H+b}\Bigr)^m,
```

is univalent in $`P`$, and $`\Phi(1)=0`$.

*Proof.* We have $`|q(H_1)^2-q(H_2)^2|\ge\frac1{128}|H_1-H_2|`$ by Lemma 2. In $`P`$

```math
|G'(H)|\le|q(1)|^2\,\frac{m(1+b)^m}{(b+\frac12)^{m+1}},
```

which is less than $`\frac1{128}`$ for large $`b`$. As $`P`$ is convex, $`\Phi(H_1)\ne\Phi(H_2)`$ for $`H_1\ne H_2`$. $`\square`$

So $`f(z)=\lambda\,\Phi\bigl(\frac1{1-z}\bigr)`$ with $`\lambda=1/\Phi'(1)`$ is in $`S`$.

## 5. Proof of Theorem 2

Let $`\delta\gt0`$ and $`\sigma=\frac12\min(\delta,1)`$. Fix integers $`m\ge0`$ and $`N\ge4`$ with $`m+2\ge\delta`$ and $`N+1\ge\delta`$. Put $`Y_1=16`$, $`Y_{l+1}=Y_l^2`$ and $`\kappa_l=(N+2)\log Y_l`$. For $`\mathrm{Re}\,H\gt0`$ let

```math
v(H)=\eta_1\sum_{l\ge1}\frac{Y_l^{1-\sigma}}{\kappa_l}\,w_l(H),\qquad
w_l(H)=\Bigl(\frac{4t}{(1+t)^2}\Bigr)^N\frac{\cos(\kappa_l\log t)}{\cosh(\pi\kappa_l/2)},\qquad t=\frac H{Y_l},
```

where $`\eta_1=\eta\,4^{-N-1}(N+1)^{-1}`$ and $`\eta`$ is as in Section 4.

**The bounds (7).** Let $`\mathrm{Re}\,t\gt0`$ and $`\beta(t)=\min(|t|,1/|t|)`$. Then $`|1+t|^2\ge1+|t|^2`$, so $`|4t(1+t)^{-2}|\le4\beta(t)`$. The functions $`\cos(\kappa_l\log t)`$ and $`\sin(\kappa_l\log t)`$ have modulus at most $`\cosh(\kappa_l\arg t)\le\cosh(\pi\kappa_l/2)`$. So $`|w_l(H)|\le4^N\beta(t)^N`$. The logarithmic derivative of $`(4t(1+t)^{-2})^N`$ is $`\frac Nt\cdot\frac{1-t}{1+t}`$, and $`|1-t|\lt|1+t|`$. So $`|w_l'(H)|\le(N+\kappa_l)4^N\beta(t)^N/|H|`$.

Moreover $`Y_l^{1-\sigma}=|H|^{1-\sigma}|t|^{\sigma-1}\le|H|^{1-\sigma}\beta(t)^{-1}`$, and $`\sum_l\beta(H/Y_l)^{N-1}\le4`$ because $`Y_{l+1}\ge2Y_l`$. As $`\kappa_l\ge1`$, this gives (7). It also shows that the series converges locally uniformly. Clearly $`v`$ is real on $`(0,\infty)`$.

**Values on the radius.** For $`x\ge1`$ we have $`\beta(x/Y_l)\le Y_l/x`$, and $`|\cos|\le1`$ for real arguments. With $`1/\cosh(\pi\kappa_l/2)\le2e^{-\kappa_l}=2Y_l^{-N-2}`$ we get

```math
|v(x)|\le C\sum_lY_l\Bigl(\frac{Y_l}x\Bigr)^NY_l^{-N-2}\le Cx^{-N}\qquad(x\ge1) .
```

Let $`f`$ be the function of Section 4 for this $`v`$, and let $`x=1/(1-r)`$. Then

```math
(1-r)^2f(r)=\lambda\Bigl[\Bigl(1+\chi x^{-2\sigma}+\frac{iv(x)}x\Bigr)^2-\frac{G(x)}{x^2}\Bigr] .
```

If $`\delta\lt1`$, then $`2\sigma=\delta`$ and this is $`\lambda+O(x^{-\delta})`$. If $`\delta\ge1`$, then $`\chi=0`$ and it is $`\lambda+O(x^{-N-1})+O(x^{-m-2})=\lambda+O(x^{-\delta})`$. So $`f`$ satisfies (1).

**Values near the circle.** Since $`k=H^2-H`$, we have

```math
\frac{f(z)-\lambda k(z)}\lambda=2iHv+R,\qquad R=2\chi H^{2-2\sigma}+\chi H^{2-4\sigma}+2i\chi H^{1-2\sigma}v-v^2+H-G .
```

By (7) and $`\sigma\le\frac12`$, $`|R|\le C|H|^{2-2\sigma}`$ for $`|H|\ge1`$.

Let $`H_l=Y_le^{i\theta_l}`$ with $`\theta_l=\frac\pi2-\frac1{\kappa_l}`$. In the term with index $`l`$ we have $`t=e^{i\theta_l}`$, so $`|4t(1+t)^{-2}|=\frac2{1+\cos\theta_l}\ge1`$ and $`\cos(\kappa_l\log t)=\cosh(\kappa_l\theta_l)`$. Hence $`|w_l(H_l)|\ge\frac12e^{\kappa_l\theta_l-\pi\kappa_l/2}=\frac1{2e}`$. The terms with other indices are small at $`H_l`$. For $`i\lt l`$ we have $`Y_i\le Y_l^{1/2}`$, and these terms have a sum of at most $`Cl\,Y_l^{(1-\sigma)/2}`$. For $`i\gt l`$ we have $`Y_i\ge Y_l^2`$, and these terms have a sum of at most $`C\sum_{i\gt l}Y_i^{1-N}Y_l^N\le CY_l^{2-N}`$. So for large $`l`$

```math
|v(H_l)|\ge\frac{Y_l^{1-\sigma}}{C\kappa_l},\qquad
|f(z_l)-\lambda k(z_l)|\ge\frac{Y_l^{2-\sigma}}{C\kappa_l},\qquad z_l=1-\frac1{H_l} .
\tag{9}
```

**Conclusion.** Suppose that $`a_n-\lambda n=O(n^{1-\sigma}(\log n)^{-3})`$. Then for $`X=1/(1-|z|)\ge2`$

```math
|f(z)-\lambda k(z)|\le\sum_n|a_n-\lambda n||z|^n\le CX^{2-\sigma}(\log X)^{-3} .
\tag{10}
```

The last step in (10) follows from the bounds $`n^{1-\sigma}`$ for $`n\le\sqrt X`$ and $`8n^{1-\sigma}(\log X)^{-3}`$ for $`n\gt\sqrt X`$.

For $`z=1-1/H`$ we have $`1-|z|^2=(2\,\mathrm{Re}\,H-1)/|H|^2`$. Now $`\mathrm{Re}\,H_l=Y_l\sin(1/\kappa_l)\ge Y_l/(2\kappa_l)`$. So for large $`l`$ the point $`H_l`$ is in $`P`$ and $`X_l=1/(1-|z_l|)\le4\kappa_lY_l`$. The right side of (10) is increasing in $`X`$ for large $`X`$. As $`\kappa_l`$ and $`\log Y_l`$ are proportional, (10) gives

```math
|f(z_l)-\lambda k(z_l)|\le C(\kappa_lY_l)^{2-\sigma}\kappa_l^{-3}=CY_l^{2-\sigma}\kappa_l^{-1-\sigma} .
```

This contradicts (9) as $`l\to\infty`$. $`\square`$

## 6. Remarks

**Where the square root comes from.** The defect $`h(\rho)`$ controls the energy of the deviation of $`f`$ from a Koebe function, so the deviation itself has the size $`\sqrt h`$. On the radius it can be much smaller, because a deviation that oscillates quickly near the circle decays towards the radius. The functions in Section 5 use this.

**The logarithm.** The exact order of the best error term between $`n^{-\sigma}(\log n)^{-3}`$ and $`n^{-\sigma}`$ is not determined here.
