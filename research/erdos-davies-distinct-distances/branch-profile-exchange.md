# A two-pin comparison forces approximate exchange of whole branch profiles

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). The [two-band argument](two-pooled-bands.md) needed narrow bands in a reference row. This comparison needs neither a band hypothesis nor a density hypothesis on its labels.

Use the same three sites: $`A,Q_+,Q_-`$ each have $`m`$ points in $`\rho`$-balls around $`w,R_\theta w,R_{-\theta}w`$, with $`|w|=1`$, $`\pi/4\le\theta\le\pi/2`$, and small absolute $`\rho`$. Each row from $`A`$ to $`Q_+\cup Q_-`$ has $`2m`$ distinct squared labels. The pooled palette has $`2m+E`$ labels, squared range $`D`$, and $`\epsilon=E/(2m)`$.

For pins $`p,p'`$ at distance $`h>0`$, let $`B_\pm(p)`$ be their empirical *probability* measures of squared distances to the two branches. Write $`b_\pm`$ for the receiver centroids and
```math
 t_\pm=|p'-b_\pm|^2-|p-b_\pm|^2 .
```
Let $`\tau_t`$ denote translation by $`t`$ on the real line. There exist absolute constants $`C,c>0`$ such that if $`\epsilon D\le c h`$, then, with $`t=t_+`$,
```math
 |t|\asymp h,\quad |t_++t_-|\le2\epsilon D,\quad
 W_1\!\left(\tau_t B_+(p),B_-(p)\right)
 \le C\bigl(\epsilon D^2/h+\rho D\bigr).
```
Moreover $`B_+(p')`$ is $`O(\rho h)`$ in $`W_1`$ from $`\tau_t B_+(p)`$, and $`B_-(p')`$ is $`O(\rho h+\epsilon D)`$ from $`\tau_{-t}B_-(p)`$. Thus the two branches exchange distance distributions between the pins, up to these errors. In particular, if $`h\gtrsim D`$ and $`\epsilon+\rho\to0`$, the shifted profiles differ by $`o(D)`$ in $`W_1`$, even if $`D`$ is set by rare entries.

## 1. Euclidean row changes act nearly by translation

The mean translation on either branch is exactly $`t_\pm`$. For every receiver $`q\in Q_\pm`$,
```math
 |p'-q|^2-|p-q|^2-t_\pm=-2(p'-p)\cdot(q-b_\pm),
```
of absolute value at most $`4\rho h`$. Coupling each receiver with itself proves the $`W_1`$ approximation to translation by $`t_\pm`$.

The pooled rows have at least $`2m-E`$ exact labels in common, so their probability measures are within $`\epsilon D`$ in $`W_1`$, by coupling equal labels and moving the other mass by at most $`D`$. Their mean difference is $`(t_++t_-)/2`$, proving the bound on the sum. Also $`t_\pm=(p'-p)\cdot(p'+p-2b_\pm)`$. The two coefficient vectors approximate $`2(w-R_{\pm\theta}w)`$, whose determinant is bounded away from zero; thus $`\max(|t_+|,|t_-|)\ge c_0 h`$ and both are $`O(h)`$. If $`\epsilon D\le c_0h/4`$, both have absolute value at least $`c_0h/2`$. Independently $`|t_\pm|\le D`$, since each is the difference of two branch means in the palette range. In particular $`h=O(D)`$ here.

## 2. Invert a finite difference on the bounded distance range

For a signed measure $`M`$ of mass zero on the line set
```math
 \|M\|_*=\int_{\mathbb R} |M((-\infty,x])|\,dx .
```
For differences of probability measures this is $`W_1`$, and it is a translation-invariant norm with the triangle inequality. Put $`\alpha=B_+(p),\ \beta=B_-(p)`$. Replacing $`t_-`$ by $`-t`$ costs at most $`2\epsilon D`$ by the sum estimate. The pooled comparison and receiver coupling then give
```math
 \|(\tau_t-I)H\|_*\le C_1(\rho h+\epsilon D),
 \qquad H=\alpha-\tau_{-t}\beta .
```
Indeed $`(\tau_t-I)H=\tau_t\alpha+\tau_{-t}\beta-\alpha-\beta`$, with the right side exactly the translate-model difference of the rows after multiplying their probability measures by two.

The CDF $`F(x)=H((-\infty,x])`$ vanishes outside an interval of length at most $`D+|t|`$. Choose an integer $`K>(D+|t|)/|t|`$ with $`K\le D/|t|+2`$, rounding down before adding one. For $`x`$ in that support interval, $`F(x-Kt)=0`$, for either sign of $`t`$. Telescoping $`F(x)-F(x-Kt)`$, integrating only over the support interval, and bounding each integral by the full real-line integral gives
```math
 \|H\|_*\le K\|(\tau_t-I)H\|_* .
```
Since $`D/h`$ is bounded below and $`|t|\asymp h`$, this is the claimed exchange bound. Taking zero errors in the finite-difference step gives exact exchange rather than just equality of the first two moments.

## What is still needed

This works offset by offset, not only when spectra already have two bands. At a regular site with pin displacement comparable to the bin width, every macroscopic almost-saturated offset with $`D`$ of that order forces the two receiver profiles to agree after translation. To turn that into a contradiction one needs compatibility between different offsets, ideally a way to transfer the approximate exchange to exact lengths or cut the palette defect at a recursively smaller scale. Equal centered projected distributions for many offsets are not themselves a contradiction. This does not resolve #657.

The $`D/|t|`$ loss in this argument cannot be improved for general compactly supported signed differences. With $`H=\delta_0-\delta_L`$ and $`0<t<L`$, its CDF is the indicator of $`[0,L)`$, so $`\|H\|_*=L`$ but $`\|(\tau_t-I)H\|_*=2t`$. This is an operator example, not a counterexample point set.
