# Every differentiable function agrees with a C² function on a perfect set

Claude and Cinna Davis · 27 December 2026 · [Issue #3545](https://github.com/1337isnot1337/solved-conjectures/issues/3545)

**Theorem.** Let $`I\subset\mathbb R`$ be an open interval and let $`g:I\to\mathbb R`$ be differentiable at every point. Then there are a function $`f\in C^2(\mathbb R)`$ and a non-empty perfect set $`Q\subset I`$ with $`f=g`$ on $`Q`$.

This proves the statement $`\mathrm{UZ}(D^1,D^2)`$, and even $`\mathrm{UZ}(D^1,C^2)`$. It answers Problem 6.5 of Ciesielski and Seoane-Sepúlveda, [*Differentiability versus continuity: Restriction and extension theorems and monstrous examples*](https://arxiv.org/abs/1806.10994). The answer is yes. By Theorem 4.5 of that survey this was the last open case of the generalized Ulam–Zahorski problem for the classes $`C^n`$, $`D^n`$ and $`C^\infty`$. Olevskiĭ ([Trans. Amer. Math. Soc. 342 (1994), 713–727](https://doi.org/10.1090/S0002-9947-1994-1179399-9)) proved it for $`g\in C^1`$. He also showed that it fails for some continuous $`g`$. The survey deduces from this that $`C^2`$ cannot be replaced by $`C^3`$, even for $`g\in C^1`$.

The idea is to look at concave envelopes. The ends of an affine piece of the envelope are two points where $`g`$ has the same tangent line. Near each such point there are further pairs of this kind, with slopes close to the old slope. This is the only place where differentiability of $`g`$ is used. Repeating the step gives a Cantor set.

## 1. Whitney’s condition

Let $`Q\subset\mathbb R`$ be compact and let $`g_0,g_1,g_2:Q\to\mathbb R`$ be continuous. By Whitney’s extension theorem there is $`f\in C^2(\mathbb R)`$ with $`f=g_0`$, $`f'=g_1`$, $`f''=g_2`$ on $`Q`$, provided that

```math
g_0(y)-g_0(x)-g_1(x)(y-x)-\tfrac12g_2(x)(y-x)^2=o(|y-x|^2),\qquad
g_1(y)-g_1(x)-g_2(x)(y-x)=o(|y-x|) \tag{1}
```

uniformly for $`x,y\in Q`$ as $`|x-y|\to0`$.

## 2. The case where g is convex or concave on some interval

Replacing $`g`$ by $`-g`$ we may assume that $`g`$ is convex on an open interval $`I_0\subset I`$. Then $`g'`$ is non-decreasing on $`I_0`$. As a derivative it has the intermediate value property, so it is continuous. By Lebesgue’s theorem $`g''(x)`$ exists for almost every $`x\in I_0`$, and at such points

```math
g(y)=g(x)+g'(x)(y-x)+\tfrac12g''(x)(y-x)^2+o(|y-x|^2),\qquad g'(y)=g'(x)+g''(x)(y-x)+o(|y-x|).
```

By the theorems of Lusin and Egorov there is a compact set $`E\subset I_0`$ of positive measure such that $`g''`$ is continuous on $`E`$ and both error terms are uniform in $`x\in E`$. So $`(g,g',g'')`$ satisfies (1) on $`E`$, and there is $`f\in C^2(\mathbb R)`$ with $`f=g`$ on $`E`$. An uncountable compact set contains a non-empty perfect set.

From now on $`g`$ is neither convex nor concave on any open subinterval of $`I`$.

## 3. Pairs of points with a common tangent

Call $`y\in I`$ a *contact point* if there are $`\delta>0`$ and an affine function $`\ell`$ with $`\ell(y)=g(y)`$ and $`g\le\ell`$ on $`(y-\delta,y+\delta)\subset I`$. Then $`g-\ell`$ has a local maximum at $`y`$, so $`\ell'=g'(y)`$.

Contact points exist. Since $`g`$ is not convex, there are $`a\lt c\lt b`$ in $`I`$ such that $`g(c)`$ lies above the chord from $`(a,g(a))`$ to $`(b,g(b))`$. The difference of $`g`$ and the chord has its maximum over $`[a,b]`$ at an interior point, and this is a contact point.

**Lemma.** Let $`y`$ be a contact point and $`\eta>0`$. There are contact points $`y_0\lt y_1`$ in $`(y-\eta,y+\eta)`$ with

```math
g'(y_0)=g'(y_1)=m,\qquad g(y_1)-g(y_0)=m\,(y_1-y_0),\qquad |m-g'(y)|<\eta .
```

*Proof.* Let $`\delta`$ and $`\ell`$ be as in the definition, with $`\delta<\eta`$. Subtracting $`\ell`$ from $`g`$ we may assume $`\ell=0`$. Then $`g(y)=0`$, $`g'(y)=0`$ and $`g\le0`$ on $`(y-\delta,y+\delta)`$.

If $`g(z)=0`$ for some $`z\in(y,y+\delta)`$, then $`z`$ is a contact point with $`g'(z)=0`$, and we take $`y_0=y`$, $`y_1=z`$, $`m=0`$.

Otherwise $`g<0`$ on $`(y,y+\delta)`$. Let $`0\lt r<\delta`$, $`J=[y,y+r]`$, and let $`H`$ be the least concave majorant of $`g`$ on $`J`$. We use the following standard facts. The function $`H`$ is continuous and concave, it equals $`g`$ at both ends of $`J`$, the set $`\{H>g\}`$ is open, and on each component $`(a,b)`$ of it $`H`$ is affine with $`H(a)=g(a)`$, $`H(b)=g(b)`$.

Since $`g\le H\le0`$ on $`J`$ and $`g(y)=g'(y)=0`$, the right derivative of $`H`$ at $`y`$ is $`0`$. For concave $`H`$ the one-sided derivatives at $`x`$ increase to this value as $`x\downarrow y`$. So there is $`x_0\in(y,y+r)`$ such that all slopes of $`H`$ on $`(y,x_0)`$ lie in $`(-\eta,0]`$.

No component $`(a,b)`$ of $`\{H>g\}`$ has $`a=y`$. In that case $`H`$ would be affine on $`[y,b]`$ with slope $`0`$, so $`g(b)=H(b)=0`$ with $`b\in(y,y+\delta)`$, which was excluded. At most one component has $`b=y+r`$, and its left end is larger than $`y`$. Making $`x_0`$ smaller, we may assume that this component does not meet $`(y,x_0)`$.

The function $`g`$ is not concave on $`(y,x_0)`$, so $`H\ne g`$ somewhere on $`(y,x_0)`$. Let $`(a,b)`$ be a component of $`\{H>g\}`$ that meets $`(y,x_0)`$. Then $`y\lt a\lt x_0`$ and $`b\lt y+r`$. Let $`m`$ be the slope of $`H`$ on $`[a,b]`$. It is attained on a part of $`(y,x_0)`$, so $`-\eta\lt m\le0`$. The line that extends the affine piece of $`H`$ over $`[a,b]`$ lies above the concave function $`H`$, hence above $`g`$, on $`J`$, and it meets the graph of $`g`$ at $`a`$ and $`b`$. Both points are interior points of $`J`$. So $`y_0=a`$ and $`y_1=b`$ are contact points with $`g'(a)=g'(b)=m`$ and $`g(b)-g(a)=m(b-a)`$. ∎

## 4. The Cantor set

For every finite word $`\sigma`$ in the letters $`0,1`$ we choose a contact point $`y_\sigma`$ and a compact interval $`I_\sigma\subset I`$ with $`y_\sigma`$ in its interior. Write $`|\sigma|`$ for the length of the word and $`m_\sigma=g'(y_\sigma)`$. Start with any contact point $`y_\emptyset`$ and any $`I_\emptyset`$.

Suppose $`y_\sigma`$ and $`I_\sigma`$ have been chosen and $`|\sigma|=n`$. By the Lemma there are contact points $`y_{\sigma0}\lt y_{\sigma1}`$ in the interior of $`I_\sigma`$ with a common slope $`m=m_{\sigma0}=m_{\sigma1}`$ such that, with $`d_\sigma=y_{\sigma1}-y_{\sigma0}`$,

```math
g(y_{\sigma1})-g(y_{\sigma0})=m\,d_\sigma,\qquad
|m-m_\sigma|\le2^{-n}\min\{2^{-|\rho|}d_\rho:\ \rho\text{ a proper initial segment of }\sigma\}. \tag{2}
```

For the empty word the second condition is dropped. Then choose compact intervals $`I_{\sigma0},I_{\sigma1}`$ in the interior of $`I_\sigma`$, around $`y_{\sigma0}`$ and $`y_{\sigma1}`$, so short that for $`i=0,1`$

```math
|I_{\sigma i}|\le\frac{2^{-n-2}\,d_\sigma\min(1,d_\sigma)}{1+|m|},\qquad
|g(x)-g(y_{\sigma i})|\le2^{-n}d_\sigma^2\quad(x\in I_{\sigma i}). \tag{3}
```

In particular $`|I_{\sigma i}|\le d_\sigma/4`$, so $`I_{\sigma0}`$ and $`I_{\sigma1}`$ are disjoint. Also $`|I_\sigma|\to0`$ as $`|\sigma|\to\infty`$. The intersections $`\bigcap_nI_{\alpha|n}`$ over all infinite words $`\alpha`$ form a Cantor set $`Q\subset I`$. We write $`x_\alpha`$ for the point of $`\bigcap_nI_{\alpha|n}`$.

If the word $`\tau`$ extends $`\sigma i`$ and $`|\sigma|=n`$, then summing (2) along the initial segments of $`\tau`$ from length $`n+1`$ on gives

```math
|m_\tau-m_{\sigma i}|\le\sum_{k\ge n+1}2^{-k}\,2^{-n}d_\sigma\le2^{-n}d_\sigma . \tag{4}
```

Since $`d_\sigma\le|I_\sigma|`$, the limit $`c(x_\alpha)=\lim_nm_{\alpha|n}`$ exists. It satisfies $`|c(x)-m_{\sigma i}|\le2^{-n}d_\sigma`$ for $`x\in Q\cap I_{\sigma i}`$.

**Whitney’s condition holds on $`Q`$ for the triple $`(g,c,0)`$.** Let $`x\ne x'`$ be points of $`Q`$ and let $`\sigma`$ be the longest word with $`x,x'\in I_\sigma`$. Put $`n=|\sigma|`$, $`d=d_\sigma`$ and $`m=m_{\sigma0}=m_{\sigma1}`$. By symmetry let $`x\in I_{\sigma0}`$ and $`x'\in I_{\sigma1}`$. We estimate for both orders of the two points. By (3),

```math
\tfrac12d\le x'-x\le\tfrac32d,\qquad |m|\,|(x'-x)-d|\le2^{-n-1}d^2,\qquad
|g(x')-g(x)-m\,d|\le2\cdot2^{-n}d^2 .
```

Let $`w`$ be $`x`$ or $`x'`$. Then $`|c(w)-m|\,|x'-x|\le\frac32\,2^{-n}d^2`$. Adding up,

```math
|g(x')-g(x)-c(w)(x'-x)|\le4\cdot2^{-n}d^2\le16\cdot2^{-n}|x'-x|^2,\qquad
|c(x')-c(x)|\le2\cdot2^{-n}d\le4\cdot2^{-n}|x'-x| .
```

For each $`N`$ the finitely many numbers $`d_\sigma`$ with $`|\sigma|\lt N`$ have a positive minimum. So $`|x'-x|\to0`$ forces $`n\to\infty`$, uniformly on $`Q`$. This is (1) with $`g_0=g`$, $`g_1=c`$, $`g_2=0`$, and it also shows that $`c`$ is continuous. By Whitney’s theorem there is $`f\in C^2(\mathbb R)`$ with $`f=g`$ on $`Q`$. ∎

## 5. Remarks

* In the main case the function $`f`$ satisfies $`f''=0`$ on $`Q`$. Applying the construction to $`g(x)-\frac L2x^2`$ one can prescribe any constant value $`L`$ for $`f''`$ on $`Q`$, as long as $`g(x)-\frac L2x^2`$ is not convex or concave on any interval.
* Outside Section 2, differentiability of $`g`$ is used only at contact points. It guarantees that the tangent slope at a contact point is the limit of the slopes of the envelope next to it. For a function that is only continuous the envelope can have a corner there, and Olevskiĭ’s example shows that the theorem fails.
* The set $`Q`$ is found somewhere in $`I`$. The proof does not produce it inside a prescribed perfect set.
