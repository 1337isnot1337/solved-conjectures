# A short fourth-power tail bound from repeated differences

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1364>

Let $G$ be cyclic of order $`N\ge2`$, and let $`f\ge0`$ have mean one. Write $`R(a)=\mathbb E_x f(x)f(x+a)`$. Suppose for some $`K\ge1`$ that
```math
 \|f\|_\infty\le D=KN^{1/8},\qquad R(a)\le K^2
```
outside at most $J$ exceptional values of $a$, where the exception clause applies only to $R$. Then for $`0<t<1`$,
```math
 \sum_{|\widehat f(\xi)|\le t}|\widehat f(\xi)|^4
 \ll_J K^{5/2}t^{4/5}. \tag{1}
```
Thus $`\|\widehat f\|_{\ell^p}^p\ll_{J,p}K^{5/2}`$ for each $`p>16/5`$. Fourier transforms use the uniform probability measure and Fourier sums use counting measure.

**Proof.** Write $`A_\xi=\mathbb E_x f(x)\overline{\chi_\xi(x)}`$, $`\sigma_\xi=|A_\xi|^2`$. Consider one band $`S=\{\xi:s/2<|A_\xi|\le s\}`$. Put
```math
 U=\sum_{\xi\in S}\sigma_\xi\chi_\xi,\qquad
 V=\sum_{\xi\in S}|A_\xi| A_\xi\chi_\xi,\qquad
 v=\sum_{\xi\in S}\sigma_\xi^2.
```
Then $`U(0)\le4v/s^2`$. For every positive integer $h$, expansion of the even moment gives $`\|V\|_{2h}\le\|U\|_{2h}`$ by the triangle inequality. The Fourier coefficients of $U$ are nonnegative and dominated by those of $R$, hence
```math
 \|U\|_{2h}^{2h}\le\mathbb E R U^{2h-1}
 \le K^2\|U\|_{2h}^{2h-1}+JD U(0)^{2h-1}/N .
```
Both functions $U,V$ are real by symmetry. By Hölder and $`\mathbb E f=1`$,
```math
 v/s\le\sum_{\xi\in S}|A_\xi|^3
   =\mathbb E f V \le D^{1/(2h)}\|U\|_{2h}.
```
If $`\|U\|_{2h}\le2K^2`$, we get $`v\le2K^2 sD^{1/(2h)}`$. Otherwise substitute the exceptional term into this inequality and raise to the power $`2h`$ to obtain
```math
 (v/s)^{2h}\le (2JD^2/N)(4v/s^2)^{2h-1},
 \qquad
 v\le (8JD^2/N)(4/s)^{2h-2}. \tag{2}
```

For $`s\ge N^{-1/9}`$ take $`h=\lceil 5\log N/(16\log(4/s))\rceil`$. Then
```math
 D^{1/(2h)}\le K^{1/2}(4/s)^{1/5},\qquad
 (4/s)^{2h-2}\le N^{5/8}.
```
Both alternatives give $`v\ll_J K^{5/2}s^{4/5}`$ since $`N^{-1/8}\le s^{4/5}`$. For $`s<N^{-1/9}`$, Parseval gives
$`v\le s^2\mathbb E f^2\le K s^{7/8}`$.
Summing the bands $`s=t/2^j`$, $`j\ge0`$, proves (1). The same band estimate with $`s=1`$ and dyadic summation gives the stated $p$-bound.

This argument can replace the small-coefficient and intermediate-coefficient estimates in the [logarithmic saving](https://github.com/1337isnot1337/solved-conjectures/blob/85873c187812bb83377f68b93448b5fc2020bf24/research/erdos-866-pairwise-sums/spectral.md). Its essential change is to pair $f$ against $V$ with the phases of the Fourier coefficients retained. Smoothing on a large Bohr set still puts a logarithmic restriction on the cutoff in that application.
