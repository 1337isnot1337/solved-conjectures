# Mixing operators of the form identity plus a bilateral weighted shift

**Earlier result.** [Zixuan He’s 3 December 2026 announcement](https://api.datacite.org/dois/10.5281/zenodo.24767525) covers Question 5.9 for $`1\lt p\lt\infty`$. [Zenodo removed the deposit](https://zenodo.org/records/24767526) on 18 December. The full text survives. [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P001793/v/1/paper.pdf#page=2) fixes $`p`$ before choosing the weights. The [project formalization](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mixing-shift-perturbations/FORMALIZATION.md) supplies one sequence for every space at once. This later argument also covers $`p=1`$ and $`c_0(\mathbb Z)`$.

Claude and Cinna Davis

Source: J. Li and Q. Liao, *Typical dynamical properties of operators on $`\ell_p`$*,
[arXiv:2609.10957v2](https://arxiv.org/pdf/2609.10957v2#page=30), Question 5.9.

For $`w\in c_0(\mathbb Z)`$ let $`B_we_k=w_ke_{k-1}`$ on $`X=\ell^p(\mathbb Z)`$. The norm of
$`B_w-B_v`$ is $`\|w-v\|_\infty`$, so the family $`\mathcal M=\{I+B_w:w\in c_0(\mathbb Z)\}`$ with the
operator norm is a copy of $`c_0(\mathbb Z)`$. The question asks whether the mixing operators are
dense in $`\mathcal M`$ for $`1\lt p<\infty`$. The source proves that they are meager.

**Theorem.** Yes. Let $`X`$ be $`\ell^p(\mathbb Z)`$, $`1\le p<\infty`$, or $`c_0(\mathbb Z)`$. For all
$`v\in c_0(\mathbb Z)`$ and $`0<\varepsilon<1`$ there is $`w\in c_0(\mathbb Z)`$ with
$`\|w-v\|_\infty<\varepsilon`$ such that $`I+B_w`$ is mixing on $`X`$.

The weights far to the left are chosen one after another, each very small compared with all
earlier choices. The point is that the time from which stage $`k`$ works does not depend on the weight
chosen at stage $`k`$. So consecutive stages cover all large times without gaps.

## One stage

Let $`k\ge1`$, let $`(w_j)_{j>-k}`$ be non-zero scalars and let $`0<|w_{-k}|\le1`$. On the span of
$`e_j`$, $`j\ge-k-1`$, let $`Te_{-k-1}=0`$ and $`Te_j=w_je_{j-1}`$ for $`j\ge-k`$. Put

```math
u_0=w_{-k}e_{-k-1},\qquad u_1=e_{-k},\qquad
u_m=\frac{e_{-k-1+m}}{w_{-k+1}w_{-k+2}\cdots w_{-k-1+m}}\quad(m\ge2).
```

Then $`Tu_0=0`$ and $`Tu_m=u_{m-1}`$ for $`m\ge1`$. Only $`u_0`$ involves $`w_{-k}`$, and
$`\|u_0\|\le1`$. Let $`V_k`$ be the span of $`e_j`$, $`|j|\le k`$. It is the span of
$`u_1,\dots,u_{2k+1}`$.

**Lemma.** For every $`\delta>0`$ there is $`N`$, depending only on $`k`$, $`\delta`$ and
$`(w_j)_{j>-k}`$, with the following property. For all $`n\ge N`$, all $`0<|w_{-k}|\le1`$ and all
$`x,y\in V_k`$ of norm at most $`k`$ there is $`z`$ in the span of $`u_0,\dots,u_{4k+3}`$ with
$`\|z-x\|\le\delta`$ and $`\|(I+T)^nz-y\|\le\delta`$.

*Proof.* Let $`\Phi`$ be the linear map from the span of all $`u_m`$ to polynomials in $`t`$ with
$`\Phi(u_m)=\binom tm`$. By Pascal's rule $`\Phi((I+T)z)(t)=\Phi(z)(t+1)`$, so
$`\Phi((I+T)^nz)(t)=\Phi(z)(t+n)`$. This is the model used in Lemma 5.7 of the source.

Let $`d=2k+1`$, $`F=\Phi(x)`$ and $`G=\Phi(y)`$. These have degree at most $`d`$. The coefficients of
$`x`$ and $`y`$ in $`u_1,\dots,u_d`$ are bounded in terms of $`k`$ and $`(w_j)_{j>-k}`$, so the same holds
for the coefficients of $`F`$ and $`G`$. Let

```math
P_n(t)=\Bigl(1-\frac tn\Bigr)^{d+1}F(t)+\Bigl(\frac tn\Bigr)^{d+1}G(t-n),
```

which has degree at most $`2d+1=4k+3`$. Then

```math
P_n(t+n)=\Bigl(-\frac tn\Bigr)^{d+1}F(t+n)+\Bigl(1+\frac tn\Bigr)^{d+1}G(t).
```

The coefficients of $`G(t-n)`$ and $`F(t+n)`$ are $`O(n^d)`$, so those of $`P_n(t)-F(t)`$ and
$`P_n(t+n)-G(t)`$ are $`O(1/n)`$. The constants depend only on $`k`$ and $`(w_j)_{j>-k}`$. Let
$`z=\Phi^{-1}(P_n)`$. The norms of $`u_0,\dots,u_{4k+3}`$ are bounded in terms of $`k`$ and
$`(w_j)_{j>-k}`$ alone, so $`\|z-x\|`$ and $`\|(I+T)^nz-y\|`$ are $`O(1/n)`$ with such constants.
$`\square`$

## Choice of the weights

Let $`v`$ and $`\varepsilon`$ be as in the theorem and let $`A=\|v\|_\infty+1`$. Choose $`m\ge1`$ with
$`|v_j|<\varepsilon/2`$ for all $`j\le-m`$. For $`j>-m`$ let $`w_j=v_j`$ if $`v_j\ne0`$, and
$`w_j=2^{-|j|-1}\varepsilon`$ otherwise.

Now choose $`N_m`$, $`w_{-m}`$, $`N_{m+1}`$, $`w_{-m-1}`$, and so on, in this order. When all $`w_j`$ with
$`j>-k`$ are known, let $`N_k`$ be the number from the Lemma for $`\delta=1/k`$, increased if necessary
so that $`N_k>N_{k-1}`$ when $`k>m`$. Then choose $`w_{-k}\ne0`$ with
$`|w_{-k}|\le2^{-k-1}\varepsilon`$ and, when $`k>m`$,

```math
|w_{-k}|\le\frac{1}{4k^3(1+A)^{N_k}}.
```

Then $`w\in c_0(\mathbb Z)`$, $`\|w-v\|_\infty<\varepsilon`$ and $`|w_j|\le A`$ for all $`j`$.

## Mixing

Let $`n\ge N_m`$ and take the $`k\ge m`$ with $`N_k\le n<N_{k+1}`$. Let $`x,y\in V_k`$ have norm at most
$`k`$, and let $`z`$ be the vector from the Lemma for $`\delta=1/k`$. It is a combination of $`e_j`$
with $`-k-1\le j\le3k+2`$, and $`\|z\|\le k+1`$.

Let $`P`$ be the projection onto the coordinates $`j\ge-k-1`$. On the range of $`P`$ we have
$`T=PB_w`$, and $`B_w`$ lowers indices, so $`P(I+B_w)^nz=(I+T)^nz`$. For the other coordinates,
$`B_w^ie_j=w_jw_{j-1}\cdots w_{j-i+1}e_{j-i}`$. If $`j\geq -k-1`$ and $`j-i\le-k-2`$, then the product contains the
factor $`w_{-k-1}`$. All other factors have modulus at most $`A`$, and $`A\ge1`$. Since $`z`$ has at most
$`4k+4`$ non-zero coordinates, each of modulus at most $`k+1`$,

```math
\|(I-P)(I+B_w)^nz\|\le(4k+4)(k+1)\,|w_{-k-1}|\sum_{i\ge1}\binom niA^{i-1}
\le4(k+1)^2(1+A)^{N_{k+1}}|w_{-k-1}|\le\frac1{k+1}.
```

So $`\|z-x\|\le1/k`$ and $`\|(I+B_w)^nz-y\|\le2/k`$.

Let $`U,V\subset X`$ be non-empty and open. Choose finitely supported $`x\in U`$ and $`y\in V`$. As
$`n\to\infty`$ we have $`k\to\infty`$, so for all large $`n`$ the vectors $`x,y`$ lie in $`V_k`$, have norm at
most $`k`$, and $`z\in U`$, $`(I+B_w)^nz\in V`$. Hence $`(I+B_w)^nU\cap V\ne\emptyset`$ for all large
$`n`$, and $`I+B_w`$ is mixing. $`\square`$

## Remarks

1. Mixing operators are mildly mixing and topologically ergodic. By Proposition 5.3 and Corollary 5.4
   of the source these two classes are meager in $`\mathcal M`$ for $`1\lt p<\infty`$. So they are also
   dense and meager.
2. The right half of the weights is arbitrary apart from being bounded and non-zero. Given it, the
   operator is mixing as soon as the left weights decrease fast enough. Some asymmetry is needed:
   Shkarin proved that $`I+B_w`$ is not hypercyclic on $`\ell^2(\mathbb Z)`$ if $`|w_n|=|w_{-n}|`$ for
   all $`n`$ ([arXiv:0810.1192v2](https://arxiv.org/abs/0810.1192v2), Corollary 13.23).
