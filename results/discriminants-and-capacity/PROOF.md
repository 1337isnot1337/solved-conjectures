# Pommerenke's two questions on the discriminants of compact plane sets

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`E\subset\mathbb C`$ be compact and let $`\kappa=\mathop{\mathrm{cap}}E`$ be its logarithmic capacity, which is also its transfinite diameter. For $`n\ge2`$ let

```math
\Delta_n(E)=\max_{w_1,\dots,w_n\in E}\ \prod_{\mu\ne\nu}|w_\mu-w_\nu| .
```

The product has $`n(n-1)`$ factors, so in the notation of [Problem 7.1 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=161) we have $`\Delta_n(E)=d_n(E)^{n(n-1)}`$. In 1964 [Pommerenke](https://doi.org/10.1007/BF01112141) proved that for connected $`E`$

```math
n^n\kappa^{n(n-1)}\le\Delta_n(E)\lt(4e^{-1}\log n+4)^n\,n^n\kappa^{n(n-1)} .
```

He asked whether the lower bound holds for all compact sets. Problem 7.1 repeats this question and asks whether the factor $`4e^{-1}\log n+4`$ can be replaced by an absolute constant.

**Theorem 1.** For every compact set $`E\subset\mathbb C`$ and every $`n\ge2`$ we have $`\Delta_n(E)\ge n^n\kappa^{n(n-1)}`$.

**Theorem 2.** For every connected compact set $`E\subset\mathbb C`$ and every $`n\ge2`$ we have $`\Delta_n(E)\le16^n\,n^n\kappa^{n(n-1)}`$.

So both answers are yes. In terms of $`d_n`$ and for $`\kappa=1`$ the theorems say $`d_n(E)^{n-1}\ge n`$ for all compact $`E`$, and $`d_n(E)^{n-1}\le16n`$ for connected $`E`$. Theorem 1 is sharp for discs. In Theorem 2 the constant $`16`$ is not best possible. It cannot be replaced by a number smaller than $`4`$, because Pommerenke gave connected sets with $`\kappa=1`$ and $`\Delta_n(E)\ge4^{n-1}n^n`$.

**The maximum $`n`$-th diameter.** Let $`D_n`$ be the maximum of $`d_n(E)`$ over the connected compact sets with $`\kappa=1`$. By Theorem 2 and Pommerenke's examples

```math
4^{1/n}\,n^{1/(n-1)}\ \le\ D_n\ \le\ (16n)^{1/(n-1)} .
```

The left inequality is an equality for $`n=2,3`$, and it is strict for every even $`n\ge4`$ by [Volk (1974)](https://doi.org/10.1090/S0002-9904-1974-13445-2). Kuz'mina found $`D_4`$ ([1982](https://doi.org/10.1007/BF01084850)). Later work, for example by [Leung and Schober (1987)](https://doi.org/10.1007/BF02790331) and [Kuznetsov (1988)](https://doi.org/10.1007/BF01374988), describes the extremal sets by quadratic differentials.

**A misprint.** The printed text of Problem 7.1 has the exponents $`2/(n-1)`$ and $`(n-1)/2`$ in place of $`1/(n-1)`$ and $`n-1`$. The formulas in Pommerenke's paper are the ones above, and we answer the questions in this form. Taken literally, the first printed inequality $`d_n(E)\ge n^{2/(n-1)}`$ is false already for the closed unit disc, where $`d_n=n^{1/(n-1)}`$. The second printed inequality $`d_n(E)^{(n-1)/2}\le Kn`$ is weaker than Theorem 2 and follows from it, and also from Pommerenke's bound.

## 1. A lower bound for polynomials in several variables

Let $`\mathbb T`$ be the unit circle. Theorem 1 is a special case of the following statement.

**Theorem 3.** Let $`Q`$ be a complex polynomial in $`n`$ variables of degree at most $`k`$, and let $`Q_k`$ be its homogeneous part of degree $`k`$. For every compact set $`E\subset\mathbb C`$ with capacity $`\kappa>0`$ we have

```math
\max_{E^n}|Q|\ \ge\ \kappa^k\max_{\mathbb T^n}|Q_k| .
```

*Proof.* Fix $`c=(c_1,\dots,c_n)\in\mathbb T^n`$ with $`Q_k(c)\ne0`$.

*Step 1. Lemniscates.* Let $`p`$ be a monic polynomial of degree $`m\ge1`$, let $`R>0`$ and $`\Lambda=\{z:|p(z)|\le R^m\}`$. We show that

```math
\max_{\Lambda^n}|Q|\ge R^k|Q_k(c)| . \tag{1}
```

For $`|\zeta|\ge R`$ let $`M(\zeta)`$ be the maximum of $`|Q(z_1,\dots,z_n)|`$ over the finitely many points $`(z_1,\dots,z_n)`$ with

```math
p(z_j)=(c_j\zeta)^m\qquad(1\le j\le n) .
```

The roots of a polynomial depend continuously on its coefficients, so $`M`$ is continuous. If $`|\zeta|=R`$, all these points belong to $`\Lambda^n`$. Hence

```math
M(\zeta)\le\max_{\Lambda^n}|Q|\qquad(|\zeta|=R) . \tag{2}
```

Let $`Z`$ be the finite set of all $`\zeta`$ for which one of the numbers $`(c_j\zeta)^m`$ is a critical value of $`p`$. Near every point outside $`Z`$ the roots are given by $`m`$ analytic functions for each $`j`$. So there $`\log M`$ is the maximum of finitely many functions $`\log|g|`$ with analytic $`g`$, and it is subharmonic. Since $`M`$ is continuous and $`Z`$ is finite, $`\log M`$ is subharmonic in $`|\zeta|>R`$. The same is true for

```math
u(\zeta)=\log M(\zeta)-k\log|\zeta| .
```

As $`\zeta\to\infty`$, the solutions of $`p(z_j)=(c_j\zeta)^m`$ are $`z_j=\eta_jc_j\zeta+O(1)`$, where $`\eta_j`$ runs through all $`m`$-th roots of unity. So

```math
u(\zeta)\ \to\ \max_{\eta}\log|Q_k(\eta_1c_1,\dots,\eta_nc_n)|\ \ge\ \log|Q_k(c)| .
```

The limit is finite, so $`u`$ is subharmonic in $`\{|\zeta|>R\}\cup\{\infty\}`$ with this value at $`\infty`$. By the maximum principle and (2), $`\log|Q_k(c)|\le\log\max_{\Lambda^n}|Q|-k\log R`$. This is (1).

*Step 2. Compact sets.* Let $`\widehat E`$ be the union of $`E`$ and the bounded components of $`\mathbb C\setminus E`$. By the maximum principle in each variable, $`\max_{\widehat E^n}|Q|=\max_{E^n}|Q|`$. By Hilbert's lemniscate theorem every neighbourhood of $`\widehat E`$ contains a set $`\Lambda\supset\widehat E`$ as in Step 1. The capacity of $`\Lambda`$ is $`R`$, so $`R\ge\kappa`$. By (1), $`\max_{\Lambda^n}|Q|\ge\kappa^k|Q_k(c)|`$. Let these sets $`\Lambda`$ shrink to $`\widehat E`$. Since $`Q`$ is continuous, $`\max_{\widehat E^n}|Q|\ge\kappa^k|Q_k(c)|`$. ∎

**Proof of Theorem 1.** For $`\kappa=0`$ there is nothing to prove. For $`\kappa>0`$ apply Theorem 3 to $`Q(z)=\prod_{\mu<\nu}(z_\mu-z_\nu)`$, which is homogeneous of degree $`k=n(n-1)/2`$. Let $`c_j=e^{2\pi ij/n}`$. For each $`\mu`$ we have $`\prod_{\nu\ne\mu}|c_\mu-c_\nu|=n`$, the modulus of the derivative of $`z^n-1`$ at $`c_\mu`$. So $`|Q(c)|^2=n^n`$, and $`\Delta_n(E)=\max_{E^n}|Q|^2\ge\kappa^{n(n-1)}n^n`$. ∎

**Remark.** For connected $`E`$, Pommerenke's proof of Theorem 1 uses the conformal map $`f`$ of $`\{|\zeta|>1\}`$ onto the outside of $`E`$ and the maximum principle for $`\prod_{\mu\neq\nu}(f(c_\mu\zeta)-f(c_\nu\zeta))/\zeta`$. Step 1 replaces $`f`$ by the many-valued function $`p^{-1}(\zeta^m)`$ and takes the largest of all branches. Theorem 3 can also be derived from Siciak's formula $`V_{E^n}(z)=\max_jg_E(z_j)`$ for the extremal function of a product set, where $`g_E`$ is Green's function of the outside of $`E`$ with pole at $`\infty`$. Put $`z=\zeta c`$ in the Bernstein–Walsh inequality $`|Q(z)|\le\max_{E^n}|Q|\,e^{kV_{E^n}(z)}`$ and let $`\zeta\to\infty`$.

## 2. Preparations for Theorem 2

Let $`E`$ be connected. If $`E`$ is a point, both sides are $`0`$. Otherwise $`\kappa>0`$, and since $`\Delta_n(tE)=t^{n(n-1)}\Delta_n(E)`$ we may assume that $`\kappa=1`$. Let $`f(\zeta)=\zeta+a_0+a_1\zeta^{-1}+\cdots`$ map $`\{|\zeta|>1\}`$ conformally onto the unbounded component of $`\mathbb C\setminus E`$. The Faber polynomials $`F_0=1,F_1,F_2,\dots`$ are monic, $`F_k`$ has degree $`k`$, and

```math
F_k(f(\zeta))=\zeta^k+k\sum_{l\ge1}a_{kl}\zeta^{-l}\qquad(|\zeta|>1,\ k\ge1)
```

with the Grunsky coefficients $`a_{kl}`$. Put $`\gamma_{kl}=\sqrt{kl}\,a_{kl}`$. Grunsky's inequality says that $`\Gamma=(\gamma_{kl})_{k,l\ge1}`$ is a contraction of $`\ell^2`$:

```math
\sum_{k\ge1}\Bigl|\sum_{l\ge1}\gamma_{kl}x_l\Bigr|^2\le\sum_{l\ge1}|x_l|^2 .
```

We also use two facts on determinants. Let $`B`$ be a matrix with $`n`$ rows in $`\ell^2`$ and $`C`$ a matrix with $`n`$ columns in $`\ell^2`$, both indexed by the same countable set $`N`$ on the other side.

* **Cauchy–Binet.** $`\det(BC)=\sum_S\det B_S\det C_S`$, where $`S`$ runs through the $`n`$-element subsets of $`N`$ and $`B_S`$, $`C_S`$ are the corresponding square parts. With the Cauchy–Schwarz inequality this gives

```math
|\det(BC)|^2\le\det(BB^*)\,\det(C^*C) . \tag{3}
```

* **Hadamard.** $`|\det C_S|^2`$ is at most the product of the squared norms of the rows of $`C_S`$. If the row with index $`\alpha\in N`$ has squared norm $`nw_\alpha`$ and $`\sum_\alpha w_\alpha\lt\infty`$, then

```math
\det(C^*C)=\sum_S|\det C_S|^2\le n^n\sum_S\prod_{\alpha\in S}w_\alpha\le n^n\prod_{\alpha\in N}(1+w_\alpha) . \tag{4}
```

## 3. Proof of Theorem 2

Let $`r=e^{1/(2n)}`$ and let $`z_1,\dots,z_n\in E`$. The polynomial $`Q(z)=\prod_{\mu<\nu}(z_\mu-z_\nu)`$ is analytic in each variable, and $`E`$ lies inside the Jordan curve $`f(\{|\zeta|=r\})`$. By the maximum principle, applied to one variable after the other, there are $`\zeta_1,\dots,\zeta_n`$ with $`|\zeta_j|=r`$ and

```math
|Q(z_1,\dots,z_n)|\le|Q(f(\zeta_1),\dots,f(\zeta_n))| .
```

Since the $`F_k`$ are monic, the right side is $`|\det A|`$ with the matrix $`A=(F_k(f(\zeta_j)))`$, where $`0\le k\le n-1`$ is the row index and $`1\le j\le n`$ the column index.

**Factorisation.** Let $`N=\{0,1,\dots,n-1\}\cup\{-1,-2,\dots\}`$. Let $`X`$ be the matrix with rows indexed by $`N`$, columns indexed by $`j`$, and entries

```math
X_{kj}=\zeta_j^k\quad(0\le k\le n-1),\qquad X_{-l,j}=\frac{\zeta_j^{-l}}{\sqrt l}\quad(l\ge1).
```

Its columns are in $`\ell^2`$ because $`r>1`$. Let $`T`$ be the matrix with row indices $`0\le k\le n-1`$ and column indices in $`N`$ that has the identity matrix in the columns $`0,\dots,n-1`$, and $`T_{k,-l}=\sqrt k\,\gamma_{kl}`$ for $`l\ge1`$, which is $`0`$ for $`k=0`$. The formula for $`F_k(f(\zeta))`$ says that $`A=TX`$.

Let $`b=\frac13`$, and let $`P`$ be the diagonal matrix on $`N`$ with $`P_k=1`$ for $`0\le k\le n-1`$ and $`P_{-l}=\sqrt{bn}`$ for $`l\ge1`$. Then $`A=(TP^{-1})(PX)`$, and (3) gives

```math
|\det A|^2\le\det(TP^{-2}T^*)\,\det(X^*P^2X) . \tag{5}
```

**First factor.** Let $`\Gamma'`$ consist of the rows $`1,\dots,n-1`$ of $`\Gamma`$ and a row of zeros with index $`0`$, and let $`D`$ be the diagonal matrix with entries $`\sqrt k`$, $`0\le k\le n-1`$. Then

```math
TP^{-2}T^*=I+\frac1{bn}D\,\Gamma'\Gamma'^*D\ \le\ I+\frac1{bn}D^2
```

in the sense of Hermitian matrices, because $`\Gamma'\Gamma'^*\le I`$. So

```math
\det(TP^{-2}T^*)\le\prod_{k=0}^{n-1}\Bigl(1+\frac k{bn}\Bigr)\le e^{nI_1},\qquad I_1=\int_0^1\log\Bigl(1+\frac xb\Bigr)dx .
```

**Second factor.** The rows of $`PX`$ have the squared norms $`nr^{2k}=ne^{k/n}`$ for $`0\le k\le n-1`$, and $`bn\cdot nr^{-2l}/l=n\cdot\frac{bn}le^{-l/n}`$ for $`l\ge1`$. By (4)

```math
\det(X^*P^2X)\le n^n\prod_{k=0}^{n-1}\bigl(1+e^{k/n}\bigr)\prod_{l\ge1}\Bigl(1+\frac{bn}l e^{-l/n}\Bigr)\le n^ne^{n(I_2+I_3)},
```

```math
I_2=\int_0^1\log(1+e^x)\,dx,\qquad I_3=\int_0^\infty\log\Bigl(1+\frac bxe^{-x}\Bigr)dx .
```

In all three cases the sum of the logarithms is at most $`n`$ times the integral, because the integrands of $`I_1`$ and $`I_2`$ increase and are taken at the left ends of intervals of length $`1/n`$, and the integrand of $`I_3`$ decreases and is taken at the right ends.

**The constant.** With $`b=\frac13`$ we have

```math
I_1=(1+b)\log\Bigl(1+\frac1b\Bigr)-1=\tfrac43\log4-1<0.8485 .
```

The function $`\log(1+e^x)`$ is convex, so

```math
I_2\le\tfrac12\bigl(\log2+\log(1+e)\bigr)<1.0033 .
```

Splitting the third integral at $`1`$,

```math
I_3\le\int_0^1\log\Bigl(1+\frac bx\Bigr)dx+\int_1^\infty be^{-x}\,dx=(1+b)\log(1+b)-b\log b+\frac be<0.8725 .
```

So $`I_1+I_2+I_3<2.7243<2.7725<\log16`$. By (5), $`|Q(z_1,\dots,z_n)|^2\le|\det A|^2\le16^nn^n`$ for all $`z_1,\dots,z_n\in E`$. This proves Theorem 2. ∎

## 4. A consequence

For a compact set $`E`$ and $`n\ge2`$ Pommerenke considered the approximants

```math
\kappa_n(E)=\Bigl(\frac1n\Delta_n(E)^{1/n}\Bigr)^{1/(n-1)} .
```

Theorem 1 gives $`\mathop{\mathrm{cap}}E\le\kappa_n(E)`$ for every compact set. Theorem 2 gives $`16^{-1/(n-1)}\kappa_n(E)\le\mathop{\mathrm{cap}}E`$ for every connected one. So $`\mathop{\mathrm{cap}}E=\kappa_n(E)+O(1/n)`$ as $`n\to\infty`$ for every fixed connected $`E`$. [Pommerenke (1965)](https://doi.org/10.1007/BF01112271) had the error term $`O(n^{-1}\log\log n)`$ for all connected sets and better ones for smooth curves.
