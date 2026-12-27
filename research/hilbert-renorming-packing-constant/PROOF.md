# A norm on Hilbert space with packing and covering constant above √2: proof

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## 1. Statements

All spaces are real, and $`|\cdot|`$ denotes the norm of every space that occurs. A subset $`D`$ of a normed space $`X`$ is *2-separated* if $`|d-d'|\ge2`$ for distinct $`d,d'\in D`$. It is *$`r`$-dense* if every $`x\in X`$ satisfies $`|x-d|\le r`$ for some $`d\in D`$. Then

```math
\gamma(X)=\inf\{r\gt0:\ X\text{ has a 2-separated }r\text{-dense subset}\}.
```

For normed spaces $`Y`$ and $`H`$ let $`Y\oplus_\infty H`$ be the space of pairs $`(y,z)`$ with the norm $`\max(|y|,|z|)`$.

**Theorem 1.** Let $`Y`$ be a finite-dimensional normed space and $`H`$ an infinite-dimensional Hilbert space. If $`\gamma(Y)\gt\sqrt2`$, then $`\gamma(Y\oplus_\infty H)\gt\sqrt2`$.

If $`\gamma(Y)\le\sqrt2`$, then $`\gamma(Y\oplus_\infty H)=\sqrt2`$. So Theorem 1 gives the exact condition. The upper bound in this second case follows from products of packings and from $`\gamma(H)=\sqrt2`$, and the lower bound is proved at the end of Section 3.

**Corollary 2.** Let $`\kappa`$ be an infinite cardinal and let $`n`$ be large, for example $`n=400`$. Fix $`n`$ of the coordinates of $`\ell_2(\kappa)`$. For $`x\in\ell_2(\kappa)`$ let $`x'`$ consist of these coordinates and $`x''`$ of all others. Then the equivalent norm $`\max(|x'|_2,|x''|_2)`$ on $`\ell_2(\kappa)`$ has $`\gamma\gt\sqrt2`$.

Corollary 2 with $`\kappa=\aleph_0`$ answers [Problem 7.4](https://arxiv.org/pdf/2602.12934v2.pdf#page=38) of De Bernardi, Russo, Sezgek and Somaglia in the positive.

**Idea.** Suppose that $`D\subset Y\oplus_\infty H`$ is 2-separated and $`r`$-dense with $`r`$ very close to $`\sqrt2`$. We construct a point $`z\in H`$ such that the elements $`(a,b)`$ of $`D`$ with $`|b-z|\lt\sqrt2`$, up to a small error, have second components at mutual distance less than 2. Then their first components are 2-separated in $`Y`$. As $`\gamma(Y)\gt\sqrt2`$, they cannot come within $`r`$ of all points of a large ball of $`Y`$. So some $`(x,z)`$ has to be covered by further elements of $`D`$, whose second components have distance almost exactly $`\sqrt2`$ from $`z`$ in infinitely many almost orthogonal directions. Moving $`z`$ slightly towards one of them adds a new element to the list. After boundedly many steps the list is too long to be 2-separated in a bounded part of $`Y`$.

## 2. The corollary follows from the theorem

*Proof of Corollary 2.* The space in question is $`\ell_2^n\oplus_\infty H`$ with $`H`$ an infinite-dimensional Hilbert space. By Theorem 1 it is enough that $`\gamma(\ell_2^n)\gt\sqrt2`$ for large $`n`$. This is noted in the introduction of the source paper. Here is the argument. Let $`D\subset\mathbb R^n`$ be 2-separated and $`r`$-dense. For $`s\gt0`$ the balls of radius $`r`$ with centres in $`D_s=D\cap B(0,s+r)`$ cover $`B(0,s)`$, so $`\#D_s\ge(s/r)^n`$. The unit balls with centres in $`D_s`$ do not overlap and lie in $`B(0,s+r+1)`$. They fill at least the fraction $`r^{-n}(s/(s+r+1))^n`$ of this ball, which tends to $`r^{-n}`$. So $`r^{-n}\le\delta_n`$, where $`\delta_n`$ is the largest upper density of a packing of unit balls in $`\mathbb R^n`$, and $`\gamma(\ell_2^n)\ge\delta_n^{-1/n}`$.

Kabatiansky and Levenshtein proved $`\delta_n\le2^{-(0.5990\ldots+o(1))n}`$. Hence $`\liminf_n\gamma(\ell_2^n)\ge2^{0.599}\gt1.51`$.

For $`n=400`$ we use the explicit bound of Levenshtein (see [Cohn and Elkies, Proposition 6.1](https://arxiv.org/pdf/math/0110009#page=14))

```math
\delta_n\le\frac{j^n}{(n/2)!^2\,4^n},\qquad j=j_{n/2}\text{ the smallest positive zero of the Bessel function }J_{n/2}.
```

Let $`q=423/2`$. Then $`J_{200}(q)\lt0`$. Since $`J_{200}\gt0`$ on $`(0,j_{200})`$, this gives $`j_{200}\lt q`$. Also $`q^{400}\cdot2^{200}\lt(200!)^2\cdot4^{400}`$. So $`\delta_{400}\lt2^{-200}`$ and $`\gamma(\ell_2^{400})\gt\sqrt2`$. The script [check.py](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/hilbert-renorming-packing-constant/check.py) verifies the two inequalities in exact rational arithmetic. ∎

## 3. Three lemmas

Let $`Y`$ be finite-dimensional with $`\gamma(Y)\gt\sqrt2`$. Fix $`R_0`$ with $`\sqrt2\lt R_0\lt\gamma(Y)`$. The closed ball of $`Y`$ with centre $`0`$ and radius $`s`$ is denoted $`B_Y(s)`$.

**Lemma 3.** There is $`\rho\gt0`$ such that for every 2-separated $`P\subset Y`$ some point of $`B_Y(\rho)`$ has distance greater than $`R_0`$ from all points of $`P`$.

*Proof.* Otherwise for each $`i\in\mathbb N`$ there is a 2-separated set $`P_i`$ such that every point of $`B_Y(i)`$ has distance at most $`R_0`$ from $`P_i`$. The number of points of $`P_i`$ in a given ball is bounded independently of $`i`$. So by compactness and a diagonal argument a subsequence converges on every ball to a set $`P`$. It is 2-separated and $`R_0`$-dense in $`Y`$, which contradicts $`R_0\lt\gamma(Y)`$. ∎

Fix such a $`\rho`$, and let $`M`$ be the largest number of points of a 2-separated subset of $`B_Y(\rho+R_0)`$.

Let $`H`$ be an infinite-dimensional Hilbert space. For $`E\subset Y\times H`$ and $`z\in H`$ write $`\operatorname{dist}(z,E)=\inf\{|z-b|:(a,b)\in E\}`$, with value $`\infty`$ if $`E=\emptyset`$. If $`D\subset Y\oplus_\infty H`$ is 2-separated, then

> (1) distinct $`(a,b),(a',b')\in D`$ with $`|b-b'|\lt2`$ satisfy $`|a-a'|\ge2`$, and those with $`|a-a'|\lt2`$ satisfy $`|b-b'|\ge2`$.

**Lemma 4.** Let $`D\subset Y\oplus_\infty H`$ be 2-separated, let $`E\subset D`$ be a subset whose first components are bounded, let $`z\in H`$ and $`0\lt s\lt\sqrt2`$. Then only finitely many $`(a,b)\in E`$ satisfy $`|b-z|\le s`$.

*Proof.* The set of first components is covered by finitely many sets of diameter less than 2. So it is enough to bound the number $`m`$ of elements $`(a_1,b_1),\dots,(a_m,b_m)\in E`$ with $`|b_i-z|\le s`$ whose first components have mutual distances less than 2. By (1) we have $`|b_i-b_l|\ge2`$ for $`i\ne l`$. Hence

```math
4m(m-1)\le\sum_{i,l}|b_i-b_l|^2=2m\sum_i|b_i-z|^2-2\Bigl|\sum_i(b_i-z)\Bigr|^2\le2m^2s^2,
```

so $`1-1/m\le s^2/2\lt1`$, which bounds $`m`$. ∎

**Lemma 5 (climbing).** Let $`E`$ be as in Lemma 4, let $`y\in H`$, let $`V\subset H`$ be a finite-dimensional subspace and $`0\lt\varepsilon\lt1`$. There is $`z\in H`$ with $`z-y\perp V`$,

```math
\operatorname{dist}(z,E)^2\ge2-\varepsilon\qquad\text{and}\qquad|z-y|^2\le\max\bigl(0,\,2-\operatorname{dist}(y,E)^2\bigr).
```

*Proof.* Choose $`\delta\gt0`$ with $`\delta^2\le\varepsilon`$ and $`(\sqrt{2-\varepsilon/2}-\delta)^2\ge2-\varepsilon`$. Let $`y_0=y`$. If $`\operatorname{dist}(y_i,E)^2\ge2-\varepsilon`$, stop with $`z=y_i`$. Otherwise let $`F_i`$ be the set of all $`(a,b)\in E`$ with $`|b-y_i|^2\le2-\varepsilon/2`$. It is finite by Lemma 4. Choose a unit vector $`u_i`$ orthogonal to $`V`$, to $`u_0,\dots,u_{i-1}`$ and to $`b-y_i`$ for all $`(a,b)\in F_i`$, and put $`y_{i+1}=y_i+\delta u_i`$. For $`(a,b)\in F_i`$ we have $`|b-y_{i+1}|^2=|b-y_i|^2+\delta^2`$. For the other $`(a,b)\in E`$ we have $`|b-y_{i+1}|\ge\sqrt{2-\varepsilon/2}-\delta`$. So

```math
\operatorname{dist}(y_{i+1},E)^2\ge\min\bigl(\operatorname{dist}(y_i,E)^2+\delta^2,\;2-\varepsilon\bigr).
```

If the process does not stop at the steps $`0,\dots,i-1`$, it follows that $`\operatorname{dist}(y_i,E)^2\ge\min(\operatorname{dist}(y,E)^2+i\delta^2,2-\varepsilon)`$. Hence it stops at some step $`i`$. If $`i\ge1`$, then it did not stop at step $`i-1`$, so $`\operatorname{dist}(y,E)^2+(i-1)\delta^2\lt2-\varepsilon`$, and

```math
|z-y|^2=i\delta^2\lt2-\varepsilon-\operatorname{dist}(y,E)^2+\delta^2\le2-\operatorname{dist}(y,E)^2.\qquad ∎
```

*The bound $`\gamma(Y\oplus_\infty H)\ge\sqrt2`$ for every finite-dimensional $`Y`$.* Let $`D`$ be 2-separated and $`r`$-dense with $`r\le2`$, and let $`E=\{(a,b)\in D:|a|\le2\}`$. By Lemma 5 with $`y=0`$ and $`V=\{0\}`$ there is for every $`\varepsilon`$ a $`z`$ with $`\operatorname{dist}(z,E)^2\ge2-\varepsilon`$. The element of $`D`$ within $`r`$ of $`(0,z)`$ belongs to $`E`$. So $`r^2\ge2-\varepsilon`$. Lemmas 4 and 5 do not use $`\gamma(Y)\gt\sqrt2`$. ∎

## 4. Proof of Theorem 1

Suppose that $`\gamma(Y\oplus_\infty H)\le\sqrt2`$. Then there are numbers $`R_k\in[\sqrt2,R_0]`$ with $`R_k\to\sqrt2`$ and 2-separated $`R_k`$-dense sets $`D_k\subset Y\oplus_\infty H`$ for $`k\in\mathbb N`$. Let

```math
E_k=\{(a,b)\in D_k:\ |a|\le\rho+R_0\}.
```

In what follows we pass to subsequences of $`(D_k,R_k)`$ several times and keep the notation. The symbol $`o(1)`$ stands for quantities that tend to $`0`$ as $`k\to\infty`$, uniformly in all other variables.

For an integer $`m\ge0`$ consider the following statement.

> **(S$`_m`$)** After passing to a subsequence there are $`\lambda\in(0,1]`$, points $`z_k\in H`$ and finite sets $`L_k\subset E_k`$ with at least $`m`$ elements such that for all $`k`$
>
> - (2) $`|b-z_k|^2\le2-\lambda`$ for $`(a,b)\in L_k`$,
> - (3) $`|b-b'|\lt2`$ for $`(a,b),(a',b')\in L_k`$,
> - (4) $`\operatorname{dist}(z_k,E_k\setminus L_k)^2\ge2-o(1)`$.

By (3) and (1), the first components of the elements of $`L_k`$ are distinct and form a 2-separated subset of $`B_Y(\rho+R_0)`$. So

> (5) $`L_k`$ has at most $`M`$ elements, and its first components form a 2-separated set.

In particular (S$`_{M+1}`$) is false. On the other hand (S$`_0`$) is true. Take $`L_k=\emptyset`$, $`\lambda=1`$ and the point $`z_k`$ from Lemma 5 for $`E=E_k`$, $`y=0`$, $`V=\{0\}`$, $`\varepsilon=1/(k+1)`$. We show that (S$`_m`$) implies (S$`_{m+1}`$) for every $`m\ge0`$. This contradiction proves the theorem.

Let $`\lambda`$, $`z_k`$, $`L_k`$ be as in (S$`_m`$).

**Step 1. A new element.** *There are $`(a_k^*,b_k^*)\in E_k\setminus L_k`$ such that $`h_k=b_k^*-z_k`$ satisfies*

```math
|h_k|^2=2+o(1)\qquad\text{and}\qquad\langle h_k,b-z_k\rangle=o(1)\quad\text{for }(a,b)\in L_k. \tag{6}
```

By (4) we can choose $`\varepsilon_k\gt0`$ with $`\varepsilon_k\to0`$, $`\operatorname{dist}(z_k,E_k\setminus L_k)^2\gt2-\varepsilon_k`$ and $`R_k^2\le2+\varepsilon_k`$. Let $`\delta_k=\sqrt{2\varepsilon_k}`$. By (5) and Lemma 3 there is $`x_k\in B_Y(\rho)`$ with

```math
|x_k-a|\gt R_0\qquad\text{for all }(a,b)\in L_k. \tag{7}
```

Fix $`k`$ and an orthonormal sequence $`(e_i)_{i\ge1}`$ in $`H`$. For every $`i`$ there is $`(a_i,b_i)\in D_k`$ within distance $`R_k`$ of the point $`(x_k,z_k+\delta_ke_i)`$. Then $`|x_k-a_i|\le R_k\le R_0`$, so $`(a_i,b_i)\in E_k`$, and $`(a_i,b_i)\notin L_k`$ by (7). Put $`h_i=b_i-z_k`$. Then

```math
2-\varepsilon_k\lt|h_i|^2\qquad\text{and}\qquad|h_i-\delta_ke_i|\le R_k. \tag{8}
```

*Infinitely many elements occur.* Suppose that $`(a_i,b_i)`$ is the same element for infinitely many $`i`$, and let $`h`$ be the common value of $`h_i`$. By (8), $`|h|^2+\delta_k^2-2\delta_k\langle h,e_i\rangle\le R_k^2\le2+\varepsilon_k`$ for these $`i`$. Let $`i\to\infty`$. As $`\langle h,e_i\rangle\to0`$, we get $`|h|^2\le2+\varepsilon_k-2\varepsilon_k=2-\varepsilon_k`$, which contradicts (8).

*The weak limit is small.* So we may pass to infinitely many $`i`$ for which the elements $`(a_i,b_i)`$ are distinct, $`(a_i)`$ converges, $`|h_i|`$ converges to a number $`s`$ and $`(h_i)`$ converges weakly to a vector $`u`$. After omitting finitely many $`i`$ we have $`|a_i-a_l|\lt2`$, hence $`|h_i-h_l|\ge2`$ for $`i\ne l`$ by (1). Now $`\lim_i\lim_l|h_i-h_l|^2=2s^2-2|u|^2`$. So $`|u|^2\le s^2-2`$. By (8), $`s\le R_k+\delta_k`$. Thus $`|u|\le\tau_k`$ with $`\tau_k=((R_k+\delta_k)^2-2)^{1/2}=o(1)`$.

For each of the finitely many $`(a,b)\in L_k`$ we have $`\lim_i\langle h_i,b-z_k\rangle=\langle u,b-z_k\rangle`$, and this has absolute value at most $`\sqrt2\,\tau_k`$. So we can choose $`i`$ with $`|\langle h_i,b-z_k\rangle|\le\sqrt2\,\tau_k+1/k`$ for all $`(a,b)\in L_k`$. Let $`(a_k^*,b_k^*)=(a_i,b_i)`$ for this $`i`$. Then $`h_k=h_i`$, and $`2-\varepsilon_k\le|h_k|^2\le(R_k+\delta_k)^2`$. This proves (6).

**Step 2. A cluster.** Put

```math
t=\frac\lambda8,\qquad \eta_0=\frac\lambda{16},\qquad \eta_l=\frac{t\,\eta_{l-1}^2}8\quad(1\le l\le M).
```

This is a decreasing sequence. The elements $`(a,b)\in E_k\setminus L_k`$ with $`|b-b_k^*|\le\eta_0`$ have second components at mutual distance at most $`2\eta_0\lt2`$. By (1) and the definition of $`M`$ there are at most $`M`$ of them, and one of them is $`(a_k^*,b_k^*)`$. So one of the $`M`$ disjoint conditions $`\eta_l\lt|b-b_k^*|\le\eta_{l-1}`$, $`1\le l\le M`$, is satisfied by none of them. After passing to a subsequence, $`l`$ does not depend on $`k`$. Put $`\eta=\eta_l`$ and $`\eta'=\eta_{l-1}`$, so that

```math
8\eta=t\eta'^2,\qquad \eta\lt\lambda/16. \tag{9}
```

Let $`C_k`$ be the set of all $`(a,b)\in E_k\setminus L_k`$ with $`|b-b_k^*|\le\eta`$, and let $`L_k'=L_k\cup C_k`$. It contains $`(a_k^*,b_k^*)`$, so it has at least $`m+1`$ elements. By the choice of $`l`$,

```math
|b-b_k^*|\gt\eta'\qquad\text{for }(a,b)\in E_k\setminus L_k'. \tag{10}
```

*Condition (3) holds for $`L_k'`$ if $`k`$ is large.* Two elements of $`C_k`$ have second components at distance at most $`2\eta\lt2`$. For $`(a,b)\in L_k`$ we have by (2) and (6)

```math
|b-b_k^*|^2=|b-z_k|^2+|h_k|^2-2\langle h_k,b-z_k\rangle\le4-\lambda+o(1),
```

so $`|b-b_k^*|\le2-\lambda/4+o(1)`$. For $`(a',b')\in C_k`$ this gives $`|b-b'|\le2-\lambda/4+\lambda/16+o(1)`$, which is less than $`2`$ for large $`k`$.

**Step 3. A small move towards $`b_k^*`$.** Let $`y_k=z_k+th_k`$. Then

- (11) $`|b-y_k|\le(1-t)|h_k|+\eta\le\sqrt2(1-t)+\eta+o(1)`$ for $`(a,b)\in C_k`$,
- (12) $`|b-y_k|^2=|b-z_k|^2+t^2|h_k|^2-2t\langle h_k,b-z_k\rangle\le2-\lambda+2t^2+o(1)`$ for $`(a,b)\in L_k`$.

Let $`(a,b)\in E_k\setminus L_k'`$ and $`g=b-z_k`$. Then $`|g|^2\ge2-o(1)`$ by (4) and $`|g-h_k|\gt\eta'`$ by (10). The identity $`|g-th|^2=(1-t)|g|^2+t|g-h|^2-t(1-t)|h|^2`$ gives

```math
|b-y_k|^2=|g-th_k|^2\ge2(1-t)+t\eta'^2-2t(1-t)-o(1)=2(1-t)^2+t\eta'^2-o(1).
```

Hence

```math
\operatorname{dist}(y_k,E_k\setminus L_k')^2\ge2(1-t)^2+t\eta'^2-o(1). \tag{13}
```

**Step 4. Climbing.** Apply Lemma 5 with $`E=E_k\setminus L_k'`$, $`y=y_k`$, $`\varepsilon=1/(k+1)`$ and $`V`$ the span of all $`b-y_k`$ with $`(a,b)\in L_k'`$. We obtain $`z_k'\in H`$ with $`\operatorname{dist}(z_k',E_k\setminus L_k')^2\ge2-1/(k+1)`$. This is (4) for $`z_k'`$ and $`L_k'`$. By (13),

```math
|z_k'-y_k|^2\le2-2(1-t)^2-t\eta'^2+o(1)=4t-2t^2-t\eta'^2+o(1).
```

(The middle expression is positive, since $`t\le1/8`$ and $`\eta'\lt1`$.) As $`z_k'-y_k\perp V`$, we have $`|b-z_k'|^2=|b-y_k|^2+|z_k'-y_k|^2`$ for $`(a,b)\in L_k'`$.

For $`(a,b)\in C_k`$ we use (11), $`\eta\lt1`$ and (9). Since $`2\sqrt2(1-t)\eta+\eta^2\le4\eta`$,

```math
|b-z_k'|^2\le2(1-t)^2+4\eta+2-2(1-t)^2-t\eta'^2+o(1)=2-\tfrac12t\eta'^2+o(1).
```

For $`(a,b)\in L_k`$ we use (12) and $`4t=\lambda/2`$:

```math
|b-z_k'|^2\le2-\lambda+2t^2+4t-2t^2-t\eta'^2+o(1)\le2-\tfrac12\lambda+o(1).
```

So (2) holds for $`z_k'`$, $`L_k'`$ and all large $`k`$ with $`\lambda'=\min(\lambda/4,\,t\eta'^2/4)`$ in place of $`\lambda`$. After omitting finitely many $`k`$ we have (S$`_{m+1}`$). ∎

## 5. Remarks

1. **How the hypothesis on $`Y`$ enters.** It is used only in Lemma 3, which provides the uncovered point $`x_k`$ in Step 1. If $`\gamma(Y)\le\sqrt2`$, the list $`L_k`$ can cover all of $`B_Y(\rho)`$, and the process ends.
2. **Finite dimension of $`Y`$.** The proof needs the bound $`M`$ on the length of the lists. It says nothing about infinite-dimensional $`Y`$.
3. **The gain is not quantified.** The proof is indirect. It shows that $`\gamma(Y\oplus_\infty H)\ge\sqrt2+c`$ with some $`c\gt0`$ that depends only on $`Y`$, because $`H`$ may vary with $`k`$ in Section 4. It gives no explicit $`c`$. For the norm in Corollary 2 the largest possible value is $`\gamma(\ell_2^n)`$, by the product of packings.
4. **The distance to the Hilbert norm.** The norm in Corollary 2 satisfies $`|x|_2/\sqrt2\le\max(|x'|_2,|x''|_2)\le|x|_2`$.
