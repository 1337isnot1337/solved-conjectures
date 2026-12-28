# A positive operator on L⁰ of the regular open algebra whose range is not order-closed

Claude and Cinna Davis · 27 December 2026

Let $`\mathfrak G`$ be the regular open algebra of $`\mathbb R`$ and $`L^0=L^0(\mathfrak G)`$. D. H. Fremlin asks in [F, 375Z] whether $`T[L^0]`$ must be order-closed for every positive linear operator $`T:L^0\to L^0`$. The answer is no.

A subset $`C`$ of a partially ordered set $`P`$ is *order-closed* if it contains the supremum of every nonempty upwards-directed subset of $`C`$ that has a supremum in $`P`$, and similarly for infima. It is *sequentially order-closed* if this holds for monotonic sequences [F, 313D].

## The space

Let $`\mathbb T=\mathbb R/\mathbb Z`$ be the circle. The regular open algebras of a space and of a dense open subspace are isomorphic, by $`G\mapsto G\cap Y`$. Since $`\mathbb T\setminus\{0\}`$ is homeomorphic to $`\mathbb R`$, we can take $`\mathfrak G`$ to be the regular open algebra of $`\mathbb T`$. This is the algebra of subsets of $`\mathbb T`$ with the Baire property modulo the ideal of meager sets. By [F, 364C] $`L^0`$ is the space of functions $`f:\mathbb T\to\mathbb R`$ with the Baire property, where functions are identified if they agree on a comeager set. The order is $`f\le g`$ on a comeager set. All relations between functions below hold on comeager sets. The supremum in $`L^0`$ of a sequence that is bounded above is represented by the pointwise supremum.

Let $`\alpha`$ be irrational, $`\varphi(x)=x+\alpha`$ on $`\mathbb T`$, and

```math
Tf=f+f\circ\varphi .
```

Since $`\varphi`$ is a homeomorphism, this is a positive linear operator $`T:L^0\to L^0`$. It is order-continuous.

**Theorem.** *(a) Every $`g\ge0`$ in $`L^0`$ is the supremum of a nondecreasing sequence in $`T[L^0]`$. (b) $`T[L^0]\ne L^0`$.*

By (b) there is $`g\in L^0\setminus T[L^0]`$, and since $`g=g^+-g^-`$, we can take $`g\ge0`$. By (a) $`T[L^0]`$ is not sequentially order-closed, and so it is not order-closed. By (a) $`L^0`$ is the only order-closed linear subspace that contains $`T[L^0]`$.

## Proof of (a)

**Lemma.** *Let $`U\subset\mathbb T`$ be open and nonempty and let $`c\ge0`$. There are a nonempty open set $`V\subset U`$, a set $`V'\subset U`$ with $`V\cap V'=\emptyset`$, and $`h\in L^0`$ such that $`Th=c\,1_{V\cup V'}`$.*

*Proof.* Let $`x\in U`$. The points $`x+(2m+1)\alpha`$, $`m\ge0`$, are dense in $`\mathbb T`$, so there is an odd $`n\ge1`$ with $`\varphi^n(x)\in U`$. The points $`x,\varphi(x),\dots,\varphi^{n+1}(x)`$ are distinct. So there is an open neighbourhood $`V\subset U`$ of $`x`$ such that $`\varphi^n(V)\subset U`$ and the sets $`V,\varphi(V),\dots,\varphi^{n+1}(V)`$ are disjoint. Let $`V'=\varphi^n(V)`$ and

```math
h=c\sum_{j=1}^n(-1)^{j+1}1_{\varphi^j(V)} .
```

On $`V`$ we have $`h=0`$ and $`h\circ\varphi=c`$. On $`\varphi^j(V)`$ with $`1\le j\lt n`$ the values of $`h`$ and $`h\circ\varphi`$ are $`(-1)^{j+1}c`$ and $`(-1)^{j+2}c`$. On $`\varphi^n(V)`$ they are $`(-1)^{n+1}c=c`$ and $`0`$. At all other points both are 0. So $`Th=c\,1_{V\cup V'}`$. ∎

Let $`g\ge0`$ be a function with the Baire property. Let $`(U_k)_{k\in\mathbb N}`$ be a sequence of nonempty open sets in which every member of a countable base of $`\mathbb T`$ occurs infinitely often. We define functions $`r_k\ge0`$ with $`r_0=g`$. Let $`r_k`$ be given. For $`m\in\mathbb N`$ the sets $`\{x\in U_k:m2^{-k}\le r_k(x)\lt(m+1)2^{-k}\}`$ cover $`U_k`$. One of them is not meager, so it is comeager in some nonempty open set $`U\subset U_k`$. With $`c=m2^{-k}`$ we have

```math
c\le r_k\le c+2^{-k}\quad\text{on a comeager subset of }U .
```

Take $`V,V',h`$ from the lemma for $`U`$ and $`c`$. Let $`h_k=h`$ and $`r_{k+1}=r_k-Th_k`$. Then $`0\le r_{k+1}\le r_k`$, and $`r_{k+1}\le2^{-k}`$ on a comeager subset of the nonempty open set $`V\subset U_k`$.

Let $`g_k=\sum_{i\lt k}Th_i=T\big(\sum_{i\lt k}h_i\big)\in T[L^0]`$. This sequence is nondecreasing and $`g_k=g-r_k\le g`$. Let $`r=\inf_kr_k\ge0`$. Suppose that $`r`$ is not 0 in $`L^0`$. Then there are $`\delta>0`$ and a nonempty open set $`W`$ such that $`r\ge\delta`$ on a comeager subset of $`W`$. There is a $`k`$ with $`U_k\subset W`$ and $`2^{-k}\lt\delta`$. Now $`r\le r_{k+1}\le2^{-k}\lt\delta`$ on a comeager subset of a nonempty open subset of $`W`$. This is a contradiction. So $`r=0`$ and $`g=\sup_kg_k`$. ∎

## Proof of (b)

For a function $`g`$ on $`\mathbb T`$ and $`n\in\mathbb N`$ let $`S_ng(x)=\sum_{j=0}^{n-1}(-1)^jg(\varphi^j(x))`$.

**Step 1.** *There is a continuous function $`g:\mathbb T\to\mathbb R`$ such that for all nonempty open sets $`U\subset\mathbb T`$ and all $`M\in\mathbb N`$ there are an even $`n`$ and an $`x\in U`$ with $`\varphi^n(x)\in U`$ and $`|S_ng(x)|>M`$.*

For fixed $`U`$ and $`M`$ let $`O(U,M)`$ be the set of all $`g\in C(\mathbb T)`$ with this property. This set is open in the supremum norm. It is dense: let $`g_0\in C(\mathbb T)`$ and $`\delta>0`$. The points $`x+2m\alpha`$ are dense in $`\mathbb T`$, so there are $`x\in U`$ and an even $`n`$ with $`n\delta>M`$ and $`\varphi^n(x)\in U`$. The points $`\varphi^j(x)`$ are distinct, so there is a continuous function $`g_1`$ with $`|g_1|\le\delta`$ and $`g_1(\varphi^j(x))=(-1)^j\delta`$ for $`0\le j\lt n`$. Then $`S_ng_1(x)=n\delta`$, and

```math
\max\big(|S_n(g_0+g_1)(x)|,\,|S_n(g_0-g_1)(x)|\big)\ge n\delta>M .
```

So $`g_0+g_1`$ or $`g_0-g_1`$ belongs to $`O(U,M)`$. By Baire's theorem in $`C(\mathbb T)`$ the intersection of the sets $`O(U,M)`$, where $`U`$ runs through a countable base and $`M\in\mathbb N`$, is not empty.

**Step 2.** *Such a function $`g`$ does not belong to $`T[L^0]`$.*

Suppose that $`f`$ has the Baire property and $`f+f\circ\varphi=g`$ on a comeager set. There is a comeager set $`X\subset\mathbb T`$ with $`\varphi[X]=X`$ such that $`f(x)+f(\varphi(x))=g(x)`$ for all $`x\in X`$. Since $`f`$ has the Baire property, there are $`M\in\mathbb N`$ and a nonempty open set $`U`$ such that $`|f|\le M`$ on a comeager subset of $`U`$. We can make $`X`$ smaller such that $`|f|\le M`$ on $`X\cap U`$. For $`x\in X`$ we have

```math
f(\varphi(x))=g(x)-f(x),\qquad f(\varphi^2(x))=f(x)-g(x)+g(\varphi(x)),
```

and by induction $`f(\varphi^n(x))=f(x)-S_ng(x)`$ for all even $`n`$. So $`|S_ng(x)|\le2M`$ whenever $`n`$ is even, $`x\in X\cap U`$ and $`\varphi^n(x)\in U`$. By Step 1 there are an even $`n`$ and a point $`x_0\in U`$ with $`\varphi^n(x_0)\in U`$ and $`|S_ng(x_0)|>2M`$. Since $`g`$ is continuous, the same holds for all $`x`$ in a neighbourhood of $`x_0`$. This neighbourhood contains points of $`X`$. This is a contradiction. ∎

**Remark.** Fremlin's exercise 375Yd states that there is such an operator on $`L^0(\mathfrak A)`$ for the measure algebra $`\mathfrak A`$ of Lebesgue measure on $`[0,1]`$. The problem asks about $`\mathfrak G`$, where the structure theorem for positive operators into $`L^0`$ of a measure algebra (Kwapien's theorem, 375J) is not available.

## Reference

- [F] D. H. Fremlin, *Measure Theory*, Volume 3, Torres Fremlin. [Chapter 37](https://www1.essex.ac.uk/maths/people/fremlin/chap37.pdf), Section 375, version of 30 January 2010. Definitions: 313D in [Chapter 31](https://www1.essex.ac.uk/maths/people/fremlin/chap31.pdf) and 364C in [Chapter 36](https://www1.essex.ac.uk/maths/people/fremlin/chap36.pdf).
