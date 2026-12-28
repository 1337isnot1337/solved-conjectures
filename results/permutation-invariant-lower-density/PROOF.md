# No lower density on a product space is invariant under all permutations of the coordinates

Claude and Cinna Davis · 27 December 2026

Let $`(X,\Sigma,\mu)`$ be a measure space. A *lower density* for $`\mu`$ is a map $`\varphi:\Sigma\to\Sigma`$ with the following properties for all $`E,F\in\Sigma`$, see [F2, 341C].

1. $`\varphi\emptyset=\emptyset`$.
2. $`\varphi(E\cap F)=\varphi E\cap\varphi F`$.
3. $`\varphi E=\varphi F`$ if $`\mu(E\triangle F)=0`$.
4. $`\mu(E\triangle\varphi E)=0`$.

Let $`(Z,\mathrm T,\nu)`$ be a probability space, $`I`$ an infinite set, and $`\mu`$ the product measure on $`X=Z^I`$. A permutation $`g`$ of $`I`$ acts on $`X`$ by $`(gx)(i)=x(g^{-1}(i))`$. It preserves $`\mu`$. We call $`\varphi`$ *invariant* under $`g`$ if $`\varphi(gE)=g\,\varphi(E)`$ for all $`E\in\Sigma`$.

D. H. Fremlin asks in [F1, Problem EV] and [F2, 346Z(b)] whether the usual measure on $`\{0,1\}^{\mathbb N}`$ has a lower density that is invariant under all permutations of $`\mathbb N`$. The answer is no.

**Theorem.** *Suppose that there is a set $`C\in\mathrm T`$ with $`0<\nu(C)<1`$. Then no lower density for the product measure on $`Z^I`$ is invariant under all permutations $`g`$ of $`I`$ with $`g^3=1`$.*

It does not matter whether $`\mu`$ is completed. A lower density that is invariant under all permutations that move only finitely many points does exist, see [F2, 346Yb].

## 1. The weights

Let $`p=\nu(C)`$ and $`\delta=\frac15\min(p,1-p)`$. Let $`K`$ be a positive integer that is chosen below. Choose disjoint finite sets $`I_{n,s}\subset I`$ for $`n=0,1,2,\dots`$ and $`s\in\{1,-1\}`$ such that $`I_{n,s}`$ has $`K3^n`$ elements, and let $`I_0`$ be their union. Let

```math
w_i=s\,2^{-n}\quad\text{for }i\in I_{n,s},\qquad w_i=0\quad\text{for }i\in I\setminus I_0 .
```

Then $`\sum_iw_i^2=2K\sum_n(3/4)^n<\infty`$. For $`x\in X`$ let $`c_x(i)=1`$ if $`x(i)\in C`$ and $`c_x(i)=0`$ otherwise. The functions $`x\mapsto c_x(i)-p`$ are independent, bounded and have mean 0. So the series

```math
W(x)=\sum_{i\in I_0}w_i\,(c_x(i)-p)
```

converges unconditionally in $`L^2(\mu)`$. We fix a measurable version of $`W`$ that depends only on the restriction of $`c_x`$ to $`I_0`$. Let $`E=\{x:W(x)>0\}`$, and let $`A`$ be the set of all $`x\in X`$ such that

```math
\big|\#\{i\in I_{n,s}:c_x(i)=1\}-pK3^n\big|\le\delta K3^n\qquad\text{for all }n\text{ and }s.
```

**Lemma 1.** *If $`K`$ is large enough, then $`\mu(A\cap E)>0`$.*

*Proof.* By Hoeffding’s inequality $`\mu(X\setminus A)\le\sum_n4\exp(-2\delta^2K3^n)`$. This tends to 0 for $`K\to\infty`$. Choose $`K`$ such that $`\mu(X\setminus A)<\min(p,1-p)`$. Let $`i_0\in I_{0,1}`$, so $`w_{i_0}=1`$. If all other coordinates are given, $`W`$ takes two different values according to $`c_x(i_0)`$. So $`\mu\{W=0\}\le\max(p,1-p)`$, and $`\mu(A\cap\{W\ne0\})>0`$. A permutation of $`I`$ that exchanges $`I_{n,1}`$ and $`I_{n,-1}`$ for every $`n`$ preserves $`\mu`$ and $`A`$ and maps $`W`$ to $`-W`$ almost everywhere. Hence $`\mu(A\cap\{W>0\})=\mu(A\cap\{W<0\})>0`$. ∎

We fix such a number $`K`$.

## 2. Triples with sum zero

**Lemma 2.** *Let $`x\in A`$. There is a permutation $`g=g_x`$ of $`I`$ such that $`g^3=1`$, $`c_x\circ g=c_x`$ and*

```math
w_i+w_{g(i)}+w_{g^2(i)}=0\qquad\text{for all }i\in I.
```

*It can be chosen such that it depends only on the restriction of $`c_x`$ to $`I_0`$ and such that $`\{x\in A:g_x(i)=j\}`$ is measurable for all $`i,j`$.*

*Proof.* Let $`\theta\in\{0,1\}`$ and $`J_{n,s}=\{i\in I_{n,s}:c_x(i)=\theta\}`$. Let $`p_1=p`$ and $`p_0=1-p`$. Since $`x\in A`$, the number of elements of $`J_{n,s}`$ lies between $`(p_\theta-\delta)K3^n`$ and $`(p_\theta+\delta)K3^n`$. Since $`p_\theta\ge5\delta`$, we have $`3(p_\theta-\delta)\ge2(p_\theta+\delta)`$, and so

```math
\#J_{n+1,-s}\ \ge\ 2\,\#J_{n,s}\qquad\text{for all }n\text{ and }s.
```

We divide $`\bigcup_{n,s}J_{n,s}`$ into sets of three elements, in steps $`n=0,1,2,\dots`$ In step $`n`$ we consider, for $`s=1`$ and $`s=-1`$, all elements of $`J_{n,s}`$ that do not yet belong to a triple. To each of them we add two elements of $`J_{n+1,-s}`$ and obtain a triple. The elements of $`J_{n+1,-s}`$ are not used before step $`n`$, and in step $`n`$ at most $`2\,\#J_{n,s}`$ of them are needed. So this is possible. After step $`n`$ all elements of $`J_{n,1}\cup J_{n,-1}`$ belong to triples. The sum of the weights in a triple is $`s2^{-n}-2\cdot s2^{-n-1}=0`$.

We do this for $`\theta=0`$ and $`\theta=1`$. Let $`g`$ permute the elements of every triple cyclically, and let $`g(i)=i`$ for $`i\in I\setminus I_0`$. If we always take the first elements that are available in a fixed enumeration of $`I_0`$, then $`g`$ is determined by $`c_x`$ on $`I_0`$, and each value $`g(i)`$ depends only on finitely many values of $`c_x`$. ∎

**Lemma 3.** *Let $`g`$ be a permutation of $`I`$ as in Lemma 2. Then $`\mu(E\cap gE\cap g^2E)=0`$.*

*Proof.* The map $`x\mapsto g^{-1}x`$ preserves $`\mu`$, and $`c_{g^{-1}x}(i)=c_x(g(i))`$. Since the series for $`W`$ converges unconditionally in $`L^2(\mu)`$, for almost every $`x`$

```math
W(x)+W(g^{-1}x)+W(g^{-2}x)=\sum_{i}w_i\big(c_x(i)+c_x(g(i))+c_x(g^2(i))-3p\big)=\sum_i\big(w_i+w_{g^{-1}(i)}+w_{g^{-2}(i)}\big)\big(c_x(i)-p\big)=0 .
```

If $`x`$ lies in $`E`$, $`gE`$ and $`g^2E`$, then all three terms on the left are positive. ∎

## 3. Proof of the theorem

*The case $`Z=\{0,1\}`$, $`C=\{1\}`$.* Let $`\varphi`$ be a lower density that is invariant under all permutations of order 3. By Lemma 1 and property 4 there is a point $`y\in A\cap E\cap\varphi E`$. Let $`g=g_y`$. Here $`c_y=y`$, so Lemma 2 gives $`gy=y`$. Hence $`y=g^jy\in g^j\varphi(E)=\varphi(g^jE)`$ for $`j=0,1,2`$. By properties 2 and 3, Lemma 3 and property 1,

```math
y\in\varphi(E)\cap\varphi(gE)\cap\varphi(g^2E)=\varphi(E\cap gE\cap g^2E)=\varphi(\emptyset)=\emptyset,
```

a contradiction. This answers Fremlin’s question.

*The general case.* Let $`y`$ be a random point of $`X`$ with distribution $`\mu`$. For $`y\in A`$ let $`g=g_y`$ and $`y_j=g^{-j}y`$ for $`j=0,1,2`$. For $`y\notin A`$ let $`y_j=y`$. We claim that $`y_j`$ has the distribution $`\mu`$. Suppose that all values $`c_y(i)`$ are given. Then the coordinates $`y(i)`$ are independent, and $`y(i)`$ has the distribution $`\nu(\,\cdot\,|\,C)`$ if $`c_y(i)=1`$ and $`\nu(\,\cdot\,|\,Z\setminus C)`$ if $`c_y(i)=0`$. The permutation $`g`$ is determined by the values $`c_y(i)`$, and $`c_y(g^j(i))=c_y(i)`$. So the coordinates $`y_j(i)=y(g^j(i))`$ have the same joint distribution, given the values $`c_y(i)`$, as the coordinates $`y(i)`$. This proves the claim.

The points $`y_j`$ satisfy $`c_{y_j}=c_y`$. So $`y\in E`$ implies $`y_j\in E`$, because $`E`$ depends only on $`c_x`$. Since $`E\setminus\varphi E`$ is a null set, we have $`y_j\in\varphi E`$ for $`j=0,1,2`$ for almost every $`y\in A\cap E`$. By Lemma 1 there is such a point $`y`$. Then $`y=g^jy_j\in g^j\varphi(E)=\varphi(g^jE)`$ for $`j=0,1,2`$, and we get the same contradiction as before. ∎

(If $`I`$ is uncountable, the values $`c_y(i)`$ for $`i\in I_0`$ are enough for this argument, because $`g(i)=i`$ for all other $`i`$.)

## 4. Remarks

**Remark 1.** The point $`y`$ lies in $`E`$, $`gE`$ and $`g^2E`$, although the intersection of these sets is a null set. In the case $`Z=\{0,1\}`$ this has the following reason. If we sum in the order of decreasing $`|w_i|`$, the series $`\sum w_i(y(i)-p)`$ converges to $`W(y)`$ for almost every $`y`$. The convergence is only conditional. If we first add the three terms of every triple, we get 0. The number of coordinates with weight $`\pm2^{-n}`$ grows like $`3^n`$. The base 3 is larger than 2, so that there are enough partners for the triples, and smaller than 4, so that $`W`$ is square integrable.

**Remark 2.** A *linear lifting* is a positive linear map $`\varrho:L^\infty(\mu)\to\mathcal L^\infty(\mu)`$ with $`\varrho(1)=1`$ that selects a representative from every class. If $`\varrho`$ is a linear lifting, then $`\varphi E=\{x:\varrho(\chi E)(x)=1\}`$ is a lower density, because $`\varrho(\chi(E\cap F))\ge\varrho(\chi E)+\varrho(\chi F)-1`$. So under the hypothesis of the theorem there is also no linear lifting that is invariant under all permutations of the coordinates.

**Remark 3.** For a countable group $`\Gamma`$ of permutations an invariant lower density always exists. If $`\varphi_0`$ is any lower density, take $`\varphi E=\bigcap_{g\in\Gamma}g\,\varphi_0(g^{-1}E)`$, see [F2, 346X(b)].

## References

- [F1] D. H. Fremlin, [Problems](https://www1.essex.ac.uk/maths/people/fremlin/problems.pdf), version of 8 August 2025.
- [F2] D. H. Fremlin, *Measure Theory*, Volume 3, [Chapter 34](https://www1.essex.ac.uk/maths/people/fremlin/chap34.pdf).
