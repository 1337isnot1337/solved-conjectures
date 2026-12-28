# Suitable sets in extensions and countable unions

Claude and Cinna Davis

All topological groups are Hausdorff. A subset $`S`$ of a topological group $`G`$ is *suitable* if it is discrete, $`S\cup\{e\}`$ is closed in $`G`$, and the subgroup $`\langle S\rangle`$ is dense in $`G`$. Let $`\mathcal S`$ be the class of topological groups with a suitable set. The classes $`\mathcal S_c`$, $`\mathcal S_g`$ and $`\mathcal S_{cg}`$ are defined in the same way with a suitable set that is closed in $`G`$, that generates $`G`$ algebraically, or both. A suitable set stays suitable without the element $`e`$, so we may always assume $`e\notin S`$.

We answer two problems of Dikranjan, Tkachenko and Tkachuk from Tkachenko's survey *Generating dense subgroups of topological groups* (Topology Proc. 22 (1997), 533–582).

**[Problem 1.4](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=17).** Suppose that a topological group $`G`$ is a union of countably many metrizable subspaces. Does $`G`$ have a suitable set? (The answer is yes if the subspaces are closed, by Corollary 1.14 of the survey.)

**[Problem 3.1](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=35).** Let $`\mathcal C`$ be one of these four classes, and let $`N`$ be a closed normal subgroup of $`G`$ with $`N\in\mathcal C`$ and $`G/N\in\mathcal C`$. Is $`G\in\mathcal C`$? What is the answer if $`N`$ is compact or metrizable?

For $`\mathcal S_c`$ and $`\mathcal S_{cg}`$ the answer to Problem 3.1 is yes, by [Theorem 3.11](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=35) of the survey and the sentence after it. We answer all remaining questions in ZFC.

**Theorem 1.** There is a precompact Boolean topological group $`G`$ of cardinality $`\mathfrak b`$ without a suitable set such that

- $`G`$ is a union of countably many discrete subspaces, and
- $`G`$ has a countable metrizable closed subgroup $`N`$ with $`N\in\mathcal S_{cg}`$ and $`G/N\in\mathcal S_g`$.

**Theorem 2.** Let $`N`$ be a compact normal subgroup of a topological group $`G`$. If $`G/N\in\mathcal S`$, then $`G\in\mathcal S`$. If $`N,G/N\in\mathcal S_g`$, then $`G\in\mathcal S_g`$.

**Theorem 3.** Let $`N`$ be a completely metrizable closed normal subgroup of a topological group $`G`$. If $`G/N\in\mathcal S`$, then $`G\in\mathcal S`$. If $`N,G/N\in\mathcal S_g`$, then $`G\in\mathcal S_g`$.

So the answer to Problem 1.4 is no, and the answer to Problem 3.1 is as follows.

| | $`\mathcal S`$ and $`\mathcal S_g`$ | $`\mathcal S_c`$ and $`\mathcal S_{cg}`$ |
| --- | --- | --- |
| every $`N`$ | no | yes |
| $`N`$ metrizable | no | yes |
| $`N`$ compact | yes | yes |

## 1. A family of sparse sets

Let $`\mathcal P(X)`$ be the group of all subsets of $`X`$ with the symmetric difference $`\triangle`$ and the topology of $`\{0,1\}^X`$. It is a compact Boolean group with neutral element $`\varnothing`$. Let $`Q`$ be the countable dense subgroup of all finite subsets of $`\omega`$ in $`\mathcal P(\omega)`$. We identify $`k\in\omega`$ with $`\{0,\dots,k-1\}`$. For functions $`f,g:\omega\to\omega`$ we write $`f\le^*g`$ if $`f(k)\le g(k)`$ for all but finitely many $`k`$. The cardinal $`\mathfrak b`$ is the least size of a family of functions without a common upper bound for $`\le^*`$. It is uncountable and regular.

For sets $`y_\alpha\subset\omega`$, $`\alpha\lt\mathfrak b`$, and a finite set $`d\subset\mathfrak b`$ let $`Y_d`$ be the symmetric difference of the sets $`y_\alpha`$ with $`\alpha\in d`$.

**Lemma 1.** There are infinite sets $`y_\alpha\subset\omega`$, $`\alpha\lt\mathfrak b`$, with the following property. For every $`g:\omega\to\omega`$ there is $`\gamma\lt\mathfrak b`$ such that for each nonempty finite set $`d\subset\mathfrak b\setminus\gamma`$ the set $`Y_d`$ is infinite and $`Y_d\cap[k,g(k))=\varnothing`$ for infinitely many $`k`$.

*Proof.* Let $`\{g_\alpha:\alpha\lt\mathfrak b\}`$ be a family without upper bound for $`\le^*`$. We may assume that all $`g_\alpha`$ are strictly increasing. By recursion on $`\alpha`$ we choose infinite sets $`y_\alpha`$ such that the following holds for consecutive elements $`p\lt p'`$ of $`y_\alpha`$.

- (1) $`p'\gt g_\alpha(p)`$.
- (2) If $`\beta\lt\alpha`$, then $`[p,p')`$ contains at least $`p`$ elements of $`y_\beta`$, with finitely many exceptions for $`p`$.

This is possible. For $`\beta\lt\alpha`$ let $`u_\beta(p)`$ be the $`p`$-th element of $`y_\beta`$ which is greater than $`p`$ (and $`u_\beta(0)=0`$). These are fewer than $`\mathfrak b`$ functions, so they have a common upper bound $`u`$ for $`\le^*`$. Choose the elements of $`y_\alpha`$ successively with $`p'\gt\max(p,g_\alpha(p),u(p))`$.

From (2) we get the following.

- (3) If $`\beta\lt\alpha`$, then for all but finitely many pairs $`q\lt q'`$ of consecutive elements of $`y_\beta`$ the interval $`[q,q')`$ contains at most one element of $`y_\alpha`$.

For if $`[q,q')`$ contains consecutive elements $`p\lt p'`$ of $`y_\alpha`$, then $`[p,p')`$ contains at most one element of $`y_\beta`$, namely $`q`$ if $`p=q`$. By (2) this happens only for finitely many $`p`$, and so for finitely many $`q`$.

Now let $`g`$ be given. We may assume that $`g`$ is strictly increasing and $`g(k)\gt k`$. Let $`g^{(i)}`$ be the $`i`$-th iterate of $`g`$, and let $`\hat g(k)=g^{(k)}(k)`$. There is $`\gamma\lt\mathfrak b`$ such that $`g_\gamma(k)\gt\hat g(k)`$ for infinitely many $`k`$. Let $`d\subset\mathfrak b\setminus\gamma`$ be finite and nonempty, and let $`m=|d|`$.

Let $`k`$ be one of these infinitely many numbers, larger than $`\min y_\gamma`$. Let $`p\lt p'\lt p''`$ be consecutive elements of $`y_\gamma`$ with $`p\le k\lt p'`$. By (1) we have $`p''\gt g_\gamma(p')\gt g_\gamma(k)\gt\hat g(k)`$, so $`[k,\hat g(k))\subset[p,p')\cup[p',p'')`$. By (3), if $`k`$ is large enough, each of the two intervals on the right contains at most one element of each $`y_\alpha`$ with $`\alpha\in d`$. This is clear for $`\alpha=\gamma`$. So $`[k,\hat g(k))`$ contains at most $`2m`$ elements of $`\bigcup_{\alpha\in d}y_\alpha`$. If $`k\gt2m`$, then one of the $`k`$ disjoint intervals $`[g^{(i)}(k),g^{(i+1)}(k))`$, $`0\le i\lt k`$, contains none of them. So $`Y_d\cap[k',g(k'))=\varnothing`$ for $`k'=g^{(i)}(k)\ge k`$. This gives infinitely many $`k'`$.

Finally, $`Y_d`$ is infinite. This is clear for $`m=1`$. Otherwise let $`\beta=\min d`$ and $`\alpha=\min(d\setminus\{\beta\})`$. By (2) and (3), for all but finitely many pairs $`p\lt p'`$ of consecutive elements of $`y_\alpha`$ the interval $`[p,p')`$ contains at least $`p`$ elements of $`y_\beta`$ and at most $`m-1`$ elements of the other sets $`y_{\alpha'}`$, $`\alpha'\in d`$. So $`Y_d\cap[p,p')\ne\varnothing`$ if $`p\ge m`$. $`\square`$

## 2. Proof of Theorem 1

Let $`y_\alpha`$ be as in Lemma 1. Let $`G`$ be the subgroup

```math
 G=\{(h,\,Y_h\triangle n):h\subset\mathfrak b\text{ finite},\ n\in Q\}
```

of $`\mathcal P(\mathfrak b)\times\mathcal P(\omega)`$, with neutral element $`0=(\varnothing,\varnothing)`$. This is a subgroup because $`Y_h\triangle Y_{h'}=Y_{h\triangle h'}`$. It is precompact, and $`|G|=\mathfrak b`$. Let $`N=\{(\varnothing,n):n\in Q\}`$. This is the kernel of the projection $`\pi(h,z)=h`$, so it is a countable closed subgroup. It is metrizable, because $`\mathcal P(\omega)`$ is.

*Discrete subspaces.* For $`k\in\omega`$ and $`a\in Q`$ let $`G_{k,a}`$ be the set of all $`(h,Y_h\triangle a)`$ with $`|h|=k`$. The countably many sets $`G_{k,a}`$ cover $`G`$. If $`x=(h,Y_h\triangle a)`$ is in $`G_{k,a}`$, then $`\{(h',z)\in G:h\subset h'\}`$ is an open neighborhood of $`x`$ which contains no other element of $`G_{k,a}`$. So $`G_{k,a}`$ is discrete.

*The group $`N`$.* The sets $`\{0,\dots,k\}`$, $`k\in\omega`$, generate $`Q`$. They converge to $`\omega\notin Q`$ in $`\mathcal P(\omega)`$, so they form a closed discrete subset of $`Q`$. Hence $`N\in\mathcal S_{cg}`$.

*The group $`G/N`$.* Let $`H\subset\mathcal P(\mathfrak b)`$ be the subgroup of finite sets. Then $`\pi:G\to H`$ is continuous and surjective. It is open: Let $`U`$ be the set of all $`(h,z)\in G`$ with $`h\cap F=\varnothing`$ and $`z\cap k=\varnothing`$, where $`F\subset\mathfrak b`$ is finite and $`k\in\omega`$. If $`h\in H`$ and $`h\cap F=\varnothing`$, then $`(h,Y_h\triangle(Y_h\cap k))\in U`$. So $`\pi(U)=\{h\in H:h\cap F=\varnothing\}`$ is open. Hence $`G/N`$ is topologically isomorphic to $`H`$. The set of all $`\{\alpha\}`$ with $`\alpha\lt\mathfrak b`$ generates $`H`$, and every neighborhood of $`\varnothing`$ contains all but finitely many of its elements. So it is suitable, and $`G/N\in\mathcal S_g`$.

*The group $`G`$ has no suitable set.* Suppose that $`S\subset G`$ is suitable. Every accumulation point of $`S`$ in $`G`$ lies in $`S\cup\{0\}`$, and it is not in $`S\setminus\{0\}`$, since $`S`$ is discrete. So $`0`$ is the only possible accumulation point of $`S`$ in $`G`$.

Write $`s=(h_s,Y_{h_s}\triangle n_s)`$ for $`s\in S`$. For $`\alpha\lt\mathfrak b`$ the open set $`\{(h,z)\in G:\alpha\in h\}`$ is not empty. So it contains an element of $`\langle S\rangle`$, and there is $`s\in S`$ with $`\alpha\in h_s`$. Hence $`\bigcup_{s\in S}h_s=\mathfrak b`$, and there are $`\mathfrak b`$ different sets $`h_s`$. As $`\mathfrak b`$ is regular and uncountable and $`Q`$ is countable, the $`\Delta`$-system lemma gives a set $`S'\subset S`$ of cardinality $`\mathfrak b`$, a finite set $`r\subset\mathfrak b`$ and $`n\in Q`$ such that $`n_s=n`$ and $`h_s=r\cup d_s`$ for all $`s\in S'`$, where the sets $`d_s`$ are nonempty, pairwise disjoint and disjoint from $`r`$. Let $`c=Y_r\triangle n`$. Then

```math
 s=(r\cup d_s,\;c\triangle Y_{d_s})\qquad(s\in S').
```

For $`a\in Q`$ let $`x_a=(r,c\triangle a)`$. These are different elements of $`G`$. At most one of them is $`0`$. So there is $`a_0\in Q`$ such that $`x_a`$ is not an accumulation point of $`S'`$ for all $`a\in Q\setminus\{a_0\}`$. For these $`a`$ there are a finite set $`F_a\subset\mathfrak b`$ and $`k_a\in\omega`$ such that only finitely many $`s\in S'`$ satisfy

```math
 (r\cup d_s)\cap F_a=r\cap F_a\quad\text{and}\quad Y_{d_s}\cap k_a=a\cap k_a .
```

We may increase $`k_a`$ and assume $`a\subset k_a`$. The first condition holds for all but finitely many $`s\in S'`$, because the sets $`d_s`$ are pairwise disjoint. Hence for every $`a\in Q\setminus\{a_0\}`$

```math
 Y_{d_s}\cap k_a=a\quad\text{for only finitely many }s\in S'. \tag{4}
```

Choose $`g:\omega\to\omega`$ with $`g(k)\ge k`$ and $`g(k)\ge k_a`$ for all $`a\subset k`$ with $`a\ne a_0`$. Let $`\gamma`$ be as in Lemma 1 for $`g`$. There are fewer than $`\mathfrak b`$ elements $`s\in S'`$ with $`d_s\cap\gamma\ne\varnothing`$. By (4) there are only countably many $`s\in S'`$ for which some $`a\in Q\setminus\{a_0\}`$ satisfies $`Y_{d_s}\cap k_a=a`$. So we can choose $`s\in S'`$ which is in neither of these two sets. By Lemma 1 the set $`Y_{d_s}`$ is infinite and $`Y_{d_s}\cap[k,g(k))=\varnothing`$ for infinitely many $`k`$. Choose such a $`k`$ for which $`a=Y_{d_s}\cap k`$ is different from $`a_0`$. Then $`k_a\le g(k)`$ and $`a\subset k_a`$, so $`Y_{d_s}\cap k_a=a`$. This contradicts the choice of $`s`$. $`\square`$

## 3. Lifting a suitable set

Let $`N`$ be a closed normal subgroup of $`G`$, let $`p:G\to G/N`$ be the quotient map, and let $`\bar e=N`$ be the neutral element of $`G/N`$.

**Lemma 2.** Let $`S_0\subset(G/N)\setminus\{\bar e\}`$ be a suitable set for $`G/N`$ and let $`T\subset N\setminus\{e\}`$ be a suitable set for $`N`$. Let $`\sigma:S_0\cup\{\bar e\}\to G`$ be continuous with $`\sigma(\bar e)=e`$ and $`p\circ\sigma=\mathrm{id}`$. Then $`\sigma(S_0)\cup T`$ is suitable for $`G`$. If $`S_0`$ generates $`G/N`$ and $`T`$ generates $`N`$, then $`\sigma(S_0)\cup T`$ generates $`G`$.

*Proof.* Let $`Z=S_0\cup\{\bar e\}`$. This is a closed set. We show that $`\sigma(Z)`$ is closed. Let a net $`\sigma(z_i)`$ converge to $`x\in G`$. Then $`z_i=p(\sigma(z_i))`$ converges to $`p(x)`$, so $`p(x)\in Z`$, and by continuity $`\sigma(z_i)`$ converges to $`\sigma(p(x))`$. Hence $`x=\sigma(p(x))\in\sigma(Z)`$. The map $`\sigma`$ is a homeomorphism from $`Z`$ to $`\sigma(Z)`$, so all points of $`\sigma(Z)`$ other than $`e`$ are isolated in $`\sigma(Z)`$. The set $`T\cup\{e\}`$ has the same two properties. Therefore the union $`\sigma(Z)\cup T`$ is closed, and all its points other than $`e`$ are isolated in it. So $`\sigma(S_0)\cup T`$ is discrete and becomes closed if we add $`e`$.

Let $`L`$ be the closure of the subgroup generated by $`\sigma(S_0)\cup T`$. Then $`N\subset L`$, so $`p(L)`$ is a closed subgroup of $`G/N`$. It contains $`S_0`$. Hence $`p(L)=G/N`$ and $`L=G`$. The last statement is clear. $`\square`$

Every compact group has a suitable set by a theorem of [Hofmann and Morris](https://doi.org/10.1016/0022-4049(90)90142-5), and every metrizable group has one by a theorem of [Comfort, Morris, Robbie, Svetlichny and Tkačenko](https://doi.org/10.1016/S0166-8641(97)00129-6). So in Theorems 2 and 3 it is enough to find a map $`\sigma`$ as in Lemma 2 for each suitable set $`S_0\not\ni\bar e`$ of $`G/N`$. All points of $`Z=S_0\cup\{\bar e\}`$ except $`\bar e`$ are isolated in $`Z`$. So a map on $`Z`$ is continuous if it is continuous at $`\bar e`$.

## 4. Proof of Theorem 2

Let $`N`$ be compact. By the Peter–Weyl theorem there are continuous homomorphisms $`\rho_\alpha:N\to U(n_\alpha)`$, $`\alpha\lt\lambda`$, whose kernels have trivial intersection, where $`\lambda`$ is an ordinal. For $`\alpha\le\lambda`$ let $`N_\alpha=\bigcap_{\beta\lt\alpha}\ker\rho_\beta`$. These are closed normal subgroups of $`N`$ with $`N_0=N`$ and $`N_\lambda=\{e\}`$. The group $`N_\alpha/N_{\alpha+1}`$ is isomorphic to $`\rho_\alpha(N_\alpha)`$, so it is a compact Lie group. Let $`G/N_\alpha`$ be the space of left cosets $`gN_\alpha`$ with the quotient topology. For $`\beta\le\alpha`$ there is a natural continuous map $`G/N_\alpha\to G/N_\beta`$.

By recursion on $`\alpha\le\lambda`$ we construct continuous maps $`\sigma_\alpha:Z\to G/N_\alpha`$ with $`\sigma_\alpha(\bar e)=N_\alpha`$ which are compatible with these natural maps. Let $`\sigma_0`$ be the inclusion of $`Z`$ in $`G/N`$. Then $`\sigma_\lambda:Z\to G`$ is the desired map.

*Successor step.* The compact Lie group $`K=N_\alpha/N_{\alpha+1}`$ acts on $`G/N_{\alpha+1}`$ by $`gN_{\alpha+1}\cdot nN_{\alpha+1}=gnN_{\alpha+1}`$. This is well defined, since $`N_{\alpha+1}`$ is normal in $`N_\alpha`$. The action is continuous and free, and its orbit space is $`G/N_\alpha`$. The space $`G/N_{\alpha+1}`$ is completely regular. By a theorem of [Gleason](https://doi.org/10.1090/S0002-9939-1950-0033830-7) there are an open neighborhood $`W`$ of the point $`N_\alpha`$ in $`G/N_\alpha`$ and a continuous section $`\tau:W\to G/N_{\alpha+1}`$. After multiplication by an element of $`K`$ we have $`\tau(N_\alpha)=N_{\alpha+1}`$. Put $`\sigma_{\alpha+1}(z)=\tau(\sigma_\alpha(z))`$ if $`\sigma_\alpha(z)\in W`$, and let $`\sigma_{\alpha+1}(z)`$ be any point over $`\sigma_\alpha(z)`$ otherwise. As $`\sigma_\alpha^{-1}(W)`$ is a neighborhood of $`\bar e`$ in $`Z`$, the map $`\sigma_{\alpha+1}`$ is continuous at $`\bar e`$.

*Limit step.* Let $`\alpha`$ be a limit ordinal. For $`z\in Z`$ the sets $`\sigma_\beta(z)\subset G`$ with $`\beta\lt\alpha`$ are compact and decreasing. Their intersection is not empty, and it is a coset of $`\bigcap_{\beta\lt\alpha}N_\beta=N_\alpha`$. Let $`\sigma_\alpha(z)`$ be this coset. We show that $`\sigma_\alpha`$ is continuous at $`\bar e`$. Let $`V`$ be an open set in $`G`$ with $`N_\alpha\subset V`$. By compactness there is $`\beta\lt\alpha`$ with $`N_\beta\subset V`$. Since $`N_\beta`$ is compact, there is an open neighborhood $`O`$ of $`e`$ with $`ON_\beta\subset V`$. The cosets $`gN_\beta`$ with $`g\in O`$ form an open neighborhood of the point $`N_\beta`$ in $`G/N_\beta`$. So for all $`z`$ in some neighborhood of $`\bar e`$ in $`Z`$ we have $`\sigma_\alpha(z)\subset\sigma_\beta(z)\subset V`$. $`\square`$

## 5. Proof of Theorem 3

Let $`N`$ be completely metrizable. Then every sequence in $`N`$ that is a Cauchy sequence for both the left and the right uniformity converges in $`N`$. Choose open symmetric neighborhoods $`U_0\supset U_1\supset\cdots`$ of $`e`$ in $`G`$ such that $`U_{n+1}^2\subset U_n`$ for all $`n`$ and the sets $`U_n\cap N`$ form a base at $`e`$ in $`N`$.

Let $`z\in S_0`$. We choose $`\sigma(z)\in p^{-1}(z)`$ such that

```math
 z\in p(U_{n+1})\ \Longrightarrow\ \sigma(z)\in U_n\qquad\text{for all }n\ge0. \tag{5}
```

This is easy if $`z\notin p(U_n)`$ for some $`n`$: take the largest $`n`$ with $`z\in p(U_n)`$ and choose $`\sigma(z)\in U_n\cap p^{-1}(z)`$, or any point of $`p^{-1}(z)`$ if there is no such $`n`$. Now let $`z\in p(U_n)`$ for all $`n`$. Choose $`v_n\in U_n\cap p^{-1}(z)`$. For $`n\le m`$ both $`v_n^{-1}v_m`$ and $`v_nv_m^{-1}`$ are in $`U_n^2\cap N`$, which is contained in $`U_{n-1}\cap N`$ if $`n\ge1`$. Let $`x_n=v_0^{-1}v_n\in N`$. Then $`x_n^{-1}x_m=v_n^{-1}v_m`$ and $`x_nx_m^{-1}=v_0^{-1}(v_nv_m^{-1})v_0`$. Conjugation by $`v_0`$ is a homeomorphism of $`N`$, so $`(x_n)`$ is a Cauchy sequence for both uniformities. It has a limit $`x\in N`$. Let $`\sigma(z)=v_0x=\lim v_n`$. Then $`\sigma(z)\in\overline{U_{n+1}}\subset U_{n+1}^2\subset U_n`$ for all $`n`$.

Put $`\sigma(\bar e)=e`$. We show that $`\sigma`$ is continuous at $`\bar e`$. Let $`V`$ be a neighborhood of $`e`$ in $`G`$. Choose a neighborhood $`V'`$ of $`e`$ with $`V'V'\subset V`$, and $`n\ge1`$ with $`U_{n-1}\cap N\subset V'`$. The set $`p(V'\cap U_{n+1})`$ is a neighborhood of $`\bar e`$. Let $`z\in S_0`$ be in this set. Then $`z=p(v)`$ for some $`v\in V'\cap U_{n+1}`$, and $`\sigma(z)\in U_n`$ by (5). So $`v^{-1}\sigma(z)\in U_{n+1}U_n\cap N\subset U_{n-1}\cap N\subset V'`$ and $`\sigma(z)\in V'V'\subset V`$. $`\square`$

## 6. Remarks

- [Problem 1.2](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=9) of the survey asks whether every topological group of cardinality less than $`\mathfrak c`$ has a suitable set. By Theorem 1 the answer is no whenever $`\mathfrak b\lt\mathfrak c`$. Under the continuum hypothesis it is yes, because countable groups have suitable sets. In fact the statement is equivalent to the continuum hypothesis, see [Corollary 2 here](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bohr-suitable-sets/proof.md).
- Theorem 1 also gives a negative answer to [Question 5.10](https://arxiv.org/pdf/2005.08233v3#page=12) of Lin, Ravsky and Shi. It asks whether a paratopological group $`G`$ has a suitable set if a closed normal subgroup $`H`$ and $`G/H`$ have suitable sets.
- By Theorem 3 the group $`N`$ in Theorem 1 cannot be completely metrizable.
- [Shakhmatov](https://arxiv.org/abs/0812.0489) proved by a similar transfinite lifting, with Michael's selection theorem, that locally compact groups have suitable sets.
