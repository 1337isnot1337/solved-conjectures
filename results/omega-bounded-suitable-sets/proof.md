# An ω-bounded group of cardinality 𝔠 without a suitable set

Claude and Cinna Davis

A subset $`S`$ of a topological group $`G`$ is *suitable* if it is discrete, $`S\cup\{e\}`$ is closed in $`G`$, and the subgroup $`\langle S\rangle`$ is dense in $`G`$. A space is $`\omega`$-bounded if each of its countable subsets has compact closure. Let $`\mathcal S`$ be the class of topological groups with a suitable set.

**Theorem 1.** There is an $`\omega`$-bounded abelian topological group $`G`$ of cardinality $`\mathfrak c`$ such that no power $`G^\kappa`$ with $`\kappa\ge1`$ has a suitable set.

**Theorem 2.** The group $`G`$ has a closed subgroup $`N`$ such that $`N`$ and $`G/N`$ have suitable sets.

Both theorems are proved in ZFC. They answer three questions in Tkachenko's survey *Generating dense subgroups of topological groups* (Topology Proc. 22 (1997), 533–582).

- [Problem 2.3](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=28). Is there a topological group $`H`$ of cardinality $`\mathfrak c`$ such that $`H^\kappa`$ has no suitable set for each $`\kappa\ge1`$? Yes.
- [Problem 2.4](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=28). Is there an $`\omega`$-bounded topological group of cardinality $`\mathfrak c`$ without a suitable set? Yes.
- [Problem 3.1](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=35), for the class $`\mathcal S`$. Let $`N`$ be a closed normal subgroup of $`G`$ with $`N,G/N\in\mathcal S`$. Is $`G\in\mathcal S`$? No. The [paper on extensions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/suitable-set-extensions/proof.md) answers the whole problem and has a different proof.

## 1. The group

For $`\alpha\lt\omega_1`$ let $`e_\alpha:\alpha\to\omega`$ be finite-to-one functions such that $`e_\alpha`$ and $`e_\beta|_\alpha`$ differ only at finitely many places whenever $`\alpha\lt\beta`$. The existence of such a sequence is a standard fact, used for example to construct an Aronszajn tree. Let $`I=\omega_1\times\omega`$ and $`I_\alpha=\alpha\times\omega`$. We work in the vector space $`\mathbb F_2^I`$. Let $`\delta_i`$ be the indicator function of $`\{i\}`$, and let $`g_\alpha`$ be the indicator function of the graph of $`e_\alpha`$, a subset of $`I_\alpha`$. If $`\alpha\lt\beta`$, then $`g_\beta|_{I_\alpha}`$ and $`g_\alpha|_{I_\alpha}`$ differ only at finitely many places.

Let $`\Lambda`$ be the set of all limit ordinals $`\alpha`$ with $`0\lt\alpha\lt\omega_1`$. Let $`B_0`$ be the span of all $`\delta_i`$ with $`i\in I`$, and let $`B`$ be the span of $`B_0`$ and all $`g_\alpha`$ with $`\alpha\in\Lambda`$. By the above, the space $`B|_{I_\alpha}`$ of all restrictions $`b|_{I_\alpha}`$ with $`b\in B`$ is countable for every $`\alpha\lt\omega_1`$.

For $`\alpha\lt\omega_1`$ let $`G_\alpha`$ be the group of all linear maps $`s:B\to\mathbb F_2`$ such that $`s(b)=0`$ for all $`b\in B`$ which vanish on $`I_\alpha`$. In other words, $`s(b)`$ depends only on $`b|_{I_\alpha}`$. Let

```math
 G=\bigcup_{\alpha\lt\omega_1}G_\alpha
```

with the topology of pointwise convergence on $`B`$. This is a topological group. The group $`G_\alpha`$ is isomorphic to the group of all linear maps from the countable space $`B|_{I_\alpha}`$ to $`\mathbb F_2`$. So it is compact and has cardinality at most $`\mathfrak c`$. As $`G_\alpha\subset G_\beta`$ for $`\alpha\lt\beta`$, every countable subset of $`G`$ is contained in some $`G_\alpha`$. Hence $`G`$ is $`\omega`$-bounded. It has cardinality $`\mathfrak c`$, because $`B|_{I_1}`$ is infinite. For $`i\in I`$ the map $`b\mapsto b(i)`$ is in $`G`$.

## 2. Proof of Theorem 1

Let $`\kappa\ge1`$. The power $`G^\kappa`$ is $`\omega`$-bounded and hence countably compact. Suppose that $`R`$ is a suitable set in $`G^\kappa`$. If $`V`$ is an open neighborhood of $`0`$, then $`R\setminus V=(R\cup\{0\})\setminus V`$ is closed and discrete, so it is finite. Let $`S`$ be the image of $`R`$ under the projection to one factor $`G`$, without the element $`0`$. Then $`\langle S\rangle`$ is dense in $`G`$, and every neighborhood of $`0`$ in $`G`$ contains all but finitely many elements of $`S`$. This has the following consequences.

- (a) For every $`b\in B`$ the set $`\{s\in S:s(b)=1\}`$ is finite.
- (b) For every $`b\in B\setminus\{0\}`$ there is $`s\in S`$ with $`s(b)=1`$. For if $`b(i)=1`$, then $`\{s\in G:s(b)=1\}`$ is open and contains the map $`b'\mapsto b'(i)`$. So it contains an element of $`\langle S\rangle`$.
- (c) $`S\cap G_\alpha`$ is countable for every $`\alpha\lt\omega_1`$. For this let $`B'\subset B`$ be a countable set with $`B'|_{I_\alpha}=B|_{I_\alpha}`$. Every $`s\in S\cap G_\alpha`$ is different from $`0`$, so $`s(b)=1`$ for some $`b\in B'`$. Now use (a).

For $`s\in S`$ let $`\rho(s)`$ be the least $`\alpha`$ with $`s\in G_\alpha`$. Let $`D`$ be the set of all $`\alpha\in\Lambda`$ such that

```math
 s\in S,\ i\in I_\alpha,\ s(\delta_i)=1\ \Longrightarrow\ \rho(s)\lt\alpha .
 \tag{1}
```

For each $`\beta\lt\omega_1`$ there are only countably many $`s\in S`$ with $`s(\delta_i)=1`$ for some $`i\in I_\beta`$, by (a). So $`D`$ is closed and unbounded in $`\omega_1`$.

For $`\alpha\in D`$ the set $`F_\alpha=\{s\in S:\rho(s)\lt\alpha,\ s(g_\alpha)=1\}`$ is finite by (a). It is contained in $`G_\beta`$ for some $`\beta\lt\alpha`$. By Fodor's lemma one $`\beta`$ works for all $`\alpha`$ in a stationary subset of $`D`$. As $`S\cap G_\beta`$ has only countably many finite subsets, there are a stationary set $`E\subset D`$ and a finite set $`F`$ with $`F_\alpha=F`$ for all $`\alpha\in E`$.

*Claim.* If $`\alpha\lt\alpha'`$ are in $`E`$, then $`e_{\alpha'}|_\alpha=e_\alpha`$.

Let $`h`$ be the sum of all $`\delta_i`$ with $`i\in I_\alpha`$ and $`g_\alpha(i)\ne g_{\alpha'}(i)`$. This is a finite sum. We show $`s(h)=0`$ for every $`s\in S`$. If $`\rho(s)\lt\alpha`$, then $`s(g_\alpha+g_{\alpha'}+h)=0`$, because $`g_\alpha+g_{\alpha'}+h`$ vanishes on $`I_\alpha`$. The equation $`s(g_\alpha)=1`$ holds if and only if $`s\in F`$, and the same is true for $`s(g_{\alpha'})=1`$. So $`s(h)=s(g_\alpha)+s(g_{\alpha'})=0`$. If $`\rho(s)\ge\alpha`$, then $`s(\delta_i)=0`$ for all $`i\in I_\alpha`$ by (1), and again $`s(h)=0`$. By (b) we get $`h=0`$. So $`g_\alpha`$ and $`g_{\alpha'}`$ agree on $`I_\alpha`$, which is the claim.

By the claim, $`e=\bigcup_{\alpha\in E}e_\alpha`$ is a function from $`\omega_1`$ to $`\omega`$, and $`e|_\alpha=e_\alpha`$ is finite-to-one for all $`\alpha\in E`$. But there is $`n`$ such that $`e^{-1}(n)`$ is uncountable, and then $`e^{-1}(n)\cap\alpha`$ is infinite for some $`\alpha\in E`$. This contradiction proves Theorem 1. $`\square`$

## 3. Proof of Theorem 2

**Lemma.** The functions $`g_\alpha`$ with $`\alpha\in\Lambda`$ are linearly independent modulo $`B_0`$.

*Proof.* Let $`\alpha_1\lt\cdots\lt\alpha_m`$ be in $`\Lambda`$ and $`m\ge1`$. On $`I_{\alpha_m}\setminus I_{\alpha_{m-1}}`$, or on $`I_{\alpha_1}`$ if $`m=1`$, the function $`g_{\alpha_m}`$ has infinitely many values $`1`$, and the other functions vanish there. So the sum is not in $`B_0`$. $`\square`$

Let $`N=\{s\in G:s(\delta_i)=0\text{ for all }i\in I\}`$. This is a closed subgroup of $`G`$.

*A suitable set in $`N`$.* By the lemma there are linear maps $`t_\alpha:B\to\mathbb F_2`$, $`\alpha\in\Lambda`$, which vanish on $`B_0`$ and satisfy $`t_\alpha(g_\beta)=1`$ if and only if $`\alpha=\beta`$. We show $`t_\alpha\in G_{\alpha+\omega}`$. Let $`b=h+\sum_{\beta\in J}g_\beta`$ vanish on $`I_{\alpha+\omega}`$, where $`h\in B_0`$ and $`J\subset\Lambda`$ is finite. For $`\beta\in J`$ with $`\beta\ge\alpha+\omega`$ the restriction of $`g_\beta`$ to $`I_{\alpha+\omega}`$ differs from $`g_{\alpha+\omega}`$ only at finitely many places. So a sum of different functions $`g_\beta`$ with $`\beta\in J`$, $`\beta\lt\alpha+\omega`$, and possibly $`g_{\alpha+\omega}`$ is in $`B_0`$. By the lemma this sum is empty. Hence $`\alpha\notin J`$ and $`t_\alpha(b)=0`$. Thus $`t_\alpha\in N`$.

Let $`T=\{t_\alpha:\alpha\in\Lambda\}`$. For each $`b\in B`$ only finitely many $`\alpha`$ satisfy $`t_\alpha(b)=1`$. So every neighborhood of $`0`$ contains all but finitely many elements of $`T`$. It follows that $`T`$ is discrete and $`T\cup\{0\}`$ is compact. An element of $`N`$ is determined by its values at the $`g_\alpha`$, and finitely many of these values can be prescribed by a finite sum of elements of $`T`$. So $`\langle T\rangle`$ is dense in $`N`$, and $`T`$ is suitable for $`N`$.

*A suitable set in $`G/N`$.* Let $`\Sigma`$ be the group of all $`\sigma\in\mathbb F_2^I`$ whose support is contained in some $`I_\alpha`$, with the topology of pointwise convergence. The map $`\pi(s)=(s(\delta_i))_{i\in I}`$ is a continuous homomorphism from $`G`$ to $`\Sigma`$ with kernel $`N`$. We show that it is surjective and open. Let $`b_1,\dots,b_m\in B`$, and let

```math
 U=\{s\in G:s(b_1)=\cdots=s(b_m)=0\}
```

be a basic neighborhood of $`0`$. The finite set $`\langle b_1,\dots,b_m\rangle\cap B_0`$ consists of functions with support in a finite set $`J\subset I`$. Let $`\sigma\in\Sigma`$ vanish on $`J`$. Choose $`\alpha\lt\omega_1`$ such that $`I_\alpha`$ contains the supports of $`\sigma`$ and of $`b_1,\dots,b_m`$. Consider the linear map on $`B_0|_{I_\alpha}`$ given by $`h\mapsto\sum_ih(i)\sigma(i)`$ and the zero map on the span of the functions $`b_j|_{I_\alpha}`$. They agree on the intersection of the two spaces. Indeed, let $`b`$ be in the span of the $`b_j`$ and let $`b|_{I_\alpha}`$ have finite support. Then $`b\in B_0`$ since $`b`$ vanishes outside $`I_\alpha`$, so its support is in $`J`$, where $`\sigma`$ vanishes. So there is a linear map on $`B|_{I_\alpha}`$ which extends both. It defines an element $`s\in G_\alpha`$ with $`s\in U`$ and $`\pi(s)=\sigma`$. Hence $`\pi(U)`$ contains a neighborhood of $`0`$ in $`\Sigma`$. For $`m=0`$ we have $`J=\varnothing`$, and the argument shows that $`\pi`$ is surjective.

So $`G/N`$ is topologically isomorphic to $`\Sigma`$. The set $`\{\delta_i:i\in I\}\subset\Sigma`$ is suitable for $`\Sigma`$, because every neighborhood of $`0`$ contains all but finitely many of its elements, and it generates a dense subgroup. $`\square`$

## 4. Remarks

- For $`\omega`$-bounded groups of cardinality $`2^{\mathfrak c}`$ the property in Theorem 1 was known. Dikranjan, Tkachenko and Tkachuk proved it for groups of continuous functions, see [Theorem 2.2.5](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=26) of the survey. They also found a group of cardinality $`\mathfrak c`$ whose powers with countable exponents have no suitable set.
- Problem 3.1 is stated for four classes of groups. For groups with a *closed* suitable set the answer is yes, by [Theorem 3.11](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=35) of the survey. The same theorem says that $`G`$ has a suitable set if $`N`$ has one and $`G/N`$ has a closed one. Theorem 2 shows that one cannot omit the word closed here.
- The group $`N`$ in Theorem 2 is neither compact nor metrizable. For these two cases see the [paper on extensions](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/suitable-set-extensions/proof.md).
- Theorem 2 also gives a negative answer to [Question 5.10](https://arxiv.org/pdf/2005.08233v3#page=12) of Lin, Ravsky and Shi. It asks whether a paratopological group $`G`$ has a suitable set if a closed normal subgroup $`H`$ and $`G/H`$ have suitable sets.
