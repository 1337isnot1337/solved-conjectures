# Parker vectors of generalised wreath products

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3559)

Let $`G`$ be a permutation group on a finite set. For $`k\ge1`$ let $`P_k(G)`$ be the number of orbits of $`G`$, acting by conjugation, on the $`k`$-cycles that occur in the cycle decomposition of elements of $`G`$. Fixed points count as 1-cycles. The vector $`(P_1(G),P_2(G),\dots)`$ is the *Parker vector* of $`G`$. [Problem 28 on Peter Cameron's page](https://cameroncounts.github.io/web/problems/oldprob_sta.html) asks: "Is it true that, if the factors of a generalized wreath product have pairwise coprime orders, then the Parker vector is independent of the poset used in the construction but depends only on the factors?"

The answer is yes. For every partially ordered set we express the Parker vector through the Parker vectors of the factors. The formula also shows that the condition on the orders is necessary.

**Earlier work.** The case of two factors is known. In his 1998 thesis Gewurz computes the Parker vectors of $`G\times H`$ and $`G\wr H`$ from those of $`G`$ and $`H`$, and notes that they agree if $`|G|`$ and $`|H|`$ are coprime ([*Sui vettori di Parker e concetti correlati*](https://www.academia.edu/45399208/Sui_vettori_di_Parker_e_concetti_correlati), Proposition 1.2.1 and the paragraph after it). By iteration this covers all partially ordered sets that are built from single points by disjoint unions and ordinal sums. The smallest one that is not of this form is the four-element set with $`a\lt c`$, $`b\lt c`$, $`b\lt d`$ and no other relations. An OpenAI Codex session that reviewed an earlier version of this page told us about the thesis. It also suggested the general formula in part 1 of the theorem. The earlier version had only part 2.

## Setting

Let $`I`$ be a finite partially ordered set. For each $`i\in I`$ let $`G_i`$ be a permutation group on a finite nonempty set $`X_i`$. Put $`U(i)=\{j\in I:j\gt i\}`$, and for $`J\subseteq I`$ put $`X_J=\prod_{j\in J}X_j`$, which is a single point if $`J=\emptyset`$. For $`x\in X_I`$ let $`x_J`$ be its projection to $`X_J`$.

The *generalised wreath product* $`W`$ of the groups $`G_i`$ over $`I`$ ([Bailey, Praeger, Rowley and Speed](https://doi.org/10.1112/plms/s3-47.1.69)) consists of all families $`f=(f_i)_{i\in I}`$ of arbitrary functions $`f_i:X_{U(i)}\to G_i`$. It acts on $`X_I`$ by

```math
(xf)_i=x_i\,f_i(x_{U(i)})\qquad(i\in I).
```

This is a permutation group, and different families give different permutations. If no two elements of $`I`$ are comparable, $`W`$ is the direct product in its product action. If $`I`$ is a chain, $`W`$ is the iterated wreath product in its imprimitive action.

A *chain* is a subset of $`I`$ in which any two elements are comparable. The empty set is a chain. For a prime $`p`$ let $`v_p(k)`$ be the exponent of $`p`$ in $`k`$. For a family $`(k_i)_{i\in I}`$ of positive integers put

```math
\Lambda\bigl((k_i)\bigr)=\prod_p p^{m_p},\qquad m_p=\max_{C\subseteq I\text{ a chain}}\ \sum_{i\in C}v_p(k_i).
```

If $`I`$ is a chain, then $`\Lambda((k_i))`$ is the product of the $`k_i`$. If no two elements of $`I`$ are comparable, it is their least common multiple.

Now put

```math
R_k=\sum_{\Lambda((k_i))=k}\ \prod_{i\in I}P_{k_i}(G_i),\qquad
Q_k=\sum_{\prod_ik_i=k}\ \prod_{i\in I}P_{k_i}(G_i),
```

where the sums run over all families $`(k_i)_{i\in I}`$ of positive integers with the given property.

> **Theorem.**
>
> 1. $`P_k(W)=R_k`$ for every $`I`$, all factors $`G_i`$ and all $`k\ge1`$.
> 2. $`P_k(W)=Q_k`$ holds for all $`k`$ if and only if $`|G_i|`$ and $`|G_j|`$ are coprime for any two incomparable elements $`i,j`$ of $`I`$.

So the Parker vector of $`W`$ is always determined by the partially ordered set and the Parker vectors of the factors. The numbers $`Q_k`$ do not depend on the partial order. This gives three consequences.

- If the orders $`|G_i|`$ are pairwise coprime, then $`W`$ has the same Parker vector for every partial order on $`I`$. This answers Cameron's question.
- If two of the orders have a common prime factor, then the partial order without relations does not give the vector $`(Q_k)`$, but every chain does. So the Parker vector is the same for all partial orders on $`I`$ if and only if the orders $`|G_i|`$ are pairwise coprime.
- For a chain there is no condition. So the Parker vector of an iterated wreath product does not depend on the order of the factors. For two factors Cameron attributes this observation to Gilbey, and it is also in the thesis of Gewurz.

For $`C_2`$ and $`C_2`$ we get $`(Q_1,Q_2,Q_3,Q_4)=(1,2,0,1)`$. This is the vector of $`C_2\wr C_2`$, and $`C_2\times C_2`$ has $`(1,3,0,0)`$, as on Cameron's page.

## Parker's formula

For a permutation $`g`$ and a point $`x`$ let $`\lambda(x,g)`$ be the length of the cycle of $`g`$ that contains $`x`$. Parker's lemma, which Cameron quotes, says that $`P_k(G)`$ is the average over $`g\in G`$ of the number of points in $`k`$-cycles of $`g`$. In other words, for a uniformly random $`g\in G`$,

```math
P_k(G)=\sum_x\Pr\bigl(\lambda(x,g)=k\bigr).\tag{1}
```

For completeness, here is a proof. Let $`c`$ be a $`k`$-cycle that occurs in an element of $`G`$, and let $`s`$ be the order of the pointwise stabilizer in $`G`$ of the support of $`c`$. Exactly $`s`$ elements of $`G`$ have $`c`$ as a cycle. An element of $`G`$ fixes $`c`$ under conjugation if and only if it acts on the support as a power of $`c`$. All $`k`$ powers occur, so there are $`ks`$ such elements, and the orbit of $`c`$ has $`|G|/(ks)`$ members. So the number of pairs of an element $`g\in G`$ and a cycle of $`g`$ in this orbit is $`|G|/k`$. Hence the elements of $`G`$ have $`P_k(G)|G|/k`$ cycles of length $`k`$ in total, which contain $`P_k(G)|G|`$ points.

## The cycle through a point

Fix $`x\in X_I`$ and let $`f\in W`$ be uniformly random. Then the elements $`f_i(y)`$, for $`i\in I`$ and $`y\in X_{U(i)}`$, are independent, and each $`f_i(y)`$ is uniform in $`G_i`$.

Call $`J\subseteq I`$ an *up-set* if $`j\in J`$ and $`j'\gt j`$ imply $`j'\in J`$. For an up-set $`J`$ the element $`f`$ acts on $`X_J`$, and we write $`L_J`$ for the length of the cycle through $`x_J`$. Thus $`L_\emptyset=1`$ and $`L_I=\lambda(x,f)`$. The set $`U(i)`$ is an up-set. Put $`M_i=L_{U(i)}`$, let $`y_0=x_{U(i)},y_1,\dots,y_{M_i-1}`$ be the successive points of the cycle through $`x_{U(i)}`$, and define

```math
h_i=f_i(y_0)f_i(y_1)\cdots f_i(y_{M_i-1})\in G_i,\qquad \ell_i=\lambda(x_i,h_i).
```

**Lemma 1.** The elements $`h_i`$, $`i\in I`$, are independent, and $`h_i`$ is uniform in $`G_i`$.

*Proof.* List $`I`$ as $`i_1,\dots,i_n`$ so that larger elements come first. The cycle $`y_0,y_1,\dots`$ used for $`h_{i_r}`$ is determined by $`f_{i_1},\dots,f_{i_{r-1}}`$. Given these functions, $`h_{i_r}`$ is a product of values of $`f_{i_r}`$ at different points. These values are independent and uniform, so $`h_{i_r}`$ is uniform in $`G_{i_r}`$. Hence $`h_{i_r}`$ is uniform and independent of $`(f_{i_1},\dots,f_{i_{r-1}})`$, which determines $`h_{i_1},\dots,h_{i_{r-1}}`$. $`\square`$

**Lemma 2.** Let $`J`$ be an up-set and let $`i\notin J`$ with $`U(i)\subseteq J`$. Then $`M_i`$ divides $`L_J`$, and

```math
L_{J\cup\{i\}}=\operatorname{lcm}(L_J,\,M_i\ell_i).
```

*Proof.* A power $`f^t`$ that fixes $`x_J`$ fixes its projection $`x_{U(i)}`$. So $`M_i`$ divides $`L_J`$. If $`f^t`$ fixes $`x_{U(i)\cup\{i\}}`$, then $`M_i`$ divides $`t`$. The power $`f^{M_i}`$ fixes $`x_{U(i)}`$ and takes $`x_i`$ to $`x_ih_i`$. So $`f^{M_ir}`$ takes $`x_i`$ to $`x_ih_i^r`$, and the cycle through $`x_{U(i)\cup\{i\}}`$ has length $`M_i\ell_i`$. Finally, $`f^t`$ fixes $`x_{J\cup\{i\}}`$ if and only if it fixes both $`x_J`$ and $`x_{U(i)\cup\{i\}}`$. $`\square`$

## Proof of the theorem

**Part 1.** We show that for every up-set $`J`$ and every prime $`p`$

```math
v_p(L_J)=\max_{C\subseteq J\text{ a chain}}\ \sum_{j\in C}v_p(\ell_j).\tag{2}
```

We use induction on $`|J|`$. For $`J=\emptyset`$ both sides are 0. A nonempty up-set has the form $`J\cup\{i\}`$, where $`i`$ is a minimal element of it and $`J`$ is the rest. Then $`J`$ is an up-set that contains $`U(i)`$. By Lemma 2,

```math
v_p(L_{J\cup\{i\}})=\max\bigl(v_p(L_J),\ v_p(L_{U(i)})+v_p(\ell_i)\bigr).
```

By induction, the first number is the maximum in (2) over the chains in $`J\cup\{i\}`$ that do not contain $`i`$. A chain in $`J\cup\{i\}`$ that contains $`i`$ consists of $`i`$ and a chain in $`U(i)`$, because $`i`$ is minimal. So by induction the second number is the maximum over the chains that contain $`i`$. This proves (2).

For $`J=I`$ we get $`\lambda(x,f)=\Lambda((\ell_i))`$. By Lemma 1 the numbers $`\ell_i`$ are independent, and $`\ell_i`$ has the same distribution as $`\lambda(x_i,g_i)`$ for a uniform $`g_i\in G_i`$. By (1) for $`W`$ and for the groups $`G_i`$,

```math
P_k(W)=\sum_{x\in X_I}\ \sum_{\Lambda((k_i))=k}\ \prod_{i\in I}\Pr(\ell_i=k_i)
=\sum_{\Lambda((k_i))=k}\ \prod_{i\in I}\ \sum_{x_i\in X_i}\Pr\bigl(\lambda(x_i,g_i)=k_i\bigr)=R_k.
```

**Part 2, the condition is sufficient.** Suppose that $`|G_i|`$ and $`|G_j|`$ are coprime for all incomparable $`i,j`$. Consider a family $`(k_i)`$ with $`\prod_iP_{k_i}(G_i)\ne0`$. Then $`k_i`$ is the length of a cycle of an element of $`G_i`$, so it divides $`|G_i|`$. For a prime $`p`$ let $`C`$ be the set of all $`i`$ with $`p\mid k_i`$. Any two elements of $`C`$ are comparable, so $`C`$ is a chain and $`m_p=\sum_{i\in I}v_p(k_i)`$. Hence $`\Lambda((k_i))=\prod_ik_i`$ for every family that contributes to $`R_k`$ or $`Q_k`$ for some $`k`$. So $`R_k=Q_k`$ for all $`k`$, and part 1 gives $`P_k(W)=Q_k`$.

**Part 2, the condition is necessary.** Always $`\Lambda((k_i))\le\prod_ik_i`$. Part 1 and the definition of $`Q_k`$ give

```math
\sum_kQ_k\log k-\sum_kP_k(W)\log k=\sum_{(k_i)}\ \Bigl(\prod_{i\in I}P_{k_i}(G_i)\Bigr)\Bigl(\log\prod_ik_i-\log\Lambda((k_i))\Bigr),\tag{3}
```

where all terms on the right are nonnegative. Suppose that a prime $`p`$ divides $`|G_a|`$ and $`|G_b|`$ for two incomparable elements $`a,b`$. By Cauchy's theorem $`G_a`$ and $`G_b`$ contain elements of order $`p`$. These have cycles of length $`p`$, so $`P_p(G_a)`$ and $`P_p(G_b)`$ are positive. Also $`P_1(G_i)\gt0`$ for every $`i`$, because the identity has fixed points. So the family with $`k_a=k_b=p`$ and all other $`k_i=1`$ has a positive coefficient in (3). Its product is $`p^2`$. No chain contains both $`a`$ and $`b`$, so $`\Lambda((k_i))=p`$. Hence (3) is positive, and $`P_k(W)\ne Q_k`$ for some $`k`$. $`\square`$
