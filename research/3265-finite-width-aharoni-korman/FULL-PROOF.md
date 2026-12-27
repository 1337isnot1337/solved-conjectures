# Every poset of finite width has a spine

This note proves the fish bone conjecture of Aharoni and Korman for posets of bounded width and every cardinality. It is stated as [Conjecture 2.2 by R. Aharoni](https://arxiv.org/pdf/2206.02576#page=2) and as [Question 3.1 by L. Hollom](https://arxiv.org/pdf/2411.16844v5#page=8). The case of countable posets is due to [Shan Chenxi](https://doi.org/10.5281/zenodo.25251684), who posted a proof on 15 December 2026.

## 1. Statement

A *spine* of a poset $`P`$ is a chain $`C`$ for which there is a partition of $`P`$ into antichains that all meet $`C`$. The *width* of $`P`$ is finite if some integer bounds the sizes of all antichains.

**Theorem 1.** Every poset of finite width has a spine.

There is no restriction on the cardinality of $`P`$. Aharoni and Korman proved the theorem for width 2, and Shan proved it for countable posets. What is new here is the case of uncountable posets of width at least 3. The proof below includes the countable case.

We write $`x\parallel y`$ if $`x`$ and $`y`$ are incomparable, and $`I(x)=\{y:y\parallel x\}`$, so $`x\notin I(x)`$. Let $`\kappa`$ be an infinite cardinal. For a subset $`T`$ of a poset $`P`$ let

```math
\varphi_P(T)=\{x\in P: |I(x)\cap T|\lt\kappa\}.
```

We call $`T`$ *$`\kappa`$-stable in $`P`$* if $`\varphi_P(T)=T`$. So every element of $`T`$ is incomparable to fewer than $`\kappa`$ elements of $`T`$, and every element of $`P\setminus T`$ is incomparable to at least $`\kappa`$ of them. We say that $`T`$ *$`\kappa`$-attacks* $`x`$ if $`|I(x)\cap T|\ge\kappa`$.

**Theorem 2.** Let $`\kappa`$ be an infinite cardinal. Every poset of finite width has a $`\kappa`$-stable subset.

For $`\kappa=\aleph_0`$ these sets are the maximal tubes of [Hollom's later paper](https://arxiv.org/abs/2607.02500v2). Part I (Sections 2–7) proves Theorem 2. Part II (Sections 8–13) deduces Theorem 1 by induction on $`|P|`$, using Theorem 2 for $`\kappa=|P|`$ and for smaller cardinals.

The axiom of choice is used throughout. All statements have dual versions, in which the order is reversed. The empty set is $`\kappa`$-stable in the empty poset only.

# Part I. Stable sets

## 2. Admissible sets

Fix $`\kappa`$. Let $`P`$ be any poset and $`\varphi=\varphi_P`$. If $`S\subseteq T`$, then $`\varphi(T)\subseteq\varphi(S)`$. Also $`\varphi(S\cup T)=\varphi(S)\cap\varphi(T)`$. A set $`K\subseteq P`$ is *admissible in $`P`$* if $`K\subseteq\varphi(K)`$ and $`K\subseteq\varphi(\varphi(K))`$. In words, for each $`k\in K`$ the set $`I(k)\cap K`$ has fewer than $`\kappa`$ elements, and $`K`$ $`\kappa`$-attacks all but fewer than $`\kappa`$ elements of $`I(k)`$. Stable sets are admissible. If $`|I(x)|\lt\kappa`$, then $`\{x\}`$ is admissible.

**Lemma 3.** If every nonempty subset $`U`$ of $`P`$ has a nonempty subset that is admissible in $`U`$, then $`P`$ has a $`\kappa`$-stable set.

*Proof.* Let $`(L_a)`$ be a chain of admissible sets with union $`L`$, and let $`l\in L_a`$. For $`L_b\supseteq L_a`$ we have $`L_b\subseteq\varphi(L_b)\subseteq\varphi(L_a)`$. So $`L\subseteq\varphi(L_a)`$. Also $`\varphi(L)\subseteq\varphi(L_a)`$. As $`l\in\varphi(\varphi(L_a))`$, the sets $`I(l)\cap L`$ and $`I(l)\cap\varphi(L)`$ have fewer than $`\kappa`$ elements. So $`L`$ is admissible. By Zorn's lemma there is a maximal admissible set $`L`$, possibly empty.

The set $`L_1=\varphi(\varphi(L))\supseteq L`$ is admissible. To see this, apply the monotone map $`\varphi\circ\varphi`$ to $`L\subseteq\varphi(L)`$ and to $`L\subseteq L_1`$. So $`L_1=L`$. Let $`G=\varphi(L)\supseteq L`$. Then $`\varphi(G)=L`$. If $`G=L`$, then $`L`$ is $`\kappa`$-stable.

Otherwise let $`U=G\setminus L`$, and let $`K\ne\varnothing`$ be admissible in $`U`$. Put $`M=L\cup K`$. We have $`L=\varphi(G)\subseteq\varphi(K)`$, so $`\varphi(M)=G\cap\varphi(K)=L\cup\varphi_U(K)`$. Hence $`M\subseteq\varphi(M)`$. Moreover $`\varphi(\varphi(M))=\varphi(L)\cap\varphi(\varphi_U(K))`$. This contains $`K`$, since $`K\subseteq G`$ and $`K`$ is admissible in $`U`$. It contains $`L`$, since $`L\subseteq\varphi(L)`$ and $`L=\varphi(G)\subseteq\varphi(\varphi_U(K))`$. So $`M`$ is admissible, which contradicts the maximality of $`L`$. ∎

## 3. Ends

From now on all posets have finite width. By Dilworth's theorem they are unions of finitely many chains.

A *down-end* is a nonempty chain $`e`$ without least element, and an *up-end* is a nonempty chain without greatest element. The elements of an end are its *terms*. A *tail* of a down-end $`e`$ is a set $`\{x\in e:x\le t\}`$ with $`t\in e`$, and a tail of an up-end is a set $`\{x\in e:x\ge t\}`$. "All low terms" of a down-end means all terms in some tail. An end is a *$`\kappa`$-end* if all its tails have at least $`\kappa`$ elements. An end is *in* a set $`X`$ if one of its tails is contained in $`X`$. For a down-end $`e`$ and an up-end $`z`$ of a poset let

```math
U(e)=\{u:u\ge t\text{ for some }t\in e\},\qquad D(z)=\{u:u\le t\text{ for some }t\in z\}.
```

Two down-ends $`e,f`$ are *equivalent*, $`e\sim f`$, if $`U(e)=U(f)`$. Two up-ends $`y,z`$ are equivalent if $`D(y)=D(z)`$. A down-end and an up-end are never equivalent. Every end is equivalent to each of its tails.

Let $`e`$ be a down-end. We write $`x\lt e`$ if $`x`$ is smaller than all terms of $`e`$, and $`x\parallel e`$ if $`x`$ is incomparable to all low terms. For up-ends we use the dual notation. For down-ends $`e,f`$ we write $`e\lt f`$ if $`t\lt f`$ for some $`t\in e`$, and hence for all low terms $`t`$ of $`e`$.

(3.1) For $`x\in P`$ and a down-end $`e`$ exactly one of $`x\in U(e)`$, $`x\lt e`$, $`x\parallel e`$ holds. Indeed, if $`x\notin U(e)`$ and $`x\not\lt t`$ for some $`t\in e`$, then $`x`$ is incomparable to all terms $`\le t`$. Each of the three relations depends only on the equivalence class of $`e`$.

(3.2) Every set $`X`$ with $`|X|\ge\kappa`$ contains a $`\kappa`$-end. So $`T`$ $`\kappa`$-attacks $`x`$ if and only if there is a $`\kappa`$-end contained in $`T\cap I(x)`$.

*Proof of (3.2).* The set $`X`$ contains a chain $`A`$ with $`|A|\ge\kappa`$. Let $`J`$ be the set of all $`a\in A`$ that have fewer than $`\kappa`$ elements of $`A`$ below them. If $`|J|\ge\kappa`$, then $`J`$ has no greatest element, and $`J`$ is a $`\kappa`$-up-end. If $`|J|\lt\kappa`$, then every $`a\in A\setminus J`$ has at least $`\kappa`$ elements of $`A\setminus J`$ below it, and $`A\setminus J\neq\varnothing`$. So $`A\setminus J`$ is a $`\kappa`$-down-end. ∎

(3.3) If the poset is partitioned into chains $`A_1,\dots,A_w`$ and $`e`$ is a $`\kappa`$-end, then there is $`j`$ such that $`e\cap A_j`$ is a $`\kappa`$-end equivalent to $`e`$. Otherwise for each $`j`$ some tail of $`e`$ has fewer than $`\kappa`$ elements in $`A_j`$, and the smallest of these tails has fewer than $`\kappa`$ elements.

**Lemma 4.** Let $`B`$ be the intersection of an up-closed set $`B_1`$ and a down-closed set $`B_2`$ of a poset $`U`$. Suppose that each $`k\in B`$ has at least $`\kappa`$ elements of $`B`$ below it if $`B_1\ne U`$, and at least $`\kappa`$ elements of $`B`$ above it if $`B_2\ne U`$. Let $`K`$ be $`\kappa`$-stable in $`B`$. Then $`K`$ $`\kappa`$-attacks every $`u\in U\setminus B`$ that is incomparable to some element of $`K`$. If $`B\ne\varnothing`$, then $`K`$ is nonempty and admissible in $`U`$.

*Proof.* Let $`k\in K`$ and $`u\in I(k)\setminus B`$. By symmetry we may assume that $`u\notin B_1`$. An element $`x\in B`$ with $`x\lt k`$ is incomparable to $`u`$, because $`u\lt x`$ gives $`u\lt k`$ and $`u\gt x`$ gives $`u\in B_1`$. So we are done if $`K`$ contains at least $`\kappa`$ elements below $`k`$. Otherwise there is $`v\in B\setminus K`$ with $`v\lt k`$. The set $`I(v)\cap K`$ has at least $`\kappa`$ elements, and all but fewer than $`\kappa`$ of them are comparable to $`k`$. They are not larger than $`k`$, since $`v\lt k`$. So $`K`$ contains at least $`\kappa`$ elements below $`k`$, a contradiction.

If $`B\ne\varnothing`$, then $`\varnothing`$ is not $`\kappa`$-stable in $`B`$, so $`K\ne\varnothing`$. For $`k\in K`$ the set $`I(k)\cap K`$ has fewer than $`\kappa`$ elements, and $`K`$ $`\kappa`$-attacks all elements of $`I(k)\setminus K`$. So $`K`$ is admissible in $`U`$. ∎

The lemma applies to $`U(\tau)`$, $`D(z)`$ and $`U(\tau)\cap D(z)`$, where $`\tau`$ is a $`\kappa`$-down-end and $`z`$ is a $`\kappa`$-up-end, with $`\tau`$ in $`D(z)`$ in the last case. In that case also $`z`$ is in $`U(\tau)`$.

**Lemma 5.** Let $`Q`$ be a poset without $`\kappa`$-up-ends.

1. There is no infinite sequence $`e^0,e^1,\dots`$ of $`\kappa`$-down-ends with $`U(e^0)\supsetneq U(e^1)\supsetneq\cdots`$.
2. $`Q`$ has a $`\kappa`$-stable set.

*Proof.* (1) Suppose there is such a sequence. Some term of $`e^n`$ is not in $`U(e^{n+1})`$, and then no lower term is. So we may replace $`e^n`$ by a tail and assume that $`e^n\cap U(e^{n+1})=\varnothing`$ for all $`n`$. By (3.3) we may pass to a subsequence and assume that all $`e^n`$ are contained in one chain $`A`$. If $`n\lt m`$, $`x\in e^n`$ and $`y\in e^m`$, then $`x\not\ge y`$, since $`U(e^m)\subseteq U(e^{n+1})`$. So $`x\lt y`$. Hence $`\bigcup_ne^n`$ is a chain without greatest element, and each of its tails contains some $`e^n`$. It is a $`\kappa`$-up-end, a contradiction.

(2) We use Lemma 3. Let $`U\subseteq Q`$ be nonempty. If $`|I(x)\cap U|\lt\kappa`$ for some $`x\in U`$, then $`\{x\}`$ is admissible in $`U`$. Otherwise $`U`$ contains a $`\kappa`$-end by (3.2), and it is a down-end. By (1) there is a $`\kappa`$-down-end $`e`$ in $`U`$ for which $`U(e)`$, taken in $`U`$, is minimal. Let $`u\in U(e)`$. If $`|I(u)\cap U(e)|\ge\kappa`$, then this set contains a $`\kappa`$-down-end $`f`$. We have $`U(f)\subseteq U(e)`$, so $`U(f)=U(e)\ni u`$ by minimality. So $`u`$ is comparable to a term of $`f`$, a contradiction. Hence $`U(e)`$ is $`\kappa`$-stable in itself, and it is admissible in $`U`$ by Lemma 4. ∎

**Lemma 6 (cutting at an end).** Let $`T`$ be $`\kappa`$-stable in $`Q`$, and let $`f`$ be a $`\kappa`$-end contained in $`T`$.

1. No element of $`T`$ is incomparable to $`f`$.
2. If $`f`$ is a down-end and $`Q^-(f)=\{v\in Q:v\lt f\}`$, or if $`f`$ is an up-end and $`Q^-(f)=D(f)`$, then $`T\cap Q^-(f)`$ is $`\kappa`$-stable in $`Q^-(f)`$.
3. If $`f`$ is a down-end, then $`T\cap U(f)`$ is $`\kappa`$-stable in $`U(f)`$. If moreover $`S`$ is $`\kappa`$-stable in $`Q^-(f)`$, then $`(T\cap U(f))\cup S`$ is $`\kappa`$-stable in $`Q`$.

*Proof.* (1) An element $`t\in T`$ with $`t\parallel f`$ would be incomparable to at least $`\kappa`$ elements of $`T`$.

(2) Let $`v\in Q^-(f)`$ and $`t\in T\cap I(v)`$. If $`t\notin Q^-(f)`$, then by (1) and (3.1) $`t\in U(f)`$ if $`f`$ is a down-end, and $`t`$ is larger than all terms of $`f`$ if $`f`$ is an up-end. In both cases $`t\gt v`$, a contradiction. So $`I(v)\cap T=I(v)\cap T\cap Q^-(f)`$, and the claim follows.

(3) In the same way $`I(v)\cap T=I(v)\cap T\cap U(f)`$ for $`v\in U(f)`$, which gives the first claim. Let $`T'=(T\cap U(f))\cup S`$ and $`v\in Q`$. If $`v\parallel f`$, then $`v\notin T'`$, and $`T'`$ $`\kappa`$-attacks $`v`$ because $`f\subseteq T'`$. Every element of $`Q^-(f)`$ is smaller than every element of $`U(f)`$. So $`I(v)\cap T'`$ is $`I(v)\cap S`$ if $`v\lt f`$, and $`I(v)\cap T\cap U(f)`$ if $`v\in U(f)`$. In both cases it has fewer than $`\kappa`$ elements if and only if $`v\in T'`$. ∎

## 4. The setting for Theorem 2

We prove Theorem 2 by induction on the width, for posets of all cardinalities. For width at most 1 the whole poset is $`\kappa`$-stable. Let $`w\ge2`$, and suppose that every poset of width less than $`w`$ has a $`\kappa`$-stable set. By Lemma 3 it suffices to show that every nonempty poset $`U`$ of width at most $`w`$ has a nonempty admissible subset. Suppose that $`U`$ is a counterexample.

Consider the graph on $`U`$ in which incomparable elements are adjacent, and let $`U'`$ be one of its components. If $`K\subseteq U'`$ is admissible in $`U'`$, then it is admissible in $`U`$, because $`I(k)\subseteq U'`$ for $`k\in K`$. So $`U'`$ is a counterexample too, and we may assume that the graph is connected. This gives:

(4.1) $`U`$ is not the union of two nonempty disjoint sets $`L,R`$ such that every element of $`L`$ is smaller than every element of $`R`$.

By Lemma 4, for all $`\kappa`$-down-ends $`\tau`$ and $`\kappa`$-up-ends $`z`$ of $`U`$:

(4.2) $`U(\tau)`$, $`D(z)`$ and, if $`\tau`$ is in $`D(z)`$, $`U(\tau)\cap D(z)`$ have no $`\kappa`$-stable sets. In particular they have width $`w`$, and by Lemma 5 $`U(\tau)`$ contains a $`\kappa`$-up-end.

(4.3) There are no $`x\in U`$, $`\kappa`$-down-end $`\tau`$ and $`\kappa`$-up-end $`z`$ with $`\tau`$ in $`D(z)`$, $`x\parallel\tau`$ and $`x\parallel z`$. Otherwise we may pass to tails and assume that $`x`$ is incomparable to all terms of $`\tau`$ and $`z`$. Let $`b\in U(\tau)\cap D(z)`$, say $`t\le b\le t'`$ with $`t\in\tau`$ and $`t'\in z`$. If $`x\le b`$, then $`x\le t'`$. If $`x\ge b`$, then $`x\ge t`$. So $`U(\tau)\cap D(z)\subseteq I(x)`$ has width less than $`w`$, a contradiction to (4.2).

We call a $`\kappa`$-down-end $`e`$ of $`U`$ *guarded* if $`x\parallel e`$ for some $`x\in U`$. Let $`x\in U`$. We have $`|I(x)|\ge\kappa`$, since otherwise $`\{x\}`$ is admissible. So $`I(x)`$ contains a $`\kappa`$-end. The assumptions on $`U`$ are symmetric under reversing the order. So we may assume that $`U`$ has a guarded $`\kappa`$-down-end.

**Lemma 7.** Let $`e`$ be a guarded $`\kappa`$-down-end of $`U`$. Then there is a term $`t`$ of $`e`$ such that $`t\in D(y)`$ for every $`\kappa`$-up-end $`y`$ in $`U(e)`$.

*Proof.* First we show:

(a) Let $`g`$ be a $`\kappa`$-down-end of $`U`$, let $`x\in U`$ be incomparable to all terms of $`g`$, and let $`s\in g`$. Then no $`\kappa`$-up-end $`y`$ in $`U(g)`$ satisfies $`y\lt s`$, by which we mean that all its terms are smaller than $`s`$. Otherwise $`x\not\le t`$ for all $`t\in y`$, and $`x\not\ge t`$ for all high terms $`t`$ of $`y`$ because they are in $`U(g)`$. So $`x\parallel y`$. As $`g`$ is in $`D(y)`$, this contradicts (4.3).

Let $`x\parallel e`$. We may replace $`e`$ by a tail and assume that $`x`$ is incomparable to all terms of $`e`$. Suppose that the lemma fails. Then for every $`m\in e`$ there is a $`\kappa`$-up-end $`y(m)`$ in $`U(e)`$ with $`m\notin D(y(m))`$. By (a) not all terms of $`y(m)`$ are smaller than $`m`$. So all high terms of $`y(m)`$ are incomparable to $`m`$. We may assume that this holds for all terms, that $`y(m)\subseteq U(e)`$, and by (3.3) that $`y(m)`$ is contained in a chain $`A(m)`$ of a fixed finite partition of $`U`$ into chains. There are a chain $`A`$ and a set $`M\subseteq e`$ that contains arbitrarily low terms of $`e`$ with $`A(m)=A`$ for all $`m\in M`$.

Choose $`m_0\in M`$, a term $`p_0`$ of $`y(m_0)`$, and let $`Y_0`$ be the tail of $`y(m_0)`$ that starts with $`p_0`$. Given $`Y_r\subseteq U(e)\cap A`$ with least element $`p_r`$, choose $`m_{r+1}\in M`$ with $`m_{r+1}\lt m_r`$ and $`m_{r+1}\lt p_r`$. Every term $`t`$ of $`y(m_{r+1})`$ is incomparable to $`m_{r+1}`$, so $`t\not\ge p_r`$, and $`t\lt p_r`$ since both are in $`A`$. Let $`Y_{r+1}`$ be the tail of $`y(m_{r+1})`$ that starts with some term $`p_{r+1}`$.

So $`G=\bigcup_{r\lt\omega}Y_r`$ is a chain in $`U(e)`$ without least element, and $`Y_{r+1}\lt p_r`$ for all $`r`$. Each tail of $`G`$ contains some $`Y_r`$, so $`G`$ is a $`\kappa`$-down-end. All terms of $`Y_r`$ are incomparable to $`m_r`$. If $`m_0`$ were smaller than some $`t\in Y_r`$, then $`m_r\le m_0\lt t`$, a contradiction. By (3.1), $`m_0\parallel G`$ or $`m_0\in U(G)`$.

Suppose that $`m_0\parallel G`$. Then $`m_0`$ is incomparable to all terms of a tail $`g`$ of $`G`$. There is $`r`$ with $`p_r\in g`$ and $`Y_{r+1}\subseteq g`$. The $`\kappa`$-up-end $`Y_{r+1}`$ is in $`U(g)`$ and $`Y_{r+1}\lt p_r`$, which contradicts (a) for $`g`$ and $`m_0`$.

So $`m_0\in U(G)`$, say $`m_0\ge t`$ with $`t\in Y_r`$. Then $`Y_{r+1}\lt p_r\le t\le m_0`$. As $`Y_{r+1}`$ is in $`U(e)`$, this contradicts (a) for $`e`$ and $`x`$. ∎

**Lemma 8.** Let $`\tau`$ be a guarded $`\kappa`$-down-end of $`U`$. Then there is a $`\kappa`$-up-end $`z`$ in $`U(\tau)`$ such that every $`\kappa`$-up-end $`y`$ in $`U(\tau)\cap D(z)`$ is equivalent to $`z`$.

*Proof.* By (4.2) there are $`\kappa`$-up-ends in $`U(\tau)`$. If no such $`z`$ exists, then there are $`\kappa`$-up-ends $`y^0,y^1,\dots`$ in $`U(\tau)`$ with $`D(y^0)\supsetneq D(y^1)\supsetneq\cdots`$. We may replace each $`y^n`$ by a tail and assume that $`y^n\subseteq U(\tau)\setminus D(y^{n+1})`$. By (3.3) we may pass to a subsequence and assume that all $`y^n`$ are in one chain $`A`$. If $`n\lt m`$, $`s\in y^n`$ and $`t\in y^m`$, then $`s\not\le t`$, since $`D(y^m)\subseteq D(y^{n+1})`$. So $`t\lt s`$. Hence $`G=\bigcup_ny^n`$ is a $`\kappa`$-down-end contained in $`U(\tau)`$.

Since $`\tau`$ is guarded, there is $`x\notin U(\tau)`$. So $`U(G)\subseteq U(\tau)`$ is not $`U`$. If $`G`$ were not guarded, then $`U`$ would be the disjoint union of $`\{u:u\lt G\}\neq\varnothing`$ and $`U(G)`$ by (3.1), which contradicts (4.1). So $`G`$ is guarded, and by Lemma 7 there is a term $`t`$ of $`G`$ that is in $`D(y)`$ for all $`\kappa`$-up-ends $`y`$ in $`U(G)`$. Let $`t\in y^n`$. Then $`t\in D(y^{n+1})`$, a contradiction. ∎

Fix a guarded $`\kappa`$-down-end $`\tau`$ and $`z`$ as in Lemma 8. We may assume that all terms of $`z`$ are in $`U(\tau)`$. Then $`\tau`$ is in $`D(z)`$. Let

```math
B=U(\tau)\cap D(z),\qquad B_t=\{b\in B:b\lt t\}\quad(t\in z).
```

Each $`B_t`$ is down-closed in $`B`$, and $`B=\bigcup_tB_t`$. By the choice of $`z`$, each $`\kappa`$-up-end $`y`$ in $`B`$ satisfies $`D(y)=D(z)\supseteq B`$. So for all $`t\in z`$ and all $`u\in B`$,

(4.4) $`B_t`$ contains no $`\kappa`$-up-end, and $`I(u)\cap B`$ contains no $`\kappa`$-up-end.

By (4.4) and Lemma 5 every subset of $`B_t`$ has a $`\kappa`$-stable set. If a $`\kappa`$-down-end $`e`$ in $`B`$ has a term in $`B_t`$, then all lower terms that belong to $`B`$ are in $`B_t`$ too.

**Lemma 9.** For every $`t\in z`$ there is a $`\kappa`$-down-end contained in $`B\setminus B_t`$.

*Proof.* Otherwise every $`\kappa`$-down-end in $`B`$ has a tail in $`B_t`$. If $`e,f`$ are such ends and $`U(f)\cap B\subsetneq U(e)\cap B`$, then $`U(f)\cap B_t\subsetneq U(e)\cap B_t`$, because low terms of $`e`$ are in $`B_t`$ and not in $`U(f)`$. By (4.4) and Lemma 5(1), applied to $`B_t`$, there is a $`\kappa`$-down-end $`e`$ in $`B`$ for which $`U(e)\cap B`$ is minimal. Here we use that $`\tau`$ is a $`\kappa`$-down-end in $`B`$, so that such ends exist. Let $`B'=U(e)\cap D(z)`$. As $`e`$ is in $`U(\tau)`$, we have $`B'\subseteq B`$. Let $`u\in B'`$ and suppose that $`|I(u)\cap B'|\ge\kappa`$. By (4.4) this set contains a $`\kappa`$-down-end $`f`$. Then $`U(f)\cap B\subseteq U(e)\cap B`$, so $`U(f)\cap B=U(e)\cap B\ni u`$, a contradiction. So $`B'`$ is $`\kappa`$-stable in itself. This contradicts (4.2) for $`e`$ and $`z`$. ∎

**Lemma 10.**

1. There is a sequence $`z_0\lt z_1\lt\cdots`$ of terms of $`z`$ such that every term of $`z`$ is smaller than some $`z_n`$.
2. For every $`t\in z`$ there is $`t'\in z`$ with $`t'\ge t`$ such that $`t\lt e`$ for every $`\kappa`$-down-end $`e\subseteq B\setminus B_{t'}`$.

*Proof.* We first show:

(b) Let $`t_0\le t_1\le\cdots`$ be terms of $`z`$, and let $`e^n\subseteq B\setminus B_{t_n}`$ be $`\kappa`$-down-ends with $`e^n\subseteq B_{t_{n+1}}`$ for all $`n`$. Then there is an infinite set $`N`$ such that every $`b\in B`$ is smaller than all terms of $`e^n`$ for all large $`n\in N`$.

By (3.3) there are an infinite set $`N`$ and a chain $`A`$ such that for $`n\in N`$ the set $`e^n\cap A`$ is a $`\kappa`$-end equivalent to $`e^n`$. Let $`n\lt m`$ be in $`N`$, $`x\in e^n\cap A`$ and $`y\in e^m\cap A`$. Then $`x\lt t_{n+1}\le t_m`$ and $`y\not\lt t_m`$. So $`x\lt y`$. Hence $`Y=\bigcup_{n\in N}(e^n\cap A)`$ is a $`\kappa`$-up-end in $`B`$, and $`D(Y)=D(z)\supseteq B`$. Let $`b\in B`$, say $`b\le x`$ with $`x\in e^n\cap A`$. Let $`m\gt n`$ be in $`N`$. Then $`b\lt y`$ for all $`y\in e^m\cap A`$, and hence for all $`y\in e^m`$, because $`e^m\cap A`$ contains arbitrarily low terms of $`e^m`$. This proves (b).

(1) Choose $`t_0\in z`$. Given $`t_n`$, choose $`e^n`$ by Lemma 9 for $`t_n`$, and then $`t_{n+1}\in z`$ larger than $`t_n`$ and than some term $`s`$ of $`e^n`$. Replace $`e^n`$ by its tail of terms $`\le s`$. By (b) every term $`b`$ of $`z`$ is smaller than the terms of some $`e^n`$, and so $`b\lt t_{n+1}`$. Let $`z_n=t_n`$.

(2) Suppose that this fails for $`t`$. Let $`t_0=\max(t,z_0)`$. Given $`t_n`$, there is a $`\kappa`$-down-end $`e^n\subseteq B\setminus B_{t_n}`$ with $`t\not\lt e^n`$. This remains true for every tail of $`e^n`$. As before we choose $`t_{n+1}\in z`$ and pass to a tail with $`e^n\subseteq B_{t_{n+1}}`$. Then (b) for $`b=t`$ gives a contradiction. ∎

We write $`B_n`$ for $`B_{z_n}`$. So $`B_0\subseteq B_1\subseteq\cdots`$ and $`B=\bigcup_nB_n`$. By Lemma 10 there is a nondecreasing function $`\mu:\mathbb N\to\mathbb N`$ with $`\mu(n)\ge n`$ and

(4.5) $`z_n\lt e`$ for every $`\kappa`$-down-end $`e\subseteq B\setminus B_{\mu(n)}`$.

## 5. Changing a stable set below an end

For a $`\kappa`$-down-end $`h\subseteq B`$ let $`B^-(h)=\{v\in B:v\lt h\}`$. It is contained in some $`B_n`$. So its subsets have $`\kappa`$-stable sets and it contains no $`\kappa`$-up-ends. We say that a set $`T`$ *reaches* a $`\kappa`$-end $`\lambda`$ if $`T`$ contains a $`\kappa`$-end equivalent to $`\lambda`$.

**Lemma 11.** Let $`\lambda\subseteq B`$ be a $`\kappa`$-down-end. There is a term $`\lambda^*`$ of $`\lambda`$ with the following property. Let $`h\subseteq B`$ be a $`\kappa`$-down-end with $`\lambda\lt h`$ that has a term smaller than $`\lambda^*`$. Then $`B^-(h)`$ has a $`\kappa`$-stable set that reaches $`\lambda`$.

*Proof.* Let $`X`$ be the set of all $`\kappa`$-down-ends $`x\subseteq U(\lambda)\cap B`$ with $`s\parallel x`$ for all low terms $`s`$ of $`\lambda`$. Let $`U`$ be partitioned into chains $`A_1,\dots,A_w`$.

(a) If $`x,y\in X`$ are contained in the same chain $`A_j`$, then $`x\sim y`$. Let $`q\in x`$. As $`q\in U(\lambda)`$, we have $`q\ge s`$ for all low terms $`s`$ of $`\lambda`$. If all terms of $`y`$ were $`\ge q`$, they would be $`\ge s`$ for all low terms $`s`$ of $`\lambda`$, which contradicts $`s\parallel y`$. So $`q`$ is larger than some term of $`y`$. Hence $`U(x)\subseteq U(y)`$, and by symmetry $`x\sim y`$.

By (3.3) every $`x\in X`$ is equivalent to some $`x'\in X`$ that is contained in one of the chains $`A_j`$. So $`X`$ contains at most $`w`$ equivalence classes. By (3.1) there is a term $`\lambda^*`$ of $`\lambda`$ such that $`\lambda^*\parallel x`$ for all $`x\in X`$.

Let $`h`$ be as in the lemma. Let $`V=U(\lambda)\cap B^-(h)`$. As $`\lambda\lt h`$, a tail of $`\lambda`$ is contained in $`V`$, and we may assume that $`\lambda\subseteq V`$ after fixing $`\lambda^*`$. The set $`V\subseteq B^-(h)`$ has a $`\kappa`$-stable set $`S`$.

(b) $`S`$ reaches $`\lambda`$. Suppose not. Then some tail of $`\lambda`$ has fewer than $`\kappa`$ elements in $`S`$, since otherwise $`S\cap\lambda`$ is a $`\kappa`$-end equivalent to $`\lambda`$. So the set $`E=\lambda\setminus S`$ contains arbitrarily low terms of $`\lambda`$. For $`s\in E`$ the set $`S`$ $`\kappa`$-attacks $`s`$. Since $`V`$ contains no $`\kappa`$-up-end, there is a $`\kappa`$-down-end $`x(s)\subseteq S\cap I(s)`$. By (3.3) we may assume that it is contained in one of the chains $`A_j`$, and after replacing $`E`$ by a subset that still contains arbitrarily low terms of $`\lambda`$ we may assume that $`j`$ does not depend on $`s`$.

If $`x\subseteq S`$ is any $`\kappa`$-down-end, then $`x\subseteq U(\lambda)`$ and $`x\not\sim\lambda`$. So some term of $`\lambda`$ is not in $`U(x)`$, and then no lower term is. By (3.1), either $`s\lt x`$ for all low terms $`s`$ of $`\lambda`$, or $`s\parallel x`$ for all low terms $`s`$ of $`\lambda`$. In the second case $`x\in X`$.

We claim that $`S`$ contains some $`x\in X`$. Suppose that no $`x(s)`$ with $`s\in E`$ is in $`X`$. Let $`x=\bigcup_{s\in E}x(s)\subseteq S\cap A_j`$. Let $`s\in E`$ and $`q\in x(s)`$. For all sufficiently low $`s'\in E`$ we have $`s'\lt x(s)`$. If $`q'\in x(s')`$ and $`q'\ge q`$, then $`q'\gt s'`$, a contradiction. So $`x(s')\lt q`$. Hence $`x`$ has no least element, and each of its tails contains some $`x(s')`$. So $`x`$ is a $`\kappa`$-down-end. If $`s\lt x`$ held for all low terms $`s`$ of $`\lambda`$, it would hold for some $`s\in E`$, which contradicts $`x(s)\subseteq I(s)`$. So $`x\in X`$.

Let $`x\in X`$ be contained in $`S`$. Then $`\lambda^*\parallel x`$. But $`x\subseteq B^-(h)`$, so all terms of $`x`$ are smaller than a term of $`h`$ that is smaller than $`\lambda^*`$. This contradiction proves (b).

Let $`S_0`$ be a $`\kappa`$-stable set of $`B^-(\lambda)\subseteq B^-(h)`$. We show that $`S\cup S_0`$ is $`\kappa`$-stable in $`B^-(h)`$. Let $`v\in B^-(h)`$. If $`v\parallel\lambda`$, then $`v\notin S\cup S_0`$, and $`S`$ $`\kappa`$-attacks $`v`$ by (b). If $`v\lt\lambda`$, then $`v`$ is smaller than all elements of $`S`$, so $`I(v)\cap(S\cup S_0)=I(v)\cap S_0`$, which has fewer than $`\kappa`$ elements if and only if $`v\in S_0`$. If $`v\in U(\lambda)`$, then $`v\in V`$ and $`v`$ is larger than all elements of $`S_0`$, so $`I(v)\cap(S\cup S_0)=I(v)\cap S`$, which has fewer than $`\kappa`$ elements if and only if $`v\in S`$. ∎

For each $`\kappa`$-down-end $`\lambda\subseteq B`$ fix $`\lambda^*`$ as in Lemma 11. Let $`N_\lambda`$ be the set of all $`\kappa`$-down-ends $`h\subseteq B`$ such that $`h\sim\lambda`$, or $`\lambda\lt h`$ and $`h`$ has a term smaller than $`\lambda^*`$. This set is closed under equivalence.

**Lemma 12.** Let $`g\subseteq B`$ be a $`\kappa`$-down-end, let $`T`$ be $`\kappa`$-stable in $`B^-(g)`$, let $`f\subseteq T`$ be a $`\kappa`$-down-end, and let $`f\in N_\lambda`$. Then $`B^-(g)`$ has a $`\kappa`$-stable set that reaches $`\lambda`$.

*Proof.* If $`f\sim\lambda`$, then $`T`$ is such a set. Otherwise $`B^-(f)`$ has a $`\kappa`$-stable set $`S`$ that reaches $`\lambda`$, by Lemma 11. Since $`f\subseteq B^-(g)`$, we have $`\{v\in B^-(g):v\lt f\}=B^-(f)`$. By Lemma 6(3) the set $`(T\cap U(f))\cup S`$ is $`\kappa`$-stable in $`B^-(g)`$. ∎

## 6. Bands and compactness

Let $`a_0=0`$. Given $`a_n`$, let $`e^{(n)}\subseteq B\setminus B_{\mu(a_n)}`$ be a $`\kappa`$-down-end, which exists by Lemma 9. After passing to a tail we have $`e^{(n)}\subseteq B_{b_n}`$ for some $`b_n`$. Let $`c_n=\mu(b_n)`$ and $`a_{n+1}=\mu(c_n)`$. Since $`B_{\mu(a_n)}`$ does not contain $`B_{b_n}`$, we have $`a_n\le\mu(a_n)\lt b_n\le c_n\le a_{n+1}`$. Let $`E_n`$ be the set of all $`\kappa`$-down-ends contained in $`B_{c_n}\setminus B_{a_n}`$. So $`e^{(n)}\in E_n`$.

(6.1) If $`h\subseteq B\setminus B_{a_{n+1}}`$ is a $`\kappa`$-down-end, in particular if $`h\in E_{n+1}`$, then $`z_{c_n}\lt h`$ by (4.5). So $`B_{c_n}\subseteq B^-(h)`$, and $`\lambda\lt h`$ for all $`\lambda\in E_n`$.

(6.2) Let $`h\in E_{n+1}`$, and let $`T`$ be $`\kappa`$-stable in $`B^-(h)`$. Then $`T`$ contains a $`\kappa`$-down-end $`f\in E_n`$.

*Proof of (6.2).* Let $`e=e^{(n)}`$. By (6.1), $`e\subseteq B^-(h)`$. If all tails of $`e`$ have at least $`\kappa`$ elements in $`T`$, then $`f=e\cap T`$ is as required. Otherwise some $`s\in e`$ is not in $`T`$, and $`T`$ $`\kappa`$-attacks $`s`$. As $`B^-(h)`$ contains no $`\kappa`$-up-end, there is a $`\kappa`$-down-end $`f\subseteq T\cap I(s)`$. If $`f`$ had no term in $`B_{c_n}=B_{\mu(b_n)}`$, then $`s\lt z_{b_n}\lt f`$ by (4.5), a contradiction. So we may pass to a tail and assume that $`f\subseteq B_{c_n}`$. If $`f`$ had a term $`q`$ in $`B_{a_n}`$, then $`q\lt z_{a_n}\lt s`$ by (4.5) for $`e`$, a contradiction. So $`f\in E_n`$. ∎

**Lemma 13.** For every $`n`$ there is a finite set $`F_n\subseteq E_n`$ with $`E_n\subseteq\bigcup_{\lambda\in F_n}N_\lambda`$.

*Proof.* Let $`U`$ be partitioned into chains $`A_1,\dots,A_w`$, and let $`E_n^j`$ be the set of all $`e\in E_n`$ that are contained in $`A_j`$. By (3.3) every element of $`E_n`$ is equivalent to an element of some $`E_n^j`$. So it suffices to cover each $`E_n^j`$ by finitely many sets $`N_\lambda`$. Fix $`j`$, and let $`\mathcal E=E_n^j\ne\varnothing`$.

For $`e,f\in\mathcal E`$ we have $`U(e)\subseteq U(f)`$ or $`U(f)\subseteq U(e)`$. If $`U(e)\subsetneq U(f)`$, then some term of $`f`$ is not in $`U(e)`$. As $`A_j`$ is a chain, this term is smaller than all terms of $`e`$, so $`f\lt e`$. Moreover:

(i) By (4.4) and Lemma 5(1), applied to $`B_{c_n}`$, every nonempty subset of $`\mathcal E`$ has an element $`e`$ with smallest $`U(e)`$.

(ii) Let $`\mathcal G\subseteq\mathcal E`$ be nonempty without an element $`e`$ with largest $`U(e)`$. Then $`G=\bigcup\mathcal G`$ is in $`\mathcal E`$, and $`U(G)=\bigcup_{e\in\mathcal G}U(e)`$. Indeed, let $`q\in e\in\mathcal G`$. There is $`f\in\mathcal G`$ with $`U(e)\subsetneq U(f)`$, so a tail of $`f`$ is below $`q`$. Hence $`G`$ is a $`\kappa`$-down-end. It is contained in $`A_j\cap B_{c_n}\setminus B_{a_n}`$.

For $`e\in\mathcal E`$ let $`\mathcal J(e)=\{f\in\mathcal E:U(f)\subseteq U(e)\}`$. We claim that each $`\mathcal J(e)`$ is covered by finitely many sets $`N_\lambda`$ with $`\lambda\in\mathcal E`$. Suppose not. By (i) there is $`e`$ with smallest $`U(e)`$ for which this fails. Let $`\mathcal G=\{f\in\mathcal E:U(f)\subsetneq U(e)\}`$. If $`\mathcal G=\varnothing`$, then $`\mathcal J(e)\subseteq N_e`$. If $`\mathcal G`$ has an element $`f`$ with largest $`U(f)`$, then $`\mathcal J(e)\subseteq\mathcal J(f)\cup N_e`$. Both contradict the choice of $`e`$. Otherwise let $`G=\bigcup\mathcal G\in\mathcal E`$ as in (ii). We have $`U(G)\subseteq U(e)`$, and $`G\notin\mathcal G`$ because $`\mathcal G`$ has no element with largest $`U`$. So $`U(G)=U(e)`$. Hence $`e^*\in U(G)`$, and there is $`f\in\mathcal G`$ with a term smaller than $`e^*`$. Let $`f'\in\mathcal G`$ with $`U(f)\subseteq U(f')`$. Then $`f'`$ has a term smaller than $`e^*`$, and $`e\lt f'`$. So $`f'\in N_e`$. Therefore $`\mathcal J(e)\subseteq\mathcal J(f)\cup N_e`$, a contradiction. This proves the claim.

If $`\mathcal E`$ has an element $`e`$ with largest $`U(e)`$, then $`\mathcal E=\mathcal J(e)`$ and we are done. Otherwise $`\bigcup\mathcal E\in\mathcal E`$ by (ii), and it is such an element, a contradiction. ∎

**Lemma 14.** For every $`n`$ and $`h\in E_{n+1}`$ there is $`\lambda\in F_n`$ such that $`\lambda\lt h`$ and $`B^-(h)`$ has a $`\kappa`$-stable set that reaches $`\lambda`$.

*Proof.* The set $`B^-(h)`$ has a $`\kappa`$-stable set $`T`$. By (6.2) there is $`f\in E_n`$ contained in $`T`$, and $`f\in N_\lambda`$ for some $`\lambda\in F_n`$. By (6.1) $`\lambda\lt h`$. Now apply Lemma 12. ∎

## 7. End of the proof of Theorem 2

For $`\lambda\in F_n`$ and $`h\in F_{n+1}`$ write $`\lambda\to h`$ if $`\lambda`$ and $`h`$ are as in Lemma 14. Every $`F_N`$ is nonempty since $`E_N`$ is. Starting with an element of $`F_N`$ and using Lemma 14 repeatedly, we get for every $`N`$ a sequence $`\lambda^0\to\lambda^1\to\dots\to\lambda^N`$ with $`\lambda^n\in F_n`$ for all $`n`$. As the sets $`F_n`$ are finite, Kőnig's lemma gives an infinite sequence $`\lambda^0\to\lambda^1\to\cdots`$ with $`\lambda^n\in F_n`$ for all $`n`$.

For each $`n`$ let $`T_n`$ be a $`\kappa`$-stable set of $`B^-(\lambda^{n+1})`$ that contains a $`\kappa`$-down-end $`f^n\sim\lambda^n`$. By Lemma 6(3) the set $`S_n=T_n\cap U(\lambda^n)`$ is $`\kappa`$-stable in

```math
V_n=\{v\in B:v\in U(\lambda^n),\ v\lt\lambda^{n+1}\},
```

and $`f^n\subseteq S_n`$. Let $`W=U(\lambda^0)\cap D(z)`$. Since $`\lambda^0\subseteq B`$, we have $`W\subseteq B`$, and $`\lambda^0`$ is in $`D(z)`$. We show that $`S=\bigcup_nS_n`$ is $`\kappa`$-stable in $`W`$. This contradicts (4.2) and proves Theorem 2.

Since $`\lambda^n\lt\lambda^{n+1}`$ for all $`n`$, every $`v\lt\lambda^n`$ satisfies $`v\lt\lambda^m`$ for all $`m\ge n`$, and $`U(\lambda^m)\subseteq U(\lambda^n)`$ for $`m\ge n`$. So $`S\subseteq W`$. If $`m\lt n`$, then every element of $`V_m`$ is smaller than $`\lambda^n`$, and hence smaller than every element of $`U(\lambda^n)`$.

Let $`v\in W`$. Then $`v\in B_{c_n}`$ for some $`n`$, and $`v\lt\lambda^{n+1}`$ by (6.1). Also $`v\not\lt\lambda^0`$, because $`v\in U(\lambda^0)`$. So there is a unique $`n\ge0`$ with $`v\not\lt\lambda^n`$ and $`v\lt\lambda^{n+1}`$.

*Case 1: $`v\parallel\lambda^n`$.* Then $`v\parallel f^n`$, so $`S`$ $`\kappa`$-attacks $`v`$. We have $`v\notin S_n`$ since $`v\notin U(\lambda^n)`$. If $`m\lt n`$, then $`v\notin S_m`$, since $`v\not\lt\lambda^n`$. If $`m\gt n`$, then $`v\lt\lambda^m`$, so $`v\notin U(\lambda^m)\supseteq S_m`$. Hence $`v\notin S`$.

*Case 2: $`v\in U(\lambda^n)`$.* Then $`v\in V_n`$. For $`m\lt n`$ the elements of $`S_m`$ are smaller than $`v`$. For $`m\gt n`$ the elements of $`S_m\subseteq U(\lambda^m)`$ are larger than $`v`$, because $`v\lt\lambda^m`$. So $`I(v)\cap S=I(v)\cap S_n`$, and $`v\in S`$ if and only if $`v\in S_n`$. As $`S_n`$ is $`\kappa`$-stable in $`V_n`$, the set $`I(v)\cap S`$ has fewer than $`\kappa`$ elements if and only if $`v\in S`$.

So $`S`$ is $`\kappa`$-stable in $`W`$. ∎

# Part II. Spines

## 8. Selecting classes, and countable posets

For an infinite cardinal $`\nu`$ let $`(\mathrm M_\nu)`$ be the statement that every poset of finite width with at most $`\nu`$ elements has a spine. In particular $`(\mathrm M_\nu)`$ implies $`(\mathrm M_\mu)`$ for infinite $`\mu\lt\nu`$. We shall prove $`(\mathrm M_\kappa)`$ for all infinite $`\kappa`$ by induction, together with a second statement $`(\mathrm S_\kappa)`$ that is introduced in Section 9.

A *spine partition* of a poset $`T`$ is a partition $`(A_c)_{c\in C}`$ of $`T`$ into antichains with $`c\in A_c`$ for all $`c`$, where the index set $`C`$ is a chain in $`T`$. The antichains $`A_c`$ are its *classes*. They are finite. A poset has a spine if and only if it has a spine partition. We write $`q\parallel A_c`$ if $`q`$ is incomparable to all elements of $`A_c`$. For an end $`e`$ of a poset $`V`$ and a term $`t`$ of $`e`$ let

```math
R(e,t)=\{v\in U(e):v\le t\}\ \text{ if }e\text{ is a down-end},\qquad R(e,t)=\{v\in D(e):v\ge t\}\ \text{ if }e\text{ is an up-end}.
```

These sets contain the corresponding tails of $`e`$, and they become smaller when $`t`$ moves towards the end. We write $`R_V(e,t)`$ if the poset has to be specified.

(8.1) If $`q\in V`$ is incomparable to $`t`$ and to all later terms of $`e`$, then $`q`$ is incomparable to all elements of $`R(e,t)`$. By symmetry let $`e`$ be a down-end, and let $`v\in R(e,t)`$. If $`q\le v`$, then $`q\le t`$. If $`q\ge v`$, then $`q`$ is larger than a term $`\le t`$ of $`e`$.

**Lemma 15.** Let $`\nu`$ be an infinite cardinal, let $`T`$ be a subset of a poset $`V`$ with $`|I(t)\cap T|\lt\nu`$ for all $`t\in T`$, and let $`(A_c)_{c\in C}`$ be a spine partition of $`T`$.

1. If $`e\subseteq T`$ is a $`\nu`$-end and $`t\in e`$, then at least $`\nu`$ classes are contained in $`R(e,t)`$.
2. If $`q\in V\setminus T`$ is $`\nu`$-attacked by $`T`$, then $`q\parallel A_c`$ for at least $`\nu`$ indices $`c`$.

*Proof.* (1) By symmetry let $`e`$ be a down-end. The set $`X=R(e,t)\cap T`$ has at least $`\nu`$ elements. So at least $`\nu`$ classes meet $`X`$. Suppose that $`A_c`$ contains $`v\in X`$ and $`a\notin X`$. Then $`a\parallel v`$. Since $`|I(a)\cap T|\lt\nu`$, we have $`a\not\parallel e`$, and $`a\lt e`$ would imply $`a\lt v`$. So $`a\in U(e)`$, and hence $`a\not\le t`$. If $`a\ge t`$, then $`a\ge v`$, a contradiction. So $`a\in I(t)\cap T`$. This set has fewer than $`\nu`$ elements. So fewer than $`\nu`$ classes meet both $`X`$ and $`T\setminus X`$.

(2) By (3.2) there is a $`\nu`$-end $`e\subseteq I(q)\cap T`$. Now use (1) and (8.1). ∎

**Lemma 16.** Let $`(A_c)_{c\in C}`$ be a spine partition of a subset $`T`$ of a poset, let $`\nu_1,\dots,\nu_m`$ be infinite cardinals, and let $`R_1,\dots,R_m`$ be pairwise disjoint sets of elements outside $`T`$ with $`|R_i|\le\nu_i`$. For $`q\in R_i`$ let $`H_q`$ be a set of at least $`\nu_i`$ indices $`c`$ with $`q\parallel A_c`$. For each $`i`$ let $`\mathcal H_i`$ be a family of at most $`\nu_i`$ sets of at least $`\nu_i`$ indices. Then $`T\cup R_1\cup\dots\cup R_m`$ has a spine partition $`(A'_c)_{c\in C}`$ such that

- $`A_c\subseteq A'_c`$ for all $`c`$, and each $`q\in R_i`$ is in $`A'_c`$ for some $`c\in H_q`$;
- each $`H\in\mathcal H_i`$ contains at least $`\nu_i`$ indices $`c`$ with $`A'_c=A_c`$.

*Proof.* If some of the cardinals $`\nu_i`$ are equal, we unite the corresponding sets $`R_i`$ and families $`\mathcal H_i`$. So let $`\nu_1\lt\dots\lt\nu_m`$. For each $`i`$ there are at most $`\nu_i`$ tasks of the following kind: choose an index in $`H_q`$, for each $`q\in R_i`$; and choose an index in $`H`$, for each $`H\in\mathcal H_i`$, with $`\nu_i`$ repetitions. Carry out the tasks for $`i=1`$, then those for $`i=2`$, and so on, for each $`i`$ in a well-order of type at most $`\nu_i`$. Always choose an index that has not been chosen before. This is possible, since before each task for $`i`$ fewer than $`\nu_i`$ indices have been chosen. Let $`A'_c=A_c\cup\{q\}`$ if $`c`$ was chosen for $`q`$, and $`A'_c=A_c`$ for all other $`c`$. ∎

(8.2) Let $`\kappa`$ be an infinite cardinal, let $`|P|\le\kappa`$, and let $`T`$ be $`\kappa`$-stable in $`P`$. If $`T`$ has a spine, then so has $`P`$. Indeed, every $`q\in P\setminus T`$ is $`\kappa`$-attacked by $`T`$. Apply Lemma 15(2) and Lemma 16 with $`m=1`$, $`\nu_1=\kappa`$, $`R_1=P\setminus T`$ and $`\mathcal H_1=\varnothing`$.

**Proposition 17.** $`(\mathrm M_{\aleph_0})`$ holds.

*Proof.* Let $`P`$ be a countable poset of finite width. By Theorem 2 it has an $`\aleph_0`$-stable set $`T`$. For each $`x\in T`$ the set $`I'(x)=\{x\}\cup(I(x)\cap T)`$ is finite. By (8.2) it suffices to show that $`T`$ has a spine. This is [Zaguia's Theorem 4](https://arxiv.org/pdf/2303.01689v1#page=2). It also follows from compactness, as we now show.

Every finite poset $`F`$ has a spine: partition $`F`$ according to the length of a longest chain with greatest element $`x`$, and take a longest chain. So for each finite $`F\subseteq T`$ there is a function $`f_F:F\to F`$ whose values form a chain, such that $`f_F(f_F(x))=f_F(x)`$ for all $`x`$, and such that $`x\parallel y`$ whenever $`x\ne y`$ and $`f_F(x)=f_F(y)`$. Hence $`f_F(x)\in I'(x)`$. As the sets $`I'(x)`$ are finite, there is a function $`f:T\to T`$ such that for every finite $`E\subseteq T`$ there is a finite $`F\supseteq E`$ with $`f=f_F`$ on $`E`$. Then $`f`$ has the same three properties, because each of them involves only finitely many elements at a time. So the values of $`f`$ form a chain $`C`$, and the sets $`f^{-1}(c)`$ with $`c\in C`$ are antichains that contain $`c`$. ∎

## 9. Good ends and towers

Let $`V`$ be a poset of finite width. For an end $`e`$ of $`V`$ let

```math
V^-(e)=\{v:v\lt e\}\ \text{ if }e\text{ is a down-end},\qquad V^-(e)=D(e)\ \text{ if }e\text{ is an up-end},
```

and let $`V^\ge(e)`$ be $`U(e)`$ if $`e`$ is a down-end, and the set of all $`v\gt e`$ if $`e`$ is an up-end. Then $`V^-(e)`$ is down-closed, every element of $`V^-(e)`$ is smaller than every element of $`V^\ge(e)`$, and all other elements $`v`$ of $`V`$ satisfy $`v\parallel e`$.

Let $`\sigma(e)`$ be the smallest of the cardinals $`|R(e,t)|`$ with $`t\in e`$. It is infinite, and $`|R(e,t)|=\sigma(e)`$ for all late terms $`t`$. We call $`e`$ *good* if

- $`e`$ is a down-end and $`|V^-(e)|\lt\sigma(e)`$, or
- $`e`$ is an up-end and $`|\{v\in D(e):v\not\ge t\}|\lt\sigma(e)`$ for all $`t\in e`$.

For a good up-end $`D(e)`$ is the union of $`R(e,t)`$ and the set in the second condition, so $`|V^-(e)|=\sigma(e)`$. Hence $`|V^-(e)|\le\sigma(e)`$ for all good ends.

If $`e\sim f`$ and $`t\in e`$, then $`R(f,s)\subseteq R(e,t)`$ for all late terms $`s`$ of $`f`$. So $`\sigma(e)`$, $`V^-(e)`$ and the property of being good depend only on the equivalence class of $`e`$. If $`W`$ is a down-closed subset of $`V`$ and $`e\subseteq W`$, then $`V^-(e)`$ and all $`R(e,t)`$ are contained in $`W`$. So they, $`\sigma(e)`$ and the property of being good are the same in $`V`$ and in $`W`$.

Let $`e`$ be an end of $`V`$. A spine partition of a subset of $`V`$ *has room at $`e`$* if for each $`t\in e`$ at least $`\sigma(e)`$ of its classes are contained in $`R(e,t)`$. It suffices to check this for all late terms $`t`$. This property too depends only on the equivalence class of $`e`$.

Let $`\nu`$ be an infinite cardinal. A *$`\nu`$-tower* is a poset $`V`$ of finite width with $`|V|=\nu`$ that has an up-end $`h`$ such that $`V=D(h)`$ and

(9.1) $`|\{v\in V:v\not\ge t\}|\lt\nu`$ for all $`t\in h`$.

If $`e`$ is a good up-end, then $`D(e)`$ is a $`\sigma(e)`$-tower.

(9.2) Let $`e`$ be a good up-end. Then every spine partition of $`D(e)`$ has room at $`e`$. Indeed, it has $`\sigma(e)`$ classes, and fewer than $`\sigma(e)`$ of them contain an element $`v\not\ge t`$.

For uncountable $`\nu`$ let $`(\mathrm S_\nu)`$ be the following statement: *for every infinite cardinal $`\delta\lt\nu`$, every $`\nu`$-tower $`V`$ has a good end $`\lambda`$ with $`\delta\le\sigma(\lambda)\lt\nu`$ and a spine partition with room at $`\lambda`$.*

**Lemma 18.** Let $`B`$ be a down-closed subset of $`V`$ whose cardinality $`\nu`$ is infinite, and let $`T`$ be $`\nu`$-stable in $`B`$. Then $`T`$ contains a good end $`e`$ of $`V`$ with $`\sigma(e)=\nu`$, and every spine partition of $`T`$ has room at $`e`$.

*Proof.* If $`|T|\lt\nu`$, then $`\varphi_B(T)=B`$, so $`T=B`$, a contradiction. So $`|T|=\nu`$. Let $`V`$ be partitioned into chains $`A_1,\dots,A_w`$. For each $`j`$ with $`|A_j\cap T|=\nu`$ let $`J_j`$ be the set of all $`a\in A_j\cap T`$ that have fewer than $`\nu`$ elements of $`A_j\cap T`$ below them. As in the proof of (3.2), let $`e_j`$ be the $`\nu`$-up-end $`J_j`$ if $`|J_j|=\nu`$, and the $`\nu`$-down-end $`(A_j\cap T)\setminus J_j`$ if $`|J_j|\lt\nu`$.

(a) If $`f\subseteq A_j\cap T`$ is a $`\nu`$-end, then $`V^-(e_j)\subseteq V^-(f)`$. Let $`f`$ be a down-end. Then each term of $`f`$ has at least $`\nu`$ elements of $`A_j\cap T`$ below it, so $`f\cap J_j=\varnothing`$. So either $`e_j`$ is a down-end and $`f\subseteq e_j`$, or $`e_j`$ is an up-end and all terms of $`f`$ are larger than all terms of $`e_j`$. In both cases the claim holds. Let $`f`$ be an up-end. If $`f\not\subseteq J_j`$, then some term of $`f`$ is not in $`J_j`$. It is larger than all terms of $`e_j`$ if $`e_j`$ is an up-end, and it is a term of $`e_j`$ if $`e_j`$ is a down-end. In both cases $`V^-(e_j)\subseteq D(f)`$. If $`f\subseteq J_j`$, then $`|J_j|=\nu`$ and $`e_j=J_j`$. No term $`a`$ of $`J_j`$ is larger than all terms of $`f`$, since fewer than $`\nu`$ elements of $`A_j\cap T`$ are below $`a`$. So $`f\sim e_j`$.

Choose $`e`$ among the ends $`e_j`$ such that $`T\cap V^-(e)`$ is minimal with respect to inclusion. If there are several $`e_j`$ with the same set $`T\cap V^-(e_j)=T\cap V^-(e)`$ and one of them is an up-end, then let $`e`$ be an up-end.

(b) Every $`\nu`$-end $`f`$ contained in $`T\cap V^-(e)`$ is an up-end equivalent to $`e`$. By (3.3) we may assume that $`f\subseteq A_j`$ for some $`j`$. Since $`f\subseteq V^-(e)`$, we have $`V^-(f)\subseteq V^-(e)`$. By (a) $`V^-(e_j)\subseteq V^-(f)\subseteq V^-(e)`$. By the choice of $`e`$, the intersections of these three sets with $`T`$ are equal. So $`f\subseteq V^-(f)`$, and $`f`$ is an up-end. Also $`f\subseteq V^-(e_j)`$. If $`e_j`$ were a down-end, then all terms of $`f`$ would be elements of $`A_j\cap T`$ smaller than $`e_j`$, and so $`f\subseteq J_j`$ with $`|J_j|\lt\nu`$, a contradiction. So $`e_j`$ is an up-end. Hence $`e`$ is an up-end. We have $`e\subseteq T\cap V^-(e)\subseteq V^-(f)=D(f)`$ and $`f\subseteq V^-(e)=D(e)`$. So $`e\sim f`$.

(c) $`V^-(e)\subseteq T`$. As $`B`$ is down-closed and $`e\subseteq B`$, we have $`V^-(e)\subseteq B`$. By Lemma 6(2) $`T\cap V^-(e)`$ is $`\nu`$-stable in $`V^-(e)`$. Suppose that $`v\in V^-(e)\setminus T`$. Then $`T\cap V^-(e)\cap I(v)`$ contains a $`\nu`$-end $`f`$. By (b) $`f`$ is an up-end and $`v\in V^-(e)=D(e)=D(f)`$. This contradicts $`f\subseteq I(v)`$.

As $`e\subseteq B`$ is a $`\nu`$-end and all $`R(e,t)`$ are contained in $`B`$, we have $`\sigma(e)=\nu`$. If $`e`$ is a down-end, then by (b) and (c) $`V^-(e)`$ contains no $`\nu`$-end, so $`|V^-(e)|\lt\nu`$ by (3.2). If $`e`$ is an up-end and $`t\in e`$, then $`\{v\in D(e):v\not\ge t\}`$ contains no $`\nu`$-end, because by (b) and (c) such an end would be equivalent to $`e`$, and it would have terms $`\ge t`$. So this set has fewer than $`\nu`$ elements by (3.2). Hence $`e`$ is good. The last claim is Lemma 15(1). ∎

**Lemma 19.** Let $`\kappa`$ be an infinite cardinal, and let $`Z`$ be a poset of finite width with $`|Z|=\kappa`$ and $`|I(x)|\lt\kappa`$ for all $`x\in Z`$. Suppose that the graph on $`Z`$ in which incomparable elements are adjacent is connected. Then $`Z`$ is a $`\kappa`$-tower, or the dual of a $`\kappa`$-tower, or for every $`p\in Z`$ the set $`\{v:v\not\lt p\}`$ is a $`\kappa`$-tower and $`\{v:v\not\gt p\}`$ is the dual of a $`\kappa`$-tower.

*Proof.* Let $`z`$ be a $`\kappa`$-up-end of $`Z`$. There is no $`x\in Z`$ with $`x\parallel z`$. So $`Z`$ is the disjoint union of $`D(z)`$ and $`\{x:x\gt z\}`$. As the graph is connected, $`D(z)=Z`$. Dually $`U(y)=Z`$ for every $`\kappa`$-down-end $`y`$ of $`Z`$. By (3.2) and duality we may assume that there is a $`\kappa`$-up-end $`z`$.

Suppose that there is no $`\kappa`$-down-end. If $`t\in z`$, then the set $`\{v:v\not\ge t\}`$ contains no $`\kappa`$-up-end $`f`$, since $`t\in Z=D(f)`$. So it has fewer than $`\kappa`$ elements by (3.2), and $`Z`$ is a $`\kappa`$-tower.

Suppose that there is a $`\kappa`$-down-end, and let $`p\in Z`$. Let $`Z_+=\{v:v\not\lt p\}`$. Since $`Z=D(z)`$, all late terms of $`z`$ are $`\ge p`$. They form an up-end $`h\subseteq Z_+`$ with $`D(h)=Z`$. Let $`t\in h`$. The set $`\{v\in Z_+:v\not\ge t\}`$ contains no $`\kappa`$-up-end, as before. It contains no $`\kappa`$-down-end $`f`$, since $`p\in Z=U(f)`$ and so all low terms of $`f`$ are smaller than $`p`$. So it has fewer than $`\kappa`$ elements, and $`Z_+`$ is a $`\kappa`$-tower. The claim about $`\{v:v\not\gt p\}`$ is dual. ∎

## 10. Cardinals of uncountable cofinality

**Lemma 20.** Let $`V`$ be a $`\nu`$-tower with $`h`$ as in (9.1), let $`t\in h`$, and let $`m\lt\nu`$ be an infinite cardinal. Then there is $`t'\in h`$ with $`t'\gt t`$ such that $`|\{v:t\le v\le t'\}|\ge m`$.

*Proof.* The set $`X=\{v:v\ge t\}`$ has $`\nu`$ elements by (9.1). It is the union of the increasing family of the sets $`X_s=\{v:t\le v\le s\}`$ with $`s\in h`$ and $`s\gt t`$. Suppose that $`|X_s|\lt m`$ for all $`s`$. Let $`\theta\le\nu`$ be the cofinality of $`h`$. Then $`\nu\le\theta\cdot m`$, so $`\theta=\nu`$. As $`\theta`$ is regular and $`m\lt\theta`$, any $`m`$ elements of $`X`$ are contained in some $`X_s`$, a contradiction. ∎

**Lemma 21.** Let $`\nu`$ be an uncountable cardinal with $`\mathrm{cf}(\nu)\gt\omega`$, and let $`\delta\lt\nu`$ be an infinite cardinal. Let $`V`$ be a poset such that

1. $`V`$ is a $`\nu`$-tower, or
2. there is $`p\in V`$ such that $`V_+=\{v:v\not\lt p\}`$ is a $`\nu`$-tower and $`V_-=\{v:v\not\gt p\}`$ is the dual of a $`\nu`$-tower.

Then there are a cardinal $`\sigma`$ with $`\delta\le\sigma\lt\nu`$ and a set $`B=B_1\cap B_2`$ with $`|B|=\sigma`$ such that $`B_1`$ is up-closed, $`B_2`$ is down-closed, the assumptions of Lemma 4 hold for $`U=V`$ and $`\kappa=\sigma`$, and at most $`\sigma`$ elements of $`V`$ are incomparable to some element of $`B`$. In the first case $`B_1=V`$.

*Proof.* (1) Let $`h`$ be as in (9.1). For $`t\in h`$ let $`d(t)=|\{v:v\not\ge t\}|\lt\nu`$. By repeated use of Lemma 20 we get $`t_0\lt t_1\lt\cdots`$ in $`h`$ such that $`|\{v:t_n\le v\le t_{n+1}\}|\ge m_n`$, where $`m_n=\max(d(t_n),\delta)`$. Let $`\sigma=\sup_nm_n`$. Then $`\delta\le\sigma\lt\nu`$ since $`\mathrm{cf}(\nu)\gt\omega`$. Let $`B_1=V`$ and $`B=B_2=\bigcup_n\{v:v\le t_n\}`$. Since $`v\le t_n`$ implies $`v\not\ge t_{n+1}`$, we have $`|B|\le\sum_nd(t_{n+1})\le\sigma`$. Let $`k\in B`$, say $`k\le t_n`$. For all $`r\ge n`$ there are at least $`m_r`$ elements of $`B`$ that are $`\ge t_r\ge k`$. The sequence $`(m_r)`$ is nondecreasing, so at least $`\sigma`$ elements of $`B`$ are larger than $`k`$. In particular $`|B|=\sigma`$. If $`u\parallel k`$, then $`u\not\ge t_n`$. So the number of elements of $`V`$ that are incomparable to some element of $`B`$ is at most $`\sum_nd(t_n)\le\sigma`$.

(2) Let $`h\subseteq V_+`$ be an up-end as in (9.1) for $`V_+`$, and let $`h'\subseteq V_-`$ be the corresponding down-end for $`V_-`$. We may assume that all terms of $`h`$ are larger than $`p`$ and all terms of $`h'`$ are smaller than $`p`$, because $`p\in V_+\cap V_-`$. For $`t\in h`$ and $`s\in h'`$ let

```math
N(s,t)=\{v\in V:v\not\ge t\text{ and }v\not\le s\}.
```

Every $`v\in V`$ is in $`V_+`$ or in $`V_-`$. So (9.1) for $`V_+`$ and its dual for $`V_-`$ give $`|N(s,t)|\lt\nu`$. By repeated use of Lemma 20 and its dual we get $`t_0\lt t_1\lt\cdots`$ in $`h`$ and $`s_0\gt s_1\gt\cdots`$ in $`h'`$ such that, with $`m_n=\max(|N(s_n,t_n)|,\delta)`$, both sets $`\{v:t_n\le v\le t_{n+1}\}`$ and $`\{v:s_{n+1}\le v\le s_n\}`$ have at least $`m_n`$ elements. Let $`\sigma=\sup_nm_n`$, $`B_1=\bigcup_n\{v:v\ge s_n\}`$ and $`B_2=\bigcup_n\{v:v\le t_n\}`$. Then $`\delta\le\sigma\lt\nu`$. If $`s_n\le v\le t_n`$, then $`v\in N(s_{n+1},t_{n+1})`$. So $`|B|\le\sigma`$. As $`s_0\lt p\lt t_0`$, all elements between $`t_r`$ and $`t_{r+1}`$ or between $`s_{r+1}`$ and $`s_r`$ are in $`B`$. So, as in (1), each $`k\in B`$ has at least $`\sigma`$ elements of $`B`$ above it and at least $`\sigma`$ below it. If $`s_n\le k\le t_n`$ and $`u\parallel k`$, then $`u\in N(s_n,t_n)`$. So at most $`\sigma`$ elements are incomparable to some element of $`B`$. ∎

**Lemma 22.** Let $`V`$, $`\sigma`$ and $`B`$ be as in Lemma 21, and suppose that $`(\mathrm M_\sigma)`$ holds. Let $`T`$ be $`\sigma`$-stable in $`B`$, and let $`Y`$ be the set of all elements of $`V\setminus T`$ that are incomparable to some element of $`T`$. Then $`T`$ is nonempty, $`T`$ has a spine partition $`(A_c)_{c\in C}`$, and $`|Y|\le\sigma`$. If $`\mathcal H`$ is a family of at most $`\sigma`$ sets of at least $`\sigma`$ elements of $`C`$, then $`T\cup Y`$ has a spine partition $`(A'_c)_{c\in C}`$ such that $`A_c\subseteq A'_c`$ for all $`c`$, and each $`H\in\mathcal H`$ contains at least $`\sigma`$ indices $`c`$ with $`A'_c=A_c`$.

*Proof.* By Lemma 21 $`|Y|\le\sigma`$. As $`B\ne\varnothing`$, we have $`T\ne\varnothing`$. By $`(\mathrm M_\sigma)`$ $`T`$ has a spine partition. The set $`T`$ $`\sigma`$-attacks all elements of $`B\setminus T`$, and by Lemma 4 it $`\sigma`$-attacks all elements of $`Y\setminus B`$. Now use Lemma 15(2) and Lemma 16 with $`m=1`$. ∎

**Proposition 23.** Let $`\kappa`$ be an uncountable cardinal with $`\mathrm{cf}(\kappa)\gt\omega`$, and suppose that $`(\mathrm M_\nu)`$ holds for all infinite $`\nu\lt\kappa`$.

1. $`(\mathrm M_\kappa)`$ holds.
2. $`(\mathrm S_\kappa)`$ holds.

*Proof.* (1) Let $`|P|\le\kappa`$. We may assume that $`|P|=\kappa`$. By Theorem 2 there is a $`\kappa`$-stable set $`T`$ in $`P`$. By (8.2) it suffices to show that $`T`$ has a spine.

A *wave* in a nonempty subset $`Q`$ of $`T`$ is a nonempty chain $`K\subseteq Q`$ together with pairwise disjoint antichains $`A_k\subseteq Q`$, $`k\in K`$, such that $`k\in A_k`$ for all $`k`$, and $`\bigcup_kA_k`$ contains all elements of $`Q`$ that are incomparable to some element of $`K`$. We show below that every nonempty $`Q\subseteq T`$ has a wave. Then we choose waves $`(A_k)_{k\in K_\alpha}`$ in $`Q_\alpha`$ by transfinite recursion, where $`Q_\alpha`$ is what remains of $`T`$ after removing $`\bigcup_{k\in K_\beta}A_k`$ for all $`\beta\lt\alpha`$, until nothing remains. If $`k\in K_\beta`$, $`k'\in K_\alpha`$ and $`\beta\lt\alpha`$, then $`k'\in Q_\beta`$ was not removed in step $`\beta`$. So $`k'`$ is comparable to $`k`$. Hence $`\bigcup_\alpha K_\alpha`$ is a chain, and it is a spine of $`T`$.

Let $`Q\subseteq T`$ be nonempty. Let $`Z`$ be a component of the graph on $`Q`$ in which incomparable elements are adjacent. A wave in $`Z`$ is a wave in $`Q`$. If $`|Z|\lt\kappa`$, then $`Z`$ has a spine, which gives a wave in $`Z`$. Let $`|Z|=\kappa`$. By Lemma 19 and duality we may assume that $`Z`$ satisfies (1) or (2) of Lemma 21 with $`\nu=\kappa`$. With $`\delta=\aleph_0`$ we get $`\sigma`$ and $`B`$. The spine partition of Lemma 22 for $`V=Z`$ and $`\mathcal H=\varnothing`$ is a wave in $`Z`$, because $`C\subseteq T'`$, where $`T'`$ is the $`\sigma`$-stable set of $`B`$ in that lemma, and $`T'\cup Y`$ contains all elements of $`Z`$ that are incomparable to some element of $`T'`$.

(2) Let $`V`$ be a $`\kappa`$-tower, and let $`\delta\lt\kappa`$ be infinite. Let $`\sigma`$ and $`B`$ be as in Lemma 21(1). So $`B`$ is down-closed. Let $`T`$ be $`\sigma`$-stable in $`B`$. By Lemma 18 $`T`$ contains a good end $`\lambda`$ of $`V`$ with $`\sigma(\lambda)=\sigma`$, and every spine partition of $`T`$ has room at $`\lambda`$. In Lemma 22 let $`\mathcal H`$ consist of the sets $`\{c\in C:A_c\subseteq R(\lambda,t)\}`$ with $`t\in\lambda`$. These are at most $`|B|=\sigma`$ sets. We get a spine partition of $`T\cup Y`$ with index set $`C\subseteq T`$ and with room at $`\lambda`$. Each element $`x`$ of $`X=V\setminus(T\cup Y)`$ is comparable to all elements of $`T`$. The elements of $`B\setminus T`$ are in $`Y`$, so $`x\notin B`$. As $`B`$ is down-closed, $`x`$ is larger than all elements of $`T`$. By (1) $`X`$ has a spine partition. The index sets of the two partitions form a chain. So together they are a spine partition of $`V`$ with room at $`\lambda`$. ∎

## 11. Gluing

Let $`V`$ be a poset of finite width. For good ends $`e,f`$ of $`V`$ we write $`e\lhd f`$ if $`e\not\sim f`$, a tail of $`e`$ is contained in $`V^-(f)`$, and $`V^-(f)`$ has a spine partition with room at $`e`$. This depends only on the equivalence classes of $`e`$ and $`f`$. If $`e\lhd f`$, then $`V^-(e)\subseteq V^-(f)`$.

**Lemma 24.** Let $`\lambda^0,\lambda^1,\dots`$ be a finite or infinite sequence of good ends of $`V`$ such that $`\lambda^k\lhd\lambda^{k+1}`$ whenever $`\lambda^{k+1}`$ is defined. Let $`V_k=V^-(\lambda^k)`$, and suppose that $`V_0`$ has a spine. Then $`\bigcup_kV_k`$ has a spine partition that has room at $`\lambda^k`$ for every $`k`$ for which $`\lambda^{k+1}`$ is defined.

*Proof.* Let $`\sigma_k=\sigma(\lambda^k)`$. So $`|V_k|\le\sigma_k`$. We have $`V_0\subseteq V_1\subseteq\cdots`$. We may pass to tails and assume that $`\lambda^k\subseteq V_{k+1}`$ and that $`\lambda^k`$ has at most $`\sigma_k`$ terms. Then $`R(\lambda^k,t)\subseteq V_{k+1}`$ for all $`t\in\lambda^k`$.

(a) There are terms $`t_k`$ of $`\lambda^k`$ such that the sets $`R(\lambda^k,t_k)`$ are pairwise disjoint. We choose $`t_k`$ recursively. Let $`j\lt k`$. It suffices to show that $`R(\lambda^k,t)`$ is disjoint from $`R(\lambda^j,t_j)`$ for all late terms $`t`$ of $`\lambda^k`$, since there are only finitely many $`j\lt k`$. We have $`R(\lambda^j,t_j)\subseteq V_{j+1}\subseteq V_k`$. If $`\lambda^k`$ is a down-end, then $`R(\lambda^k,t)\cap V_k=\varnothing`$. Let $`\lambda^k`$ be an up-end. If $`\lambda^j`$ is a down-end, then $`t_j\in V_k=D(\lambda^k)`$ is smaller than all late terms $`t`$ of $`\lambda^k`$, and all elements of $`R(\lambda^j,t_j)`$ are $`\le t_j`$. If $`\lambda^j`$ is an up-end and some term $`t`$ of $`\lambda^k`$ is not in $`D(\lambda^j)`$, then $`R(\lambda^k,t)`$ is disjoint from $`D(\lambda^j)\supseteq R(\lambda^j,t_j)`$. Otherwise $`D(\lambda^k)\subseteq D(\lambda^j)`$, so $`V_j=V_{j+1}=\dots=V_k`$. For $`j\le i\lt k`$ we have $`\lambda^i\subseteq V_{i+1}=V_i`$, so $`\lambda^i`$ is an up-end. Hence $`\lambda^j`$ and $`\lambda^{j+1}`$ are up-ends with $`D(\lambda^j)=V_j=V_{j+1}=D(\lambda^{j+1})`$. This contradicts $`\lambda^j\lhd\lambda^{j+1}`$.

We now construct spine partitions $`\mathcal P_k=(A^k_c)_{c\in C^k}`$ of $`V_k`$ with room at $`\lambda^0,\dots,\lambda^{k-1}`$ such that $`C^k\subseteq C^{k+1}`$ and $`A^k_c\subseteq A^{k+1}_c`$ for $`c\in C^k`$, and such that moreover

(b) if $`j\lt k`$ and $`A^k_c\subseteq R(\lambda^j,t_j)`$, then $`A^{k+1}_c=A^k_c`$.

Let $`\mathcal P_0`$ be any spine partition of $`V_0`$. Let $`\mathcal P_k`$ be given, and suppose that $`\lambda^{k+1}`$ is defined. Let $`\lambda=\lambda^k`$, and let $`(E_c)_{c\in D}`$ be a spine partition of $`V_{k+1}`$ with room at $`\lambda`$.

(c) $`D\subseteq V_k\cup V^\ge(\lambda)`$. Let $`c\in D`$. For every $`t\in\lambda`$ there is $`c_t\in D\cap R(\lambda,t)`$. Let $`\lambda`$ be a down-end. If $`c\ge c_t`$ for some $`t`$, then $`c\in U(\lambda)`$. Otherwise $`c\lt c_t\le t`$ for all $`t`$, and $`c\in V_k`$. Let $`\lambda`$ be an up-end. If $`c\le c_t`$ for some $`t`$, then $`c\in D(\lambda)=V_k`$. Otherwise $`c\gt c_t\ge t`$ for all $`t`$, and $`c\in V^\ge(\lambda)`$.

Let $`D'=D\cap V^\ge(\lambda)`$. If $`c\in D'`$, then $`E_c\cap V_k=\varnothing`$, since the elements of $`V_k`$ are smaller than $`c`$. Let $`S`$ be the set of all $`q\in V_{k+1}\setminus V_k`$ that are in $`E_c`$ for some $`c\in D\cap V_k`$. By (c) the classes $`A^k_c`$ with $`c\in C^k`$ and $`E_c`$ with $`c\in D'`$ form a partition of $`V_{k+1}\setminus S`$. Since $`C^k\subseteq V_k`$ and $`D'\subseteq V^\ge(\lambda)`$, the set $`C^{k+1}=C^k\cup D'`$ is a chain. So this is a spine partition $`\mathcal P'`$ of $`V_{k+1}\setminus S`$.

(d) $`\mathcal P'`$ has room at $`\lambda`$. If $`\lambda`$ is a down-end, then the classes $`E_c\subseteq R(\lambda,t)`$ have $`c\in U(\lambda)`$, so $`c\in D'`$, and there are at least $`\sigma_k`$ of them for each $`t`$. If $`\lambda`$ is an up-end, then $`\mathcal P_k`$ is a spine partition of $`D(\lambda)`$, and it has room at $`\lambda`$ by (9.2).

(e) $`|S|\le\sigma_k`$, and $`q\parallel\lambda`$ for all $`q\in S`$. Let $`q\in E_c`$ with $`c\in V_k`$ and $`q\notin V_k`$. Then $`q\ne c`$, so $`q\parallel c`$, and hence $`q\notin V^\ge(\lambda)`$. So $`q\parallel\lambda`$. As the classes are finite and $`|V_k|\le\sigma_k`$, we get $`|S|\le\sigma_k`$.

Let $`q\in S`$. By (8.1) there is a term $`t`$ of $`\lambda`$, not earlier than $`t_k`$, such that $`q`$ is incomparable to all elements of $`R(\lambda,t)`$. Let $`H_q`$ be the set of the at least $`\sigma_k`$ indices $`c\in C^{k+1}`$ whose class in $`\mathcal P'`$ is contained in $`R(\lambda,t)`$. We apply Lemma 16 to $`\mathcal P'`$ with $`m=1`$, $`\nu_1=\sigma_k`$, $`R_1=S`$, and with the family $`\mathcal H_1`$ of the sets of all $`c`$ whose class in $`\mathcal P'`$ is contained in $`R(\lambda,t)`$, for $`t\in\lambda`$. We get a spine partition $`\mathcal P_{k+1}`$ of $`V_{k+1}`$ with room at $`\lambda^k`$. Only classes contained in $`R(\lambda^k,t_k)`$ have been enlarged. By (a) this gives (b). Let $`j\lt k`$. By (b) all classes of $`\mathcal P_k`$ that are contained in $`R(\lambda^j,t_j)`$ are classes of $`\mathcal P_{k+1}`$. So $`\mathcal P_{k+1}`$ has room at $`\lambda^j`$.

If the sequence is finite with last member $`\lambda^n`$, then $`\mathcal P_n`$ is as required. Otherwise let $`A_c=\bigcup_kA^k_c`$ for $`c\in\bigcup_kC^k`$, where the union is over all $`k`$ with $`c\in C^k`$. These sets form a spine partition of $`\bigcup_kV_k`$. By (b), for each $`j`$ the classes of $`\mathcal P_{j+1}`$ that are contained in $`R(\lambda^j,t_j)`$ are not changed later. So this partition has room at $`\lambda^j`$. ∎

**Corollary 25.** Let $`e\lhd f\lhd g`$ be good ends of $`V`$ such that $`V^-(e)`$ has a spine. Then $`e\lhd g`$.

*Proof.* By Lemma 24 $`V^-(g)`$ has a spine partition with room at $`e`$. A tail of $`e`$ is contained in $`V^-(f)\subseteq V^-(g)`$. Suppose that $`e\sim g`$. Then $`V^-(e)\subseteq V^-(f)\subseteq V^-(g)=V^-(e)`$. So a tail of $`e`$ is contained in $`V^-(e)`$ and a tail of $`f`$ is contained in $`V^-(g)=V^-(f)`$. Hence $`e`$ and $`f`$ are up-ends, and $`D(e)=V^-(e)=V^-(f)=D(f)`$. This contradicts $`e\not\sim f`$. ∎

## 12. Towers of countable cofinality

**Proposition 26.** Let $`\kappa`$ be an uncountable cardinal with $`\mathrm{cf}(\kappa)=\omega`$. Suppose that $`(\mathrm M_\nu)`$ holds for all infinite $`\nu\lt\kappa`$ and $`(\mathrm S_\nu)`$ holds for all uncountable $`\nu\lt\kappa`$. Let $`V`$ be a $`\kappa`$-tower. Then there are good ends $`\lambda^0,\lambda^1,\dots`$ of $`V`$ and a spine partition of $`V`$ such that $`\sigma(\lambda^k)\lt\kappa`$ for all $`k`$, $`\sup_k\sigma(\lambda^k)=\kappa`$, $`V=\bigcup_kV^-(\lambda^k)`$, and the partition has room at every $`\lambda^k`$. In particular $`(\mathrm S_\kappa)`$ holds.

*Proof.* Let $`h`$ be as in (9.1) for $`\nu=\kappa`$. For an infinite cardinal $`\delta\lt\kappa`$ let $`E_\delta`$ be the set of all good ends $`e`$ of $`V`$ with $`\delta\le\sigma(e)\lt\kappa`$. If $`e\in E_\delta`$, then $`|V^-(e)|\le\sigma(e)\lt\kappa`$, so $`V^-(e)`$ has a spine. Hence Corollary 25 can be applied to all elements of $`E_\delta`$.

(a) $`E_\delta\neq\varnothing`$. The set $`V`$ is the union of the increasing family of sets $`\{v:v\le t\}`$ with $`t\in h`$. Each of them has fewer than $`\kappa`$ elements by (9.1), applied to a larger term. If all of them had fewer than $`\delta`$ elements, then $`\kappa\le\theta\cdot\delta`$, where $`\theta\le\kappa`$ is the cofinality of $`h`$. This is impossible, since $`\theta`$ is regular and $`\kappa`$ is singular. So there is $`t`$ such that $`\nu=|\{v:v\le t\}|`$ satisfies $`\delta\le\nu\lt\kappa`$. By Theorem 2 and Lemma 18 there is a good end $`e`$ with $`\sigma(e)=\nu`$.

Let $`M_\delta`$ be the set of all $`e\in E_\delta`$ such that $`e`$ is an up-end with $`\sigma(e)=\delta`$ or a down-end with $`|V^-(e)|\lt\delta`$.

(b) $`M_\delta`$ contains only finitely many equivalence classes. Let $`V`$ be partitioned into finitely many chains. By (3.3), for the cardinal $`\aleph_0`$, every end is equivalent to an end contained in one of these chains. So it suffices to show that two ends $`e,f\in M_\delta`$ of the same type that are contained in a chain $`A`$ are equivalent. Suppose that they are not.

Let $`e,f`$ be up-ends. We may assume that some term $`t`$ of $`f`$ is not in $`D(e)`$. Then $`t\gt e`$, and $`D(e)\subseteq\{v\in D(f):v\not\ge t\}`$. The second set has fewer than $`\sigma(f)=\delta`$ elements, but $`|D(e)|=\sigma(e)=\delta`$, a contradiction. Let $`e,f`$ be down-ends. We may assume that some term $`t`$ of $`f`$ is not in $`U(e)`$. Then $`t\lt e`$, and $`R(f,t)\subseteq\{v:v\le t\}\subseteq V^-(e)`$. So $`\delta\le\sigma(f)\le|V^-(e)|\lt\delta`$, a contradiction.

(c) For every $`e\in E_\delta`$ there is $`m\in M_\delta`$ with $`m\sim e`$ or $`m\lhd e`$. We use induction on $`|V^-(e)|`$, and among ends with the same value of $`|V^-(e)|`$ we treat up-ends first. Let $`e\in E_\delta\setminus M_\delta`$. It suffices to find $`e'\in E_\delta`$ that comes before $`e`$ and satisfies $`e'\lhd e`$. Then there is $`m\in M_\delta`$ with $`m\sim e'`$ or $`m\lhd e'`$, and $`m\lhd e`$ by Corollary 25.

Let $`e`$ be a down-end. Then $`\nu=|V^-(e)|`$ satisfies $`\delta\le\nu\lt\sigma(e)\lt\kappa`$. Let $`T`$ be $`\nu`$-stable in $`V^-(e)`$. By Lemma 18 $`T`$ contains a good end $`e'`$ of $`V`$ with $`\sigma(e')=\nu`$. So $`e'\in E_\delta`$. By $`(\mathrm M_\nu)`$ $`T`$ has a spine partition, and it has room at $`e'`$. All elements of $`V^-(e)\setminus T`$ are $`\nu`$-attacked by $`T`$. By Lemma 15(2) and Lemma 16 with $`m=1`$, $`\nu_1=\nu`$ and the family of the sets $`\{c:A_c\subseteq R(e',t)\}`$ with $`t\in e'`$, the set $`V^-(e)`$ has a spine partition with room at $`e'`$. As $`e'\subseteq V^-(e)`$ and $`e`$ is a down-end, $`e'\not\sim e`$. So $`e'\lhd e`$. If $`e'`$ is a down-end, then $`|V^-(e')|\lt\sigma(e')=\nu`$. If $`e'`$ is an up-end, then $`|V^-(e')|=\nu`$. So $`e'`$ comes before $`e`$ in both cases.

Let $`e`$ be an up-end. Then $`\nu=\sigma(e)`$ satisfies $`\delta\lt\nu\lt\kappa`$, and $`V^-(e)=D(e)`$ is a $`\nu`$-tower. By $`(\mathrm S_\nu)`$ it has a good end $`e'`$ with $`\delta\le\sigma(e')\lt\nu`$ and a spine partition with room at $`e'`$. As $`D(e)`$ is down-closed, $`e'`$ is a good end of $`V`$ with the same $`\sigma(e')`$. So $`e'\in E_\delta`$, $`e'\not\sim e`$ and $`e'\lhd e`$. Moreover $`|V^-(e')|\le\sigma(e')\lt\nu=|V^-(e)|`$. This proves (c).

Let $`\delta_0\lt\delta_1\lt\cdots`$ be infinite cardinals with supremum $`\kappa`$, and let $`F_n\subseteq M_{\delta_n}`$ be a finite set that contains an element of every equivalence class of $`M_{\delta_n}`$. Since $`F_{n+1}\subseteq E_{\delta_n}`$, for each $`f\in F_{n+1}`$ there is $`e\in F_n`$ with $`e\sim f`$ or $`e\lhd f`$. By (a) and (c) no $`F_n`$ is empty. By Kőnig's lemma there are $`e^n\in F_n`$ such that $`e^n\sim e^{n+1}`$ or $`e^n\lhd e^{n+1}`$ for all $`n`$. We have $`\delta_n\le\sigma(e^n)\lt\kappa`$. So $`(e^n)`$ is not eventually constant up to equivalence. We keep only the first member of each maximal block of consecutive equivalent ends and get an infinite sequence $`\lambda^0\lhd\lambda^1\lhd\cdots`$ with $`\sup_k\sigma(\lambda^k)=\kappa`$.

Let $`v\in V`$. There are $`t\in h`$ with $`v\lt t`$ and $`k`$ with $`\sigma(\lambda^k)\gt|\{u:u\not\ge t\}|`$. So for each $`s\in\lambda^k`$ there is $`u\in R(\lambda^k,s)`$ with $`u\ge t\gt v`$. If $`\lambda^k`$ is an up-end, then $`u\in D(\lambda^k)`$, so $`v\in D(\lambda^k)`$. If $`\lambda^k`$ is a down-end, then $`v\lt u\le s`$ for all $`s\in\lambda^k`$. In both cases $`v\in V^-(\lambda^k)`$. Hence $`V=\bigcup_kV^-(\lambda^k)`$, and Lemma 24 gives the partition. ∎

## 13. Singular cardinals of countable cofinality

**Proposition 27.** Let $`\kappa`$ be as in Proposition 26, with the same assumptions. Then $`(\mathrm M_\kappa)`$ holds.

*Proof.* As in the proof of Proposition 23 it suffices to show that $`T`$ has a spine if $`T`$ is $`\kappa`$-stable in a poset with $`\kappa`$ elements. Consider the graph on $`T`$ in which incomparable elements are adjacent. Elements of different components are comparable, so spines of the components form a spine of $`T`$. So it suffices to show that each component $`Z`$ has a spine. This holds by assumption if $`|Z|\lt\kappa`$. Let $`|Z|=\kappa`$. If $`Z`$ is a $`\kappa`$-tower or the dual of a $`\kappa`$-tower, then we use Proposition 26. By Lemma 19 we may assume that there is $`p\in Z`$ such that $`Z_+=\{v:v\not\lt p\}`$ is a $`\kappa`$-tower and $`Z_-=\{v:v\not\gt p\}`$ is the dual of a $`\kappa`$-tower.

**The two outer parts.** By Proposition 26 there are a good end $`\lambda`$ of $`Z_+`$ with $`\sigma=\sigma_{Z_+}(\lambda)\lt\kappa`$ and $`p\in Z_+^-(\lambda)`$, and a spine partition $`(A_c)_{c\in C}`$ of $`Z_+`$ with room at $`\lambda`$. We write $`R(t)=R_{Z_+}(\lambda,t)`$. In $`Z`$ let $`L=Z^-(\lambda)`$ and $`L'=Z^\ge(\lambda)`$. So $`L`$ is down-closed, $`p\in L`$, $`L\cap Z_+=Z_+^-(\lambda)`$ has at most $`\sigma`$ elements, and $`L'\subseteq Z_+`$ since $`p\lt v`$ for all $`v\in L'`$. All elements of $`Z\setminus(L\cup L')`$ are incomparable to $`\lambda`$. They are in $`Z_+`$, since $`v\lt p`$ implies $`v\in L`$. As in part (c) of the proof of Lemma 24, $`C\subseteq L\cup L'`$. Let $`C'=C\cap L'`$. For $`c\in C'`$ we have $`A_c\cap L=\varnothing`$. If $`c\in C\cap L`$, then no element of $`A_c`$ is in $`L'`$. So the classes $`A_c`$ with $`c\in C'`$ cover $`L'`$ and all elements $`v\parallel\lambda`$ of $`Z`$ except for a set $`S`$ with $`|S|\le\sigma`$.

We apply the dual statements to $`Z_-`$. The dual of a good end of $`Z_-`$ is an end $`y`$ of $`Z_-`$ with a cardinal $`\rho\lt\kappa`$ in place of $`\sigma`$, and there is a spine partition $`(G_c)_{c\in D}`$ of $`Z_-`$. For an up-end $`y`$ let $`M^+=\{v\in Z:v\gt y\}`$ and $`M^-=D(y)`$, and for a down-end $`y`$ let $`M^+=U(y)`$ and $`M^-=\{v\in Z:v\lt y\}`$. Then $`p\in M^+`$, the set $`M^+`$ is up-closed, $`|M^+\cap Z_-|\le\rho`$, all elements of $`M^-`$ are smaller than all elements of $`M^+`$, $`M^-\subseteq Z_-`$, and the classes $`G_c`$ with $`c\in D'=D\cap M^-`$ are disjoint from $`M^+`$ and cover $`M^-`$ and all elements $`v\parallel y`$ of $`Z`$ except for a set $`S'`$ with $`|S'|\le\rho`$.

**The middle part.** Let $`M=L\cap M^+`$. Then $`p\in M`$. An element of $`M`$ is in $`L\cap Z_+`$ or in $`M^+\cap Z_-`$. So $`|M|\le\sigma+\rho\lt\kappa`$. Every element of $`Z`$ is in $`M`$, in $`L'`$, in $`M^-`$, or incomparable to $`\lambda`$ or to $`y`$. We have $`M^-\lt p\lt L'`$ elementwise, $`M\lt L'`$ and $`M^-\lt M`$ elementwise.

If $`M`$ is infinite, let $`\nu=|M|`$, and let $`T'`$ be $`\nu`$-stable in $`M`$. If $`M`$ is finite, let $`T'=M`$. By assumption $`T'`$ has a spine partition $`(H_c)_{c\in C''}`$.

(a) Let $`\lambda`$ be an up-end. Then $`M`$ is infinite, $`\sigma\le\nu`$, and for every $`t\in\lambda`$ at least $`\sigma`$ of the classes $`H_c`$ are contained in $`R(t)`$. To see this, let $`t_0\in\lambda`$ with $`t_0\ge p`$. It suffices to consider $`t\ge t_0`$. We have $`L=D(\lambda)`$. Each $`r\in R(t_0)`$ satisfies $`r\in L`$ and $`r\ge p`$, so $`r\in M`$. Hence $`\sigma\le|M|`$. Let $`r\in R(t_0)`$, and let $`s\in\lambda`$ with $`s\ge r`$. If $`a\in M`$ and $`a\parallel r`$, then $`a\not\lt p`$ since $`p\le r`$. So $`a\in Z_+\cap D(\lambda)`$, and $`a\not\ge s`$. Since $`\lambda`$ is a good end of $`Z_+`$, there are fewer than $`\sigma\le\nu`$ such elements $`a`$. So $`r\in T'`$ because $`T'`$ is $`\nu`$-stable in $`M`$. Hence $`R(t_0)\subseteq T'`$.

Let $`t\in\lambda`$ with $`t\ge t_0`$. Since $`|R(t)|\ge\sigma`$, at least $`\sigma`$ of the classes $`H_c`$ meet $`R(t)`$. If such a class also contains $`a\notin R(t)`$, then $`a\parallel r`$ for some $`r\in R(t)`$. As before $`a\in Z_+\cap D(\lambda)`$, and $`a\not\ge t`$ because $`a\notin R(t)`$. There are fewer than $`\sigma`$ such elements $`a`$. This proves (a).

(b) The dual statement holds if $`y`$ is a down-end, with $`\rho`$ in place of $`\sigma`$.

**The union.** The set $`D'\cup C''\cup C'`$ is a chain. We take the classes $`G_c`$, $`c\in D'`$, the classes $`H_c`$, $`c\in C''`$, and the classes $`A_c`$, $`c\in C'`$. The classes $`H_c`$ are disjoint from all others. An element of $`G_c\cap A_{c'}`$ is in neither $`M^-`$ nor $`L'`$, because $`L'`$ is disjoint from $`Z_-`$ and $`M^-`$ is disjoint from $`Z_+`$. So it is incomparable to $`\lambda`$ and to $`y`$, and it is not $`c`$ or $`c'`$. We remove all such elements from $`G_c`$. The result is a spine partition $`\mathcal P`$ of a subset of $`Z`$. All elements that are not covered are in $`S`$, in $`S'\setminus S`$ or in $`M\setminus T'`$. We assign them to classes of $`\mathcal P`$ by Lemma 16. Let $`q`$ be such an element.

- Let $`q\in S`$. Then $`q\in Z_+`$ and $`q\parallel\lambda`$. By (8.1) there is $`t\in\lambda`$ such that $`q`$ is incomparable to all elements of $`R(t)`$. At least $`\sigma`$ classes of $`\mathcal P`$ are contained in $`R(t)`$. If $`\lambda`$ is an up-end, this holds by (a). If $`\lambda`$ is a down-end, then $`R(t)\subseteq U(\lambda)=L'`$, so the at least $`\sigma`$ classes $`A_c\subseteq R(t)`$ have indices in $`C'`$.
- Let $`q\in S'\setminus S`$. Dually, there are at least $`\rho`$ classes $`X`$ of $`\mathcal P`$ with $`q\parallel X`$. Here we note that no elements have been removed from the classes $`G_c\subseteq M^-`$.
- Let $`q\in M\setminus T'`$. Then $`M`$ is infinite, and $`T'`$ $`\nu`$-attacks $`q`$. By Lemma 15(2) $`q\parallel H_c`$ for at least $`\nu`$ indices $`c`$.

We have $`|S|\le\sigma`$ and $`|S'|\le\rho`$. If $`M`$ is infinite, then $`|M\setminus T'|\le\nu`$, and if $`M`$ is finite, then $`M\setminus T'=\varnothing`$. So Lemma 16 with $`m=3`$ or $`m=2`$ gives a spine partition of $`Z`$. ∎

**Proof of Theorem 1.** Finite posets of course have spines. We show by induction that $`(\mathrm M_\kappa)`$ holds for every infinite cardinal $`\kappa`$ and $`(\mathrm S_\kappa)`$ holds for every uncountable cardinal $`\kappa`$. Suppose that this is true for all smaller cardinals. If $`\kappa=\aleph_0`$, use Proposition 17. If $`\mathrm{cf}(\kappa)\gt\omega`$, use Proposition 23. If $`\kappa`$ is uncountable and $`\mathrm{cf}(\kappa)=\omega`$, use Propositions 26 and 27. ∎

## 14. Earlier work

R. Aharoni states the theorem as [Conjecture 2.2](https://arxiv.org/pdf/2206.02576#page=2), for posets of bounded width, and credits it to Aharoni and Korman, who proved the case of width 2. It is also [Question 3.1 of Hollom](https://arxiv.org/pdf/2411.16844v5#page=8) and [Conjecture 4.3 of Hollom and Randall Shaw](https://arxiv.org/pdf/2511.13709v1#page=11). For posets that only have no infinite antichain the statement is false, by Hollom's example.

**Countable posets.** The theorem for countable posets of finite width was first proved by Shan Chenxi, [*Spines in countable posets of finite width*](https://doi.org/10.5281/zenodo.25251684), posted on 15 December 2026. Shan reports a [Lean formalization](https://doi.org/10.5281/zenodo.25251924), which we have not run. We found that paper only after the proof above was written. An [earlier note](https://github.com/1337isnot1337/solved-conjectures/blob/c12481c70aaf085d63204716d6e603ac5fe22705/research/3265-finite-width-aharoni-korman/PROOF.md) of 27 December 2026 in this repository proves the same theorem and has no priority for it. Shan's proof also builds maximal tubes from small pieces. The protected tubes in that paper are the admissible sets of Section 2 for $`\kappa=\aleph_0`$, and its Section 2 contains Lemma 3 for this cardinal. The constructions of the pieces are different. Shan's paper uses countability in several places and does not treat uncountable posets.

**Tubes.** For $`\kappa=\aleph_0`$ the stable sets are the maximal tubes of [Hollom's paper on tubes](https://arxiv.org/abs/2607.02500v2). Its Proposition 4.3 says that a countable poset without infinite antichains has a spine if it has a maximal tube, and the argument in (8.2) and Proposition 17 is of this kind. The spine of a poset in which every element is incomparable to only finitely many elements is due to [Zaguia](https://arxiv.org/pdf/2303.01689v1#page=2).
