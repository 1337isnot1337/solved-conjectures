# Countable posets of finite width have a spine

This note answers, for countable posets, Question 3.1 of L. Hollom, [*The Aharoni–Korman conjecture is false*](https://arxiv.org/pdf/2411.16844v5#page=8). Uncountable posets are not treated.

## 1. Statement

A *spine* of a poset $`P`$ is a chain $`C`$ for which there is a partition of $`P`$ into antichains that all meet $`C`$. The *width* of $`P`$ is finite if some integer bounds the sizes of all antichains. Hollom asks whether every poset of finite width has a spine. He notes that this was open even for countable posets of width 3.

**Theorem 1.** Every countable poset of finite width has a spine.

We write $`x\parallel y`$ if $`x`$ and $`y`$ are incomparable, and $`I(x)=\{y:y\parallel x\}`$, so $`x\notin I(x)`$. For a subset $`T`$ of a poset $`P`$ let

```math
\varphi_P(T)=\{x\in P: I(x)\cap T\text{ is finite}\}.
```

We call $`T`$ *stable in $`P`$* if $`\varphi_P(T)=T`$. So every element of a stable set is incomparable to only finitely many of its elements, and every element outside is incomparable to infinitely many of them. Hollom calls such sets maximal tubes. We say that $`T`$ *attacks* $`x`$ if $`I(x)\cap T`$ is infinite.

**Theorem 2.** Every countable poset of finite width has a stable set.

**Theorem 2 implies Theorem 1.** This is [Proposition 4.3 of Hollom](https://arxiv.org/abs/2607.02500v2). We include the argument. Let $`T`$ be stable in $`P`$. Every element of $`T`$ is incomparable to only finitely many elements of $`T`$. By [Zaguia’s Theorem 4](https://arxiv.org/pdf/2303.01689v1#page=2), $`T`$ has a spine $`C`$, with a partition into antichains $`A_c`$ $`(c\in C)`$, $`c\in A_c`$.

Let $`p\in P\setminus T`$. We claim that $`p`$ is incomparable to all elements of $`A_c`$ for infinitely many $`c`$. As $`I(p)\cap T`$ is infinite and has no infinite antichain, it contains an infinite chain, so by symmetry we may assume that it contains a sequence $`g_0>g_1>\dots`$. Let $`g_i\in A_{c_i}`$. The $`c_i`$ are distinct. Suppose that for infinitely many $`i`$ there is $`a_i\in A_{c_i}`$ comparable to $`p`$. Then $`a_i\ne g_i`$ and $`a_i\parallel g_i`$. Since $`a_i\in T`$, it is comparable to $`g_l`$ for all large $`l`$.

- If $`a_i\lt p`$, then $`a_i\not>g_l`$ for all $`l`$, since $`p\parallel g_l`$. So $`a_i\lt g_l`$ for large $`l`$, and then $`a_i\lt g_i`$, a contradiction.
- So $`a_i>p`$ for infinitely many $`i`$. These $`a_i`$ are distinct elements of $`T`$, so one of them is comparable to $`g_0`$. If $`a_i\ge g_0`$, then $`a_i\ge g_i`$, a contradiction. If $`a_i\lt g_0`$, then $`p\lt g_0`$, a contradiction.

This proves the claim. Enumerate $`P\setminus T`$ and add its elements one after another to antichains $`A_c`$, each to one that has not been used before and all of whose elements are incomparable to it. The result is a partition of $`P`$ into antichains that meet $`C`$. ∎

The rest of the note proves Theorem 2.

## 2. Admissible sets

Let $`P`$ be any poset and $`\varphi=\varphi_P`$. If $`S\subseteq T`$, then $`\varphi(T)\subseteq\varphi(S)`$. A set $`K\subseteq P`$ is *admissible in $`P`$* if $`K\subseteq\varphi(K)`$ and $`K\subseteq\varphi(\varphi(K))`$. In words, for each $`k\in K`$ the set $`I(k)\cap K`$ is finite, and $`K`$ attacks all but finitely many elements of $`I(k)`$. Stable sets are admissible. If $`I(x)`$ is finite, then $`\{x\}`$ is admissible.

**Lemma 3.** If every nonempty subset $`U`$ of $`P`$ has a nonempty subset that is admissible in $`U`$, then $`P`$ has a stable set.

*Proof.* Let $`(L_a)`$ be a chain of admissible sets with union $`L`$, and let $`l\in L_a`$. For $`L_b\supseteq L_a`$ we have $`L_b\subseteq\varphi(L_b)\subseteq\varphi(L_a)`$. So $`L\subseteq\varphi(L_a)`$. Also $`\varphi(L)\subseteq\varphi(L_a)`$. As $`l\in\varphi(\varphi(L_a))`$, the sets $`I(l)\cap L`$ and $`I(l)\cap\varphi(L)`$ are finite. So $`L`$ is admissible. By Zorn's lemma there is a maximal admissible set $`L`$, possibly empty.

The set $`L_1=\varphi(\varphi(L))\supseteq L`$ is admissible. To see this, apply the monotone map $`\varphi\circ\varphi`$ to $`L\subseteq\varphi(L)`$ and to $`L\subseteq L_1`$. So $`L_1=L`$. Let $`G=\varphi(L)\supseteq L`$. Then $`\varphi(G)=L`$. If $`G=L`$, then $`L`$ is stable.

Otherwise let $`U=G\setminus L`$, and let $`K\ne\varnothing`$ be admissible in $`U`$. Put $`M=L\cup K`$. We have $`L=\varphi(G)\subseteq\varphi(K)`$, so $`\varphi(M)=\varphi(L)\cap\varphi(K)=G\cap\varphi(K)=L\cup\varphi_U(K)`$. Hence $`M\subseteq\varphi(M)`$. Moreover $`\varphi(\varphi(M))=\varphi(L)\cap\varphi(\varphi_U(K))`$. This contains $`K`$, since $`K\subseteq G`$ and $`K`$ is admissible in $`U`$. It contains $`L`$, since $`L\subseteq\varphi(L)`$ and $`L=\varphi(G)\subseteq\varphi(\varphi_U(K))`$. So $`M`$ is admissible, which contradicts the maximality of $`L`$. ∎

## 3. Ends

From now on all posets have finite width. So every infinite set contains an infinite chain, and therefore a strictly decreasing or a strictly increasing sequence.

A *down-end* is a strictly decreasing sequence $`e=(e_0>e_1>\dots)`$. Let $`U(e)=\{u:u\ge e_m\text{ for some }m\}`$. An *up-end* is a strictly increasing sequence $`z=(z_0\lt z_1\lt\dots)`$, with $`D(z)=\{u:u\le z_m\text{ for some }m\}`$. An end is *in* a set $`X`$ if all but finitely many of its terms are in $`X`$. Two down-ends $`e,f`$ are *equivalent*, $`e\sim f`$, if $`U(e)=U(f)`$, and similarly for up-ends. For $`x\in P`$ write $`x\lt e`$ if $`x\lt e_m`$ for all $`m`$, and $`x\parallel e`$ if $`x\parallel e_m`$ for all large $`m`$. For down-ends $`e,f`$ write $`e\lt f`$ if $`e_m\lt f`$ for some $`m`$, and hence for all larger $`m`$.

(3.1) For $`x\in P`$ and a down-end $`e`$ exactly one of $`x\in U(e)`$, $`x\lt e`$, $`x\parallel e`$ holds. Indeed, if $`x\notin U(e)`$ and $`x\not\lt e_m`$, then $`x\parallel e_l`$ for all $`l\ge m`$.

(3.2) A set $`T`$ attacks $`x`$ if and only if there is an end in $`T`$ all of whose terms are in $`I(x)`$.

(3.3) If $`e\sim f`$, then $`x\lt e`$ if and only if $`x\lt f`$, and $`x\parallel e`$ if and only if $`x\parallel f`$.

(3.4) Let $`e`$ be a down-end, let $`X\subseteq U(e)`$, and suppose that for every large $`m`$ the set $`X`$ contains an element incomparable to $`e_m`$. Then there are a down-end $`x`$ in $`X`$ and indices $`m_0\lt m_1\lt\dots`$ such that $`x_r\parallel e_{m_r}`$ for all $`r`$.

*Proof of (3.4).* Partition the poset into finitely many chains. One of them, $`A`$, contains an element of $`X\cap I(e_m)`$ for all $`m`$ in an infinite set $`M`$. Choose $`m_0\in M`$ and $`x_0\in A\cap X\cap I(e_{m_0})`$. Given $`x_r\in U(e)`$, choose $`m_{r+1}\in M`$ larger than $`m_r`$ with $`e_{m_{r+1}}\lt x_r`$, and $`x_{r+1}\in A\cap X\cap I(e_{m_{r+1}})`$. Then $`x_{r+1}\not\ge x_r`$, so $`x_{r+1}\lt x_r`$ because $`A`$ is a chain. ∎

**Lemma 4.** Let $`B`$ be one of the sets $`U(\tau)`$, $`D(z)`$, $`U(\tau)\cap D(z)`$, where $`\tau`$ is a down-end and $`z`$ is an up-end of a poset $`U`$, and $`\tau`$ is in $`D(z)`$ in the last case. If $`K`$ is stable in $`B`$, then $`K`$ is nonempty and admissible in $`U`$.

*Proof.* If $`K=\varnothing`$, then $`\varphi_B(K)=B\ne\varnothing`$, so $`K`$ is not stable. Let $`k\in K`$. Then $`I(k)\cap K`$ is finite, and $`K`$ attacks all elements of $`B\setminus K`$. It remains to show that $`K`$ attacks every $`u\in I(k)\setminus B`$. By symmetry we may assume that $`B\subseteq U(\tau)`$ and $`u\notin U(\tau)`$. All large terms of $`\tau`$ are in $`B`$. Since $`k\in U(\tau)`$, $`u\lt\tau`$ would imply $`u\lt k`$. So $`u\parallel\tau`$ by (3.1). If infinitely many terms of $`\tau`$ are in $`K`$, then $`K`$ attacks $`u`$.

Otherwise $`K`$ attacks $`\tau_m`$ for all large $`m`$. By (3.4) there are a down-end $`x`$ in $`K`$ and $`m_0\lt m_1\lt\dots`$ with $`x_r\parallel\tau_{m_r}`$. If $`u\in U(x)`$, then $`u\in U(\tau)`$, a contradiction. Suppose $`u\lt x`$. As $`k\in K`$, $`k`$ is comparable to $`x_r`$ for all large $`r`$. If $`k\ge x_r`$ for some $`r`$, then $`u\lt k`$, a contradiction. So $`k\lt x_r`$ for all large $`r`$. But $`k>\tau_{m_r}`$ for all large $`r`$, so $`x_r>\tau_{m_r}`$, a contradiction. Hence $`u\parallel x`$ by (3.1), and $`K`$ attacks $`u`$. ∎

**Lemma 5.** Let $`Q`$ be a poset without up-ends.

1. There is no infinite strictly decreasing sequence of up-closed subsets of $`Q`$.
2. $`Q`$ has a stable set.

*Proof.* (1) If $`V_0\supsetneq V_1\supsetneq\dots`$ are up-closed and $`v_n\in V_n\setminus V_{n+1}`$, then $`v_n\not\ge v_m`$ for $`n\lt m`$. As there are no infinite antichains, Ramsey's theorem gives an up-end.

(2) We use Lemma 3. Let $`U\subseteq Q`$ be nonempty. If $`I(x)\cap U`$ is finite for some $`x\in U`$, then $`\{x\}`$ is admissible in $`U`$. Otherwise $`U`$ is infinite and has a down-end. By (1) there is a down-end $`e`$ in $`U`$ for which $`U(e)`$, taken in $`U`$, is minimal. Let $`u\in U(e)`$. If $`I(u)\cap U(e)`$ were infinite, it would contain a down-end $`f`$. Then $`U(f)\subseteq U(e)`$, so $`U(f)=U(e)\ni u`$, which contradicts $`f_m\parallel u`$. So $`U(e)`$ is stable in itself, and it is admissible in $`U`$ by Lemma 4. ∎

**Lemma 6 (cutting at an end).** Let $`T`$ be stable in $`Q`$, let $`f`$ be a down-end in $`T`$, and let $`S`$ be stable in $`Q^-(f)=\{v\in Q:v\lt f\}`$. Then $`T'=(T\cap U(f))\cup S`$ is stable in $`Q`$. Moreover $`T\cap U(f)`$ is stable in $`Q\cap U(f)`$.

*Proof.* Every element of $`Q^-(f)`$ is smaller than every element of $`U(f)`$. Let $`v\in Q`$.

If $`v\parallel f`$, then $`v\notin T'`$, and $`T'`$ attacks $`v`$ because large terms of $`f`$ are in $`T\cap U(f)`$.

If $`v\lt f`$, then $`I(v)\cap T'=I(v)\cap S`$, and $`v\in T'`$ if and only if $`v\in S`$.

Let $`v\in U(f)`$. Then $`I(v)\cap T'=I(v)\cap T\cap U(f)`$. We claim that this is $`I(v)\cap T`$. Let $`t\in I(v)\cap T`$ and $`t\notin U(f)`$. Then $`t\not\lt f`$, since otherwise $`t\lt v`$. So $`t\parallel f`$, which is impossible as $`t`$ and $`f`$ are in $`T`$. Hence $`v\in T'`$ if and only if $`v\in T`$, which holds if and only if $`I(v)\cap T=I(v)\cap T'=I(v)\cap T\cap U(f)`$ is finite. This proves both statements. ∎

## 4. The setting

We prove Theorem 2 by induction on the width. For width at most 1 the whole poset is stable. Let $`w\ge2`$, and suppose that every countable poset of width less than $`w`$ has a stable set. By Lemma 3 it suffices to show that every nonempty countable poset $`U`$ of width at most $`w`$ has a nonempty admissible subset. Suppose that $`U`$ is a counterexample. Then $`U`$ has no stable set, so its width is $`w`$. By Lemma 4, for all down-ends $`\tau`$ and up-ends $`z`$ of $`U`$,

(4.1) $`U(\tau)`$, $`D(z)`$ and, if $`\tau`$ is in $`D(z)`$, $`U(\tau)\cap D(z)`$ have no stable sets. In particular they have width $`w`$, and by Lemma 5 $`U(\tau)`$ has an up-end.

(4.2) There are no $`x\in U`$, down-end $`\tau`$ and up-end $`z`$ with $`\tau`$ in $`D(z)`$, $`x\parallel\tau`$ and $`x\parallel z`$. Otherwise we may assume that $`x\parallel\tau_m`$ and $`x\parallel z_m`$ for all $`m`$. Let $`b\in U(\tau)\cap D(z)`$, say $`\tau_m\le b\le z_n`$. If $`x\le b`$, then $`x\le z_n`$. If $`x\ge b`$, then $`x\ge\tau_m`$. So $`U(\tau)\cap D(z)\subseteq I(x)`$ has width less than $`w`$, a contradiction to (4.1).

We call a down-end $`e`$ of $`U`$ *guarded* if $`x\parallel e`$ for some $`x\in U`$. The set $`I(x)`$ is infinite for each $`x\in U`$, since otherwise $`\{x\}`$ is admissible. So there is an end in $`I(x)`$. The assumptions on $`U`$ are symmetric under reversing the order. So we may assume that $`U`$ has a guarded down-end.

**Lemma 7.** Let $`e`$ be a guarded down-end of $`U`$. Then there is $`M`$ such that $`e_M\in D(y)`$ for every up-end $`y`$ in $`U(e)`$.

*Proof.* First we show:

(a) Let $`g`$ be a down-end of $`U`$ and let $`x\in U`$ with $`x\parallel g_m`$ for all $`m`$. Then no up-end $`y`$ in $`U(g)`$ satisfies $`y_n\lt g_0`$ for all $`n`$. Otherwise $`x\not\le y_n`$ for all $`n`$, and $`x\not\ge y_n`$ for all large $`n`$ because $`y_n\in U(g)`$. So $`x\parallel y`$. As $`g`$ is in $`D(y)`$, this contradicts (4.2).

Let $`x\parallel e`$. If the lemma holds for a tail of $`e`$, it holds for $`e`$. So we may assume that $`x\parallel e_m`$ for all $`m`$. Suppose that the lemma fails. Then for every $`m`$ there is an up-end $`y^m`$ in $`U(e)`$ with $`e_m\notin D(y^m)`$. By (a) not all terms of $`y^m`$ are smaller than $`e_m\le e_0`$, so $`y^m_n\parallel e_m`$ for all large $`n`$. We may assume that this holds for all $`n`$, that all terms of $`y^m`$ are in $`U(e)`$, and that they are in one chain $`A^m`$ of a fixed partition of $`U`$ into $`w`$ chains. Let $`A^m=A`$ for all $`m`$ in the infinite set $`M`$. Choose $`m_0\in M`$ and $`p_0=y^{m_0}_0`$. Given $`p_r\in U(e)`$, choose $`m_{r+1}\in M`$ with $`m_{r+1}>m_r`$ and $`e_{m_{r+1}}\lt p_r`$. Every term $`y`$ of $`y^{m_{r+1}}`$ is incomparable to $`e_{m_{r+1}}`$, so $`y\not\ge p_r`$, and $`y\lt p_r`$ since both are in $`A`$. Let $`p_{r+1}=y^{m_{r+1}}_0`$.

So $`p=(p_0>p_1>\dots)`$ is a down-end in $`U(e)`$, $`p_r\parallel e_{m_r}`$, and for every $`r`$ the up-end $`y^{m_{r+1}}`$ is in $`U(p)`$ and all its terms are smaller than $`p_r`$. For each $`m`$ and each $`r`$ with $`m_r\ge m`$ we have $`p_r\not\ge e_m`$. By (3.1), $`e_m\parallel p`$ or $`e_m\in U(p)`$. Suppose that $`e_m\parallel p`$ for some $`m`$. Then $`e_m`$ is incomparable to all terms of the tail $`g=(p_r>p_{r+1}>\dots)`$ for some $`r`$, and the up-end $`y^{m_{r+1}}`$ contradicts (a) for $`g`$ and $`e_m`$. So $`e_0\in U(p)`$, say $`p_r\le e_0`$. Then all terms of the up-end $`y^{m_{r+1}}`$ in $`U(e)`$ are smaller than $`e_0`$, which contradicts (a). ∎

**Lemma 8.** Let $`\tau`$ be a guarded down-end of $`U`$. Then there is an up-end $`z`$ in $`U(\tau)`$ such that every up-end $`y`$ in $`U(\tau)\cap D(z)`$ satisfies $`D(y)=D(z)`$.

*Proof.* Let $`\mathcal D`$ be the set of all $`D(y)`$ with $`y`$ an up-end in $`U(\tau)`$. It is nonempty by (4.1). We need a minimal element of $`\mathcal D`$. By Zorn's lemma, it is enough to show that each chain $`\mathcal C\subseteq\mathcal D`$ without a least element has a lower bound in $`\mathcal D`$. As $`U`$ is countable, there are $`D(y^0)\supsetneq D(y^1)\supsetneq\dots`$ in $`\mathcal C`$ whose intersection is $`\bigcap\mathcal C`$. Suppose that $`\mathcal C`$ has no lower bound in $`\mathcal D`$. Choose a term $`q_n`$ of $`y^n`$ in $`U(\tau)\setminus D(y^{n+1})`$. For $`n\lt m`$ we have $`q_m\in D(y^{n+1})`$ and hence $`q_n\not\le q_m`$. By Ramsey's theorem there are $`n_0\lt n_1\lt\dots`$ such that $`\zeta=(q_{n_0}>q_{n_1}>\dots)`$ is a down-end in $`U(\tau)`$. For each $`r`$ the up-end $`y^{n_{r+1}}`$ is in $`U(\zeta)`$, and $`\zeta_r=q_{n_r}\notin D(y^{n_r+1})\supseteq D(y^{n_{r+1}})`$. By Lemma 7, $`\zeta`$ is not guarded. So $`U`$ is the disjoint union of $`R=U(\zeta)`$ and $`L=\{u:u\lt\zeta\}`$, and every element of $`L`$ is smaller than every element of $`R`$.

Since $`\tau`$ is guarded, $`\tau\not\sim\zeta`$. As $`\zeta`$ is in $`U(\tau)`$, some $`\tau_m`$ is not in $`U(\zeta)`$, so $`\tau`$ is in $`L`$. Let $`N=U(\tau)\cap L`$. If $`y`$ is an up-end in $`N`$, then $`y_n\lt q_{n_r}`$ for all $`n`$ and $`r`$, so $`D(y)\subseteq\bigcap_r D(y^{n_r})=\bigcap\mathcal C`$, and $`D(y)`$ is a lower bound of $`\mathcal C`$ in $`\mathcal D`$, a contradiction. So $`N`$ has no up-ends, and by Lemma 5 it has a stable set $`K`$. By Lemma 4, applied to the poset $`L`$, $`K`$ is nonempty and admissible in $`L`$. No element of $`R`$ is incomparable to an element of $`K`$. So $`K`$ is admissible in $`U`$, a contradiction. ∎

Fix a guarded down-end $`\tau`$ and $`z`$ as in Lemma 8. We may assume that all terms of $`z`$ are in $`U(\tau)`$. Then $`\tau`$ is in $`D(z)`$. Let

```math
B=U(\tau)\cap D(z),\qquad B_n=\{b\in B:b\lt z_n\}.
```

So $`B_0\subseteq B_1\subseteq\dots`$, $`B=\bigcup_n B_n`$, and each $`B_n`$ is down-closed in $`B`$. By the choice of $`z`$, each up-end $`y`$ in $`B`$ satisfies $`D(y)=D(z)\supseteq B`$. So for all $`n`$ and all $`u\in B`$,

(4.3) $`B_n`$ has no up-end, and $`I(u)\cap B`$ has no up-end.

**Lemma 9.** For every $`n`$ there is a down-end $`e`$ in $`B`$ with no term in $`B_n`$.

*Proof.* Otherwise all down-ends in $`B`$ are in $`B_n`$ for some $`n`$. The set $`U(e)\cap B`$ is determined by the up-closed subset $`U(e)\cap B_n`$ of $`B_n`$. By (4.3) and Lemma 5(1) there is a down-end $`e`$ in $`B`$ for which $`U(e)\cap B`$ is minimal. Let $`B'=U(e)\cap D(z)`$. As $`e`$ is in $`U(\tau)`$, we have $`B'\subseteq B`$. Let $`u\in B'`$. By (4.3) there is no up-end in $`I(u)\cap B'`$. If $`f`$ is a down-end in $`I(u)\cap B'`$, then $`U(f)\cap B=U(e)\cap B\ni u`$, a contradiction. So $`I(u)\cap B'`$ is finite for all $`u\in B'`$, and $`B'`$ is stable in itself. This contradicts (4.1). ∎

**Lemma 10.** For every $`n`$ there is $`m`$ such that $`I(u)\cap B\subseteq B_m`$ for all $`u\in B_n`$.

*Proof.* Otherwise there are $`u_k\in B_n`$ and $`v_k\in B\setminus B_k`$ with $`u_k\parallel v_k`$ for all $`k`$. Every $`B_m`$ contains only finitely many $`v_k`$. So no subsequence of $`(v_k)`$ is constant or strictly decreasing, and by Ramsey's theorem we may pass to a subsequence for which $`(v_k)`$ is an up-end in $`B`$. By (4.3) $`(u_k)`$ has no strictly increasing subsequence. So we may also assume that $`(u_k)`$ is constant or strictly decreasing. As $`D((v_k))=D(z)\ni u_0`$, there is $`k`$ with $`u_0\le v_k`$. Then $`u_k\le u_0\le v_k`$, a contradiction. ∎

## 5. Changing a stable set below an end

By (4.3) and Lemma 5 every subset of $`B_N`$ has a stable set, for each $`N`$. For a down-end $`h`$ in $`B`$ let $`B^-(h)=\{v\in B:v\lt h\}`$. Some $`B_N`$ contains a term of $`h`$, and then $`B^-(h)\subseteq B_N`$. We say that a set $`T`$ *reaches* a down-end $`\lambda`$ if there is a down-end $`f\sim\lambda`$ in $`T`$.

**Lemma 11.** For every down-end $`\lambda`$ in $`B`$ there is an index $`k(\lambda)`$ with the following property. Let $`h`$ be a down-end in $`B`$ with $`\lambda\lt h`$ and $`h_i\lt\lambda_{k(\lambda)}`$ for some $`i`$. Then $`B^-(h)`$ has a stable set that reaches $`\lambda`$.

*Proof.* Let $`X`$ be the set of all down-ends $`x`$ in $`U(\lambda)\cap B`$ with $`\lambda_m\parallel x`$ for all large $`m`$. Let $`U`$ be partitioned into chains $`A_1,\dots,A_w`$.

(a) If $`x,y\in X`$ are in the same chain $`A_j`$, then $`x\sim y`$. Let $`r`$ be large, so that $`x_r\in A_j\cap U(\lambda)`$. Then $`x_r\ge\lambda_m`$ for all large $`m`$. If $`y_s\ge x_r`$ for all large $`s`$, then $`y_s\ge\lambda_m`$ for all large $`s`$ and $`m`$, which contradicts $`\lambda_m\parallel y`$. So $`y_s\lt x_r`$ for some $`s`$. By symmetry $`x\sim y`$.

Every $`x\in X`$ has a subsequence in one of the chains $`A_j`$, which is equivalent to $`x`$ and in $`X`$ by (3.3). So $`X`$ contains at most $`w`$ equivalence classes. By (3.3) there is $`k=k(\lambda)`$ such that $`\lambda_k\parallel x`$ for all $`x\in X`$.

Let $`h`$ be as in the lemma. Let $`V=U(\lambda)\cap B^-(h)`$. As $`\lambda\lt h`$, $`\lambda`$ is in $`V`$. The set $`V`$ has a stable set $`S`$.

(b) $`S`$ reaches $`\lambda`$. Suppose not. Then $`S`$ contains only finitely many terms of $`\lambda`$, so $`S`$ attacks $`\lambda_m`$ for all large $`m`$. By (3.4) there are a down-end $`x`$ in $`S`$ and indices $`m_0\lt m_1\lt\dots`$ with $`x_r\parallel\lambda_{m_r}`$ for all $`r`$. Since $`x\not\sim\lambda`$ and $`x`$ is in $`U(\lambda)`$, there is $`m`$ with $`\lambda_m\notin U(x)`$. Let $`l\ge m`$. Then $`\lambda_l\notin U(x)`$. If $`\lambda_l\lt x`$, then $`\lambda_{m_r}\le\lambda_l\lt x_r`$ for every $`r`$ with $`m_r\ge l`$, a contradiction. So $`\lambda_l\parallel x`$ for all $`l\ge m`$ and $`x\in X`$. Hence $`\lambda_k\parallel x`$. But $`x_r\lt h_i\lt\lambda_k`$ for all large $`r`$, a contradiction.

Let $`S_0`$ be a stable set of $`\{v\in B:v\lt\lambda\}\subseteq B^-(h)`$. We show that $`S\cup S_0`$ is stable in $`B^-(h)`$. Let $`v\in B^-(h)`$. If $`v\parallel\lambda`$, then $`v\notin S\cup S_0`$, and $`S`$ attacks $`v`$ by (b) and (3.3). If $`v\lt\lambda`$, then $`v`$ is smaller than all elements of $`S`$, so $`I(v)\cap(S\cup S_0)=I(v)\cap S_0`$, which is finite if and only if $`v\in S_0`$. If $`v\in U(\lambda)`$, then $`v\in V`$ and $`v`$ is larger than all elements of $`S_0`$, so $`I(v)\cap(S\cup S_0)=I(v)\cap S`$, which is finite if and only if $`v\in S`$. ∎

For each down-end $`\lambda`$ in $`B`$ fix $`k(\lambda)`$ as in Lemma 11. Let $`N_\lambda`$ be the set of all down-ends $`h`$ in $`B`$ such that $`h\sim\lambda`$, or $`\lambda\lt h`$ and $`h_i\lt\lambda_{k(\lambda)}`$ for some $`i`$.

**Lemma 12.** Let $`Q\subseteq B`$ be $`B^-(g)`$ for a down-end $`g`$ in $`B`$. Let $`T`$ be stable in $`Q`$, let $`f`$ be a down-end in $`T`$, and let $`f\in N_\lambda`$. Then $`Q`$ has a stable set that reaches $`\lambda`$.

*Proof.* If $`f\sim\lambda`$, then $`T`$ is such a set. Otherwise $`B^-(f)`$ has a stable set $`S`$ that reaches $`\lambda`$, by Lemma 11. As $`f`$ is in $`Q`$, we have $`\{v\in Q:v\lt f\}=B^-(f)`$. By Lemma 6 the set $`(T\cap U(f))\cup S`$ is stable in $`Q`$. ∎

## 6. Bands and compactness

By Lemma 10 there is a nondecreasing function $`\mu:\mathbb N\to\mathbb N`$ with $`\mu(n)\ge n`$ and

(6.1) $`I(u)\cap B\subseteq B_{\mu(n)}`$ for all $`u\in B_n`$.

Let $`c_0=0`$. Given $`c_n`$, let $`e^{(n)}`$ be a down-end in $`B`$ with no term in $`B_{\mu(\mu(c_n))}`$, which exists by Lemma 9. We may assume that all its terms are in $`B`$. Let $`b_n`$ be such that $`e^{(n)}_0\in B_{b_n}`$, and let $`c_{n+1}=\mu(b_n)`$. Then all terms of $`e^{(n)}`$ are in $`B_{b_n}`$, and $`c_{n+1}\ge b_n>\mu(\mu(c_n))\ge c_n`$. Let $`E_n`$ be the set of all down-ends with all terms in $`B_{c_{n+1}}\setminus B_{\mu(c_n)}`$. So $`e^{(n)}\in E_n`$.

(6.2) If $`h\in E_n`$, then $`B_{c_n}\subseteq B^-(h)`$. To see this, let $`v\in B_{c_n}`$. If $`v\ge h_i`$ for some $`i`$, then $`h_i\in B_{c_n}`$. If $`v\parallel h_i`$ for some $`i`$, then $`h_i\in B_{\mu(c_n)}`$ by (6.1). Both are impossible. So $`v\lt h`$.

(6.3) Let $`h\in E_{n+1}`$, and let $`T`$ be stable in $`B^-(h)`$. Then there is a down-end $`f\in E_n`$ in $`T`$. To see this, note that $`B^-(h)\supseteq B_{c_{n+1}}`$ by (6.2), so all terms of $`e=e^{(n)}`$ are in $`B^-(h)`$. If infinitely many of them are in $`T`$, they form such an $`f`$. Otherwise there is $`m`$ with $`e_m\notin T`$, and $`T`$ attacks $`e_m`$. As $`B^-(h)`$ has no up-end, there is a down-end $`f`$ with all terms in $`T\cap I(e_m)`$. By (6.1) and $`e_m\in B_{b_n}`$ all $`f_i`$ are in $`B_{c_{n+1}}`$. If $`f_i\in B_{\mu(c_n)}`$, then $`e_m\in B_{\mu(\mu(c_n))}`$ by (6.1), a contradiction. So $`f\in E_n`$.

**Lemma 13.** For every $`n`$ there is a finite set $`F_n\subseteq E_n`$ with $`E_n\subseteq\bigcup_{\lambda\in F_n}N_\lambda`$.

*Proof.* Let $`C=B_{c_{n+1}}`$. For $`e\in E_n`$ the set $`U(e)`$ is determined by $`C\setminus U(e)`$, which is a down-closed subset of $`C`$. As $`C`$ has no up-ends and no infinite antichains, every down-closed subset of $`C`$ consists of the elements of $`C`$ that are at most one of its finitely many maximal elements. Since $`C`$ is countable, there are only countably many such sets. So $`E_n`$ has only countably many equivalence classes. Let $`\lambda^0,\lambda^1,\dots`$ be representatives in $`E_n`$ (with repetitions if there are only finitely many classes).

Suppose that the lemma fails. Then for every $`j`$ there is $`f^j\in E_n`$ that is not in $`N_{\lambda^0}\cup\dots\cup N_{\lambda^j}`$. We may replace each $`f^j`$ by a subsequence in one of the chains $`A_1,\dots,A_w`$, because $`N_\lambda`$ is closed under equivalence. The $`f^j`$ equivalent to $`\lambda^i`$ have $`j\lt i`$. So there is an infinite set $`M`$ such that the $`f^j`$ $`(j\in M)`$ are in the same chain $`A`$ and pairwise inequivalent. For two such ends $`f^j,f^l`$ one of them has a term that is not in $`U`$ of the other, so $`f^j\lt f^l`$ or $`f^l\lt f^j`$. By Ramsey's theorem there are $`j_0\lt j_1\lt\dots`$ in $`M`$ with $`f^{j_0}\lt f^{j_1}\lt\dots`$ or $`f^{j_0}>f^{j_1}>\dots`$. In the first case choose terms $`x_r`$ of $`f^{j_r}`$ with $`x_r\lt f^{j_{r+1}}`$. Then $`x_0\lt x_1\lt\dots`$ is an up-end in $`C`$, a contradiction. In the second case let $`x_0=f^{j_0}_0`$, and for $`r\ge1`$ let $`x_r`$ be a term of $`f^{j_r}`$ with $`x_r\lt f^{j_{r-1}}`$. Then $`x=(x_0>x_1>\dots)`$ is a down-end in $`E_n`$, so $`x\sim\lambda^i`$ for some $`i`$. Let $`\lambda=\lambda^i`$. There is $`s`$ with $`x_s\le\lambda_{k(\lambda)}`$. For $`r>s`$ the term $`x_r`$ of $`f^{j_r}`$ satisfies $`x_r\lt x_s\le\lambda_{k(\lambda)}`$. Also $`x_{r+1}\lt f^{j_r}`$, so $`\lambda\lt f^{j_r}`$. Hence $`f^{j_r}\in N_{\lambda^i}`$ for all $`r>s`$. For $`j_r\ge i`$ this contradicts the choice of $`f^{j_r}`$. ∎

**Lemma 14.** For every $`n`$ and $`h\in E_{n+1}`$ there is $`\lambda\in F_n`$ such that $`\lambda\lt h`$ and $`B^-(h)`$ has a stable set that reaches $`\lambda`$.

*Proof.* The set $`B^-(h)`$ has a stable set $`T`$. By (6.3) there is $`f\in E_n`$ in $`T`$, and $`f\in N_\lambda`$ for some $`\lambda\in F_n`$. By (6.2) all terms of $`\lambda`$ are in $`B_{c_{n+1}}\subseteq B^-(h)`$, so $`\lambda\lt h`$. Now apply Lemma 12. ∎

## 7. End of the proof of Theorem 2

For $`\lambda\in F_n`$ and $`h\in F_{n+1}`$ write $`\lambda\to h`$ if $`\lambda`$ and $`h`$ are as in Lemma 14. Every $`F_N`$ is nonempty since $`E_N`$ is. Starting with an element of $`F_N`$ and using Lemma 14 repeatedly, we get for every $`N`$ a sequence $`\lambda^0\to\lambda^1\to\dots\to\lambda^N`$ with $`\lambda^n\in F_n`$ for all $`n`$. As the sets $`F_n`$ are finite, König's lemma gives an infinite sequence $`\lambda^0\to\lambda^1\to\cdots`$ with $`\lambda^n\in F_n`$ for all $`n`$.

For each $`n`$ let $`T_n`$ be a stable set of $`B^-(\lambda^{n+1})`$ that contains a down-end $`f^n\sim\lambda^n`$. By Lemma 6 the set $`S_n=T_n\cap U(\lambda^n)`$ is stable in

```math
V_n=\{v\in B:v\in U(\lambda^n),\ v\lt\lambda^{n+1}\},
```

and $`f^n`$ is in $`S_n`$. Let $`W=U(\lambda^0)\cap D(z)`$. Since $`\lambda^0`$ is in $`B`$, we have $`W\subseteq B`$, and $`\lambda^0`$ is in $`D(z)`$. We show that $`S=\bigcup_n S_n`$ is stable in $`W`$. This contradicts (4.1) and proves Theorem 2.

Since $`\lambda^n\lt\lambda^{n+1}`$ for all $`n`$, every $`v\lt\lambda^n`$ satisfies $`v\lt\lambda^m`$ for all $`m\ge n`$, and $`U(\lambda^m)\subseteq U(\lambda^n)`$ for $`m\ge n`$. So $`S\subseteq W`$. Moreover:

(7.1) If $`m\lt n`$, then every element of $`V_m`$ is smaller than $`\lambda^n`$, and hence smaller than every element of $`U(\lambda^n)`$.

Let $`v\in W`$. Then $`v\in B_{c_n}`$ for some $`n\ge1`$, and $`v\lt\lambda^n`$ by (6.2). Also $`v\not\lt\lambda^0`$, because $`v\in U(\lambda^0)`$. So there is a unique $`n\ge0`$ with $`v\not\lt\lambda^n`$ and $`v\lt\lambda^{n+1}`$.

*Case 1: $`v\parallel\lambda^n`$.* Then $`v\parallel f^n`$, so $`S`$ attacks $`v`$. We have $`v\notin S_n`$ since $`v\notin U(\lambda^n)`$. If $`m\lt n`$, then $`v\notin S_m`$ by (7.1). If $`m>n`$, then $`v\lt\lambda^m`$, so $`v\notin U(\lambda^m)\supseteq S_m`$. Hence $`v\notin S`$.

*Case 2: $`v\in U(\lambda^n)`$.* Then $`v\in V_n`$. For $`m\lt n`$ the elements of $`S_m`$ are smaller than $`v`$ by (7.1). For $`m>n`$ the elements of $`S_m\subseteq U(\lambda^m)`$ are larger than $`v`$, because $`v\lt\lambda^m`$. So $`I(v)\cap S=I(v)\cap S_n`$, and $`v\in S`$ if and only if $`v\in S_n`$. As $`S_n`$ is stable in $`V_n`$, $`I(v)\cap S`$ is finite if and only if $`v\in S`$.

So $`S`$ is stable in $`W`$. ∎
