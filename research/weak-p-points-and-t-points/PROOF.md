# Weak P-points and discrete ultrafilters need not be T-points

This note answers Problems 4.2 and 4.3 of T. Banakh and I. Protasov, [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=10).

## 1. Statement

All ultrafilters are on countable sets. We use the definitions of the source. A free ultrafilter $`p`$ on $`\omega`$ is

* a *weak P-point* if for any sequence $`(q_n)`$ of free ultrafilters different from $`p`$ there is $`U\in p\setminus\bigcup_nq_n`$,
* an *$`\mathrm{OK}_\kappa`$-point* if for any sequence $`(U_n)_{n\ge1}`$ in $`p`$ there is a family $`(V_\alpha)_{\alpha\lt\kappa}`$ in $`p`$ with $`V_{\alpha_1}\cap\dots\cap V_{\alpha_n}\subseteq^*U_n`$ for all $`n\ge1`$ and $`\alpha_1\lt\dots\lt\alpha_n\lt\kappa`$,
* *discrete* if for every injective $`\varphi:\omega\to\mathbb R`$ there is $`U\in p`$ for which $`\varphi[U]`$ is a discrete subspace of $`\mathbb R`$,
* a *T-point* if for every increasing sequence $`(E_n)`$ of finitary entourages on $`\omega`$ there is $`U\in p`$ such that for every $`n`$ the set $`\{x\in U:U\cap E_n(x)\ne\{x\}\}`$ is finite. It is a *cellular T-point* if this holds for all increasing sequences of finitary entourages that are equivalence relations.

An equivalence relation is a finitary entourage if the sizes of its classes are bounded by one integer. Every T-point is a cellular T-point. Problem 4.2 asks: *Is each weak P-point (or $`\mathrm{OK}_{\mathfrak c}`$-point) a T-point?* Problem 4.3 asks: *Is each discrete ultrafilter a T-point?*

**Theorem 1 (ZFC).** There is an $`\mathrm{OK}_{\mathfrak c}`$-point that is not a cellular T-point.

**Theorem 2.** If there is a P-point, then there is a discrete ultrafilter that is not a cellular T-point.

So the answer to Problem 4.2 is no in ZFC, in both versions, because $`\mathrm{OK}_{\omega_1}`$-points are weak P-points. The answer to Problem 4.3 is no under the continuum hypothesis, or whenever there is a P-point. There are models of ZFC without nowhere dense ultrafilters (S. Shelah, see [42] in the source), hence without discrete ones. There the statement in Problem 4.3 holds for trivial reasons. So it is independent of ZFC.

## 2. An OK-point without thin sets

Let $`\omega=\bigsqcup_{j\in\omega}I_j`$ with $`|I_j|=2^j`$. For each $`n`$ let $`E_n`$ be an equivalence relation on $`\omega`$ such that every $`I_j`$ with $`j\ge n`$ is divided into $`2^{j-n}`$ classes of size $`2^n`$, every $`I_j`$ with $`j\lt n`$ is one class, and $`E_n\subseteq E_{n+1}`$. Such relations exist: identify $`I_j`$ with the set of binary sequences of length $`j`$, and let $`E_n`$ relate sequences whose first $`j-n`$ terms agree. These are finitary entourages.

Let $`\mathcal F_0`$ be the filter of all $`U\subseteq\omega`$ with $`|I_j\setminus U|/2^j\to0`$ for $`j\to\infty`$. It contains all cofinite sets.

**Lemma 2.1.** An ultrafilter $`p\supseteq\mathcal F_0`$ is not a cellular T-point.

*Proof.* Suppose that $`U\in p`$ and that for every $`n`$ the set $`\{x\in U:U\cap E_n(x)\neq\{x\}\}`$ is finite. Then for every $`n`$ and all sufficiently large $`j`$ the set $`U\cap I_j`$ has at most one point in each of the $`2^{j-n}`$ classes of $`E_n`$ in $`I_j`$. So $`|U\cap I_j|/2^j\le2^{-n}`$ for these $`j`$. Hence $`|U\cap I_j|/2^j\to0`$ and $`\omega\setminus U\in\mathcal F_0\subseteq p`$, a contradiction. ∎

It remains to find an $`\mathrm{OK}_{\mathfrak c}`$-point that contains $`\mathcal F_0`$. This is Kunen's construction of $`\mathrm{OK}_{\mathfrak c}`$-points, started with $`\mathcal F_0`$ in place of the filter of cofinite sets. We give the details.

Let $`\mathcal F`$ be a filter on $`\omega`$ that contains all cofinite sets. A set $`B`$ is *$`\mathcal F`$-positive* if it meets every member of $`\mathcal F`$. Let $`K\subseteq\mathfrak c`$. A family of sets $`A^i_{\alpha n}\subseteq\omega`$ $`(i\in K,\ \alpha\lt\mathfrak c,\ n\ge1)`$ is an *independent linked family* for $`\mathcal F`$ if

* **(L1)** $`A^i_{\alpha n}\subseteq A^i_{\alpha,n+1}`$,
* **(L2)** $`\bigcap_{\alpha\in\sigma}A^i_{\alpha n}`$ is finite if $`\sigma\subset\mathfrak c`$ has $`n+1`$ elements,
* **(L3)** if $`\tau\subseteq K`$ is finite and for each $`i\in\tau`$ we have $`n_i\ge1`$ and a set $`\sigma_i\subset\mathfrak c`$ with $`n_i`$ elements, then $`\bigcap_{i\in\tau}\bigcap_{\alpha\in\sigma_i}A^i_{\alpha n_i}`$ is $`\mathcal F`$-positive.

We call the sets in (L3) *basic sets* over $`K`$. The empty intersection $`\omega`$ is one of them.

**Lemma 2.2.** There is an independent linked family for $`\mathcal F_0`$ with $`K=\mathfrak c`$.

*Proof.* Let $`S`$ be the set of all pairs $`(k,g)`$ with $`k\in\omega`$ and $`g`$ a function from the power set $`P(k)`$ to $`P(P(k))`$. It is countable, and for each $`k`$ it contains only finitely many pairs $`(k,g)`$. For $`X,Y\subseteq\omega`$ and $`n\ge1`$ let
```math
D^X_{Yn}=\{(k,g)\in S:|g(X\cap k)|\le n,\ Y\cap k\in g(X\cap k)\}.
```
Clearly $`D^X_{Yn}\subseteq D^X_{Y,n+1}`$. If $`Y_0,\dots,Y_n`$ are different, then the sets $`Y_l\cap k`$ are different for all large $`k`$, so $`\bigcap_lD^X_{Y_ln}`$ is finite. Let $`X_1,\dots,X_t`$ be different, and let $`\sigma_l\subset P(\omega)`$ have $`n_l`$ elements. For all large $`k`$ the sets $`X_l\cap k`$ are different, and there is $`g`$ with $`g(X_l\cap k)=\{Y\cap k:Y\in\sigma_l\}`$ for all $`l`$. So $`\bigcap_l\bigcap_{Y\in\sigma_l}D^{X_l}_{Yn_l}`$ is infinite. Index the sets $`X`$ and $`Y`$ by $`\mathfrak c`$, fix a bijection $`s:\omega\to S`$, and let $`A^X_{Yn}=\bigcup\{I_j:s(j)\in D^X_{Yn}\}`$. If $`D\subseteq S`$ is finite, then $`\bigcup\{I_j:s(j)\in D\}`$ is finite. If $`D`$ is infinite, this union is $`\mathcal F_0`$-positive, because every member of $`\mathcal F_0`$ meets $`I_j`$ for almost all $`j`$. ∎

**Proposition 2.3.** There is an $`\mathrm{OK}_{\mathfrak c}`$-point $`p\supseteq\mathcal F_0`$.

*Proof.* Fix the family of Lemma 2.2. We define filters $`\mathcal F_\mu`$ and sets $`K_\mu\subseteq\mathfrak c`$ for $`\mu\lt\mathfrak c`$ such that $`\mathcal F_\mu`$ increases, $`K_\mu`$ decreases, $`K_0=\mathfrak c`$, $`K_\mu\setminus K_{\mu+1}`$ is finite, and

* **(I)** the sets $`A^i_{\alpha n}`$ with $`i\in K_\mu`$ are an independent linked family for $`\mathcal F_\mu`$.

At limits let $`\mathcal F_\mu=\bigcup_{\nu\lt\mu}\mathcal F_\nu`$ and $`K_\mu=\bigcap_{\nu\lt\mu}K_\nu`$. This preserves (I). For $`\mu\lt\mathfrak c`$ we have $`|\mathfrak c\setminus K_\mu|\le|\mu|+\aleph_0\lt\mathfrak c`$, so $`K_\mu`$ is infinite.

List all subsets of $`\omega`$ as $`(Z_\mu)_{\mu\lt\mathfrak c}`$, and list all decreasing sequences $`(U_n)_{n\ge1}`$ of subsets of $`\omega`$ so that each of them occurs for cofinally many $`\mu\lt\mathfrak c`$. The step from $`\mu`$ to $`\mu+1`$ has two parts.

*Part 1. Decide $`Z=Z_\mu`$.* If $`Z\cap B`$ is $`\mathcal F_\mu`$-positive for all basic sets $`B`$ over $`K_\mu`$, let $`\mathcal F'`$ be the filter generated by $`\mathcal F_\mu\cup\{Z\}`$, and $`K'=K_\mu`$. Then (I) holds for $`\mathcal F',K'`$. Otherwise let $`B`$ be a basic set with $`Z\cap B`$ not positive, defined with a finite $`\tau\subseteq K_\mu`$. Let $`\mathcal F'`$ be the filter generated by $`\mathcal F_\mu\cup\{B\}`$ and $`K'=K_\mu\setminus\tau`$. Then $`\omega\setminus Z\in\mathcal F'`$. If $`B'`$ is basic over $`K'`$, then $`B\cap B'`$ is basic over $`K_\mu`$, so it is $`\mathcal F_\mu`$-positive, and $`B'`$ is $`\mathcal F'`$-positive. So (I) holds.

*Part 2. Treat the sequence $`(U_n)`$ with number $`\mu`$.* If not all $`U_n`$ are in $`\mathcal F'`$, let $`\mathcal F_{\mu+1}=\mathcal F'`$ and $`K_{\mu+1}=K'`$. Suppose that all $`U_n`$ are in $`\mathcal F'`$. Choose $`i\in K'`$, let $`K_{\mu+1}=K'\setminus\{i\}`$, and for $`\alpha\lt\mathfrak c`$ let
```math
V_\alpha=(\omega\setminus U_1)\cup\bigcap_{n\ge1}U_n\cup\bigcup_{n\ge1}\bigl(A^i_{\alpha n}\cap U_n\setminus U_{n+1}\bigr),\qquad V'_\alpha=V_\alpha\cap U_1 .
```
Let $`\mathcal F_{\mu+1}`$ be generated by $`\mathcal F'`$ and all $`V'_\alpha`$. Let $`\sigma\subset\mathfrak c`$ have $`n`$ elements. Then the following holds.

**(2.4)**

```math
U_n\cap\bigcap_{\alpha\in\sigma}A^i_{\alpha n}\subseteq\bigcap_{\alpha\in\sigma}V'_\alpha\subseteq^*U_n.
```
For the first inclusion let $`x`$ be in the set on the left. If $`x\notin\bigcap_mU_m`$, then $`x\in U_m\setminus U_{m+1}`$ for some $`m\ge n`$, and $`x\in A^i_{\alpha n}\subseteq A^i_{\alpha m}`$ for $`\alpha\in\sigma`$. For the second inclusion let $`x\in\bigcap_{\alpha\in\sigma}V'_\alpha\setminus U_n`$. Then $`x\in U_m\setminus U_{m+1}`$ for some $`m\lt n`$, and $`x\in\bigcap_{\alpha\in\sigma}A^i_{\alpha m}`$. This set is finite by (L2), since $`\sigma`$ has at least $`m+1`$ elements.

By the first inclusion and (L3) for $`\mathcal F',K'`$, the set $`B'\cap\bigcap_{\alpha\in\sigma}V'_\alpha`$ is $`\mathcal F'`$-positive for every basic set $`B'`$ over $`K_{\mu+1}`$. So (I) holds for $`\mu+1`$.

Let $`p=\bigcup_{\mu\lt\mathfrak c}\mathcal F_\mu`$. By Part 1 it is an ultrafilter, and it contains $`\mathcal F_0`$. Let $`(U_n)_{n\ge1}`$ be a sequence in $`p`$. We may replace $`U_n`$ by $`U_1\cap\dots\cap U_n`$ and assume that the sequence decreases. Since $`\mathfrak c`$ has uncountable cofinality, there is $`\nu\lt\mathfrak c`$ with $`U_n\in\mathcal F_\nu`$ for all $`n`$. The sequence has a number $`\mu\ge\nu`$. By the second inclusion in (2.4) the sets $`V'_\alpha\in p`$ of step $`\mu`$ are as required for an $`\mathrm{OK}_{\mathfrak c}`$-point. ∎

Theorem 1 follows from Lemma 2.1 and Proposition 2.3. For completeness we recall why $`p`$ is a weak P-point. Let $`(q_n)_{n\ge1}`$ be free ultrafilters different from $`p`$. Choose $`U_n\in p\setminus q_n`$ and sets $`V_\alpha`$ $`(\alpha\lt\omega_1)`$ for this sequence. If each $`V_\alpha`$ were in some $`q_n`$, then for some $`n`$ uncountably many $`V_\alpha`$ would be in $`q_n`$, and so would $`U_n`$. This is a contradiction.

## 3. Products of P-points

For free ultrafilters $`q,r`$ on $`\omega`$ let $`q\otimes r`$ be the ultrafilter on $`\omega\times\omega`$ of all $`U`$ with $`\{i:U_i\in r\}\in q`$, where $`U_i=\{k:(i,k)\in U\}`$. It is free. We identify $`\omega\times\omega`$ with $`\omega`$ by a bijection.

**Lemma 3.1.** $`q\otimes r`$ is never a cellular T-point.

*Proof.* Let $`E_n`$ be the equivalence relation on $`\omega\times\omega`$ in which $`(i,k)`$ and $`(i',k')`$ are equivalent if they are equal or if $`k=k'`$ and $`i,i'\le n`$. Its classes have at most $`n+1`$ elements, and $`E_n\subseteq E_{n+1}`$. Let $`U\in q\otimes r`$. There are $`i\lt i'`$ with $`U_i,U_{i'}\in r`$. The set $`U_i\cap U_{i'}`$ is infinite. For all $`k`$ in it $`(i,k)`$ and $`(i',k)`$ are two $`E_{i'}`$-equivalent elements of $`U`$. ∎

**Lemma 3.2.** If $`q`$ and $`r`$ are P-points, then $`q\otimes r`$ is discrete.

*Proof.* We use that for a P-point $`r`$ and a function $`g:\omega\to[0,1]`$ there is $`W\in r`$ such that $`g(k)`$ converges to $`\lim_rg`$ along $`W`$. Indeed let $`W\subseteq^*\{k:|g(k)-\lim_rg|\lt2^{-n}\}`$ for all $`n`$.

Let $`\varphi:\omega\times\omega\to\mathbb R`$ be injective. We compose it with an embedding of $`\mathbb R`$ in $`(0,1)`$ and assume that its values are in $`(0,1)`$. For each $`i`$ let $`\rho_i\in[0,1]`$ be the limit of $`k\mapsto\varphi(i,k)`$ along $`r`$, and let $`W_i\in r`$ be such that $`\varphi(i,k)\to\rho_i`$ along $`W_i`$. As $`\varphi`$ is injective we may also assume $`\varphi(i,k)\ne\rho_i`$ for $`k\in W_i`$. Let $`\rho=\lim_q\rho_i`$, and let $`V\in q`$ be such that $`\rho_i\to\rho`$ along $`V`$. We may assume that $`\rho_i=\rho`$ for all $`i\in V`$ or $`\rho_i\ne\rho`$ for all $`i\in V`$.

*Case 1: $`\rho_i=\rho`$ for all $`i\in V`$.* Let $`U`$ be the set of all $`(i,k)`$ with $`i\in V`$, $`k\in W_i`$ and $`|\varphi(i,k)-\rho|\lt2^{-i}`$. Then $`U\in q\otimes r`$. For $`\varepsilon\gt0`$ only finitely many $`(i,k)\in U`$ satisfy $`|\varphi(i,k)-\rho|\ge\varepsilon`$, because this gives $`2^{-i}\gt\varepsilon`$, and for fixed $`i`$ only finitely many $`k\in W_i`$ are possible. So $`\rho`$ is the only possible accumulation point of $`\varphi[U]`$, and $`\rho\notin\varphi[U]`$. Hence $`\varphi[U]`$ is discrete.

*Case 2: $`\rho_i\ne\rho`$ for all $`i\in V`$.* Then each value is taken by $`\rho_i`$ for only finitely many $`i\in V`$, and the set $`R=\{\rho_i:i\in V\}`$ has $`\rho`$ as its only accumulation point. So there are pairwise disjoint open intervals $`O_\theta\ni\theta`$ for $`\theta\in R`$. Let $`U`$ be the set of all $`(i,k)`$ with $`i\in V`$, $`k\in W_i`$ and $`\varphi(i,k)\in O_{\rho_i}`$. Then $`U\in q\otimes r`$. For each $`\theta\in R`$ the set $`\varphi[U]\cap O_\theta`$ is the union of finitely many sets $`\{\varphi(i,k):(i,k)\in U\}`$ with $`\rho_i=\theta`$. So its only possible accumulation point in $`O_\theta`$ is $`\theta`$, and $`\theta`$ is not one of the values $`\varphi(i,k)`$ with $`\rho_i=\theta`$. Hence every point of $`\varphi[U]\cap O_\theta`$ is isolated in $`\varphi[U]`$. ∎

Theorem 2 follows from Lemmas 3.1 and 3.2 with $`q=r`$ a P-point.
