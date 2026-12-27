# Cellular coarse structures on the natural numbers

This note answers Problems 2.7, 2.8, 2.9 and 2.10 of T. Banakh and I. Protasov, [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=6). The questions come from T. Banakh, [*Small uncountable cardinals in large-scale topology*](https://arxiv.org/abs/2002.08800v7), cited below as [B].

## 1. Statement

An *entourage* on $`\omega`$ is a set $`E\subseteq\omega\times\omega`$ that contains the diagonal. For $`x\in\omega`$ and $`A\subseteq\omega`$ let $`E(x)=\{y:(x,y)\in E\}`$ and $`E[A]=\bigcup_{a\in A}E(a)`$. A *coarse structure* on $`\omega`$ is a family $`\mathcal E`$ of entourages with union $`\omega\times\omega`$ that is closed under taking smaller entourages and such that for $`E,F\in\mathcal E`$ the set $`EF^{-1}`$ is contained in a member of $`\mathcal E`$. A *base* is a subfamily such that every member of $`\mathcal E`$ is contained in a member of the subfamily. The *weight* is the least size of a base. The structure is

* *locally finite* if $`E(x)`$ and $`E^{-1}(x)`$ are finite for all $`E\in\mathcal E`$ and $`x`$,
* *finitary* if for each $`E\in\mathcal E`$ the sizes of $`E(x)`$ and $`E^{-1}(x)`$ are bounded by one integer,
* *cellular* if it has a base of equivalence relations.

We only consider locally finite structures. For these the bounded sets are the finite sets. Such a structure is

* *indiscrete* if for every infinite $`A`$ there is $`E\in\mathcal E`$ with $`E(a)\cap A\ne\{a\}`$ for infinitely many $`a\in A`$,
* *inseparated* if for all infinite $`A,B`$ there is $`E\in\mathcal E`$ with $`E[A]\cap E[B]`$ infinite,
* *large* if for every infinite $`A`$ there is $`E\in\mathcal E`$ with $`E[A]=\omega`$.

Large structures are inseparated, and inseparated ones are indiscrete.

If $`\mathcal B`$ is a family of equivalence relations on $`\omega`$ with finite classes, if any two members of $`\mathcal B`$ are contained in a third, and if $`\bigcup\mathcal B=\omega\times\omega`$, then $`\mathcal B`$ is a base of a cellular locally finite coarse structure. If the classes of each member have bounded size, the structure is finitary. This is how all structures below are given.

**Theorem 1.**

1. *(Problem 2.7.)* There is an inseparated cellular finitary coarse structure on $`\omega`$. This is a theorem of ZFC.
2. *(Problem 2.8.)* It is consistent that some indiscrete, and even some inseparated, cellular finitary coarse structure on $`\omega`$ has weight smaller than $`\mathfrak c`$. In the model obtained by adding $`\aleph_2`$ Cohen reals the least weight is $`\aleph_1`$ in both cases.
3. *(Problem 2.9.)* If there is a large cellular locally finite coarse structure on $`\omega`$, then there is a rapid ultrafilter. So there is none in Laver's model, and ZFC does not prove that one exists.
4. *(Problem 2.10.)* The least weight of an indiscrete cellular locally finite coarse structure on $`\omega`$ is $`\mathfrak b`$. The same holds for inseparated ones. This is a theorem of ZFC.

In the notation of the source, part 1 says $`\Sigma^\circ_{<\omega}\le\mathfrak c`$. Part 2 says that $`\Delta^\circ_{<\omega}=\Sigma^\circ_{<\omega}=\aleph_1\lt\mathfrak c`$ is consistent. Part 3 says that $`\Lambda^\circ_\omega=\mathfrak c^+`$ is consistent. Part 4 says $`\Delta^\circ_\omega=\Sigma^\circ_\omega=\mathfrak b`$.

Before this, part 1 was known if $`\Delta^\circ_{<\omega}=\mathfrak c`$ and part 4 if $`\mathfrak t=\mathfrak b`$. Large cellular locally finite structures were known to exist if $`\mathfrak t=\mathfrak d`$ ([B, Theorem 5.2]). So their existence is independent of ZFC. Problem 2.9 also asks whether their least weight is $`\mathfrak d`$ in case ZFC proves that they exist. Since it does not, that part is void.

We write $`A\subseteq^*B`$ if $`A\setminus B`$ is finite and $`A=^*B`$ if $`A\subseteq^*B\subseteq^*A`$. Two sets are *almost disjoint* if their intersection is finite. $`[\omega]^\omega`$ is the set of infinite subsets of $`\omega`$. An almost disjoint family of infinite sets is *maximal* if every infinite set has infinite intersection with a member.

## 2. Locally finite structures of weight $`\mathfrak b`$

For infinite $`D\subseteq\omega`$ let $`E_D`$ be the equivalence relation in which $`x\le y`$ are equivalent if $`D\cap[x,y)=\varnothing`$. Its classes are finite intervals. If $`D'\subseteq D`$, then $`E_D\subseteq E_{D'}`$.

**Lemma 2.1** (P. Simon). There is a family $`\mathcal D\subseteq[\omega]^\omega`$ of size $`\mathfrak b`$ such that

1. for $`D,D'\in\mathcal D`$ and $`k\in\omega`$ there is $`D''\in\mathcal D`$ with $`D''\subseteq(D\cap D')\setminus k`$,
2. for every strictly increasing sequence $`w_0\lt w_1\lt\cdots`$ of integers there is $`D\in\mathcal D`$ with $`D\cap[w_n,w_{n+1})=\varnothing`$ for infinitely many $`n`$.

In other words, there is a nonmeager filter with a base of size $`\mathfrak b`$. We include a proof for completeness.

*Proof.* In both cases below we find a family $`\mathcal D_0`$ of size $`\mathfrak b`$ whose finite intersections are all infinite and which satisfies 2. The sets $`(D_1\cap\dots\cap D_j)\setminus k`$ with $`D_i\in\mathcal D_0`$ and $`k\in\omega`$ then satisfy 1 and 2.

*Case $`\mathfrak b\lt\mathfrak d`$.* Let $`(f_\alpha)_{\alpha<\mathfrak b}`$ be unbounded in $`(\omega^\omega,\le^*)`$, where the $`f_\alpha`$ are strictly increasing and $`f_\alpha\le^*f_\beta`$ for $`\alpha\lt\beta`$. The family has fewer than $`\mathfrak d`$ members, so there is $`g`$ with $`g\not\le^*f_\alpha`$ for all $`\alpha`$. We may take $`g`$ nondecreasing. The sets $`D_\alpha=\{n:g(n)>f_\alpha(n)\}`$ are infinite, and $`D_\beta\subseteq^*D_\alpha`$ for $`\alpha\lt\beta`$. So finite intersections are infinite. Suppose 2 fails for $`(w_n)`$. Then for every $`\alpha`$ and almost every $`n`$ there is $`k\in D_\alpha\cap[w_n,w_{n+1})`$, so $`f_\alpha(w_n)\le f_\alpha(k)\lt g(k)\le g(w_{n+1})`$. Let $`h(m)=g(w_{n+2})`$ for $`m\in[w_n,w_{n+1})`$. For almost all $`m`$ we get $`f_\alpha(m)\le f_\alpha(w_{n+1})\lt g(w_{n+2})=h(m)`$. So $`h`$ bounds the family, a contradiction.

*Case $`\mathfrak b=\mathfrak d`$.* Choose partitions $`\mathcal I_\alpha`$ $`(\alpha\lt\mathfrak d)`$ of $`\omega`$ into finite intervals such that for each partition $`\mathcal J`$ of $`\omega`$ into finite intervals there is $`\alpha`$ for which almost every interval of $`\mathcal I_\alpha`$ contains an interval of $`\mathcal J`$. This is possible, see A. Blass, [*Combinatorial cardinal characteristics of the continuum*](https://doi.org/10.1007/978-1-4020-5764-9_7), Theorem 2.10. We define $`D_\alpha`$ by recursion on $`\alpha\lt\mathfrak b`$ so that finite intersections of $`\{D_\beta:\beta\le\alpha\}`$ are infinite. At step $`\alpha`$ let $`\mathcal C`$ be the set of finite intersections of $`\{D_\beta:\beta\lt\alpha\}`$, including $`\omega`$. It has fewer than $`\mathfrak b`$ members. For $`C\in\mathcal C`$ let $`h_C(n)`$ be the least $`m>n`$ such that $`[n,m)`$ meets $`C`$ and contains an interval of $`\mathcal I_\alpha`$. There is a strictly increasing $`h`$ with $`h_C\le^*h`$ for all $`C\in\mathcal C`$ and $`h(n)\gt n`$. Put $`y_0=0`$, $`y_{i+1}=h(y_i)`$ and $`D_\alpha=\bigcup_i[y_{2i},y_{2i+1})`$. Every $`C\in\mathcal C`$ meets almost every $`[y_i,y_{i+1})`$, so $`C\cap D_\alpha`$ is infinite. Also $`D_\alpha`$ misses the intervals $`[y_{2i+1},y_{2i+2})`$, and almost all of these contain an interval of $`\mathcal I_\alpha`$. Now let $`(w_n)`$ be given, let $`\mathcal J`$ consist of the intervals $`[w_n,w_{n+1})`$ and $`[0,w_0)`$ (if $`w_0\gt 0`$), and choose $`\alpha`$ for $`\mathcal J`$. Then $`D_\alpha`$ misses infinitely many intervals of $`\mathcal J`$. ∎

*Proof of Theorem 1(4).* Let $`\mathcal D`$ be as in Lemma 2.1. By 1 the relations $`E_D`$ $`(D\in\mathcal D)`$ are directed. Their union is $`\omega\times\omega`$, because $`E_D`$ contains $`k\times k`$ if $`D\cap k=\varnothing`$. So they are a base of a cellular locally finite coarse structure of weight at most $`\mathfrak b`$. Let $`A,B`$ be infinite. Choose $`(w_n)`$ so that every $`[w_n,w_{n+1})`$ meets $`A`$ and $`B`$, and $`D\in\mathcal D`$ as in 2. If $`D\cap[w_n,w_{n+1})=\varnothing`$, then $`[w_n,w_{n+1})`$ lies in one class of $`E_D`$. So $`E_D[A]\cap E_D[B]`$ is infinite. The structure is inseparated, hence indiscrete.

Conversely, every indiscrete locally finite coarse structure on $`\omega`$, cellular or not, has weight at least $`\mathfrak b`$ ([B, Lemma 4.3], quoted as Theorem 2.1(1) in the problem paper). ∎

## 3. Large structures give rapid filters

A filter $`\mathcal F`$ on $`\omega`$ that contains all cofinite sets is *rapid* if for every $`f:\omega\to\omega`$ there is $`D\in\mathcal F`$ whose increasing enumeration $`d_0\lt d_1\lt\cdots`$ satisfies $`d_n\ge f(n)`$ for all $`n`$.

*Proof of Theorem 1(3).* Let $`\mathcal E`$ be a large cellular locally finite coarse structure on $`\omega`$ and $`\mathcal B`$ a base of equivalence relations. Their classes are finite. For $`E\in\mathcal B`$ let $`M_E`$ be the set of the maxima of the classes of $`E`$. It is infinite. If $`E\subseteq E'`$ are both in $`\mathcal B`$, then every class of $`E'`$ is a union of classes of $`E`$, so $`M_{E'}\subseteq M_E`$. As $`\mathcal B`$ is directed, the sets $`M_E`$ and the cofinite sets generate a proper filter $`\mathcal F`$.

Let $`f:\omega\to\omega`$. We may assume that $`f`$ is strictly increasing. Let $`X`$ be the range of $`f`$. Since $`\mathcal E`$ is large there is $`E\in\mathcal B`$ with $`E[X]=\omega`$, that is, every class of $`E`$ meets $`X`$. Let $`m_0\lt m_1\lt\cdots`$ enumerate $`M_E`$. The $`n+1`$ classes with maxima $`m_0,\dots,m_n`$ are disjoint subsets of $`[0,m_n]`$, and each contains an element of $`X`$. So $`[0,m_n]`$ contains at least $`n+1`$ elements of $`X`$, which means $`m_n\ge f(n)`$. Hence $`\mathcal F`$ is rapid. Every ultrafilter that contains $`\mathcal F`$ is a rapid ultrafilter.

In Laver's model there are no rapid ultrafilters (A. W. Miller, [*There are no Q-points in Laver's model for the Borel conjecture*](https://doi.org/10.1090/S0002-9939-1980-0548093-2), Proc. Amer. Math. Soc. 78 (1980), 103–106). ∎

## 4. Small weight after adding Cohen reals

**Lemma 4.1.** Let $`E_0\subseteq E_1\subseteq\cdots`$ be equivalence relations on $`\omega`$ with union $`\omega\times\omega`$ such that for each $`n`$ the classes of $`E_n`$ are finite of bounded size. Let $`\mathbb P`$ be the set of pairs $`(s,n)`$ where $`n\in\omega`$ and $`s`$ is an involution without fixed points of a finite set $`\mathrm{dom}(s)\subset\omega`$. Put $`(t,m)\le(s,n)`$ if $`t\supseteq s`$, $`m\ge n`$, and any two distinct points of $`\mathrm{dom}(t)`$ that are not both in $`\mathrm{dom}(s)`$ are $`E_n`$-inequivalent. Let $`G\subset\mathbb P`$ be a generic filter and $`g=\bigcup\{s:(s,n)\in G\}`$.

1. For each $`n`$ the smallest equivalence relation $`D_n`$ that contains $`E_n`$ and the graph of $`g`$ has finite classes of bounded size.
2. If $`X,Y`$ are infinite subsets of $`\omega`$ in the ground model, then $`g(x)\in Y`$ for infinitely many $`x\in X\cap\mathrm{dom}(g)`$.

*Proof.* The relation $`\le`$ is transitive. Indeed let $`(u,l)\le(t,m)\le(s,n)`$, and let $`x,y\in\mathrm{dom}(u)`$ be distinct and not both in $`\mathrm{dom}(s)`$. If both are in $`\mathrm{dom}(t)`$, they are $`E_n`$-inequivalent by $`(t,m)\le(s,n)`$. Otherwise they are $`E_m`$-inequivalent, and $`E_n\subseteq E_m`$.

1. The conditions with second coordinate at least $`n`$ are dense. Let $`(s,n')\in G`$ with $`n'\ge n`$. Any two distinct points of $`\mathrm{dom}(g)`$ that are not both in $`\mathrm{dom}(s)`$ are $`E_n`$-inequivalent. Let $`K`$ be the union of the $`E_n`$-classes that meet $`\mathrm{dom}(s)`$. It is finite. Let $`C`$ be an $`E_n`$-class outside $`K`$. It contains at most one point $`x`$ of $`\mathrm{dom}(g)`$. If there is one, then $`g(x)\notin\mathrm{dom}(s)`$, because $`\mathrm{dom}(s)`$ is closed under $`g`$. So the class $`C'`$ of $`g(x)`$ contains no other point of $`\mathrm{dom}(g)`$, and it is outside $`K`$. Then $`C\cup C'`$ is a class of $`D_n`$. If there is no such $`x`$, then $`C`$ is a class of $`D_n`$. Therefore $`K`$ is a union of classes of $`D_n`$. All classes are finite, and their sizes are bounded.

2. Given $`(s,n)`$ and $`k`$ there are distinct $`x\in X`$, $`y\in Y`$ above $`k`$ that are $`E_n`$-inequivalent to each other and to all points of $`\mathrm{dom}(s)`$, since classes are finite. Then $`(s\cup\{(x,y),(y,x)\},n)\le(s,n)`$. So this follows from genericity. ∎

The set $`\mathbb P`$ is countable and does not depend on $`(E_n)`$, only its order does. Fix a bijection $`e:\omega\to\mathbb P`$. For $`r\in\omega^\omega`$ let $`p_0=(\varnothing,0)`$, and let $`p_{k+1}=e(r(k))`$ if $`e(r(k))\le p_k`$ and $`p_{k+1}=p_k`$ otherwise. If $`r`$ is Cohen generic over a model that contains $`(E_n)`$, then $`(p_k)`$ meets every dense subset of $`\mathbb P`$ in that model. Let $`g((E_n),r)`$ be the involution given by the filter that $`(p_k)`$ generates.

*Proof of Theorem 1(2).* Let $`(r_\xi)_{\xi<\omega_2}`$ be Cohen generic over $`V`$, for finite partial functions from $`\omega_2\times\omega`$ to $`\omega`$. In $`V`$ fix surjections $`e_\alpha:\omega\to\alpha`$ for $`0\lt\alpha\lt\omega_1`$. We define $`g_\alpha`$ for $`\alpha\lt\omega_1`$ by recursion. For finite $`a\subset\omega_1`$ and $`n\in\omega`$ let $`E(a,n)`$ be the smallest equivalence relation that contains $`n\times n`$ and the graphs of $`g_\beta`$ for $`\beta\in a`$. Suppose that $`E(a,n)`$ has finite classes of bounded size for all finite $`a\subset\alpha`$ and all $`n`$. Put $`E^\alpha_n=E(\{e_\alpha(i):i\lt n\},n)`$, or $`E^0_n=E(\varnothing,n)`$ if $`\alpha=0`$, and $`g_\alpha=g((E^\alpha_n),r_\alpha)`$. The sequence $`(E^\alpha_n)_n`$ is in $`V[r_\xi:\xi\lt\alpha]`$, and $`r_\alpha`$ is Cohen generic over this model. So Lemma 4.1 applies. Every $`E(a,n)`$ with finite $`a\subset\alpha+1`$ is contained in one of the relations $`D_m`$ of the lemma, so the hypothesis is preserved. At limit steps it is preserved because $`a`$ is finite.

The relations $`E(a,n)`$ with finite $`a\subset\omega_1`$ are directed and have union $`\omega\times\omega`$. So they are a base of a cellular finitary coarse structure $`\mathcal E`$ of weight at most $`\aleph_1`$. Let $`X,Y`$ be infinite sets in $`V[r_\xi:\xi\lt\omega_2]`$. By the countable chain condition there is a countable $`S\subset\omega_2`$ in $`V`$ with $`X,Y\in V[r_\xi:\xi\in S]`$. Choose $`\alpha\lt\omega_1`$ with $`S\cap\omega_1\subseteq\alpha`$. Then $`r_\alpha`$ is Cohen generic over $`V[r_\xi:\xi\in S\cup\alpha]`$, which contains $`X`$, $`Y`$ and $`(E^\alpha_n)`$. By part 2 of the lemma, $`g_\alpha(x)\in Y`$ for infinitely many $`x\in X`$. So $`E(\{\alpha\},0)[X]\cap E(\{\alpha\},0)[Y]`$ is infinite, and $`\mathcal E`$ is inseparated.

In this model $`\mathfrak c\ge\aleph_2`$. An indiscrete locally finite coarse structure on $`\omega`$ has uncountable weight ([B, Proposition 2.6]). So both least weights are $`\aleph_1`$. ∎

## 5. An inseparated cellular finitary structure in ZFC

### 5.1 The distributivity number

A family $`\mathcal O\subseteq[\omega]^\omega`$ is *dense open* if every infinite set has a subset in $`\mathcal O`$, and if $`A\in\mathcal O`$, $`B\in[\omega]^\omega`$ and $`B\subseteq^*A`$ imply $`B\in\mathcal O`$. Let $`\mathfrak h`$ be the least size of a set of dense open families whose intersection is not dense. We use the following known facts.

* $`\aleph_1\le\mathfrak h\le\mathfrak c`$. The intersection of fewer than $`\mathfrak h`$ dense open families is dense open. The same is true for families of infinite subsets of a fixed infinite set $`A`$, by a bijection between $`\omega`$ and $`A`$.
* $`\mathfrak h`$ has uncountable cofinality. If $`\mathfrak h=\sup_n\kappa_n`$ with $`\kappa_n\lt\mathfrak h`$, then an intersection of $`\mathfrak h`$ dense open families is an intersection of countably many intersections of at most $`\kappa_n`$ of them, so it is dense.
* There is a sequence $`(\mathcal O_\alpha)_{\alpha<\mathfrak h}`$ of dense open families with $`\mathcal O_\alpha\supseteq\mathcal O_\beta`$ for $`\alpha\lt\beta`$ and $`\bigcap_\alpha\mathcal O_\alpha=\varnothing`$. To see this take dense open $`\mathcal O'_\alpha`$ $`(\alpha\lt\mathfrak h)`$ and an infinite $`A`$ such that no infinite subset of $`A`$ is in all of them. Let $`i:\omega\to A`$ be a bijection and $`\mathcal O_\alpha=\{B:i[B]\in\bigcap_{\beta\le\alpha}\mathcal O'_\beta\}`$.

Fix such a sequence.

### 5.2 Levels, links and branches

A *link* is a triple $`\ell=(P,Q,f)`$ where $`P,Q\subset\omega`$ are infinite and disjoint and $`f:P\to Q`$ is a bijection. The sets $`P,Q`$ are the *ends* of $`\ell`$. Let $`\hat\ell=f\cup f^{-1}`$. This is an involution of $`P\cup Q`$. If an infinite set $`A`$ is almost contained in an end of $`\ell`$, let $`\ell A=\hat\ell[A\cap(P\cup Q)]`$.

By recursion on $`\alpha\lt\mathfrak h`$ we construct a family $`T_\alpha\subset[\omega]^\omega`$ and a set $`\mathcal L_\alpha`$ of links such that the following hold.

* **(a)** $`T_\alpha`$ is a maximal almost disjoint family, and $`T_\alpha\subseteq\mathcal O_\alpha`$.
* **(b)** If $`\beta\lt\alpha`$, every member of $`T_\alpha`$ is almost contained in a member of $`T_\beta`$. This member is unique.
* **(c)** The ends of the links in $`\mathcal L_\alpha`$ are members of $`T_\alpha`$, and all these ends are different: a link has two different ends, and different links in $`\mathcal L_\alpha`$ have no common end.
* **(d)** If $`\beta\lt\alpha`$, $`\ell\in\mathcal L_\beta`$ and $`N\in T_\alpha`$ is almost contained in an end of $`\ell`$, then $`\ell N=^*N'`$ for some $`N'\in T_\alpha`$.
* **(e)** is stated below.

Suppose that this is done for all $`\beta\lt\alpha`$, where $`\alpha\le\mathfrak h`$. A *branch* of length $`\alpha`$ is a function $`b`$ with $`b(\beta)\in T_\beta`$ for $`\beta\lt\alpha`$ such that some infinite set $`A`$ satisfies $`A\subseteq^*b(\beta)`$ for all $`\beta\lt\alpha`$. We say that such an $`A`$ *lies on* $`b`$. Let $`\mathcal B_\alpha`$ be the set of branches of length $`\alpha`$. For $`\alpha=0`$ there is only the empty branch, and all infinite sets lie on it.

A set lies on at most one branch of length $`\alpha`$, and sets that lie on different branches are almost disjoint. If $`\alpha\lt\mathfrak h`$, then every infinite set has an infinite subset that lies on a branch of length $`\alpha`$, because for every $`\beta\lt\alpha`$ the infinite sets that are almost contained in a member of $`T_\beta`$ form a dense open family. If $`\beta\lt\gamma\lt\alpha`$, then $`b(\gamma)\subseteq^*b(\beta)`$ by (b). So $`b(\beta)`$ lies on $`b\restriction\beta`$.

Let $`\ell\in\mathcal L_\beta`$ with $`\beta\lt\alpha`$. We say that $`\ell`$ *acts on* $`b\in\mathcal B_\alpha`$ if $`b(\beta)`$ is an end of $`\ell`$. Let this be so and let $`A`$ lie on $`b`$. If $`\beta\lt\gamma\lt\alpha`$, then $`\ell A\subseteq^*\ell b(\gamma)`$, which is almost equal to a member of $`T_\gamma`$ by (d). If $`\gamma\le\beta`$, then $`\ell A`$ is almost contained in the other end of $`\ell`$, which is almost contained in a member of $`T_\gamma`$. So $`\ell A`$ lies on a branch, and this branch depends only on $`\ell`$ and $`b`$. We call it $`\ell b`$. The link $`\ell`$ acts on $`\ell b`$, we have $`\ell\ell b=b`$ and $`\ell b\ne b`$, and $`A\mapsto\ell A`$ is, modulo finite sets, a bijection between the sets on $`b`$ and the sets on $`\ell b`$ which preserves $`\subseteq^*`$. By (c), at most one link from each level $`\beta`$ acts on $`b`$. If $`\ell`$ has level $`\beta\lt\delta\lt\alpha`$ and acts on $`b`$, then it acts on $`b\restriction\delta`$ and $`\ell(b\restriction\delta)=(\ell b)\restriction\delta`$.

Let $`\Gamma_\alpha`$ be the graph on $`\mathcal B_\alpha`$ in which $`b`$ is joined to $`\ell b`$ for each link $`\ell`$ of level less than $`\alpha`$ that acts on $`b`$. A *walk* of length $`n`$ from $`b_0`$ to $`b_n`$ is a sequence $`b_0,\ell_1,b_1,\dots,\ell_n,b_n`$ with $`b_i=\ell_ib_{i-1}`$. It is *reduced* if $`\ell_i\ne\ell_{i+1}`$ for $`1\le i\lt n`$. If $`\ell_i=\ell_{i+1}`$, then $`b_{i+1}=b_{i-1}`$, and we may delete $`\ell_i,b_i,\ell_{i+1},b_{i+1}`$ from the walk. Now we can state the last condition.

* **(e)** If two ends of links in $`\mathcal L_\alpha`$ lie on branches in the same component of $`\Gamma_\alpha`$, then they are equal.

**Lemma 5.1.** Suppose that (a)–(e) hold at all levels below $`\alpha`$, where $`\alpha\le\mathfrak h`$. Then $`\Gamma_\alpha`$ has no reduced walk of positive length from a branch to itself.

*Proof.* We use induction on $`\alpha`$. Let $`b_0,\ell_1,\dots,\ell_n,b_n=b_0`$ be a reduced walk with $`n\ge1`$ and let $`\beta`$ be the greatest level of the links $`\ell_i`$. Put $`c_i=b_i\restriction\beta\in\mathcal B_\beta`$. If $`\ell_i`$ has level less than $`\beta`$, then $`c_{i-1}`$ and $`c_i=\ell_ic_{i-1}`$ lie in one component of $`\Gamma_\beta`$. If $`\ell_i`$ has level $`\beta`$, then $`b_{i-1}(\beta)`$ and $`b_i(\beta)`$ are the two ends of $`\ell_i`$, and they lie on $`c_{i-1}`$ and $`c_i`$. By (e) at level $`\beta`$, these are in different components of $`\Gamma_\beta`$.

If only one $`\ell_i`$ has level $`\beta`$, then the other steps join $`c_i`$ to $`c_n=c_0`$ and $`c_0`$ to $`c_{i-1}`$ within one component. This is a contradiction. Otherwise let $`i\lt j`$ be the first two indices of links of level $`\beta`$. Then $`c_i,\dots,c_{j-1}`$ are in one component. The end $`b_i(\beta)`$ of $`\ell_i`$ lies on $`c_i`$ and the end $`b_{j-1}(\beta)`$ of $`\ell_j`$ lies on $`c_{j-1}`$. By (e) these ends are equal. So $`\ell_i=\ell_j`$ by (c), and $`c_i=c_{j-1}`$. The links $`\ell_{i+1},\dots,\ell_{j-1}`$ give a reduced walk in $`\Gamma_\beta`$ from $`c_i`$ to itself. By induction it has length 0, so $`j=i+1`$. But $`\ell_i=\ell_{i+1}`$ contradicts that the walk is reduced. ∎

A walk with links $`\ell_1,\dots,\ell_n`$ from $`b`$ to $`b'`$ gives a partial injection $`\hat\ell_n\cdots\hat\ell_1`$ of $`\omega`$. If $`A`$ lies on $`b`$, this map is defined at almost all points of $`A`$, and it sends $`A`$ to a set on $`b'`$. Deleting two consecutive equal links changes the map at most by extending its domain. By the lemma, a walk from $`b`$ to itself can be reduced to length 0 by such deletions. Hence we have the following.

**(5.2)** If two walks lead from $`b`$ to $`b'`$, their maps agree at almost all points of each set that lies on $`b`$.

For $`b,b'`$ in one component let $`\varphi_{b,b'}`$ be the map from sets on $`b`$ to sets on $`b'`$ given by any walk, defined modulo finite sets. Then $`\varphi_{b',b''}\varphi_{b,b'}=\varphi_{b,b''}`$. Since at most one link of each level acts on a branch, every component of $`\Gamma_\alpha`$ has at most $`|\alpha|+\aleph_0`$ elements. For $`\alpha\lt\mathfrak h`$ this is less than $`\mathfrak h`$.

### 5.3 The recursion step

Let $`\alpha\lt\mathfrak h`$ and suppose that (a)–(e) hold below $`\alpha`$. Let $`\mathcal X_\alpha`$ be the set of all infinite $`X\subseteq\omega`$ for which there are $`\mathfrak c`$ branches $`b\in\mathcal B_\alpha`$ such that some infinite subset of $`X`$ lies on $`b`$. For $`X\in\mathcal X_\alpha`$ these branches lie in $`\mathfrak c`$ different components, because the components have size at most $`|\alpha|+\aleph_0\lt\mathfrak c`$. There are at most $`\mathfrak c`$ pairs $`(X,Y)\in\mathcal X_\alpha\times\mathcal X_\alpha`$. By recursion we choose for each of them two components, a branch in each of them, an infinite subset $`P=P_{XY}`$ of $`X`$ on the first branch and an infinite subset $`Q=Q_{XY}`$ of $`Y`$ on the second branch, in such a way that all components chosen for all pairs are different.

For every component $`K`$ of $`\Gamma_\alpha`$ choose a root $`r_K\in K`$. If $`K`$ is one of the chosen components, let $`r_K`$ be the chosen branch. Let $`\mathcal W_K`$ be the family of all sets $`A`$ on $`r_K`$ such that $`\varphi_{r_K,b}(A)\in\mathcal O_\alpha`$ for all $`b\in K`$. Every set on $`r_K`$ has a subset in $`\mathcal W_K`$, because $`|K|\lt\mathfrak h`$ and each of the conditions defines a dense open family of subsets of the given set. So we can shrink the sets $`P_{XY}`$ and $`Q_{XY}`$ and assume that they are in $`\mathcal W_K`$ for their components $`K`$. They are almost disjoint, and by deleting finitely many points we make them disjoint.

For each $`K`$ let $`\mathcal T_K`$ be a maximal almost disjoint subfamily of $`\mathcal W_K`$ that contains the set $`P_{XY}`$ or $`Q_{XY}`$ chosen for $`K`$, if there is one. Let $`T_\alpha`$ consist of the sets $`\varphi_{r_K,b}(A)`$ for all components $`K`$, all $`b\in K`$ and all $`A\in\mathcal T_K`$. Here we choose one representative modulo finite sets for each of them, and $`A`$ itself if $`b=r_K`$. For each pair $`(X,Y)`$ choose a bijection $`f_{XY}:P_{XY}\to Q_{XY}`$, and let $`\mathcal L_\alpha`$ be the set of all links $`(P_{XY},Q_{XY},f_{XY})`$.

*Proof of (a)–(e) at level $`\alpha`$.* Sets in $`T_\alpha`$ that lie on different branches are almost disjoint, and so are different sets on one branch, since $`\varphi_{r_K,b}`$ preserves this. Let $`X`$ be infinite. It has an infinite subset $`A`$ on some branch $`b`$, in a component $`K`$. By maximality of $`\mathcal T_K`$ some $`B\in\mathcal T_K`$ has infinite intersection with $`\varphi_{b,r_K}(A)`$. Then $`\varphi_{r_K,b}(B)`$ has infinite intersection with $`A`$. So $`T_\alpha`$ is maximal. The rest of (a) holds by the choice of $`\mathcal W_K`$, and (b) holds since members of $`T_\alpha`$ lie on branches. (c) and (e) hold since the ends of the links in $`\mathcal L_\alpha`$ lie on branches from different components. For (d) let $`N=^*\varphi_{r_K,b}(A)`$ with $`A\in\mathcal T_K`$ be almost contained in an end of $`\ell`$. This end is $`b(\beta)`$, so $`\ell`$ acts on $`b`$, and $`\ell N=^*\varphi_{r_K,\ell b}(A)`$. ∎

This finishes the construction. Let $`\mathcal L=\bigcup_{\alpha<\mathfrak h}\mathcal L_\alpha`$.

### 5.4 All infinite sets are treated

**Lemma 5.3.** For all infinite $`X,Y\subseteq\omega`$ there is a link $`(P,Q,f)\in\mathcal L`$ with $`P\subseteq X`$ and $`Q\subseteq Y`$.

*Proof.* Say that $`T_\alpha`$ *splits* an infinite set $`Z`$ if two different members of $`T_\alpha`$ have infinite intersection with $`Z`$. Every infinite $`Z`$ is split by some $`T_\alpha`$. Otherwise for every $`\alpha\lt\mathfrak h`$ there is exactly one $`N_\alpha\in T_\alpha`$ with $`Z\cap N_\alpha`$ infinite, and $`Z\subseteq^*N_\alpha`$ by maximality of $`T_\alpha`$. Then $`Z\in\mathcal O_\alpha`$ for all $`\alpha`$, which is impossible. If $`T_\alpha`$ splits $`Z`$ and $`\alpha\lt\alpha'\lt\mathfrak h`$, then $`T_{\alpha'}`$ splits $`Z`$ by (b).

Let $`X`$ be infinite. We choose infinite sets $`Z_s`$ for $`s\in 2^{<\omega}`$ and ordinals $`\alpha_0\lt\alpha_1\lt\cdots`$ below $`\mathfrak h`$. Let $`Z_\varnothing=X`$. If $`Z_s`$ is given for all $`s\in2^n`$, choose $`\alpha_n`$ greater than the previous ordinals such that $`T_{\alpha_n}`$ splits all these $`Z_s`$. For $`s\in2^n`$ let $`Z_{s0}`$ and $`Z_{s1}`$ be the intersections of $`Z_s`$ with two different members of $`T_{\alpha_n}`$, both infinite. Let $`\alpha_X=\sup_n\alpha_n`$. Then $`\alpha_X\lt\mathfrak h`$.

Let $`\alpha_X\le\alpha\lt\mathfrak h`$. For $`x\in2^\omega`$ choose an infinite $`A_x\subseteq X`$ that is almost contained in every $`Z_{x\restriction n}`$ and lies on a branch $`b_x\in\mathcal B_\alpha`$. If $`x\ne y`$ first differ at $`n`$, then $`b_x(\alpha_n)\ne b_y(\alpha_n)`$. So there are $`\mathfrak c`$ different branches $`b_x`$, and $`X\in\mathcal X_\alpha`$. Now take $`\alpha=\max(\alpha_X,\alpha_Y)`$ and the link that was chosen for $`(X,Y)`$ at level $`\alpha`$. ∎

### 5.5 Finitely many links

For a finite $`\Phi\subset\mathcal L`$ let $`E_\Phi`$ be the smallest equivalence relation on $`\omega`$ that contains the graphs of all $`\hat\ell`$ with $`\ell\in\Phi`$.

**Lemma 5.4.** Let $`m`$ be the number of levels of links in $`\Phi`$. All classes of $`E_\Phi`$ are finite, and all but finitely many have at most $`2^m`$ elements.

*Proof.* If $`\Phi=\varnothing`$, then $`E_\Phi`$ is the diagonal and $`m=0`$. So let $`m\ge1`$. Let $`\beta_1\lt\dots\lt\beta_m`$ be the levels and $`\alpha=\beta_m+1\lt\mathfrak h`$. For $`b\in\mathcal B_\alpha`$ let $`C_0(b)=\{b\}`$, and for $`1\le k\le m`$ let $`C_k(b)`$ be the set of all branches that can be reached from $`b`$ by walks with links in $`\Phi`$ of levels at most $`\beta_k`$.

We show $`|C_k(b)|\le2^k`$ by induction on $`k`$. Let $`k\ge1`$. Suppose that links in $`\Phi`$ of level $`\beta_k`$ act on $`d`$ and on $`d'`$, where $`d,d'\in C_{k-1}(b)`$. A walk from $`d`$ to $`d'`$ with links of lower levels restricts to a walk in $`\Gamma_{\beta_k}`$ from $`d\restriction\beta_k`$ to $`d'\restriction\beta_k`$. The ends $`d(\beta_k)`$ and $`d'(\beta_k)`$ lie on these branches, so they are equal by (e), and $`d\restriction\beta_k=d'\restriction\beta_k`$. By Lemma 5.1 the restricted walk can be reduced to length 0 by deleting consecutive equal links. The same deletions reduce the walk from $`d`$ to $`d'`$ to length 0. So $`d=d'`$. Hence at most one element $`d`$ of $`C_{k-1}(b)`$ is acted on by a link $`\ell\in\Phi`$ of level $`\beta_k`$, and there is only one such $`\ell`$. If there is none, $`C_k(b)=C_{k-1}(b)`$. Otherwise the only such element of $`C_{k-1}(\ell d)`$ is $`\ell d`$, and $`C_k(b)=C_{k-1}(b)\cup C_{k-1}(\ell d)`$. In both cases $`|C_k(b)|\le2^k`$.

Let $`M=2^m`$ and suppose that the $`E_\Phi`$-class of $`x`$ has more than $`M`$ elements for infinitely many $`x`$. For such $`x`$ there are $`M+1`$ sequences of length at most $`M`$ of links in $`\Phi`$ whose maps $`\hat\ell_n\cdots\hat\ell_1`$ are defined at $`x`$ and send $`x`$ to $`M+1`$ different points. There are only finitely many choices of sequences, so there is an infinite set $`Z`$ of points $`x`$ with the same choice. Let $`A\subseteq Z`$ be infinite and lie on $`b\in\mathcal B_\alpha`$. If $`\ell\in\Phi`$ has level $`\beta`$ and $`\hat\ell`$ is defined on an infinite set $`A'`$ that lies on a branch $`b'\in\mathcal B_\alpha`$, then $`A'`$ has infinite intersection with an end of $`\ell`$, so this end is $`b'(\beta)`$ and $`\ell`$ acts on $`b'`$. So the $`M+1`$ sequences are walks from $`b`$. They end in elements of $`C_m(b)`$, which has at most $`M`$ elements. Two of them end in the same branch. By (5.2) their maps agree at almost all points of $`A`$. This contradicts the choice of the sequences.

So all but finitely many points are in classes with at most $`M`$ elements. All points of an infinite class are in a class with more than $`M`$ elements, so there is no infinite class. ∎

*Proof of Theorem 1(1).* For finite $`\Phi\subset\mathcal L`$ and $`n\in\omega`$ let $`E_{\Phi,n}`$ be the smallest equivalence relation that contains $`E_\Phi`$ and $`n\times n`$. It arises from $`E_\Phi`$ by uniting at most $`n`$ classes. So its classes are finite of bounded size. We have $`E_{\Phi,n}\cup E_{\Phi',n'}\subseteq E_{\Phi\cup\Phi',\max(n,n')}`$, and the union of all these relations is $`\omega\times\omega`$. So they are a base of a cellular finitary coarse structure $`\mathcal E`$ on $`\omega`$.

Let $`X,Y`$ be infinite. Let $`\ell=(P,Q,f)`$ be a link in $`\mathcal L`$ with $`P\subseteq X`$ and $`Q\subseteq Y`$, and let $`E=E_{\{\ell\}}`$. Then $`P\subseteq E[X]\cap E[Y]`$. So $`\mathcal E`$ is inseparated. Its weight is at most $`|\mathcal L|\cdot\aleph_0\le\mathfrak c`$. ∎

**Remark.** By [B, Propositions 2.15 and 2.16] the perturbations of $`\mathcal E`$ by the free ultrafilters that contain a fixed end $`P`$ of a link are $`2^{\mathfrak c}`$ different inseparated cellular finitary coarse structures. So [B, Corollary 5.10], proved there under $`\Delta^\circ_{<\omega}=\mathfrak c`$, also holds in ZFC.

## 6. What remains

The value of $`\Delta^\circ_{<\omega}`$ in ZFC is not determined here. It lies between $`\mathrm{non}(\mathcal M)`$ and $`\mathfrak c`$, since $`\Delta=\mathrm{non}(\mathcal M)`$ by [Brech, Brendle and Telles](https://arxiv.org/abs/2410.21102). We do not know whether every rapid filter gives a large cellular locally finite structure, or whether such a structure of weight $`\mathfrak d`$ exists whenever there is one at all.
