# Trees, the κ-Erdős–Pósa property and the first ω-Erdős cardinal

This note answers Problems 1.13, 1.16, 1.17, 1.18 and 1.21 of Thilo Krill, [*The Erdős–Pósa property for infinite graphs*](https://arxiv.org/pdf/2411.02561v1#page=3). One implication that Problem 1.21 touches stays open and is named below. The main part of Problem 1.17 follows from a theorem of Shelah from 1982. The details are in §10.

## 1. Statements

Graphs are simple and undirected. A *subgraph embedding* is an injective map that sends edges to edges. A graph $`G`$ is a *proper subgraph of itself* if it has a subgraph embedding into itself that is not surjective on vertices. A *subgraph-antichain* is a set of graphs none of which embeds in another. A tree is *rayless* if it has no one-way infinite path.

For an infinite cardinal $`\kappa`$, a graph $`G`$ has the *$`\kappa`$-EPP* if every graph $`\Gamma`$ either contains $`\kappa`$ disjoint copies of $`G`$ or has a set $`X`$ of fewer than $`\kappa`$ vertices such that $`\Gamma-X`$ contains no copy of $`G`$. It has the *EPP* if some $`f:\mathbb N\to\mathbb N`$ works for all finite $`k`$: every $`\Gamma`$ contains $`k`$ disjoint copies of $`G`$ or has at most $`f(k)`$ vertices meeting all copies.

Write $`\kappa\to(\omega)^{\lt\omega}_2`$ if for every $`F:[\kappa]^{\lt\omega}\to2`$ there is an infinite $`H\subseteq\kappa`$ such that $`F`$ is constant on $`[H]^n`$ for each $`n`$. Let $`\kappa(\omega)`$ be the least $`\kappa`$ with this property, if there is one. It is called the first $`\omega`$-Erdős cardinal. The relation passes to larger cardinals, so $`\kappa\not\to(\omega)^{\lt\omega}_2`$ means exactly that $`\kappa\lt\kappa(\omega)`$ or $`\kappa(\omega)`$ does not exist. We write $`\kappa\lt\kappa(\omega)`$ for this. It is a standard fact that $`\kappa(\omega)`$ is strongly inaccessible, and we use only that it is regular and uncountable.

**Theorem A.** For every infinite cardinal $`\kappa`$ the following are equivalent.

1. $`\kappa\lt\kappa(\omega)`$, that is, $`\kappa\not\to(\omega)^{\lt\omega}_2`$.
2. There is a subgraph-antichain of $`\kappa`$ rayless trees of size $`\kappa`$.
3. There is a subgraph-antichain of $`\kappa`$ trees of any sizes.
4. There is a rayless tree without the $`\kappa`$-EPP.
5. There is a tree without the $`\kappa`$-EPP.
6. There is a tree of size $`\kappa`$ that is not a proper subgraph of itself.

If $`\kappa\ge\kappa(\omega)`$, then every tree of every size has the $`\kappa`$-EPP, and every tree of size at least $`\kappa(\omega)`$ is a proper subgraph of itself.

A *rooted embedding* of rooted trees is a subgraph embedding sending root to root. Write $`S\le S'`$ if there is one. It sends children to children, so it preserves levels. For a regular uncountable cardinal $`\kappa`$ let $`\mathrm{RV}(\kappa)`$ be the statement that for every sequence $`(G_\alpha)_{\alpha\lt\kappa}`$ of rayless rooted trees of size less than $`\kappa`$ there are $`\alpha\lt\beta`$ with $`G_\alpha\le G_\beta`$. Let $`\mathfrak r`$ be the least regular uncountable $`\kappa`$ with $`\mathrm{RV}(\kappa)`$, if there is one, and read $`\kappa\lt\mathfrak r`$ as true if there is none.

**Theorem B.** For every uncountable cardinal $`\kappa`$ there is a rayless tree of size $`\kappa`$ that is not a proper subgraph of itself if and only if $`\kappa\lt\mathfrak r`$. If $`\mathfrak r`$ exists, it is strongly inaccessible. If $`\kappa(\omega)`$ exists, then $`\mathfrak r`$ exists and $`\mathfrak r\lt\kappa(\omega)`$.

**Theorem C (ZFC).** For all infinite cardinals $`\mu\lt\kappa`$ with $`\mu\lt\kappa(\omega)`$ there is a rayless tree of size $`\kappa`$ that has the $`\kappa`$-EPP but has neither the $`\mu`$-EPP nor the EPP. In particular this holds for $`\mu=\aleph_0`$ and every uncountable $`\kappa`$.

**Theorem D (ZFC).**

1. For all infinite cardinals $`\mu\lt\kappa`$ there is a graph of size $`\kappa`$ that has the $`\kappa`$-EPP but has neither the $`\mu`$-EPP nor the EPP.
2. For all infinite cardinals $`\mu\lt\kappa`$ there is a graph of size $`\kappa`$ that has the EPP and the $`\rho`$-EPP for every infinite $`\rho\le\mu`$, but does not have the $`\kappa`$-EPP.
3. The disjoint union of the cycles $`C_m`$ $`(m\ge3)`$ has the $`\aleph_0`$-EPP but not the EPP.

**Answers.** Problems 1.13, 1.16 and 1.17 ask whether something exists for every uncountable cardinal $`\kappa`$. In each case it exists exactly for $`\kappa\lt\kappa(\omega)`$. So each positive answer is equivalent to the nonexistence of an $`\omega`$-Erdős cardinal, and ZFC proves none of them if the existence of an $`\omega`$-Erdős cardinal is consistent with ZFC. For Problem 1.18, requiring rayless trees changes nothing in Problems 1.13 and 1.17, at any cardinal. It does change Problem 1.16. If $`\lambda=\kappa(\omega)`$ exists, then $`V_\lambda`$ is a model of ZFC without $`\omega`$-Erdős cardinals in which $`\mathfrak r`$ exists. In that model Problem 1.16 has a positive answer and its rayless version has a negative one. Problem 1.21 asks whether the $`\kappa`$-EPP, the $`\mu`$-EPP and the EPP are equivalent for infinite cardinals $`\mu\le\kappa`$ and graphs of size at least $`\kappa`$. By Theorem D the answer is no. For $`\mu\lt\kappa`$ neither of the $`\kappa`$-EPP and the $`\mu`$-EPP implies the other, for uncountable $`\kappa`$ neither of the $`\kappa`$-EPP and the EPP implies the other, and the $`\aleph_0`$-EPP does not imply the EPP. We do not know whether the EPP implies the $`\aleph_0`$-EPP for infinite graphs. The graphs in Theorem D are disconnected. Theorem C gives trees for the first part when $`\mu\lt\kappa(\omega)`$, and by Theorem A there are none when $`\mu\ge\kappa(\omega)`$.

## 2. Two facts about elementary shifts

Throughout, $`\mathfrak M=(H(\theta),\in,\lt^*,\dots)`$ is a structure in a countable language, where $`\lt^*`$ well-orders $`H(\theta)`$. So $`\mathfrak M`$ has definable Skolem functions. Let $`N\prec\mathfrak M`$ and let $`j:N\to N`$ be elementary, meaning that $`\mathfrak M\models\varphi(a)`$ if and only if $`\mathfrak M\models\varphi(j(a))`$ for tuples $`a`$ from $`N`$. Then $`j`$ fixes everything definable in $`\mathfrak M`$ without parameters.

Suppose $`j`$ moves some ordinal, and let $`\delta`$ be the least ordinal in $`N`$ with $`j(\delta)\ne\delta`$. Then $`j(\delta)\gt\delta`$. Otherwise $`j(j(\delta))=j(\delta)`$ by minimality, against injectivity. If $`A\in N`$ and $`A\subseteq\delta`$, then

```math
j(A)\cap\delta=A, \tag{2.1}
```

because $`j(\xi)=\xi`$ for $`\xi\in N\cap\delta`$, so $`N`$ sees no element where the two sides differ. The same holds for subsets of $`\delta^n`$ and $`[\delta]^n`$. Put $`\delta_k=j^k(\delta)`$. These ordinals increase strictly with $`k`$.

**Lemma 2.1.** Let $`X\in N`$ with $`X\subseteq[\mathrm{Ord}]^n`$, $`n\ge1`$ and $`j(X)=X`$. Then either $`[\{\delta_k:k\lt\omega\}]^n\subseteq X`$ or $`[\{\delta_k:k\lt\omega\}]^n\cap X=\varnothing`$.

*Proof.* Let $`\mathcal U`$ be the set of all $`D\in N`$ with $`D\subseteq\delta`$ and $`\delta\in j(D)`$. We first show by induction on $`n`$ that for every $`Y\in N`$ with $`Y\subseteq[\delta]^n`$ there is $`D\in\mathcal U`$ with $`[D]^n\subseteq Y`$ or $`[D]^n\cap Y=\varnothing`$.

For $`n=1`$ we identify singletons with their elements, and one of $`Y`$ and $`\delta\setminus Y`$ is in $`\mathcal U`$, since $`\delta\in j(\delta)`$. Now let $`Y\subseteq[\delta]^{n+1}`$. Put $`Z=\{a\in[\delta]^n:a\cup\{\delta\}\in j(Y)\}`$, which is in $`N`$. By induction there is $`D\in\mathcal U`$ with $`[D]^n\subseteq Z`$ or $`[D]^n\cap Z=\varnothing`$. Assume the first. The second is the same with the complement of $`Y`$. Let

```math
E=\{\eta\in D:\ a\cup\{\eta\}\in Y\text{ for all }a\in[D\cap\eta]^n\}.
```

Then $`E\in N`$ and $`[E]^{n+1}\subseteq Y`$. By elementarity, $`\delta\in j(E)`$ means that $`\delta\in j(D)`$ and $`a\cup\{\delta\}\in j(Y)`$ for all $`a\in[j(D)\cap\delta]^n`$. By (2.1), $`j(D)\cap\delta=D`$, so this holds by the choice of $`D`$. Thus $`E\in\mathcal U`$.

Apply this to $`Y=X\cap[\delta]^n`$, and say $`[D]^n\subseteq X`$. Since $`j(X)=X`$, we get $`[j^m(D)]^n\subseteq X`$ for all $`m`$. By (2.1), $`D\subseteq j(D)`$, so $`j^m(D)\subseteq j^{m+1}(D)`$ for all $`m`$. From $`\delta\in j(D)`$ we get $`\delta_k\in j^{k+1}(D)`$. So $`\delta_0,\dots,\delta_{m}\in j^{m+1}(D)`$ for every $`m`$, and every $`n`$-element subset of $`\{\delta_k:k\lt\omega\}`$ is in $`X`$. The case $`[D]^n\cap X=\varnothing`$ is the same. ∎

An *ordered tree* is a rooted tree with a well-ordering $`\prec`$ of the set of children of each vertex. An *ordered embedding* is a rooted embedding that is strictly increasing on the children of each vertex.

**Lemma 2.2.** Let $`S\in N`$ be an ordered tree. Then $`S`$ has an ordered embedding into $`j(S)`$. In particular $`S\le j(S)`$.

*Proof.* Let $`S'=j(S)`$. Let $`P`$ be the set of finite partial maps $`p`$ from $`S`$ to $`S'`$ whose domain contains the root and with each vertex its parent, such that $`p`$ sends root to root, children to children, and is strictly increasing on the children in its domain of each vertex. For an ordinal $`\xi`$ define when $`p\in P`$ is *removed at stage $`\xi`$*: it was not removed earlier, and there is $`v\in S\setminus\mathrm{dom}(p)`$ whose parent is in $`\mathrm{dom}(p)`$ such that every $`q\in P`$ with $`q\supseteq p`$ and $`\mathrm{dom}(q)=\mathrm{dom}(p)\cup\{v\}`$ was removed at an earlier stage. Let $`\rho(p)`$ be the stage at which $`p`$ is removed, and let $`P_\infty`$ be the set of $`p`$ that are never removed. So

```math
\text{if }p\in P_\infty,\ v\in S\setminus\mathrm{dom}(p)\text{ and the parent of }v\text{ is in }\mathrm{dom}(p),\text{ some }q\in P_\infty\text{ extends }p\text{ with }v\in\mathrm{dom}(q). \tag{2.2}
```

The objects $`P,\rho,P_\infty`$ are definable from $`S,S'`$, so they are in $`N`$. If $`d`$ is a finite subset of $`S\cap N`$ containing the root and closed under parents, then $`j\restriction d\in P\cap N`$. We claim $`j\restriction d\in P_\infty`$ for all such $`d`$. Suppose $`p=j\restriction d`$ is removed. By elementarity there is a vertex $`v\in N`$ witnessing this. Then $`q=j\restriction(d\cup\{v\})`$ extends $`p`$, so $`\rho(q)\lt\rho(p)`$. Repeating this gives an infinite decreasing sequence of ordinals, a contradiction. In particular, the map $`p_0`$ sending the root of $`S`$ to the root of $`S'`$ is in $`P_\infty`$.

For $`v\in S`$ and $`w\in S'`$ write $`v\to w`$ if $`p(v)=w`$ for some $`p\in P_\infty`$. We claim that if $`v\to w`$, there is a strictly increasing map $`g`$ from the children of $`v`$ to the children of $`w`$ with $`c\to g(c)`$ for all $`c`$. Define $`g`$ by recursion along $`\prec`$. Let $`g(c)`$ be the least child $`d`$ of $`w`$ with $`c\to d`$ and $`d\succ g(c')`$ for all children $`c'\prec c`$ of $`v`$. We show by induction on $`c`$ that $`g(c)`$ exists and

```math
g(c)\preceq p(c)\quad\text{whenever }p\in P_\infty,\ p(v)=w\text{ and }c\in\mathrm{dom}(p). \tag{2.3}
```

There is such a $`p`$ by (2.2), since $`v\to w`$. Let $`p`$ be any such map. For $`c'\prec c`$ extend $`p`$ to $`q\in P_\infty`$ with $`c'\in\mathrm{dom}(q)`$. Then $`g(c')\preceq q(c')\prec q(c)=p(c)`$ by the induction hypothesis. So $`p(c)`$ is a child $`d`$ of $`w`$ with $`c\to d`$ and $`d\succ g(c')`$ for all $`c'\prec c`$. Hence $`g(c)`$ exists and $`g(c)\preceq p(c)`$.

Now define $`h:S\to S'`$ level by level, starting with root to root and using the maps $`g`$ for the pairs $`v\to h(v)`$. This is an ordered embedding. ∎

**Lemma 2.3.** Let $`\lambda\to(\omega)^{\lt\omega}_2`$ and let $`(T_i)_{i\lt\lambda}`$ be rooted trees of any sizes. Then there are $`i_0\lt i_1\lt\cdots`$ with $`T_{i_m}\le T_{i_n}`$ for all $`m\lt n`$.

*Proof.* Order the children of each vertex by a well-ordering, and let $`\mathfrak M=(H(\theta),\in,\lt^*,(T_i)_{i\lt\lambda})`$ with $`\theta`$ large. We first find an infinite set $`I\subseteq\lambda`$ of order-indiscernibles for $`\mathfrak M`$. Let $`(\varphi_k)`$ list all formulas, with $`\varphi_k`$ in the variables $`v_0,\dots,v_{m_k-1}`$, and choose distinct $`n_k\ge2m_k`$. For $`x_0\lt\cdots\lt x_{n_k-1}`$ let $`F(\{x_0,\dots,x_{n_k-1}\})=1`$ if

```math
\mathfrak M\models\varphi_k(x_0,\dots,x_{m_k-1})\leftrightarrow\varphi_k(x_{m_k},\dots,x_{2m_k-1}),
```

and let $`F`$ be $`0`$ in all other cases. Let $`I`$ be infinite and homogeneous for $`F`$. We may take $`I`$ of order type $`\omega`$. Among three increasing tuples from $`I`$ of length $`m_k`$, each above the last, two agree on $`\varphi_k`$. So the constant value of $`F`$ on $`[I]^{n_k}`$ is $`1`$. Hence any two increasing $`m_k`$-tuples from $`I`$ agree on $`\varphi_k`$, since both agree with a third tuple above them.

Let $`I=\{i_0\lt i_1\lt\cdots\}`$, let $`N`$ be the Skolem hull of $`I`$, and define $`j:N\to N`$ by $`j(t(i_0,\dots,i_m))=t(i_1,\dots,i_{m+1})`$ for Skolem terms $`t`$. By indiscernibility $`j`$ is well defined and elementary. Since $`j(i_0)=i_1`$, we have $`j(T_{i_0})=T_{i_1}`$, and Lemma 2.2 gives $`T_{i_0}\le T_{i_1}`$. By indiscernibility $`T_{i_m}\le T_{i_n}`$ for all $`m\lt n`$. ∎

## 3. Antichains below the threshold

**Theorem 3.1.** Let $`\kappa`$ be infinite with $`\kappa\not\to(\omega)^{\lt\omega}_2`$. There are rayless trees $`T_\alpha`$ $`(\alpha\lt\kappa)`$ of size $`\kappa`$, none of which is a subgraph of another.

*Proof.* Fix $`F:[\kappa]^{\lt\omega}\to2`$ with no infinite homogeneous set, and let $`\mathfrak M=(H(\kappa^+),\in,\lt^*,F,\kappa)`$. List all formulas as $`\varphi_0,\varphi_1,\dots`$ so that the free variables of $`\varphi_i`$ are among $`v_0,\dots,v_i`$. For $`s=(x_0,\dots,x_{n-1})\in\kappa^n`$ let

```math
\mathrm{tp}(s)=\{i\lt n:\ \mathfrak M\models\varphi_i(x_0,\dots,x_i)\}.
```

Let $`W`$ be the set of all nonempty strictly increasing finite sequences $`(x_0,\dots,x_{n-1})`$ in $`\kappa`$ with

```math
\mathrm{tp}(x_0,\dots,x_{n-2})=\mathrm{tp}(x_1,\dots,x_{n-1}), \tag{3.1}
```

where the condition is empty for $`n=1`$. If $`s\in W`$, then every nonempty initial segment of $`s`$ is in $`W`$.

*Claim 1. There is no infinite sequence $`(x_n)_{n\lt\omega}`$ all of whose nonempty finite initial segments are in $`W`$.* Suppose there is one. By (3.1) for all $`n`$, the tuples $`(x_0,\dots,x_i)`$ and $`(x_1,\dots,x_{i+1})`$ agree on $`\varphi_i`$ for every $`i`$. Let $`N`$ be the Skolem hull of $`\{x_n:n\lt\omega\}`$. As before, $`j(t(x_0,\dots,x_m))=t(x_1,\dots,x_{m+1})`$ defines an elementary map $`j:N\to N`$ with $`j(x_0)=x_1\gt x_0`$. Its least moved ordinal $`\delta`$ is at most $`x_0`$, hence less than $`\kappa`$, and $`j(\kappa)=\kappa`$, so all $`\delta_k`$ are below $`\kappa`$. For $`n\ge1`$ the set $`\{a\in[\kappa]^n:F(a)=1\}`$ is definable in $`\mathfrak M`$, so $`j`$ fixes it. By Lemma 2.1, $`F`$ is constant on $`[\{\delta_k:k\lt\omega\}]^n`$ for each $`n`$. This contradicts the choice of $`F`$.

For $`\alpha\lt\kappa`$ let $`W_\alpha`$ be the tree of all $`s\in W`$ with first entry $`\alpha`$, ordered by extension, with root $`(\alpha)`$.

*Claim 2. If $`\alpha\lt\beta`$, no map $`h:W_\alpha\to W_\beta`$ preserves length, extension and $`\mathrm{tp}`$.* Suppose $`h`$ does. Put $`z_0=\alpha`$ and $`z_1=\beta`$. Then $`h((z_0))=(z_1)`$, so $`\mathrm{tp}(z_0)=\mathrm{tp}(z_1)`$ and $`(z_0,z_1)\in W_\alpha`$. Suppose $`n\ge1`$, $`s=(z_0,\dots,z_n)\in W_\alpha`$ and $`h((z_0,\dots,z_{n-1}))=(z_1,\dots,z_n)`$. Then $`h(s)=(z_1,\dots,z_n,z_{n+1})`$ for some $`z_{n+1}\gt z_n`$. Since $`\mathrm{tp}(s)=\mathrm{tp}(h(s))`$, the sequence $`(z_0,\dots,z_{n+1})`$ satisfies (3.1) and is in $`W_\alpha`$. So the recursion continues and gives an infinite sequence that contradicts Claim 1.

*Labelled trees.* Let $`\langle l,n\rangle`$ be an injective pairing function from $`\mathbb N^2`$ to $`\mathbb N`$. For each $`\alpha\lt\kappa`$ let $`S_\alpha`$ be the following rooted tree with labels in $`\mathbb N`$ on its edges, where an edge from level $`l-1`$ to level $`l`$ has a label of the form $`\langle l,n\rangle`$. The root has two children $`a`$ and $`b`$. The tree above $`a`$ is $`W_\alpha`$, with $`a=(\alpha)`$. The edge from a sequence $`s\in W_\alpha`$ of length $`l`$ to its parent has label $`\langle l,2c\rangle`$, where $`c`$ is a code in $`\mathbb N`$ for the finite set $`\mathrm{tp}(s)`$. The tree above $`b`$ consists of all finite strictly decreasing sequences of ordinals below $`\alpha`$, ordered by extension, with $`b`$ the empty sequence. Its edges, and the edge from $`b`$ to the root, have labels $`\langle l,1\rangle`$. By Claim 1, $`S_\alpha`$ is rayless. Its size is at most $`\kappa`$.

*Claim 3. If $`\alpha\ne\beta`$, there is no rooted embedding $`S_\alpha\to S_\beta`$ that preserves labels.* Such a map sends $`a`$ to $`a`$ and $`b`$ to $`b`$. The part above $`a`$ excludes $`\alpha\lt\beta`$ by Claim 2. The tree above $`b`$ in $`S_\alpha`$ is well-founded of rank $`\alpha`$, and maps that send children to children do not decrease ranks. So $`\alpha\le\beta`$. Hence $`\alpha=\beta`$.

*Removing the labels.* Let $`T_\alpha`$ be obtained from $`S_\alpha`$ by replacing each edge of label $`e`$ by a path of length $`3^e`$ and then attaching $`\kappa`$ new leaves to each vertex of $`S_\alpha`$. This is a rayless tree of size $`\kappa`$. The vertices of $`S_\alpha`$ have degree $`\kappa`$ in $`T_\alpha`$, and all others have degree at most $`2`$.

Let $`f:T_\alpha\to T_\beta`$ be a subgraph embedding. Then $`f`$ maps $`S_\alpha`$ into $`S_\beta`$. Let $`vw`$ be an edge of $`S_\alpha`$ of label $`e=\langle l,n\rangle`$. The path of length $`3^e`$ from $`v`$ to $`w`$ is mapped to the path from $`f(v)`$ to $`f(w)`$ in $`T_\beta`$. So $`3^e`$ is the sum of $`3^{e'}`$ over the labels $`e'`$ on the path from $`f(v)`$ to $`f(w)`$ in $`S_\beta`$. That path goes down towards the root and then up, so it uses at most two edges between any two consecutive levels. Labels determine levels, so each label occurs at most twice. By uniqueness of base-three expansions, the path is a single edge of label $`e`$. Hence $`f`$ sends edges of $`S_\alpha`$ between levels $`l-1`$ and $`l`$ to edges of $`S_\beta`$ between the same levels with the same label.

Suppose $`f`$ sends the root of $`S_\alpha`$ to level $`1`$. Then $`f(a)`$ and $`f(b)`$ are both the root of $`S_\beta`$, which contradicts injectivity. So $`f`$ sends the root to the root. By induction on levels, $`f`$ sends children to children. So $`f`$ restricts to a rooted embedding $`S_\alpha\to S_\beta`$ that preserves labels, and $`\alpha=\beta`$ by Claim 3. ∎

## 4. From antichains to trees without the κ-EPP

**Lemma 4.1.** Let $`\mu`$ be an infinite cardinal, let $`\{T_\alpha:\alpha\lt\mu\}`$ be a subgraph-antichain of trees, and let $`\nu`$ be an infinite cardinal. Attach $`\nu`$ new leaves to each vertex of $`T_\alpha`$ to obtain $`T'_\alpha`$, and choose $`t_\alpha\in V(T_\alpha)`$. Let $`T`$ be the tree consisting of the disjoint union of the $`T'_\alpha`$, a new vertex $`r`$, and for each $`\alpha`$ a path $`r\,m_\alpha\,t_\alpha`$ with a new vertex $`m_\alpha`$. Then $`T`$ has neither the $`\mu`$-EPP nor the EPP. If all $`T_\alpha`$ are rayless, so is $`T`$.

*Proof.* Let $`\pi:[\mu]^2\to\mu`$ be injective. Take copies $`T^i`$ $`(i\lt\mu)`$ of $`T`$, writing $`r^i`$, $`m^i_\alpha`$, $`t^i_\alpha`$ and $`T'^{\,i}_\alpha`$ for the copies of the parts. For each pair $`i\lt i'`$, identify $`T'^{\,i}_\alpha`$ with $`T'^{\,i'}_\alpha`$ by the natural isomorphism for $`\alpha=\pi(\{i,i'\})`$. Make no other identifications. Let $`\Gamma`$ be the resulting graph. Every vertex of $`\Gamma`$ is in at most two of the $`T^i`$. So if $`|X|\lt\mu`$, some $`T^i`$ avoids $`X`$.

We show that $`\Gamma`$ has no two disjoint copies of $`T`$. This proves the lemma, since then no finite $`f(2)`$ works either. Let $`f:T\to\Gamma`$ be a subgraph embedding. Let $`M`$ be the set of all $`m^i_\alpha`$. These vertices have degree $`2`$ in $`\Gamma`$, and the components of $`\Gamma-M`$ are the single vertices $`r^i`$ and the copies of the trees $`T'_\beta`$. Fix $`\alpha`$. The vertices of $`T_\alpha`$ have infinite degree in $`T`$, so $`f(V(T_\alpha))`$ is disjoint from $`M`$. As $`T_\alpha`$ is connected, $`f(V(T_\alpha))`$ lies in one component of $`\Gamma-M`$. Since $`T_\alpha`$ belongs to an antichain with at least two members, it has more than one vertex. So this component is a copy of some $`T'_\beta`$. The vertices of $`f(V(T_\alpha))`$ have infinite degree, so they are in the copy of $`T_\beta`$. Hence $`T_\alpha`$ embeds in $`T_\beta`$ and $`\beta=\alpha`$. So $`f(t_\alpha)`$ is a vertex of a copy of $`T_\alpha`$.

Let $`\alpha\ne\beta`$. The path $`f(t_\alpha)f(m_\alpha)f(r)f(m_\beta)f(t_\beta)`$ has length $`4`$ and joins a copy of $`T'_\alpha`$ to a copy of $`T'_\beta`$. Every path in $`\Gamma`$ that leaves a copy of $`T'_\alpha`$ and ends in a copy of $`T'_\beta`$ has a subpath of the form $`t^i_\alpha\,m^i_\alpha\,r^i\,m^i_\gamma\,t^i_\gamma`$. So a path of length $`4`$ equals this subpath, and $`f(r)=r^i`$, $`f(t_\alpha)=t^i_\alpha`$ and $`f(t_\beta)=t^i_\beta`$ for some $`i`$. Since $`f(r)=r^i`$ determines $`i`$, we get $`f(t_\alpha)=t^i_\alpha`$ for all $`\alpha`$.

Now let $`f`$ and $`f'`$ be two embeddings with $`f(r)=r^i`$ and $`f'(r)=r^{i'}`$. If $`i=i'`$, their images share $`r^i`$. Otherwise they share $`t^i_\alpha=t^{i'}_\alpha`$ for $`\alpha=\pi(\{i,i'\})`$. ∎

## 5. The κ-EPP for tame trees

This section adapts the proof of Theorem 1.9 in Krill's paper, which assumes that a family of graphs is well-quasi-ordered. We replace that assumption by a cardinal bound.

Let $`T`$ be a rooted tree. For a vertex $`v`$ let $`B(v)`$ be the subtree of all vertices whose path to the root contains $`v`$, rooted at $`v`$. For a cardinal $`\mu`$, a child $`c`$ of $`v`$ is *$`\mu`$-poor* if fewer than $`\mu`$ children $`c'`$ of $`v`$ satisfy $`B(c)\le B(c')`$, and *$`\mu`$-rich* otherwise. Let $`\lambda`$ be a regular uncountable cardinal. Call $`T`$ *$`\lambda`$-tame* if for every regular $`\mu\ge\lambda`$ every vertex has fewer than $`\mu`$ children that are $`\mu`$-poor.

**Lemma 5.1.** If $`\lambda=\kappa(\omega)`$ exists, every rooted tree is $`\lambda`$-tame.

*Proof.* Suppose $`\mu\ge\lambda`$ is regular and $`v`$ has a set $`Q`$ of at least $`\mu`$ children that are $`\mu`$-poor. By recursion choose $`c_\xi\in Q`$ for $`\xi\lt\mu`$ such that $`B(c_\eta)\not\le B(c_\xi)`$ for all $`\eta\lt\xi`$. This is possible, since for each $`\xi`$ the previous choices exclude fewer than $`\mu`$ children by regularity. The sequence $`(B(c_\xi))_{\xi\lt\lambda}`$ contradicts Lemma 2.3. ∎

**Theorem 5.2.** Let $`\lambda`$ be regular and uncountable, let $`T`$ be a $`\lambda`$-tame rooted tree of any size, and let $`\kappa\ge\lambda`$. Then $`T`$ has the $`\kappa`$-EPP.

*Proof.* Let $`\Gamma`$ be a graph such that $`\Gamma-X`$ contains a copy of $`T`$ whenever $`|X|\lt\kappa`$. Let $`\hat T`$ be the rooted tree consisting of a new root $`o`$ whose children are the roots of $`\kappa`$ disjoint copies of $`T`$. We must embed the forest $`\hat T-o`$ in $`\Gamma`$. Each child of $`o`$ is $`\mu`$-poor if $`\mu\gt\kappa`$ and $`\mu`$-rich if $`\mu\le\kappa`$. So $`\hat T`$ is $`\lambda`$-tame.

A *subtree* here is a set $`U\subseteq V(\hat T)`$ that contains $`o`$ and the parent of each of its other vertices. Let $`\mu\ge\lambda`$ be regular. A subtree is *$`\mu`$-closed* if it contains all $`\mu`$-poor children of its vertices. The *$`\mu`$-closure* $`\mathrm{cl}_\mu(U)`$ is the least $`\mu`$-closed subtree containing $`U`$. It arises from $`U`$ by adding $`\mu`$-poor children $`\omega`$ times. As $`\mu`$ is regular and uncountable, tameness gives $`|\mathrm{cl}_\mu(U)|\lt\mu`$ if $`|U|\lt\mu`$, and $`|\mathrm{cl}_\mu(U)|=|U|`$ if $`|U|\ge\mu`$.

A *good map* on a subtree $`U`$ is an injective map $`f:U\setminus\{o\}\to V(\Gamma)`$ that sends edges to edges, such that for every $`u\in U\setminus\{o\}`$ there is a subgraph embedding $`g:B(u)\to\Gamma`$ with $`g(u)=f(u)`$. Restrictions of good maps to subtrees are good, and so are unions of increasing chains of good maps.

*Claim. Let $`\mu\ge\lambda`$ be regular, let $`U'\subseteq U`$ be subtrees such that $`U'`$ is $`\mu`$-closed and $`|U'|\lt\mu`$. Then every good map on $`U'`$ extends to a good map on $`U`$.*

The Claim with $`\mu=\lambda`$, $`U'=\{o\}`$ and $`U=\hat T`$ proves the theorem. Here $`\{o\}`$ is $`\lambda`$-closed because $`\kappa\ge\lambda`$. We prove the Claim by induction on the cardinal $`|U|`$, for all $`\mu`$ and $`U'`$ at once.

*Case 1: $`|U|\le\mu`$.* Let $`U=\{u_\nu:\nu\lt\mu\}`$, with repetitions if $`|U|\lt\mu`$. We build increasing $`\mu`$-closed subtrees $`U_\nu`$ of size less than $`\mu`$ and increasing good maps $`f_\nu`$ on them for $`\nu\lt\mu`$, with $`u_\nu\in U_{\nu+1}`$, starting with the given map on $`U_0=U'`$. At limits take unions. At a successor step it suffices to show the following. If $`c\notin U_\nu`$ is a child of some $`u\in U_\nu`$, then $`f_\nu`$ extends to a good map on $`U_\nu\cup D`$, where $`D`$ is the smallest set that contains $`c`$ and all $`\mu`$-poor children of its elements. Indeed $`U_\nu\cup D`$ is again a $`\mu`$-closed subtree of size less than $`\mu`$, and finitely many such steps along the path to $`u_\nu`$ add $`u_\nu`$.

Let $`Z`$ be the image of $`f_\nu`$, so $`|Z|\lt\mu`$. As $`U_\nu`$ is $`\mu`$-closed, $`c`$ is $`\mu`$-rich. First let $`u\ne o`$. Take $`g:B(u)\to\Gamma`$ with $`g(u)=f_\nu(u)`$. There are at least $`\mu`$ children $`c'`$ of $`u`$ with $`B(c)\le B(c')`$, and the sets $`g(B(c'))`$ are disjoint. So there is such a $`c'`$ with $`g(B(c'))\cap Z=\varnothing`$. Let $`h:B(c)\to B(c')`$ be a rooted embedding, and extend $`f_\nu`$ by $`g\circ h`$ on $`D\subseteq B(c)`$. The new vertex $`g(h(c))=g(c')`$ is adjacent to $`g(u)=f_\nu(u)`$. For $`d\in D`$ the map $`g\circ h\restriction B(d)`$ shows that the extension is good. Now let $`u=o`$. Then $`\mu\le\kappa`$ since $`c`$ is $`\mu`$-rich. So $`|Z|\lt\kappa`$, and there is an embedding $`g:B(c)\to\Gamma-Z`$ because $`B(c)`$ is a copy of $`T`$. Extend $`f_\nu`$ by $`g\restriction D`$.

The union of the $`f_\nu`$ is a good map on a subtree containing $`U`$. Restrict it to $`U`$.

*Case 2: $`\sigma=|U|\gt\mu`$ is regular.* Replace $`U`$ by $`\mathrm{cl}_\sigma(U)`$, which has the same size. Let $`U''=\mathrm{cl}_\sigma(U')\subseteq U`$. Then $`|U''|\lt\sigma`$. By the induction hypothesis the good map on $`U'`$ extends to $`U''`$. By Case 1 with $`\sigma`$ in place of $`\mu`$ it extends further to $`U`$.

*Case 3: $`\sigma=|U|\gt\mu`$ is singular.* Let $`\eta=\mathrm{cf}(\sigma)`$, and let $`(\sigma_\nu)_{\nu\lt\eta}`$ be a strictly increasing continuous sequence of cardinals with supremum $`\sigma`$ and $`\sigma_0\ge\max(\eta,\mu)`$. Fix a bijection $`e:\sigma\to U`$ and let $`A_\nu=e[\sigma_\nu]`$. These sets increase with $`\nu`$ and have union $`U`$, and $`|A_\nu|=\sigma_\nu`$. For $`u\in\hat T`$ and $`\rho\lt\eta`$, the vertex $`u`$ has at most $`\sigma_\rho`$ children that are $`\sigma_\rho^+`$-poor. Let $`(p^u_\rho(\xi))_{\xi\lt\sigma_\rho}`$ list them, with repetitions if needed. If there are none, let $`p^u_\rho(\xi)=u`$.

Define subtrees $`U_\nu`$ of size at most $`\sigma_\nu`$ for $`\nu\lt\eta`$. Let $`U_0=\mathrm{cl}_{\sigma_0^+}(U'\cup A_0)`$, where we first add the ancestors of the vertices in $`A_0`$. Let $`U_{\nu+1}`$ be the $`\sigma_{\nu+1}^+`$-closure of the subtree generated by

```math
U_\nu\cup A_{\nu+1}\cup\{p^u_\rho(\xi):\ u\in U_\nu,\ \rho\lt\eta,\ \xi\lt\min(\sigma_\nu,\sigma_\rho)\}.
```

At limits take unions. We check that $`U_\nu`$ is $`\sigma_\nu^+`$-closed for every $`\nu`$. This is clear for $`\nu=0`$ and for successors. Let $`\nu`$ be a limit, let $`u\in U_\nu`$ and let $`c`$ be a $`\sigma_\nu^+`$-poor child of $`u`$. Then $`c=p^u_\nu(\xi)`$ for some $`\xi\lt\sigma_\nu`$. By continuity there is $`\nu'\lt\nu`$ with $`u\in U_{\nu'}`$ and $`\xi\lt\sigma_{\nu'}`$. So $`c\in U_{\nu'+1}\subseteq U_\nu`$.

By the induction hypothesis the good map on $`U'`$ extends to $`U_0`$. If a good map on $`U_\nu`$ is given, the induction hypothesis with $`\sigma_\nu^+`$ in place of $`\mu`$ extends it to $`U_{\nu+1}`$, since $`|U_\nu|\lt\sigma_\nu^+`$ and $`|U_{\nu+1}|\lt\sigma`$. At limits take unions. The union over all $`\nu\lt\eta`$ is a good map on a subtree that contains every $`A_\nu`$, since $`A_\nu\subseteq A_{\nu+1}\subseteq U_{\nu+1}`$. So this subtree contains $`U`$, and we restrict the map to $`U`$. ∎

## 6. Proof of Theorem A

**(1) ⇒ (2)** is Theorem 3.1. **(2) ⇒ (3)** and **(4) ⇒ (5)** are trivial. **(2) ⇒ (4)** is Lemma 4.1 with $`\mu=\nu=\kappa`$.

**(3) ⇒ (1).** Suppose $`\kappa\ge\lambda=\kappa(\omega)`$. Given $`\kappa`$ trees, choose a root in each. By Lemma 2.3 one of them embeds in another.

**(5) ⇒ (1).** Suppose $`\kappa\ge\lambda=\kappa(\omega)`$. Every tree is $`\lambda`$-tame by Lemma 5.1 and has the $`\kappa`$-EPP by Theorem 5.2.

**(6) ⇒ (1).** Let $`\lambda=\kappa(\omega)`$ and let $`T`$ be a tree with $`|T|\ge\lambda`$. Choose a root. If every vertex had fewer than $`\lambda`$ children, every level would have size less than $`\lambda`$ by regularity, and so would $`T`$, since $`\lambda`$ is uncountable. So some vertex $`v`$ has distinct children $`c_i`$ $`(i\lt\lambda)`$. By Lemma 2.3 there are $`i_0\lt i_1\lt\cdots`$ with $`B(c_{i_n})\le B(c_{i_{n+1}})`$ for all $`n`$. Map each $`B(c_{i_n})`$ into $`B(c_{i_{n+1}})`$ by a rooted embedding and fix all other vertices. This is a subgraph embedding of $`T`$ into itself that misses $`c_{i_0}`$.

**(2) ⇒ (6).** This is Krill's proof of his Theorem 1.15, which uses only the antichain. We repeat it. Let $`\mathcal U'`$ be a subgraph-antichain of $`\kappa`$ trees of size $`\kappa`$. For $`U\in\mathcal U'`$ attach two new leaves to each vertex, and let $`\mathcal U`$ be the set of the resulting trees, taken disjoint. In such a tree the vertices of degree at least $`3`$ are the old vertices. So $`\mathcal U`$ is again a subgraph-antichain. No tree in $`\mathcal U`$ has two adjacent vertices of degree at most $`2`$, and each has $`\kappa`$ leaves. Let $`R`$ be the tree in which every vertex has degree $`\kappa`$. Fix a bijection $`t\mapsto U_t`$ from $`V(R)`$ to $`\mathcal U`$, and for each $`t`$ a bijection from the neighbours of $`t`$ in $`R`$ to the leaves of $`U_t`$. For each edge $`tt'`$ of $`R`$ join the leaf of $`U_t`$ assigned to $`t'`$ to the leaf of $`U_{t'}`$ assigned to $`t`$. The result is a tree $`U^*`$ of size $`\kappa`$. The ends of the new edges have degree $`2`$ in $`U^*`$.

Let $`h:U^*\to U^*`$ be a subgraph embedding and let $`U\in\mathcal U`$. If $`h(U)`$ contained a new edge, its two preimages would be adjacent vertices of $`U`$ of degree at most $`2`$ in $`U^*`$, hence of degree at most $`2`$ in $`U`$. This is impossible. So $`h(U)`$ lies in one member of $`\mathcal U`$, which must be $`U`$. Every vertex $`x`$ of $`U^*`$ lies on a path between two members of $`\mathcal U`$ that do not contain $`x`$ and lie in different components of $`U^*-x`$. The image of $`h`$ is connected and meets both, so it contains $`x`$. Thus $`h`$ is surjective. ∎

## 7. Proof of Theorem B

**Trees of size at least $`\mathfrak r`$.** Suppose $`\rho=\mathfrak r`$ exists, and let $`T`$ be a rayless tree with $`|T|\ge\rho`$. Choose a root. There is a vertex $`v`$ with $`|B(v)|\ge\rho`$ and $`|B(c)|\lt\rho`$ for all children $`c`$ of $`v`$. Otherwise we could build a ray. As $`\rho`$ is regular, $`v`$ has distinct children $`c_\alpha`$ $`(\alpha\lt\rho)`$. By the Erdős–Dushnik–Miller theorem $`\rho\to(\rho,\omega)^2`$ there is either a set $`A\subseteq\rho`$ of size $`\rho`$ with $`B(c_\alpha)\not\le B(c_\beta)`$ for all $`\alpha\lt\beta`$ in $`A`$, or an increasing sequence $`\alpha_0\lt\alpha_1\lt\cdots`$ with $`B(c_{\alpha_m})\le B(c_{\alpha_n})`$ for $`m\lt n`$. The first contradicts $`\mathrm{RV}(\rho)`$. In the second case $`T`$ is a proper subgraph of itself, as in the proof of (6) ⇒ (1).

**Rigid trees.** Call a rayless rooted tree $`S`$ *rigid* if every rooted embedding $`S\to S`$ is surjective. For rooted trees $`S_i`$ $`(i\in I)`$ let $`\bigvee_{i\in I}S_i`$ be the rooted tree in which the root has the roots of disjoint copies of the $`S_i`$ as children.

**Lemma 7.1.** Let $`S_i`$ $`(i\in I)`$ be rigid. Suppose there is no sequence of distinct indices $`i_0,i_1,\dots`$ with $`S_{i_n}\le S_{i_{n+1}}`$ for all $`n`$. Then $`\bigvee_{i\in I}S_i`$ is rigid. In particular this holds for finite $`I`$ and for antichains under $`\le`$.

*Proof.* A rooted embedding $`h`$ of $`\bigvee S_i`$ into itself gives an injection $`\sigma:I\to I`$ and rooted embeddings $`h_i:S_i\to S_{\sigma(i)}`$. If $`i,\sigma(i),\sigma^2(i),\dots`$ were distinct, they would contradict the hypothesis. Since $`\sigma`$ is injective, it is a permutation with finite cycles. Composing the $`h_i`$ around the cycle that ends in $`S_i`$ gives a rooted embedding $`S_i\to S_i`$, which is surjective. So its last factor is surjective. Every $`h_i`$ is the last factor of such a composition. Hence $`h`$ is surjective. ∎

For an infinite cardinal $`\kappa`$ let $`\mathrm P(\kappa)`$ be the statement that there are $`\kappa`$ rigid trees of size at most $`\kappa`$ that are pairwise incomparable under $`\le`$. For an uncountable cardinal $`\kappa`$ let $`\mathrm Q(\kappa)`$ be the statement that there are rigid trees $`H_\alpha`$ $`(\alpha\lt\kappa)`$ of size less than $`\kappa`$ such that no sequence of distinct indices satisfies $`H_{\alpha_n}\le H_{\alpha_{n+1}}`$ for all $`n`$.

*(a) $`\mathrm P(\aleph_0)`$ holds.* Let $`F_n`$ be a path of length $`n`$ starting at the root whose last vertex has two further children. Rooted embeddings preserve levels, so these trees are pairwise incomparable. Finite trees are rigid.

*(b) If $`\mathrm P(\kappa)`$ holds, there are $`2^\kappa`$ pairwise incomparable rigid trees of size exactly $`\kappa`$.* Let $`\{S_i:i\lt\kappa\}`$ witness $`\mathrm P(\kappa)`$. There are $`2^\kappa`$ subsets of $`\kappa`$ of size $`\kappa`$, none contained in another. For such a set $`X`$ take $`\bigvee_{i\in X}S_i`$. It is rigid by Lemma 7.1, and an embedding for $`X`$ into the one for $`X'`$ gives $`X\subseteq X'`$.

*(c) Let $`\kappa`$ be uncountable, let $`\mathrm P(\mu)`$ hold for all infinite $`\mu\lt\kappa`$, and suppose that $`\kappa`$ is not strongly inaccessible. Then there are $`\kappa`$ pairwise incomparable rigid trees of size less than $`\kappa`$.* So $`\mathrm P(\kappa)`$ and $`\mathrm Q(\kappa)`$ hold. If $`\kappa\le2^\mu`$ for some infinite $`\mu\lt\kappa`$, this follows from (b). Otherwise $`\kappa`$ is a strong limit, so it is singular. Let $`\eta=\mathrm{cf}(\kappa)`$ and let $`(\kappa_i)_{i\lt\eta}`$ be increasing and cofinal in $`\kappa`$ with $`\kappa_0\gt\eta`$. By (b) there are pairwise incomparable rigid trees $`S_{i,\beta}`$ $`(\beta\lt\kappa_i)`$ of size exactly $`\kappa_i`$. Let $`E_i`$ $`(i\lt\eta)`$ witness $`\mathrm P(\eta)`$. Let $`T_{i,\beta}`$ be the tree whose root has two children, with $`S_{i,\beta}`$ and $`E_i`$ above them. It is rigid by Lemma 7.1. Let $`T_{i,\beta}\le T_{i',\beta'}`$. As $`|S_{i,\beta}|\gt\eta\ge|E_{i'}|`$, we get $`S_{i,\beta}\le S_{i',\beta'}`$ and $`E_i\le E_{i'}`$. So $`i=i'`$ and then $`\beta=\beta'`$.

*(d) Let $`\kappa`$ be strongly inaccessible, let $`\mathrm P(\mu)`$ hold for all infinite $`\mu\lt\kappa`$, and suppose that $`\mathrm{RV}(\kappa)`$ fails. Then $`\mathrm P(\kappa)`$ and $`\mathrm Q(\kappa)`$ hold.* For a rooted tree $`X`$ let $`X^{(1)}`$ be the tree whose root has two children, one of which has only the root of $`X`$ as a child, with $`X`$ above it, while the other has only a leaf as a child. Let $`X^{(2)}`$ be the tree whose root has a single child, whose children are the root of $`X`$, with $`X`$ above it, and a leaf. If $`X`$ is rigid, so are $`X^{(1)}`$ and $`X^{(2)}`$ by Lemma 7.1. Counting children at levels $`0`$ and $`1`$ gives $`X^{(1)}\not\le Y^{(2)}`$ and $`X^{(2)}\not\le Y^{(1)}`$ for all $`X,Y`$. Also $`X^{(1)}\le Y^{(1)}`$ implies $`X\le Y`$, and $`X^{(2)}\le Y^{(2)}`$ implies $`X\le Y`$. If the root of $`X`$ is sent to the extra leaf, $`X`$ is a single vertex and $`X\le Y`$ holds anyway.

For each rayless rooted tree $`G`$ of size less than $`\kappa`$ we define a rigid tree $`\Phi(G)`$ of size less than $`\kappa`$ by recursion on the rank of $`G`$. We consider only trees $`G`$ whose vertex set is a subset of $`\kappa`$, so that the choices below are indexed by a set. Every rooted tree of size less than $`\kappa`$ is isomorphic to such a tree. If $`G`$ is a single vertex, so is $`\Phi(G)`$. Otherwise let $`C`$ be the set of children of the root of $`G`$. As $`|C|\lt\kappa`$, there are pairwise incomparable rigid trees $`L_c`$ $`(c\in C)`$ of size less than $`\kappa`$. Let

```math
K_c=\Phi(B(c))^{(1)}\vee L_c^{(2)},\qquad \Phi(G)=\bigvee_{c\in C}K_c .
```

If $`K_c\le K_{c'}`$, where the two sides may come from different trees $`G`$ and $`G'`$, then $`\Phi(B(c))\le\Phi(B(c'))`$ and $`L_c\le L_{c'}`$. So for a fixed $`G`$ the trees $`K_c`$ are pairwise incomparable. By Lemma 7.1, $`\Phi(G)`$ is rigid. Its size is less than $`\kappa`$ as $`\kappa`$ is regular. By induction on the rank of $`G`$, $`\Phi(G)\le\Phi(G')`$ implies $`G\le G'`$.

Let $`(G_\alpha)_{\alpha\lt\kappa}`$ witness the failure of $`\mathrm{RV}(\kappa)`$, and put $`H_\alpha=\Phi(G_\alpha)`$. Then $`H_\alpha\not\le H_\beta`$ for $`\alpha\lt\beta`$. Every infinite sequence of distinct ordinals has terms $`\alpha_m\lt\alpha_n`$ with $`m\lt n`$. By transitivity of $`\le`$ this proves $`\mathrm Q(\kappa)`$.

For $`X\subseteq\kappa`$ let $`T_X=\bigvee_{\alpha\in X}H_\alpha`$, which is rigid by Lemma 7.1. Suppose $`T_X\le T_{X'}`$. Then there is an injection $`\sigma:X\to X'`$ with $`H_\alpha\le H_{\sigma(\alpha)}`$, and so $`\sigma(\alpha)\le\alpha`$, for all $`\alpha\in X`$. On $`X\setminus X'`$ we have $`\sigma(\alpha)\lt\alpha`$. If $`X\setminus X'`$ were stationary, $`\sigma`$ would be constant on a stationary set by Fodor's lemma, against injectivity. By Solovay's theorem $`\kappa`$ is the union of $`\kappa`$ disjoint stationary sets $`X_i`$. The trees $`T_{X_i}`$ are pairwise incomparable, rigid and of size $`\kappa`$. This proves $`\mathrm P(\kappa)`$.

**Trees of size less than $`\mathfrak r`$.** By (a), (c), (d) and induction, $`\mathrm P(\kappa)`$ holds for all infinite $`\kappa\lt\mathfrak r`$ and $`\mathrm Q(\kappa)`$ for all uncountable $`\kappa\lt\mathfrak r`$. Let $`\kappa\lt\mathfrak r`$ be uncountable, let $`(H_\alpha)_{\alpha\lt\kappa}`$ witness $`\mathrm Q(\kappa)`$, and let $`T=\bigvee_{\alpha\lt\kappa}H_\alpha`$. This is a rayless tree of size $`\kappa`$, rigid by Lemma 7.1. Its root has degree $`\kappa`$, and every other vertex has degree less than $`\kappa`$ because $`|H_\alpha|\lt\kappa`$. So every subgraph embedding $`T\to T`$ fixes the root. Hence it is a rooted embedding and is surjective. Thus $`T`$ is not a proper subgraph of itself.

**$`\mathfrak r`$ is strongly inaccessible.** Otherwise (c) with $`\kappa=\mathfrak r`$ gives $`\mathfrak r`$ pairwise incomparable rayless trees of size less than $`\mathfrak r`$, against $`\mathrm{RV}(\mathfrak r)`$.

**$`\mathfrak r\lt\kappa(\omega)`$.** Let $`\lambda=\kappa(\omega)`$ and $`\mathfrak M=(H(\theta),\in,\lt^*)`$ with $`\theta`$ large. As in the proof of Lemma 2.3 there are indiscernibles $`i_0\lt i_1\lt\cdots`$ below $`\lambda`$, their Skolem hull $`N`$ and an elementary $`j:N\to N`$ with $`j(i_n)=i_{n+1}`$. Let $`\delta`$ be the least ordinal in $`N`$ moved by $`j`$. Then $`\delta\le i_0\lt\lambda`$. We show that $`\delta`$ is regular and uncountable and that $`\mathrm{RV}(\delta)`$ holds.

All finite ordinals and $`\omega`$ are definable, so $`\delta\gt\omega`$. If $`\delta`$ is not regular, there are $`\gamma\lt\delta`$ and a cofinal map $`g:\gamma\to\delta`$ in $`N`$. For $`\xi\in N\cap\gamma`$ we have $`j(g)(\xi)=j(g(\xi))=g(\xi)`$, so $`j(g)=g`$. But $`j(g)`$ is cofinal in $`j(\delta)\gt\delta`$, a contradiction.

Suppose $`\mathrm{RV}(\delta)`$ fails. Then there is a sequence $`G=(G_\alpha)_{\alpha\lt\delta}`$ in $`N`$ of rooted trees of size less than $`\delta`$ with $`G_\alpha\not\le G_\beta`$ for $`\alpha\lt\beta`$. We may assume that the vertex set of $`G_\alpha`$ is an ordinal less than $`\delta`$. Then the usual order of ordinals makes each $`G_\alpha`$ an ordered tree. For $`\alpha\in N\cap\delta`$, (2.1) gives $`j(G_\alpha)=G_\alpha`$, so $`j(G)_\alpha=j(G_\alpha)=G_\alpha`$. By elementarity of $`N`$ in $`\mathfrak M`$,

```math
j(G)\restriction\delta=G,\qquad\text{hence}\qquad j(j(G))\restriction j(\delta)=j(G).
```

Let $`d=j(G)_\delta`$. Then $`j(j(G))_\delta=d`$ and $`j(j(G))_{j(\delta)}=j(d)`$. By elementarity $`j(j(G))_\alpha\not\le j(j(G))_\beta`$ for all $`\alpha\lt\beta\lt j(j(\delta))`$. With $`\alpha=\delta`$ and $`\beta=j(\delta)`$ this says $`d\not\le j(d)`$. This contradicts Lemma 2.2. So $`\mathrm{RV}(\delta)`$ holds and $`\mathfrak r\le\delta\lt\lambda`$. ∎

**The model $`V_\lambda`$.** Let $`\lambda=\kappa(\omega)`$. It is strongly inaccessible, so $`V_\lambda`$ is a model of ZFC. The relation $`\kappa\to(\omega)^{\lt\omega}_2`$ and the statement $`\mathrm{RV}(\kappa)`$ have the same truth value in $`V_\lambda`$ and in $`V`$ for $`\kappa\lt\lambda`$. So $`V_\lambda`$ has no $`\omega`$-Erdős cardinal, but $`\mathfrak r`$ exists there. By Theorem A applied in $`V_\lambda`$, every uncountable cardinal of $`V_\lambda`$ is the size of a tree that is not a proper subgraph of itself. By Theorem B applied in $`V_\lambda`$, this fails for rayless trees of size $`\mathfrak r`$.

## 8. Proof of Theorem C

Let $`\mu\lt\kappa`$ be infinite cardinals with $`\mu\lt\kappa(\omega)`$. By Theorem 3.1 there is a subgraph-antichain of $`\mu`$ rayless trees $`T_\alpha`$ of size $`\mu`$. Let $`T`$ be the tree of Lemma 4.1 with $`\nu=\kappa`$. It is rayless, has size $`\kappa`$, and has neither the $`\mu`$-EPP nor the EPP.

Root $`T`$ at $`r`$ and let $`\lambda=\mu^+\le\kappa`$. We check that $`T`$ is $`\lambda`$-tame. Let $`\mu'\ge\lambda`$ be regular. Every vertex of $`T`$ has at most $`\mu`$ children that are not among the attached leaves. The attached leaves at a vertex are $`\kappa`$ children $`c`$ with isomorphic one-vertex trees $`B(c)`$. If $`\mu'\le\kappa`$, they are $`\mu'`$-rich. If $`\mu'\gt\kappa`$, there are $`\kappa\lt\mu'`$ of them. In both cases the vertex has fewer than $`\mu'`$ children that are $`\mu'`$-poor. By Theorem 5.2, $`T`$ has the $`\kappa`$-EPP. ∎

For $`\mu=\aleph_0`$ the finite trees in Figure 3 of Krill's paper can be used in place of Theorem 3.1.

## 9. Proof of Theorem D

We use the following fact. For every infinite cardinal $`\nu`$ there are a connected graph $`J`$ of size $`\nu`$ and a graph $`\Gamma`$ such that $`\Gamma`$ has no two disjoint copies of $`J`$ and $`\Gamma-X`$ contains a copy of $`J`$ whenever $`|X|\lt\nu`$. For $`\nu=\aleph_0`$ let $`J`$ and $`\Gamma`$ both be a one-way infinite path. For uncountable $`\nu`$ this is what Krill proves for his Theorem 1.11. He constructs a graph of size $`\nu`$ that is not a proper subgraph of itself by gluing 2-connected graphs along a tree, so it is connected. Then he attaches two leaves to each vertex to get $`J`$, and the proof of his Theorem 5.2 gives $`\Gamma`$.

**Part 1.** Take $`J`$ and $`\Gamma`$ for $`\nu=\mu`$. Let $`G`$ be the disjoint union of $`J`$ and $`\kappa`$ isolated vertices, and let $`\Gamma'`$ be the disjoint union of $`\Gamma`$ and $`\kappa`$ isolated vertices. Every copy of $`J`$ in $`\Gamma'`$ is in $`\Gamma`$. So $`\Gamma'`$ has no two disjoint copies of $`G`$, but $`\Gamma'-X`$ contains a copy of $`G`$ whenever $`|X|\lt\mu`$. Hence $`G`$ has neither the $`\mu`$-EPP nor the EPP.

Now let $`\Delta`$ be a graph such that $`\Delta-X`$ contains a copy of $`G`$ whenever $`|X|\lt\kappa`$. The union of $`\kappa`$ disjoint copies of $`G`$ has $`\kappa`$ components, each of size at most $`\mu`$. Choose disjoint copies of them in $`\Delta`$ by recursion of length $`\kappa`$. Before each step fewer than $`\kappa`$ vertices are used, so the next component can be found among the others. Hence $`G`$ has the $`\kappa`$-EPP.

**Part 2.** Take $`J`$ and $`\Gamma`$ for $`\nu=\kappa`$. Let $`G`$ be the disjoint union of $`\mu`$ copies of $`J`$. Since $`\mu\cdot\mu=\mu`$, every graph that contains a copy of $`G`$ contains $`\mu`$ disjoint copies of $`G`$. So $`G`$ has the EPP and the $`\rho`$-EPP for every infinite $`\rho\le\mu`$, always with $`X=\varnothing`$. Let $`\Gamma'`$ be the disjoint union of $`\mu`$ copies of $`\Gamma`$. If $`|X|\lt\kappa`$, then $`\Gamma'-X`$ still contains a copy of $`J`$ in each copy of $`\Gamma`$, and so it contains a copy of $`G`$. As $`J`$ is connected, every copy of $`J`$ in $`\Gamma'`$ is in one of the copies of $`\Gamma`$, and none of these contains two disjoint copies of $`J`$. So $`\Gamma'`$ has at most $`\mu\lt\kappa`$ disjoint copies of $`J`$, and it does not have $`\kappa`$ disjoint copies of $`G`$. Hence $`G`$ does not have the $`\kappa`$-EPP.

**Part 3.** Let $`G`$ be the disjoint union of the cycles $`C_m`$ $`(m\ge3)`$. Suppose $`\Delta-X`$ contains a copy of $`G`$ for every finite $`X`$. The components of $`\aleph_0`$ disjoint copies of $`G`$ are countably many finite cycles, and we can choose disjoint copies of them in $`\Delta`$ one after another. So $`G`$ has the $`\aleph_0`$-EPP.

Let $`m\ge3`$, and let $`\Gamma_m`$ be the disjoint union of the complete graph $`K_{2m-1}`$ and of $`\aleph_0`$ copies of $`C_n`$ for each $`n\ge3`$ with $`n\ne m`$. Every copy of $`C_m`$ in $`\Gamma_m`$ is in $`K_{2m-1}`$, which has fewer than $`2m`$ vertices. So $`\Gamma_m`$ has no two disjoint copies of $`G`$. If $`|X|\lt m`$, then at least $`m`$ vertices of $`K_{2m-1}`$ are not in $`X`$, and $`\Gamma_m-X`$ contains a copy of $`G`$. So a function $`f`$ as in the definition of the EPP would satisfy $`f(2)\ge m`$ for every $`m`$. ∎

## 10. Earlier work

- **Krill.** The problems are from [arXiv:2411.02561](https://arxiv.org/abs/2411.02561). Krill proves statements 2, 5 and 6 of Theorem A for all $`\kappa`$ under the assumption that there are no weakly inaccessible cardinals. The proof of (2) ⇒ (6) is his. Section 5 follows his proof of Theorem 1.9, and Lemma 4.1 develops his Theorem 5.2. Theorem D uses his graphs without the $`\kappa`$-EPP.
- **Shelah.** Theorem 5.7 of S. Shelah, [*Better quasi-orders for uncountable cardinals*](https://shelah.logic.at/files/95666/110.pdf), Israel J. Math. 42 (1982), 177–226, states that the well-ordering number of the class of rooted trees of height at most $`\omega`$ under injective level-preserving embeddings is the first uncountable beautiful cardinal, which is $`\kappa(\omega)`$. The implication (3) ⇒ (1) and Lemma 2.3 are therefore due to Shelah, and his incomparable rooted trees for $`\kappa\lt\kappa(\omega)`$ are the counterpart of Theorem 3.1. This note gives direct proofs, for arbitrary subgraph embeddings of unrooted trees and with rayless trees below the threshold. Krill's paper does not cite Shelah's theorem.
- **Standard facts.** The strong inaccessibility of $`\kappa(\omega)`$ and the passage from homogeneous sets to indiscernibles are due to Silver. See A. Kanamori, *The Higher Infinite*, §7 and §9.
