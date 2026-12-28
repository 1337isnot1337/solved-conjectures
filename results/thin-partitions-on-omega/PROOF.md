# Thin partitions of finitary coarse spaces on ω

This note answers Problem 6.7 of T. Banakh and I. Protasov, [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=16).

## 1. Statement

For a subgroup $`G`$ of the group $`S_\omega`$ of all permutations of $`\omega`$ let $`\mathcal E_G`$ be the finitary coarse structure on $`\omega`$ induced by $`G`$. A set $`E\subseteq\omega\times\omega`$ belongs to $`\mathcal E_G`$ if it contains the diagonal and if there are finite sets $`F\subseteq G`$ and $`B\subset\omega`$ with
```math
E\subseteq\{(x,y):y=x\ \text{or}\ y\in Fx\}\cup(B\times B).
```
Let $`E(x)=\{y:(x,y)\in E\}`$. For $`m\ge1`$ a set $`T\subseteq\omega`$ is *$`m`$-thin* if for every $`E\in\mathcal E_G`$ all but finitely many $`x\in T`$ satisfy $`|E(x)\cap T|\le m`$. A 1-thin set is called *thin*.

Problem 6.7 asks: *Is there a ZFC-example of a subgroup $`G\subseteq S_\omega`$ of cardinality $`|G|=\omega_1`$ such that the finitary coarse space $`(\omega,\mathcal E_G)`$ is 2-thin but cannot be covered by finitely many 1-thin subspaces?*

A poset is *σ-linked* if it is a countable union of sets whose elements are pairwise compatible. $`\mathrm{MA}_\kappa(\sigma\text{-linked})`$ says that for every σ-linked poset and every family of at most $`\kappa`$ dense subsets there is a filter that meets all of them.

**Theorem 1.** Let $`\kappa`$ be an infinite cardinal and assume $`\mathrm{MA}_\kappa(\sigma\text{-linked})`$. Let $`G\subseteq S_\omega`$ be a subgroup with $`|G|\le\kappa`$, and let $`T\subseteq\omega`$ be $`m`$-thin in $`(\omega,\mathcal E_G)`$. Then $`T`$ is a union of $`m`$ thin sets.

**Corollary 2.** The answer to Problem 6.7 is no. The existence of such a group $`G`$ is independent of ZFC.

*Proof.* Martin's axiom together with $`\mathfrak c\gt\omega_1`$ is consistent and implies $`\mathrm{MA}_{\omega_1}(\sigma\text{-linked})`$. Then by Theorem 1 every 2-thin space $`(\omega,\mathcal E_G)`$ with $`|G|=\omega_1`$ is a union of two thin sets. On the other hand, Theorem 6.3 of the source gives a group $`G`$ of cardinality $`\mathfrak r`$ with the required properties in ZFC. So there is one of cardinality $`\omega_1`$ if $`\mathfrak r=\omega_1`$, for example under the continuum hypothesis. ∎

## 2. Proof of Theorem 1

Let $`F\subseteq G`$ be finite. Let $`\Gamma_F`$ be the graph on $`T`$ in which two different points $`x,y`$ are joined if $`y=gx`$ or $`x=gy`$ for some $`g\in F`$. We call its components *$`F`$-classes*.

**(2.1)** All but finitely many $`F`$-classes have at most $`m`$ points, and all $`F`$-classes are finite. Indeed let $`F'`$ be the set of all products of at most $`m`$ elements of $`F\cup F^{-1}`$. If the $`F`$-class of $`x`$ has more than $`m`$ points, then it contains a connected set of $`m+1`$ points that contains $`x`$. All of these are in $`\{x\}\cup F'x`$. Since $`T`$ is $`m`$-thin, this happens only for finitely many $`x`$.

Let $`\mathbb P`$ be the set of all pairs $`p=(c,F)`$ such that $`F\subseteq G`$ is finite, $`c:M\to\{1,\dots,m\}`$ is a function on a finite set $`M=\mathrm{dom}(c)\subseteq T`$, $`M`$ is a union of $`F`$-classes, and all $`F`$-classes outside $`M`$ have at most $`m`$ points. Put $`(c',F')\le(c,F)`$ if $`c'\supseteq c`$, $`F'\supseteq F`$, and

* if $`x,y\in\mathrm{dom}(c')\setminus\mathrm{dom}(c)`$ are different points of one $`F`$-class, then $`c'(x)\ne c'(y)`$.

This relation is transitive. Let $`(c'',F'')\le(c',F')\le(c,F)`$, and let $`x\ne y`$ be points of $`\mathrm{dom}(c'')\setminus\mathrm{dom}(c)`$ in one $`F`$-class. This $`F`$-class is contained in one $`F'`$-class, and $`\mathrm{dom}(c')`$ is a union of $`F'`$-classes. So either both points are in $`\mathrm{dom}(c')`$ or none is. In the first case $`c''(x)\ne c''(y)`$ because $`(c',F')\le(c,F)`$, and in the second case because $`(c'',F'')\le(c',F')`$.

**(2.2)** *For $`x\in T`$ the set of all $`(c,F)`$ with $`x\in\mathrm{dom}(c)`$ is dense.* Let $`(c,F)\in\mathbb P`$ and $`x\notin\mathrm{dom}(c)`$. The $`F`$-class $`K`$ of $`x`$ is disjoint from $`\mathrm{dom}(c)`$ and has at most $`m`$ points. Extend $`c`$ by an injective function $`K\to\{1,\dots,m\}`$.

**(2.3)** *For $`g\in G`$ the set of all $`(c,F)`$ with $`g\in F`$ is dense.* Let $`(c,F)\in\mathbb P`$ and $`F'=F\cup\{g\}`$. By (2.1) there is a finite $`M'\supseteq\mathrm{dom}(c)`$ that is a union of $`F'`$-classes and contains all $`F'`$-classes with more than $`m`$ points. The set $`M'\setminus\mathrm{dom}(c)`$ is a union of $`F`$-classes with at most $`m`$ points. Extend $`c`$ to $`c':M'\to\{1,\dots,m\}`$ so that $`c'`$ is injective on each of them. Then $`(c',F')\le(c,F)`$.

**(2.4)** *Conditions $`(c,F_1)`$ and $`(c,F_2)`$ with the same first coordinate are compatible.* Let $`F'=F_1\cup F_2`$ and let $`M'\supseteq M=\mathrm{dom}(c)`$ be finite, a union of $`F'`$-classes, and contain all $`F'`$-classes with more than $`m`$ points. The set $`M'\setminus M`$ is a union of $`F_1`$-classes and also a union of $`F_2`$-classes, and all these classes have at most $`m`$ points. Consider the bipartite multigraph whose vertices are the $`F_1`$-classes and the $`F_2`$-classes in $`M'\setminus M`$, and in which each point $`x\in M'\setminus M`$ is an edge between its $`F_1`$-class and its $`F_2`$-class. All degrees are at most $`m`$. By Kőnig's theorem the edges have a proper colouring with $`m`$ colours. This is a function $`d:M'\setminus M\to\{1,\dots,m\}`$ that is injective on each $`F_1`$-class and on each $`F_2`$-class. So $`(c\cup d,F')\in\mathbb P`$ is below both conditions.

There are only countably many functions $`c`$. So $`\mathbb P`$ is σ-linked by (2.4). By $`\mathrm{MA}_\kappa(\sigma\text{-linked})`$ there is a filter $`H\subseteq\mathbb P`$ that meets the dense sets in (2.2) and (2.3) for all $`x\in T`$ and $`g\in G`$. The union of the functions $`c`$ with $`(c,F)\in H`$ is a function $`f:T\to\{1,\dots,m\}`$.

Let $`T_i=f^{-1}(i)`$. We show that $`T_i`$ is thin. Let $`E\in\mathcal E_G`$, and let $`F`$ and $`B`$ be finite sets as in the definition of $`\mathcal E_G`$. Since $`H`$ is a filter and meets the sets in (2.3), there is $`(c,F_0)\in H`$ with $`F\subseteq F_0`$. Let $`x\in T_i\setminus(\mathrm{dom}(c)\cup B)`$ and $`y\in E(x)\cap T_i`$, and suppose that $`y\ne x`$. Then $`y\in Fx`$, so $`x`$ and $`y`$ are in one $`F_0`$-class, and $`y\notin\mathrm{dom}(c)`$ because $`\mathrm{dom}(c)`$ is a union of $`F_0`$-classes. There is $`(c',F')\in H`$ below $`(c,F_0)`$ with $`x,y\in\mathrm{dom}(c')`$. So $`f(x)=c'(x)\ne c'(y)=f(y)`$, a contradiction. Hence $`E(x)\cap T_i=\{x\}`$ for all but finitely many $`x\in T_i`$. ∎

**Remark.** The proof shows more. If $`\kappa`$ is the least cardinality of a group $`G\subseteq S_\omega`$ for which $`(\omega,\mathcal E_G)`$ is 2-thin and not a union of finitely many thin sets, then $`\kappa\le\mathfrak r`$ and $`\mathrm{MA}_\kappa(\sigma\text{-linked})`$ fails.
