# Fibres and disjoint maximal antichains in distributive lattices: proof

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

All ordered sets are finite. A *fibre* of an ordered set is a subset that meets every maximal antichain. For a distributive lattice $`D`$ let $`f(D)`$ be the smallest size of a fibre of $`D`$. D. Duffus and B. Sands [DS] conjectured in 2001:

**Conjecture 1.** *There is a constant $`\rho>0`$ such that $`f(D)\ge|D|^\rho`$ for all distributive lattices $`D`$.*

**Conjecture 4.** *There is a constant $`c>0`$ such that every distributive lattice $`D`$ contains $`|D|^c`$ pairwise disjoint maximal antichains.*

Conjecture 4 implies Conjecture 1, because a fibre meets each of the disjoint antichains. We prove both.

**Theorem.** There is a constant $`c_0>0`$ such that every finite distributive lattice $`D`$ satisfies the following.

1. Every fibre of $`D`$ has at least $`c_0|D|^{0.12}`$ elements.
2. $`D`$ contains at least $`c_0|D|^{0.02}`$ pairwise disjoint maximal antichains.

The conjectures follow. If $`|D|\ge2`$, then the sets that consist only of the least or only of the largest element are two disjoint maximal antichains. So a small enough exponent removes the constant $`c_0`$.

**Idea.** Let $`D`$ be the lattice of ideals of a poset $`P`$. The elements of $`D`$ correspond to the antichains of $`P`$. We turn almost every antichain $`S`$ of $`P`$ into a maximal antichain $`A_S`$ of $`D`$ such that each element of $`D`$ lies in only a small fraction of the sets $`A_S`$. A fibre meets all of them, so it must be large.

## 1. Maximal antichains from antichains of the poset

By Birkhoff’s theorem we may assume that $`D`$ is the set of all ideals (down-closed subsets) of a finite poset $`P`$, ordered by inclusion. For $`x\in D`$ let $`\max x`$ be the set of maximal elements of $`x`$, and let $`\min(P\setminus x)`$ be the set of minimal elements of its complement. Both are antichains, and each of them determines $`x`$. If $`p\in\max x`$ then $`x\setminus\{p\}\in D`$, and if $`p\in\min(P\setminus x)`$ then $`x\cup\{p\}\in D`$.

**Lemma 1.** *Let $`S`$ be a nonempty antichain of $`P`$. Let $`\mathcal U`$ be a family of subsets of $`S`$ that contains with each set all larger subsets of $`S`$. Suppose that $`S\in\mathcal U`$ and $`\emptyset\notin\mathcal U`$. Then $`D`$ has a maximal antichain $`A`$ with at most $`2^{|S|}`$ elements such that every $`x\in A`$ has one of these two properties:*

1. $`x\cap S\in\mathcal U`$, and $`\max x=x\cap S`$;
2. $`x\cap S\notin\mathcal U`$, and $`\min(P\setminus x)=S\setminus x`$.

*Moreover, no proper subset of $`x\cap S`$ is in $`\mathcal U`$ in the first case, and every subset of $`S`$ that properly contains $`x\cap S`$ is in $`\mathcal U`$ in the second case.*

*Proof.* Let $`U=\{x\in D:x\cap S\in\mathcal U\}`$. This is an up-set of $`D`$. It contains the largest element $`P`$ and does not contain the least element $`\emptyset`$.

Let $`x`$ be a minimal element of $`U`$. For every $`p\in\max x`$ the ideal $`x\setminus\{p\}`$ is not in $`U`$, so $`(x\setminus\{p\})\cap S\ne x\cap S`$ and $`p\in S`$. Hence $`\max x\subseteq x\cap S`$. Conversely, every $`s\in x\cap S`$ lies below some $`p\in\max x\subseteq S`$, and $`s=p`$ because $`S`$ is an antichain. So $`\max x=x\cap S`$. For $`p\in x\cap S=\max x`$ we have seen that $`(x\cap S)\setminus\{p\}\notin\mathcal U`$. This gives the first property and the addition to it. In the same way, every maximal element of $`D\setminus U`$ has the second property and the addition to it.

Let $`A`$ consist of all minimal elements of $`U`$ and of those maximal elements of $`D\setminus U`$ that do not lie below any minimal element of $`U`$. An element of $`D\setminus U`$ never lies above an element of $`U`$. So $`A`$ is an antichain. It is maximal: every element of $`U`$ lies above a minimal element of $`U`$. Every element of $`D\setminus U`$ lies below a maximal element $`y`$ of $`D\setminus U`$. If $`y\notin A`$, then $`y`$ lies below a minimal element of $`U`$, which is in $`A`$.

Finally, $`x\in A`$ is determined by the set $`x\cap S`$. If this set is in $`\mathcal U`$ it is $`\max x`$, and otherwise its complement in $`S`$ is $`\min(P\setminus x)`$. So $`|A|\le2^{|S|}`$. $`\square`$

**Lemma 2.** *Let $`(A_i)_{i\in I}`$ be a finite nonempty family of maximal antichains of $`D`$, and suppose that every element of $`D`$ lies in $`A_i`$ for at most $`\Delta`$ indices $`i`$.*

1. *Every fibre of $`D`$ has at least $`|I|/\Delta`$ elements.*
2. *If $`|A_i|\le m`$ for all $`i`$, then at least $`|I|/(m\Delta)`$ of the sets $`A_i`$ are pairwise disjoint.*

*Proof.* A fibre $`F`$ meets every $`A_i`$, so $`|I|\le\sum_{x\in F}|\{i:x\in A_i\}|\le|F|\Delta`$. For the second part choose sets $`A_i`$ one after the other, each disjoint from the chosen ones, as long as possible. A chosen set meets at most $`m\Delta`$ sets of the family, including itself. At the end every set of the family meets a chosen one. $`\square`$

From now on let $`N=|D|`$, and let $`d`$ be the width of $`P`$, that is, the largest size of an antichain of $`P`$. The map $`x\mapsto\max x`$ is a bijection from $`D`$ to the set of all antichains of $`P`$. So $`P`$ has exactly $`N`$ antichains, and $`N\ge2^d`$. If $`N=1`$ the Theorem is trivial. Let $`N\ge2`$, so $`d\ge1`$.

## 2. Many ideals compared with the width

**Proposition 1.** *Every fibre of $`D`$ has at least $`\sqrt N/(4\sqrt2\cdot2^d)`$ elements, and $`D`$ has at least $`\sqrt N/(4\sqrt2\cdot4^d)`$ pairwise disjoint maximal antichains.*

*Proof.* If $`N\lt2\cdot4^d`$, then both numbers are smaller than 1 and there is nothing to show. Let $`N\ge2\cdot4^d`$ and

```math
\theta=\Big(\frac N{2\cdot4^d}\Big)^{1/2}\ge1.
```

For an antichain $`T`$ of $`P`$ let $`n(T)`$ be the number of antichains $`S`$ of $`P`$ with $`T\subseteq S`$. Call $`T`$ *popular* if $`n(T)\ge N/\theta`$. Subsets of popular antichains are popular, and $`\emptyset`$ is popular. Every antichain has at most $`2^d`$ subsets. Hence

```math
\sum_Tn(T)=\sum_S2^{|S|}\le2^dN,
```

and there are at most $`2^d\theta`$ popular antichains. Call an antichain $`S`$ *bad* if it is the union of two popular antichains, and *good* otherwise. There are at most $`(2^d\theta)^2=4^d\theta^2=N/2`$ bad antichains. So there are at least $`N/2`$ good ones.

Let $`S`$ be good. Then $`S`$ is not popular, because $`S=S\cup\emptyset`$. We apply Lemma 1 to $`S`$ and the family $`\mathcal U`$ of all subsets of $`S`$ that are not popular. Let $`A_S`$ be the resulting maximal antichain. It has at most $`2^d`$ elements.

Fix $`x\in D`$. If $`x\in A_S`$ has the first property in Lemma 1, then $`\max x`$ is not popular and is contained in $`S`$. This happens for fewer than $`N/\theta`$ antichains $`S`$. If $`x\in A_S`$ has the second property, then $`x\cap S`$ is popular. Since $`S`$ is good and $`S=(x\cap S)\cup(S\setminus x)`$, the set $`S\setminus x=\min(P\setminus x)`$ is not popular. It is contained in $`S`$, so this also happens for fewer than $`N/\theta`$ antichains $`S`$.

So Lemma 2 applies to the family of all $`A_S`$ with $`S`$ good, with $`|I|\ge N/2`$, $`\Delta=2N/\theta`$ and $`m=2^d`$. It gives the lower bounds $`\theta/4`$ and $`\theta/(4\cdot2^d)`$. Here $`\theta=\sqrt N/(\sqrt2\cdot2^d)`$. $`\square`$

## 3. Few ideals compared with the width

**Proposition 2.** *Every fibre of $`D`$ has at least $`(5/4)^d/(d+1)`$ elements, and $`D`$ has at least $`(17/16)^d/(d+1)`$ pairwise disjoint maximal antichains.*

For Boolean lattices the first part is a theorem of Duffus, Sands and Winkler [DSW], and the construction below is theirs in this case.

*Proof.* Let $`Q`$ be an antichain of $`P`$ with $`d`$ elements, and let $`l\ge1`$ be an integer with $`2l-1\le d`$. For every $`S\subseteq Q`$ with $`2l-1`$ elements we apply Lemma 1 to the family of all subsets of $`S`$ with at least $`l`$ elements. Let $`A_S`$ be the resulting maximal antichain. It has at most $`2^{2l-1}`$ elements.

Fix $`x\in D`$. If $`x\in A_S`$ has the first property, then $`\max x`$ is a subset of $`S`$ with exactly $`l`$ elements. If it has the second property, then $`x\cap S`$ has exactly $`l-1`$ elements, and $`\min(P\setminus x)=S\setminus x`$ is a subset of $`S`$ with exactly $`l`$ elements. A given subset of $`Q`$ with $`l`$ elements lies in $`\binom{d-l}{l-1}`$ sets $`S`$. So we can apply Lemma 2 with

```math
|I|=\binom d{2l-1},\qquad\Delta=2\binom{d-l}{l-1},\qquad m=2^{2l-1}.
```

We have

```math
\binom d{2l-1}\binom{2l-1}l=\binom dl\binom{d-l}{l-1},\qquad2\binom{2l-1}l=\binom{2l}l\le4^l,
```

and therefore

```math
\frac{|I|}\Delta=\binom dl\Big/\binom{2l}l\ge4^{-l}\binom dl,\qquad\frac{|I|}{m\Delta}\ge2\cdot16^{-l}\binom dl.
```

It remains to choose $`l`$. For $`q\in\{4,16\}`$ let $`t_l=q^{-l}\binom dl`$. Then $`\sum_{l=0}^dt_l=(1+1/q)^d`$, so some $`l`$ satisfies $`t_l\ge(1+1/q)^d/(d+1)`$. Take the $`l`$ for which $`t_l`$ is largest, and the smallest such $`l`$ if there are several. If $`l=0`$, then $`(1+1/q)^d/(d+1)\le1`$, and the claimed lower bound is trivial. If $`l\ge1`$, then $`t_l\gt t_{l-1}`$, that is, $`(d-l+1)/(ql)\gt1`$. So $`4l\lt d-l+1`$ and $`2l-1\le d`$. $`\square`$

## 4. End of the proof

Let $`F`$ be a fibre of $`D`$. By the two propositions,

```math
\log_2|F|\ge\tfrac12\log_2N-d-\tfrac52,\qquad\log_2|F|\ge\beta d-\log_2(d+1),\qquad\beta=\log_2\tfrac54=0.3219\ldots
```

We multiply the first inequality by $`\beta`$ and add the second one. The terms with $`d`$ cancel, except for the logarithm. Since $`d\le\log_2N`$, we get

```math
(1+\beta)\log_2|F|\ge\tfrac\beta2\log_2N-\log_2(1+\log_2N)-1.
```

As $`\beta/(2+2\beta)=0.1217\ldots\gt0.12`$, this proves the first part of the Theorem.

Let $`k`$ be the largest number of pairwise disjoint maximal antichains of $`D`$. In the same way

```math
\log_2k\ge\tfrac12\log_2N-2d-\tfrac52,\qquad\log_2k\ge\gamma d-\log_2(d+1),\qquad\gamma=\log_2\tfrac{17}{16}=0.0874\ldots
```

We multiply the first inequality by $`\gamma/2`$ and add the second one. This gives

```math
(1+\tfrac\gamma2)\log_2k\ge\tfrac\gamma4\log_2N-\log_2(1+\log_2N)-1.
```

As $`\gamma/(4+2\gamma)=0.0209\ldots\gt0.02`$, this proves the second part. $`\blacksquare`$

## 5. Remarks

**Exponents.** We did not try to find the best exponents. If the first bound in Proposition 2 is replaced by a bound $`f(2^d)\ge c\,2^{\beta d}`$ for Boolean lattices with a larger $`\beta`$, then the exponent in the Theorem becomes $`\beta/(2+2\beta)`$. (By [DS, Theorem 2] we have $`f(D)\ge f(2^d)`$.) Łuczak’s bound in [DS] has $`\beta=1/3`$ and gives $`f(D)\ge c\,|D|^{1/8}`$. The bound $`\beta=0.37586`$ of Andoni, Dallant, Kozma and Yu [ADKY] gives $`f(D)\ge c\,|D|^{0.136}`$.

**Lattices of small dimension.** The width $`d`$ of $`P`$ is the dimension of $`D`$. If $`|D|=2^{\kappa d}`$, then Proposition 1 gives $`f(D)\ge c\,|D|^{1/2-1/\kappa}`$. So for a sequence of lattices with $`\log|D|/d\to\infty`$ the exponent tends to at least $`1/2`$. This is best possible, because the product of two chains with $`a`$ elements has a fibre with $`2a-1`$ elements [DS, p. 349].

**What stays open.** Lonc and Rival conjectured that the smallest fibres of a Boolean lattice are the sets of all elements comparable to an element of middle rank, and Duffus and Sands conjectured that Boolean lattices have the smallest fibres among all distributive lattices with $`2^k`$ elements [DS, Conjecture 3]. We do not know whether $`f(D)\ge c\,|D|^{1/2}`$ holds for all distributive lattices.

## References

- [ADKY] A. Andoni, J. Dallant, L. Kozma and H. Yu, *Optimal chain density, entropy, and space-time tradeoffs for the TSP*, [arXiv:2607.11311](https://arxiv.org/abs/2607.11311), 2026.
- [DS] D. Duffus and B. Sands, *Minimum sized fibres in distributive lattices*, [J. Austral. Math. Soc. 70 (2001), 337–350](https://doi.org/10.1017/S144678870000238X).
- [DSW] D. Duffus, B. Sands and P. Winkler, *Maximal chains and antichains in Boolean lattices*, [SIAM J. Discrete Math. 3 (1990), 197–205](https://doi.org/10.1137/0403017).
