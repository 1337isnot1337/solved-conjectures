# An elementary group that is a chief factor of itself

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. Result

We use the terms of Reid and Wesolek, [*Dense normal subgroups and chief factors in locally compact groups*](https://arxiv.org/abs/1601.07317), cited as [RW]. A group is l.c.s.c. if it is locally compact and second countable, and t.d.l.c.s.c. if it is also totally disconnected. $`\mathcal E`$ is the class of elementary groups and $`\xi`$ is the decomposition rank. A *chief factor* of a topological group $`G`$ is a quotient $`K/L`$, where $`L<K`$ are closed normal subgroups of $`G`$ and no closed normal subgroup of $`G`$ lies strictly between them.

[Question 8.25 of [RW]](https://arxiv.org/pdf/1601.07317#page=48) starts from a topologically characteristically simple l.c.s.c. group $`G_0`$. If $`G_0`$ is abelian, elementary of rank at most $`\omega+1`$, or of semisimple type, the process stops. Otherwise it passes to a non-abelian robust chief factor $`G_1`$ of $`G_0`$ and continues with $`G_1`$. The question is whether this always stops after finitely many steps, and whether it does when $`G_0`$ is elementary.

**Theorem.** There is a topologically characteristically simple group $`P\in\mathcal E`$ with $`\xi(P)>\omega+1`$ that is not of semisimple type and has a robust non-abelian chief factor isomorphic to $`P`$.

So $`G_n=P`$ for all $`n`$ is an infinite sequence as in the question. The answer to both parts is no.

**What is taken from the companion proof.** Section 3 of [*Topologically simple elementary groups of large rank*](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/simple-elementary-groups-rank/PROOF.md), cited as [S], constructs a group $`N`$ from the following data: a totally ordered set $`\Lambda`$, a group $`A\in\mathcal E`$ acting faithfully on a countable set $`X`$ with open point stabilisers, a point $`o\in X`$, and a compact open subgroup $`U\le A`$ that fixes $`o`$. We write $`N_\Lambda(A,U)`$ for it. It is a group of permutations of the set $`X^{(\Lambda)}`$ of functions $`\Lambda\to X`$ that take the value $`o`$ at all but finitely many places. We recall what is needed.

* An index of level $`\lambda`$ is a pair $`i=(\lambda,s)`$ with $`s\in X^{(\{\kappa>\lambda\})}`$. An element $`g`$ is given by labels $`g(i)\in A`$, almost all in $`U`$, through $`(gz)_\lambda=g(\lambda,z|\lambda)z_\lambda`$, where $`z|\lambda`$ is the restriction of $`z`$ to $`\{\kappa>\lambda\}`$. It acts on indices and preserves levels. The labels satisfy $`(gh)(i)=g(hi)h(i)`$ and, for $`i=g^{-1}j`$, $`(gwg^{-1})(j)=g(wi)w(i)g(i)^{-1}`$.
* The elements with all labels in $`U`$ form a compact open subgroup with the product topology. This determines the group topology.
* $`a^{[i]}`$ is the element with label $`a`$ at $`i`$ and 1 elsewhere. The map $`a\mapsto a^{[i]}`$ is a topological isomorphism from $`A`$ onto a closed subgroup $`A^{[i]}`$.
* By Lemma 3 of [S], $`N_\Lambda(A,U)\in\mathcal E`$.
* By Lemma 4 of [S], the subgroups $`A^{[i]}`$ generate a dense subgroup. If $`A`$ is transitive on $`X`$, then $`N_\Lambda(A,U)`$ is transitive on $`X^{(\Lambda)}`$ and on the indices of each level.

The proofs of these statements in [S] use only that $`\Lambda`$ is a countable totally ordered set, and the statements without a transitivity assumption do not use that $`A`$ is transitive or topologically perfect.

A nontrivial group in $`\mathcal E`$ is *admissible* if it is topologically perfect and acts faithfully and transitively on a countable set with open point stabilisers.

From now on $`\Lambda=\mathbb Z[1/2]\cap(0,1)`$, and $`Q`$ is the commutator subgroup of Thompson's group $`F`$, a countable perfect group that acts on $`\Lambda`$ transitively and preserves the order. [S, Proposition 5(2)] says that if $`A`$ is admissible, acting on $`X`$, then every nontrivial closed normal subgroup of $`N_\Lambda(A,U)\rtimes Q`$ contains $`N_\Lambda(A,U)`$. Its proof also shows:

* **(S5)** If $`A`$ is admissible, then every nontrivial closed normal subgroup of $`N_\Lambda(A,U)`$ contains $`A^{[i]}`$ for some index $`i`$.

Indeed, the second step of that proof uses only conjugation by elements of $`N_\Lambda(A,U)`$.

## 2. A self-similar group

By the [Main Theorem of e Silva](https://arxiv.org/abs/2310.13239) there is a group in $`\mathcal E`$ of rank $`\omega+2`$. (Reid and Wesolek state this earlier in [RW, Proposition 9.7].) By [S, Lemma 1] it is a quotient of a closed subgroup of an admissible group $`B`$, and so $`\xi(B)\ge\omega+2`$. Let $`B`$ act on the countable set $`Y`$ as in the definition of admissible. Fix $`o\in Y`$ and a compact open subgroup $`V\le B`$ that fixes $`o`$.

Fix $`\lambda_*\in\Lambda`$. Let $`\mathbb L`$ be the set of sequences $`l=(l_1,l_2,\dots)`$ in $`\Lambda`$ with $`l_k=\lambda_*`$ for all but finitely many $`k`$, ordered lexicographically. It is a countable totally ordered set. For $`\lambda\in\Lambda`$ and $`l\in\mathbb L`$ let $`\lambda l=(\lambda,l_1,l_2,\dots)`$. Then $`\mathbb L`$ is the disjoint union of the sets $`\lambda\mathbb L`$. If $`\lambda<\kappa`$, all elements of $`\lambda\mathbb L`$ are below all elements of $`\kappa\mathbb L`$, and $`l\mapsto\lambda l`$ preserves the order.

Let $`\Omega=Y^{(\mathbb L)}`$, let $`0\in\Omega`$ be the constant function $`o`$, let $`H_0=N_{\mathbb L}(B,V)`$, and let $`W`$ be its compact open subgroup of elements with all labels in $`V`$. Then $`W`$ fixes 0. For $`z\in\Omega`$ and $`\lambda\in\Lambda`$ define $`z_\lambda\in\Omega`$ by $`(z_\lambda)_l=z_{\lambda l}`$. This identifies

```math
\Omega=\Omega^{(\Lambda)}, \tag{1}
```

where the base point of $`\Omega`$ is 0.

Let $`\mathcal A`$ be the class of all groups $`A\in\mathcal E`$ of permutations of $`\Omega`$ that contain $`W`$ as an open subgroup with its given topology. For $`A\in\mathcal A`$ the point stabilisers are open, since their intersections with $`W`$ are open in $`W`$, and $`W`$ fixes 0. So $`N(A):=N_\Lambda(A,W)`$ is defined, and by (1) it is a group of permutations of $`\Omega`$.

**Lemma 1.** For $`A\in\mathcal A`$ the compact open subgroup of $`N(A)`$ consisting of the elements with all labels in $`W`$ is $`W`$, with the same topology. Moreover $`N(H_0)=H_0`$.

*Proof.* For $`\lambda\in\Lambda`$ and $`l\in\mathbb L`$, the elements of $`\mathbb L`$ above $`\lambda l`$ are those in $`\kappa\mathbb L`$ with $`\kappa>\lambda`$ and the $`\lambda l'`$ with $`l'>l`$. So under (1) the index $`(\lambda l,z|\lambda l)`$ for $`\mathbb L`$ corresponds to the pair consisting of the index $`(\lambda,z|\lambda)`$ for $`\Lambda`$ and the index $`(l,z_\lambda|l)`$ for $`\mathbb L`$. This is a bijection between the indices for $`\mathbb L`$ and the pairs $`(i,j)`$, where $`i`$ is an index for $`\Lambda`$ with values in $`\Omega`$ and $`j`$ is an index for $`\mathbb L`$. Suppose that a permutation $`g`$ of $`\Omega`$ is given by labels $`g(i)\in H_0`$ for the indices $`i`$ for $`\Lambda`$. Then

```math
(gz)_{\lambda l}=\bigl(g(\lambda,z|\lambda)z_\lambda\bigr)_l=g(\lambda,z|\lambda)(l,z_\lambda|l)\;z_{\lambda l}.
```

So $`g`$ has the label $`g(i)(j)\in B`$ at the index $`(i,j)`$. All $`g(i)`$ lie in $`W`$ if and only if all these labels lie in $`V`$. Almost all $`g(i)`$ lie in $`W`$, and the finitely many others lie in $`H_0`$, if and only if almost all labels $`g(i)(j)`$ lie in $`V`$. This proves both claims, and the two product topologies on $`W`$ agree. $`\square`$

For $`A\in\mathcal A`$ let $`\Theta(A)=N(A)\rtimes Q`$, where $`Q`$ permutes the coordinates in $`\Omega^{(\Lambda)}`$ as in [S]. By Lemma 1 and [S, Lemma 3], $`\Theta(A)\in\mathcal A`$. If $`A\le A'`$ are in $`\mathcal A`$, then $`\Theta(A)\le\Theta(A')`$. Let $`H_{n+1}=\Theta(H_n)`$ for $`n\ge0`$. By Lemma 1 $`H_0=N(H_0)\le H_1`$, and by induction $`H_n\le H_{n+1}`$ for all $`n`$. Each $`H_n`$ contains the open subgroup $`W`$, so $`H_n`$ is open in $`H_{n+1}`$. Let

```math
H=\bigcup_{n\ge0}H_n,\qquad G=N(H).
```

**Lemma 2.** $`H\in\mathcal A`$, $`H=G\rtimes Q`$, and $`H`$ is admissible with its action on $`\Omega`$. Every nontrivial closed normal subgroup of $`H`$ contains $`G`$.

*Proof.* $`H\in\mathcal E`$ as a countable increasing union of open subgroups in $`\mathcal E`$, so $`H\in\mathcal A`$. An element of $`N(H)`$ has only finitely many labels outside $`W`$, so $`N(H)=\bigcup_nN(H_n)`$. Hence $`\Theta(H)=\bigcup_n\Theta(H_n)=H`$, that is, $`H=G\rtimes Q`$.

$`H`$ is transitive on $`\Omega`$, because $`H_0`$ is by [S, Lemma 4]. Let $`R`$ be the closure of $`[H,H]`$. We show by induction that $`H_n\le R`$. The subgroups $`B^{[j]}\le H_0`$ for indices $`j`$ for $`\mathbb L`$ are topologically perfect, so they lie in $`R`$, and they generate a dense subgroup of $`H_0`$. So $`H_0\le R`$. Let $`H_n\le R`$. For an index $`i`$ for $`\Lambda`$ the map $`h\mapsto h^{[i]}`$ is a topological isomorphism from $`H`$ onto a closed subgroup of $`G\le H`$. So $`R^{[i]}`$ is the closure of $`[H^{[i]},H^{[i]}]`$ and lies in $`R`$. Hence $`H_n^{[i]}\le R`$ for all $`i`$, and these groups generate a dense subgroup of $`N(H_n)`$. Also $`Q\le R`$, as $`Q`$ is perfect. So $`H_{n+1}\le R`$. This shows $`R=H`$, and $`H`$ is admissible.

The last claim is [S, Proposition 5(2)] for $`A=H`$, because $`N_\Lambda(H,W)\rtimes Q=H`$. $`\square`$

**Lemma 3.**

1. The centre of $`G`$ is trivial.
2. $`\xi(G)\ge\omega+2`$.

*Proof.* (1) The centre of $`G`$ is a closed normal subgroup of $`H`$. If it were nontrivial, it would contain $`G`$ by Lemma 2, and $`G`$ would be abelian. But $`G`$ has subgroups $`H^{[i]}\cong H`$, and $`H`$ is topologically perfect and nontrivial.

(2) $`G`$ has a closed subgroup $`H^{[i]}\cong H`$. The group $`H`$ has the open, hence closed, subgroup $`H_0`$, which has a closed subgroup isomorphic to $`B`$. The rank is monotone for closed subgroups [RW, Proposition 3.5]. $`\square`$

## 3. The chief factor

Fix $`\lambda\in\Lambda`$. Let $`J`$ be the set of indices of level $`\lambda`$ for $`\Lambda`$ with values in $`\Omega`$. It is countably infinite. Note that $`W\le G`$, by Lemma 1. Let $`L`$ be the set of all $`g\in G`$ with label 1 at all levels $`\ge\lambda`$. Let $`K`$ be the set of all $`g\in G`$ with label 1 at all levels $`>\lambda`$ and labels in $`G`$ (rather than only in $`H`$) at level $`\lambda`$.

Elements with label 1 at all levels above $`\lambda`$ act trivially on $`J`$. Let $`w`$ be such an element, $`g\in G`$, $`j\in J`$ and $`i=g^{-1}j`$. Then

```math
(gwg^{-1})(j)=g(i)\,w(i)\,g(i)^{-1}. \tag{2}
```

The group $`L`$ is the kernel of the action of $`G`$ on the functions of finite support on $`\{\kappa\ge\lambda\}`$. By (2), and since $`G`$ is normal in $`H`$, both $`L`$ and $`K`$ are closed normal subgroups of $`G`$. The map $`w\mapsto(w(j))_{j\in J}`$ is a continuous homomorphism from $`K`$ onto the local direct product

```math
P=\{p:J\to G\mid p(j)\in W\text{ for all but finitely many }j\}
```

with kernel $`L`$. It is open, because it maps $`K\cap W`$ onto $`W^J`$. So $`K/L\cong P`$. For $`j\in J`$ let $`G^{(j)}\cong G`$ be the $`j`$-th coordinate subgroup of $`P`$.

**Lemma 4.** $`K/L`$ is a chief factor of $`G`$.

*Proof.* Let $`R`$ be a closed normal subgroup of $`G`$ with $`L<R\le K`$, and let $`\bar R\le P`$ be its image. Choose $`r\in\bar R`$ and $`j\in J`$ with $`r(j)\ne1`$. The centre of $`G`$ is trivial, so there is $`h\in G`$ with $`[h,r(j)]\ne1`$. The element $`h^{[j]}`$ lies in $`G`$, and by (2) it acts on $`P`$ as conjugation by $`h`$ in the $`j`$-th coordinate. So $`\bar R`$ contains the element of $`G^{(j)}`$ with entry $`[h,r(j)]`$. By (2), conjugation by $`h^{[j]}`$ with $`h\in H`$ shows that $`\bar R\cap G^{(j)}`$ corresponds to a closed normal subgroup of $`H`$ in $`G`$. It is nontrivial, so it is $`G`$ by Lemma 2, and $`G^{(j)}\le\bar R`$. By [S, Lemma 4], $`G`$ acts transitively on $`J`$. So by (2) $`\bar R`$ contains $`G^{(j')}`$ for every $`j'\in J`$. These subgroups generate a dense subgroup of $`P`$. Hence $`\bar R=P`$ and $`R=K`$. $`\square`$

*Proof of the Theorem.*

*$`P`$ is topologically characteristically simple.* A closed characteristic subgroup of $`K/L`$ is invariant under conjugation by $`G`$, so this follows from Lemma 4.

*$`P\in\mathcal E`$, it is not abelian, and $`\xi(P)\ge\omega+2`$.* $`P`$ is a quotient of the closed subgroup $`K`$ of $`G\in\mathcal E`$, and it has the closed subgroup $`G^{(j)}\cong G`$. Use Lemma 3.

*$`P`$ has a chief factor isomorphic to $`P`$.* Fix $`j\in J`$. Let $`K^{(j)}`$ and $`L^{(j)}`$ be the subgroups of $`G^{(j)}\cong G`$ that correspond to $`K`$ and $`L`$. An element $`p\in P`$ acts on $`G^{(j)}`$ by conjugation as $`p(j)\in G`$ does on $`G`$. So the closed normal subgroups of $`P`$ that lie in $`G^{(j)}`$ correspond to the closed normal subgroups of $`G`$. By Lemma 4, $`K^{(j)}/L^{(j)}`$ is a chief factor of $`P`$, and it is isomorphic to $`K/L\cong P`$.

*This chief factor is robust.* This means that no chief factor associated with it is compact or quasi-discrete. By [RW, Proposition 7.9], if one of two associated chief factors is elementary, then so is the other, and they have the same rank. Here this rank is at least $`\omega+2`$. Compact and quasi-discrete t.d.l.c.s.c. groups have rank at most 2 [RW, Lemma 3.14 and the definition of the rank].

*$`P`$ is not of semisimple type.* Suppose it is. The centre of $`P`$ is trivial by Lemma 3. By [RW, Theorem 6.12], $`P`$ is a quasi-product of non-abelian topologically simple groups. In particular $`P`$ has a closed normal subgroup $`C`$ that is non-abelian and topologically simple. Choose $`c\in C`$ and $`j\in J`$ with $`c(j)\ne1`$, and $`h\in G`$ with $`[c(j),h]\ne1`$. The commutator of $`c`$ with the element of $`G^{(j)}`$ with entry $`h`$ lies in $`C\cap G^{(j)}`$ and is not trivial. So the closed normal subgroup $`C\cap G^{(j)}`$ of $`C`$ is not trivial, and $`C\le G^{(j)}`$. We may therefore regard $`C`$ as a closed normal subgroup of $`G=N_\Lambda(H,W)`$.

By (S5) $`C`$ contains $`H^{[i]}`$ for some index $`i=(\mu,s)`$. Let $`M`$ be the closed normal subgroup of $`G`$ of all elements with label 1 at all levels $`\ge\mu`$. Then $`C\cap M\ne C`$, since $`H^{[i]}\not\le M`$. Choose $`h\in H`$ and $`x\in\Omega`$ with $`hx\ne x`$, a level $`\nu<\mu`$, and an index $`k=(\nu,t)`$ with $`t|\mu=s`$ and $`t_\mu=x`$. Then $`h^{[i]}k\ne k`$. Let $`1\ne a\in H`$. The labels of $`h^{[i]}`$ at levels $`\le\nu`$ are 1, so $`h^{[i]}a^{[k]}(h^{[i]})^{-1}=a^{[k']}`$ with $`k'=h^{[i]}k`$, as computed in the proof of [S, Proposition 5(2)]. So $`[h^{[i]},a^{[k]}]=a^{[k']}(a^{[k]})^{-1}`$ is a nontrivial element of $`C\cap M`$. This contradicts the topological simplicity of $`C`$. $`\square`$

## 4. Remarks

1. By [RW, Theorem 8.21] the group $`P`$ is of stacking type.
2. The theorem rules out one natural well-foundedness condition. It does not affect others. Since $`P`$ is elementary, its decomposition rank is a countable ordinal, and the process of passing to discrete residuals of compactly generated open subgroups does stop. The chief factor above has the same rank as $`P`$.
3. The construction works for every admissible group $`B`$, and $`B`$ embeds in $`P`$ as a closed subgroup. So such groups $`P`$ exist with rank at least $`\omega^n+2`$ for every $`n`$.
