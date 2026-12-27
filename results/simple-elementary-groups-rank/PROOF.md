# Topologically simple elementary groups of large rank

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. Result

All groups called t.d.l.c.s.c. are totally disconnected, locally compact, second countable and Hausdorff. Wesolek's class $`\mathcal E`$ of *elementary* groups is the smallest class of t.d.l.c.s.c. groups that contains the profinite and the discrete ones and is closed under group extensions of profinite and discrete groups and under countable increasing unions of open subgroups. Its decomposition rank $`\xi`$ takes countable successor ordinals as values. The trivial group has rank 1.

[Problem 9.3 of Caprace and Monod](https://arxiv.org/pdf/1801.05187#page=8) asks for a characterisation of the elementary groups that are topologically simple, and then: "Are they all of rank 2?"

**Theorem 1.** For every $`G\in\mathcal E`$ there are a topologically simple group $`S\in\mathcal E`$ and a closed subgroup $`C\le S`$ with a continuous open surjection $`C\to G`$. In particular $`\xi(S)\ge\xi(G)`$.

**Theorem 2.** There is a topologically simple group $`S\in\mathcal E`$ with $`\xi(S)\ge\omega+1`$. The answer to the question in Problem 9.3 is no.

The following facts are used.

* **(E1)** $`\mathcal E`$ is closed under closed subgroups, quotients by closed normal subgroups, group extensions within the t.d.l.c.s.c. groups, and countable increasing unions of open subgroups. The last property is part of the definition, and the others are [Theorem 1.3 of Wesolek](https://arxiv.org/abs/1405.4851).
* **(E2)** If $`H`$ is a closed subgroup or a quotient by a closed normal subgroup of $`G\in\mathcal E`$, then $`\xi(H)\le\xi(G)`$ ([Reid and Wesolek, Proposition 3.5](https://arxiv.org/abs/1601.07317)).
* **(E3)** A nontrivial t.d.l.c.s.c. group has rank 2 if and only if every compactly generated open subgroup has a basis of identity neighbourhoods consisting of compact open normal subgroups (same paper, Lemma 3.13).
* **(E4)** A nontrivial topologically characteristically simple group in $`\mathcal E`$ has rank 2 or rank $`\alpha+1`$ for an infinite countable limit ordinal $`\alpha`$ (same paper, Corollary 3.21).

**Theorem 1 implies Theorem 2.** Let $`G=(\mathbb Z/2)^{\mathbb Z}\rtimes\mathbb Z`$, where $`\mathbb Z`$ shifts the coordinates of the compact group $`B=(\mathbb Z/2)^{\mathbb Z}`$. It is compactly generated and lies in $`\mathcal E`$. Let $`V`$ be an open normal subgroup of $`G`$ with $`V\le B`$. It contains all elements of $`B`$ that vanish on some finite set of coordinates. By shift invariance it contains every element with a single nonzero coordinate. These generate a dense subgroup of $`B`$, and $`V`$ is closed, so $`V=B`$. By (E3) $`\xi(G)\ge3`$. The group $`S`$ of Theorem 1 then has $`\xi(S)\ge3`$, and (E4) gives $`\xi(S)\ge\omega+1`$. $`\square`$

**Notation.** $`[x,y]=xyx^{-1}y^{-1}`$. A topological group is *topologically perfect* if its commutator subgroup is dense. Call a nontrivial group $`H\in\mathcal E`$ *admissible* if it is topologically perfect and acts faithfully and transitively on some countable set $`Z`$ with open point stabilisers. Then $`|Z|\ge2`$. The set $`Z`$ may be finite.

## 2. A starting group

**Lemma 1.** Every $`G\in\mathcal E`$ is a quotient of a closed subgroup of an admissible group.

*Proof.* Let $`A`$ be the closure of $`[G,G]`$ and

```math
K=\{(g_1,\dots,g_5)\in G^5: g_1g_2g_3g_4g_5\in A\}.
```

Since $`G/A`$ is abelian, $`K`$ is a closed normal subgroup of $`G^5`$ and is invariant under permutations of the coordinates. Let $`P=K\rtimes\mathrm{Alt}(5)`$. It lies in $`\mathcal E`$. The first coordinate maps $`K`$ onto $`G`$, because $`(g,g^{-1},1,1,1)\in K`$. This map is open, as is every continuous surjective homomorphism between second countable locally compact groups.

*$`P`$ is topologically perfect.* Let $`P'`$ be the closure of $`[P,P]`$ and let $`e_i:G\to G^5`$ be the coordinate embeddings. Then $`\mathrm{Alt}(5)\le P'`$. For $`a\in G`$ put $`k=e_1(a)e_3(a)^{-1}\in K`$ and $`\sigma=(2\,3)(4\,5)`$. Then $`\sigma k\sigma^{-1}=e_1(a)e_2(a)^{-1}`$, so $`k^{-1}\sigma k\sigma^{-1}=e_3(a)e_2(a)^{-1}`$ lies in $`P'`$. As $`\mathrm{Alt}(5)`$ is 2-transitive, $`e_i(a)e_j(a)^{-1}\in P'`$ for all $`i\ne j`$. The commutator of $`e_1(a)e_2(a)^{-1}`$ and $`e_1(b)e_3(b)^{-1}`$ is $`e_1([a,b])`$, so $`e_1(A)\le P'`$. Given $`(g_1,\dots,g_5)\in K`$, multiply it on the right by $`e_1(g_i)e_i(g_i)^{-1}\in P'`$ for $`i=2,3,4,5`$ in turn. The result is $`e_1(g_1g_2g_3g_4g_5)\in e_1(A)\le P'`$. Hence $`K\le P'`$ and $`P'=P`$.

*A faithful transitive action.* Let $`U_1\ge U_2\ge\cdots`$ be a basis of identity neighbourhoods of $`P`$ consisting of compact open subgroups. Let $`Z_0`$ be the disjoint union of the countable sets $`P/U_k`$ and let $`Z=Z_0\times\mathbb N`$, with $`P`$ acting on the first factor. The action is faithful with open point stabilisers, and every nontrivial element of $`P`$ moves infinitely many points. Let $`D`$ be the group of finitary even permutations of $`Z`$ with the discrete topology. The group $`P`$ acts on $`D`$ by conjugation, and the stabiliser of an element of $`D`$ contains the pointwise stabiliser of its finite support, so this action is continuous. Let $`H=D\rtimes P`$, acting on $`Z`$. If $`\sigma p`$ acts trivially with $`\sigma\in D`$ and $`p\in P`$, then $`p`$ is finitary, so $`p=1`$ and $`\sigma=1`$. The action of $`H`$ is therefore faithful. It is transitive because $`D`$ is, and point stabilisers are open. The group $`H`$ lies in $`\mathcal E`$ as an extension of a countable discrete group by $`P`$. It is topologically perfect because $`D`$ is perfect and $`P`$ is topologically perfect. So $`H`$ is admissible, and $`G`$ is a quotient of its closed subgroup $`K`$. $`\square`$

## 3. A wreath power along the dyadic rationals

Let $`\Lambda=\mathbb Z[1/2]\cap(0,1)`$ with its usual order, and let $`Q`$ be the commutator subgroup of Thompson's group $`F`$ of piecewise linear homeomorphisms of $`[0,1]`$. We use the following standard facts ([Cannon, Floyd and Parry, *Introductory notes on Richard Thompson's groups*, Section 4](https://doi.org/10.5169/seals-87877)): $`Q`$ is a countable infinite simple group, it consists of the elements of $`F`$ that are the identity near 0 and near 1, and it acts transitively on $`\Lambda`$. It preserves the order. The set $`\Lambda`$ has no least element.

Let $`H`$ be admissible with action on $`Z`$. Fix a point $`o\in Z`$ and a compact open subgroup $`U`$ of $`H`$ that fixes $`o`$.

For $`\Upsilon\subseteq\Lambda`$ the *support* of a function $`z:\Upsilon\to Z`$ is $`\{\lambda:z_\lambda\ne o\}`$. Let $`\Omega`$ be the set of functions $`\Lambda\to Z`$ of finite support. Let $`I`$ be the set of pairs $`i=(\lambda,s)`$, where $`\lambda\in\Lambda`$ and $`s`$ is a function of finite support on $`\{\kappa\in\Lambda:\kappa>\lambda\}`$. Call $`\lambda`$ the *level* of $`i`$. Both sets are countable. For $`z\in\Omega`$ let $`z|\lambda`$ be the restriction of $`z`$ to $`\{\kappa>\lambda\}`$, and use the same notation for functions $`s`$ as above. Write 0 for functions with constant value $`o`$. The *cone* of $`i=(\lambda,s)`$ is $`\Omega_i=\{z\in\Omega:z|\lambda=s\}`$. Cones of two different indices of the same level are disjoint.

**The group $`N`$.** Let $`a:I\to H`$ be a function with $`a(i)\in U`$ for all but finitely many $`i`$. Define $`g=g_a:\Omega\to\Omega`$ by

```math
(gz)_\lambda=a(\lambda,z|\lambda)\,z_\lambda .
```

The function $`gz`$ has finite support, because $`(gz)_\lambda=o`$ whenever $`z_\lambda=o`$ and $`a(\lambda,z|\lambda)\in U`$. Let $`N`$ be the set of all these maps. The function $`a`$ is determined by $`g`$, because $`H`$ acts faithfully on $`Z`$. We write $`g(i)`$ for $`a(i)`$ and call it the *label* of $`g`$ at $`i`$. The restriction $`(gz)|\lambda`$ depends only on $`z|\lambda`$. So $`g`$ also acts on $`I`$, by $`g(\lambda,s)=(\lambda,gs)`$ with $`(gs)_\kappa=g(\kappa,s|\kappa)s_\kappa`$. It preserves levels, and $`g\Omega_i\subseteq\Omega_{gi}`$.

**Lemma 2.** $`N`$ is a group of permutations of $`\Omega`$, it acts on $`I`$ by permutations, $`g\Omega_i=\Omega_{gi}`$, and for $`g,h\in N`$ and $`i\in I`$

```math
(gh)(i)=g(hi)\,h(i),\qquad g^{-1}(i)=g(g^{-1}i)^{-1}. \tag{1}
```

*Proof.* The formula for $`gh`$ follows from the definition. If $`h`$ is a bijection of $`I`$, it shows that $`gh`$ has almost all labels in $`U`$. To see that $`g=g_a`$ is bijective, let $`z'\in\Omega`$. Let $`\Phi`$ be the finite set of all $`\lambda`$ such that $`z'_\lambda\ne o`$ or $`a(\lambda,s)\notin U`$ for some $`s`$. Suppose $`gz=z'`$. For $`\lambda\notin\Phi`$ we get $`z_\lambda=a(\lambda,z|\lambda)^{-1}o=o`$. For $`\lambda\in\Phi`$ we need $`z_\lambda=a(\lambda,z|\lambda)^{-1}z'_\lambda`$, where $`z|\lambda`$ is determined by the values of $`z`$ at the elements of $`\Phi`$ above $`\lambda`$. Going down through the finite set $`\Phi`$, we find exactly one solution $`z`$, and it satisfies $`gz=z'`$. The same argument on $`\{\kappa>\lambda\}`$ shows that $`g`$ permutes the indices of level $`\lambda`$. So $`g`$ is a bijection of $`\Omega`$ and of $`I`$, and its inverse is the map with labels $`i\mapsto g(g^{-1}i)^{-1}`$, almost all of which lie in $`U`$. $`\square`$

For $`i\in I`$ and $`h\in H`$ let $`h^{[i]}\in N`$ have label $`h`$ at $`i`$ and label 1 elsewhere. It fixes $`i`$, so $`h\mapsto h^{[i]}`$ is an injective homomorphism. Let $`H^{[i]}`$ be its image. The group $`H^{[i]}`$ fixes every point outside $`\Omega_i`$. It has no fixed point in $`\Omega_i`$, because $`H`$ has no fixed point in $`Z`$. So

```math
\Omega_i \text{ is the set of points moved by } H^{[i]}. \tag{2}
```

**The topology.** Let $`W`$ be the set of all $`g\in N`$ with all labels in $`U`$. It is a subgroup by (1). Give it the product topology of $`U^I`$. It is compact, metrisable and totally disconnected. For $`g\in W`$ and an index $`j=(\lambda,s)`$, the element $`gs`$ is $`o`$ outside the support of $`s`$, and on the support it is given by $`(gs)_\kappa=g(\kappa,s|\kappa)s_\kappa`$. So $`gj`$ depends only on finitely many labels of $`g`$, and it is a locally constant function of $`g\in W`$. The same holds for $`gz`$ with $`z\in\Omega`$. By (1) multiplication and inversion are continuous on $`W`$. For the inverse, note that $`g^{-1}i=j`$ means $`gj=i`$, which is an open condition on $`g`$. So $`W`$ is a profinite group that acts on $`\Omega`$ and $`I`$ with open point stabilisers.

Let $`g\in N`$ and let $`E`$ be the finite set of indices where the label of $`g`$ is not in $`U`$. Let

```math
W_g=\{w\in W: wi=i \text{ and } w(i)\in U\cap g(i)^{-1}Ug(i) \text{ for all } i\in E\}.
```

This is an open subgroup of $`W`$. For $`w\in W_g`$, $`j\in I`$ and $`i=g^{-1}j`$, (1) gives

```math
(gwg^{-1})(j)=g(wi)\,w(i)\,g(i)^{-1}. \tag{3}
```

If $`i\in E`$, then $`wi=i`$ and this element lies in $`U`$. If $`i\notin E`$, then $`wi\notin E`$, because $`w`$ permutes $`I`$ and fixes $`E`$ pointwise, so all three factors lie in $`U`$. Hence $`gW_gg^{-1}\le W`$, and by (3) the map $`w\mapsto gwg^{-1}`$ is continuous from $`W_g`$ to $`W`$. By the standard criterion (Bourbaki, *General Topology*, Chapter III, §1.2, Proposition 1), $`N`$ has a unique group topology in which $`W`$ is an open subgroup with the given topology. It is Hausdorff, locally compact and totally disconnected. The actions of $`N`$ on $`\Omega`$ and $`I`$ have open point stabilisers. The map $`h\mapsto h^{[i]}`$ is a topological isomorphism from $`H`$ onto a closed subgroup of $`N`$: it maps $`U`$ homeomorphically onto the compact group $`H^{[i]}\cap W`$, and locally compact subgroups are closed.

**Lemma 3.** $`N\in\mathcal E`$.

*Proof.* For a finite set $`\Phi\subset\Lambda`$ let $`N_\Phi`$ be the set of $`g\in N`$ whose labels at all indices with level outside $`\Phi`$ lie in $`U`$. By (1) it is a subgroup, and it is open because it contains $`W`$. The groups $`N_\Phi`$ form a countable directed family with union $`N`$. So it is enough to show $`N_\Phi\in\mathcal E`$, including second countability.

For an upper set $`\Upsilon\subseteq\Lambda`$ let $`N_\Phi^\Upsilon`$ be the group of all $`g\in N_\Phi`$ whose labels at levels in $`\Upsilon`$ are 1. It is the kernel of the action of $`N_\Phi`$ on the functions of finite support on $`\Upsilon`$, so it is a closed normal subgroup. Let $`\Upsilon\subset\Upsilon'`$ be upper sets.

(a) Suppose that $`\Upsilon'\setminus\Upsilon`$ is disjoint from $`\Phi`$. For $`g\in N_\Phi^\Upsilon`$ let $`w`$ have the labels of $`g`$ at levels in $`\Upsilon'\setminus\Upsilon`$ and label 1 elsewhere. Then $`w\in W\cap N_\Phi^\Upsilon`$, and $`g`$ and $`w`$ act in the same way on functions on $`\Upsilon'`$. So $`w^{-1}g\in N_\Phi^{\Upsilon'}`$. Hence $`N_\Phi^\Upsilon/N_\Phi^{\Upsilon'}`$ is the image of a compact second countable group, and it is profinite.

(b) Suppose that $`\Upsilon=\{\kappa>\lambda\}`$ and $`\Upsilon'=\Upsilon\cup\{\lambda\}`$. Let $`J`$ be the set of indices of level $`\lambda`$. Elements of $`N_\Phi^\Upsilon`$ act trivially on $`J`$. For $`\lambda\in\Phi`$, by (1), $`g\mapsto(g(i))_{i\in J}`$ is a homomorphism from $`N_\Phi^\Upsilon`$ onto the local direct product

```math
\{b:J\to H \mid b(i)\in U\text{ for all but finitely many }i\},
```

in which $`U^J`$ is an open compact subgroup. The kernel is $`N_\Phi^{\Upsilon'}`$. The homomorphism is continuous and open, because it maps $`W\cap N_\Phi^\Upsilon`$ onto $`U^J`$ by coordinate projection. The local direct product is the union of its open subgroups $`H^{T}\times U^{J\setminus T}`$ with $`T\subset J`$ finite, so it is second countable and lies in $`\mathcal E`$.

Let $`\Phi=\{\lambda_1>\dots>\lambda_r\}`$. Passing through the upper sets $`\emptyset`$, $`\{\kappa>\lambda_1\}`$, $`\{\kappa\ge\lambda_1\}`$, $`\{\kappa>\lambda_2\}`$, …, $`\{\kappa\ge\lambda_r\}`$, $`\Lambda`$ gives a finite series of closed normal subgroups from $`N_\Phi`$ to 1 whose factors are as in (a) and (b). So $`N_\Phi`$ is second countable and lies in $`\mathcal E`$ by (E1). $`\square`$

**Lemma 4.**

1. $`N`$ is transitive on $`\Omega`$. For each $`\lambda`$ and any two indices $`i,j`$ of level $`\lambda`$ there is $`g\in N`$ with $`gi=j`$ whose labels at all levels $`\le\lambda`$ are 1.
2. The subgroups $`H^{[i]}`$, $`i\in I`$, generate a dense subgroup of $`N`$.

*Proof.* (1) Let $`z\in\Omega`$. For each $`\lambda`$ in the support of $`z`$ choose $`h_\lambda\in H`$ with $`h_\lambda o=z_\lambda`$. The element of $`N`$ with label $`h_\lambda`$ at $`(\lambda,0)`$ for these $`\lambda`$ and label 1 elsewhere maps 0 to $`z`$. The same construction on $`\{\kappa>\lambda\}`$ maps $`(\lambda,0)`$ to any index of level $`\lambda`$ and uses only labels at levels above $`\lambda`$. By (1) the elements whose labels at levels $`\le\lambda`$ are all 1 form a subgroup, which gives the claim.

(2) First let $`g`$ have exactly $`n\ge1`$ nontrivial labels, one of them at $`i`$. Put $`k=g(i)^{[i]}`$. As $`k`$ fixes $`i`$, (1) gives $`(gk^{-1})(i)=1`$ and $`(gk^{-1})(j)=g(k^{-1}j)`$ for $`j\ne i`$. So $`gk^{-1}`$ has $`n-1`$ nontrivial labels. By induction $`g`$ is a product of elements of the groups $`H^{[i]}`$.

Now let $`g\in N`$ be arbitrary and let $`E`$ be the finite set of indices where its label is not in $`U`$. Choose finite sets $`A_1\subseteq A_2\subseteq\cdots`$ with union $`I`$ and $`E\subseteq A_1`$. Let $`g_n`$ have the labels of $`g`$ on $`A_n`$ and label 1 elsewhere. We show $`g_n^{-1}g\to1`$. By (1)

```math
(g_n^{-1}g)(i)=g_n(g_n^{-1}gi)^{-1}\,g(i).
```

Let $`i=(\lambda,s)`$, and suppose that $`A_n`$ contains $`(\kappa,s|\kappa)`$ for all $`\kappa`$ in the support of $`s`$. Then $`(gs)_\kappa=(g_ns)_\kappa`$ for these $`\kappa`$. For every other $`\kappa`$ we have $`s_\kappa=o`$. If $`(\kappa,s|\kappa)\in A_n`$, the two labels agree, and otherwise both labels lie in $`U`$ and fix $`o`$. So $`g_ni=gi`$. Hence for each $`i`$ we have $`g_n^{-1}gi=i`$ for all large $`n`$, and once $`i\in A_n`$ the label of $`g_n^{-1}g`$ at $`i`$ is 1. Take $`n`$ so large that this holds for all $`i\in E`$. For $`i\notin E`$ the index $`j=g_n^{-1}gi`$ is not in $`E`$, because $`g_n^{-1}g`$ fixes $`E`$ pointwise. So $`g_n(j)\in\{g(j),1\}\subseteq U`$ and $`g(i)\in U`$. Therefore $`g_n^{-1}g\in W`$ for large $`n`$, and its labels converge to 1 pointwise. $`\square`$

**The group $`H'`$.** The group $`Q`$ acts on $`\Omega`$ by $`(qz)_\lambda=z_{q^{-1}\lambda}`$ and on $`I`$ by $`q(\lambda,s)=(q\lambda,s\circ q^{-1})`$. For $`g\in N`$ the permutation $`qgq^{-1}`$ lies in $`N`$ and has label $`g(q^{-1}i)`$ at $`i`$. So $`Q`$ normalises $`N`$ and $`W`$, acts on $`W`$ by a permutation of coordinates, and $`qh^{[i]}q^{-1}=h^{[qi]}`$. Moreover $`Q\cap N=1`$. Indeed, let $`1\ne q\in Q\cap N`$. Replacing $`q`$ by $`q^{-1}`$ if necessary, we have $`q\lambda>\lambda`$ for some $`\lambda`$. Let $`z`$ have support $`\{\lambda\}`$. Then $`z|q\lambda=0`$ and $`z_{q\lambda}=o`$, so an element of $`N`$ that fixes $`0\in\Omega`$ maps $`z`$ to a function with value $`o`$ at $`q\lambda`$. But $`q`$ fixes 0 and $`(qz)_{q\lambda}=z_\lambda\ne o`$, a contradiction. Let

```math
H'=N\rtimes Q
```

act on $`\Omega`$, with $`N`$ open and $`Q`$ discrete.

**Proposition 5.**

1. $`H'`$ is admissible, with its action on $`\Omega`$.
2. Every nontrivial closed normal subgroup of $`H'`$ contains $`N`$.
3. There are an open subgroup $`L\le N`$ and a compact normal subgroup $`M`$ of $`L`$ such that $`L/M\cong H`$ as topological groups.

*Proof.* (1) $`H'\in\mathcal E`$ by Lemma 3 and (E1), since $`Q`$ is countable and discrete. It is a group of permutations of $`\Omega`$, transitive by Lemma 4, with open point stabilisers. The closure of $`[H',H']`$ contains the perfect group $`Q`$ and each $`H^{[i]}\cong H`$. By Lemma 4 it contains $`N`$, so it is $`H'`$.

(3) Fix $`\lambda\in\Lambda`$ and $`i_0=(\lambda,0)`$. Let $`L`$ be the set of $`g\in N`$ with $`g(i)\in U`$ for all $`i\ne i_0`$. Each $`g\in L`$ fixes $`i_0`$, because its labels at levels above $`\lambda`$ lie in $`U`$ and fix $`o`$. By (1) $`L`$ is a subgroup and $`g\mapsto g(i_0)`$ is a homomorphism from $`L`$ onto $`H`$. The subgroup $`L`$ is open, because it contains $`W`$. The homomorphism restricts to the coordinate projection $`W\to U`$, so it is continuous and open. Its kernel $`M`$ is a closed subgroup of $`W`$, so it is compact.

(2) Let $`R\ne1`$ be a closed normal subgroup of $`H'`$.

*$`R\cap N\ne1`$.* Otherwise $`R`$ commutes with $`N`$, as both are normal. Let $`r\in R`$. By (2) $`r\Omega_i=\Omega_i`$ for all $`i`$. For $`z\in\Omega`$ and each $`\lambda`$ apply this to $`i=(\lambda,z|\lambda)`$ to get $`(rz)|\lambda=z|\lambda`$. As $`\Lambda`$ has no least element, $`rz=z`$. So $`R=1`$, a contradiction.

*$`R`$ contains some $`H^{[i]}`$.* Let $`1\ne m\in R\cap N`$. There are $`z\in\Omega`$ and $`\kappa\in\Lambda`$ with $`(mz)_\kappa\ne z_\kappa`$. Choose $`\lambda<\kappa`$ in $`\Lambda`$ and let $`i=(\lambda,z|\lambda)`$. Then $`mi=(\lambda,(mz)|\lambda)\ne i`$, so $`\Omega_{mi}=m\Omega_i`$ is disjoint from $`\Omega_i`$. Let $`a,b\in H^{[i]}`$ and $`x=mam^{-1}`$. All points moved by $`x`$ lie in $`\Omega_{mi}`$, so $`x`$ commutes with $`a`$ and $`b`$. Therefore

```math
[[m,a],b]=(xa^{-1})\,b\,(ax^{-1})\,b^{-1}=a^{-1}bab^{-1}=[a^{-1},b]
```

lies in $`R`$. So $`R`$ contains the closure of $`[H^{[i]},H^{[i]}]`$, which is $`H^{[i]}`$.

*$`R`$ contains every $`H^{[j]}`$.* Let $`j\in I`$ and let $`\lambda`$ be the level of $`i`$. Choose $`q\in Q`$ such that $`k=qj`$ has level $`\lambda`$. By Lemma 4 there is $`g\in N`$ with $`gk=i`$ whose labels at all levels $`\le\lambda`$ are 1. We claim $`gh^{[k]}g^{-1}=h^{[i]}`$ for $`h\in H`$. By (3) the label of $`gh^{[k]}g^{-1}`$ at $`e\in I`$ is $`g(h^{[k]}e')\,h^{[k]}(e')\,g(e')^{-1}`$, where $`e'=g^{-1}e`$. If $`e'`$ has level above $`\lambda`$, then $`h^{[k]}`$ fixes $`e'`$ and has label 1 there, so the product is 1. If $`e'`$ has level at most $`\lambda`$, then both labels of $`g`$ are 1, and the product is $`h^{[k]}(e')`$. This is $`h`$ for $`e'=k`$, that is, $`e=i`$, and 1 otherwise. So $`(gq)H^{[j]}(gq)^{-1}=H^{[i]}\le R`$ and $`H^{[j]}\le R`$.

By Lemma 4 and since $`R`$ is closed, $`N\le R`$. $`\square`$

## 4. The simple group

*Proof of Theorem 1.* Let $`G\in\mathcal E`$. By Lemma 1 there are an admissible group $`H_1`$ and a closed subgroup $`K_1\le H_1`$ with a continuous open surjection $`K_1\to G`$. For $`n\ge1`$ let $`H_{n+1}=(H_n)'`$, with the open normal subgroup $`N_{n+1}`$ of $`H_{n+1}`$, the open subgroup $`L_n\le N_{n+1}`$ and the continuous open surjection $`\pi_n:L_n\to H_n`$ with compact kernel from Proposition 5.

For $`n\ge1`$ let $`S_n`$ be the group of all sequences $`(x_m)_{m\ge n}`$ with

```math
x_m\in H_m,\qquad x_{m+1}\in L_m,\qquad \pi_m(x_{m+1})=x_m\qquad(m\ge n),
```

with the topology induced from the product. Let $`\rho_n:S_n\to H_n`$ be the projection to $`x_n`$. It is surjective, because all $`\pi_m`$ are surjective. A continuous open surjective homomorphism of locally compact groups with compact kernel is proper. So for compact $`X\subseteq H_n`$ the entries $`x_m`$ of the sequences in $`\rho_n^{-1}(X)`$ lie in compact sets, and the defining conditions are closed. Hence $`\rho_n`$ is proper. It follows that $`S_n`$ is locally compact and that $`\rho_n`$ is a closed map with compact kernel $`C_n`$. As a surjective continuous homomorphism of second countable locally compact groups, $`\rho_n`$ is also open. The group $`S_n`$ is t.d.l.c.s.c., and it lies in $`\mathcal E`$ as an extension of the profinite group $`C_n`$ by $`H_n`$.

Omitting $`x_n`$ is an injective map $`S_n\to S_{n+1}`$, since $`x_n=\pi_n(x_{n+1})`$. It is a topological isomorphism onto the open subgroup $`\rho_{n+1}^{-1}(L_n)`$ of $`S_{n+1}`$. We identify $`S_n`$ with this subgroup. So

```math
S_1\le S_2\le\cdots,\qquad \rho_{n+1}(S_n)=L_n\le N_{n+1}. \tag{4}
```

Let $`S=\bigcup_nS_n`$, with every $`S_n`$ open. Then $`S`$ is t.d.l.c.s.c. and $`S\in\mathcal E`$ by (E1).

The compact groups $`C_n`$ form a decreasing sequence. If $`x\in S_{n+1}`$ and $`\rho_{n+1}(x)=1`$, then $`x\in S_n`$ by (4), and $`\rho_n(x)=\pi_n(1)=1`$. Their intersection is trivial, because all entries of an element of $`\bigcap_nC_n`$ are 1. By compactness every identity neighbourhood of $`S`$ contains $`C_n`$ for all large $`n`$.

*$`S`$ is topologically simple.* Let $`T\ne1`$ be a closed normal subgroup of $`S`$. Choose $`1\ne t\in T`$. There is $`n_0`$ with $`t\in S_{n}\setminus C_{n}`$ for all $`n\ge n_0`$. Let $`n\ge n_0`$. Then $`\rho_{n+1}(T\cap S_{n+1})`$ is a nontrivial normal subgroup of $`H_{n+1}`$. It is closed, as $`\rho_{n+1}`$ is a closed map. By Proposition 5(2) it contains $`N_{n+1}`$. By (4) it contains $`\rho_{n+1}(S_n)`$, and therefore

```math
S_n\subseteq (T\cap S_{n+1})\,C_{n+1}\qquad(n\ge n_0).
```

Let $`x\in S`$. For all large $`n`$ we have $`x\in S_n`$, so $`x=t_nc_n`$ with $`t_n\in T`$ and $`c_n\in C_{n+1}`$. Here $`c_n\to1`$, so $`t_n=xc_n^{-1}\to x`$. As $`T`$ is closed, $`x\in T`$. So $`T=S`$. The group $`S`$ is not trivial, because it has the subgroup $`S_1`$ with quotient $`H_1`$.

Finally let $`C=\rho_1^{-1}(K_1)`$. It is closed in $`S_1`$. As $`S_1`$ is open, hence closed, in $`S`$, the group $`C`$ is closed in $`S`$. The composition $`C\to K_1\to G`$ is a continuous surjective homomorphism of second countable locally compact groups, so it is open. By (E2) $`\xi(S)\ge\xi(C)\ge\xi(G)`$. $`\square`$

## 5. Remarks

1. **Larger ranks.** For every $`n`$ there is an elementary group of rank $`\omega^n+2`$ ([e Silva, Main Theorem](https://arxiv.org/abs/2310.13239)). By Theorem 1 and (E4) there are topologically simple elementary groups of rank greater than $`\omega^n+2`$ for every $`n`$. In particular case (6) of [Theorem 8.21 of Reid and Wesolek](https://arxiv.org/pdf/1601.07317#page=46), quasi-products of copies of a topologically simple group of rank greater than $`\omega+1`$, does occur for elementary groups. The authors write that they do not know this. [A preprint by Henriksson](https://doi.org/10.5281/zenodo.24958276) of December 2026 states that elementary groups have arbitrarily large countable rank. If that is correct, then so do the topologically simple ones.
2. **Compact generation.** The groups $`S`$ of rank greater than 2 are not compactly generated, since every compactly generated topologically simple group in $`\mathcal E`$ is discrete.
3. **What is not covered.** Theorem 1 does not characterise the topologically simple groups in $`\mathcal E`$. It shows that they are as varied as $`\mathcal E`$ itself, in the sense that every elementary group is a quotient of a closed subgroup of one of them.
4. **Relation to earlier constructions.** The wreath power in Section 3 is close to the groups $`E_X(G,U)`$ of Reid and Wesolek, which use a tree with a fixed end, that is, the ordered set $`\mathbb Z`$ with the shift. Their groups have $`\mathbb Z`$ as a quotient, so they are not topologically perfect, and the construction cannot be repeated without change. The ordered set $`\Lambda`$ with the perfect group $`Q`$ avoids this. Wreath powers over ordered sets go back to P. Hall.
