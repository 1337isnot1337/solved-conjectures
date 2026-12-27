# Primitive groups with finite suborbits that are not well-founded

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. The question and the answer

"T.d.l.c.s.c." means totally disconnected, locally compact and second countable. Let $`\mathcal E`$ be [Wesolek's class](https://arxiv.org/abs/1405.4851) of elementary t.d.l.c.s.c. groups, and let $`\mathcal S`$ be the class of all t.d.l.c. groups that are non-discrete, compactly generated and topologically simple. In [*A class of well-founded totally disconnected locally compact groups*](https://arxiv.org/abs/2108.02952), Reid defines a partial order on the compactly generated open subgroups of a group, and calls the group *$`\mathcal S`$-well-founded* if this order is well-founded. A permutation group is *subdegree-finite* if all orbits of all point stabilisers are finite. Reid asks:

> [Question 1.13](https://arxiv.org/pdf/2108.02952#page=7). Let $`G`$ be a primitive closed subdegree-finite group. Must $`G`$ be $`\mathcal S`$-well-founded? What if we also assume $`G`$ is in $`\mathcal S`$ and/or one-ended?

**Theorem 1.** (a) There is a primitive closed subdegree-finite group $`G`$ of permutations of a countable set that belongs to $`\mathcal S`$ and is not $`\mathcal S`$-well-founded.

(b) The wreath product $`G\wr C_2`$ in product action is a primitive closed subdegree-finite group that is one-ended and not $`\mathcal S`$-well-founded.

So the answer to the first question is no, and it stays no if one of the two extra conditions is assumed. We do not know the answer for groups that are one-ended and in $`\mathcal S`$ at the same time.

**Method.** The group $`G`$ acts on a tree with infinite local actions at half of the vertices. The local action is a discrete group $`F`$ with a finite maximal subgroup $`P`$, which exists by small cancellation theory. The local actions at neighbouring vertices are linked modulo a subgroup of order 2 that is normal in $`P`$. The link is weak enough for $`G`$ to be primitive. It is strong enough for an open subgroup to preserve a subtree on which the local actions are infinite dihedral with two orbits. From this action one gets a simple group $`U^+`$ that is not compactly generated and that is a quotient of a closed normal subgroup of one of its own compactly generated open subgroups. In a well-founded group the rank would have to drop at this step.

## 2. What we use

For a compactly generated t.d.l.c.s.c. group $`H`$ let $`\mathrm{Res}(H)`$ be the intersection of all open normal subgroups. Let $`\mathrm{Res}_\omega(H)`$ be the smallest closed normal subgroup $`N`$ such that $`H/N`$ is elementary of finite rank. It exists by [Definition 1.2](https://arxiv.org/pdf/2108.02952#page=4) of Reid's paper.

**From Reid's paper.** By Lemma 2.18 the theory applies to the class $`\mathcal S`$. Every $`\mathcal S`$-well-founded group $`G`$ has a rank $`\xi^{\mathcal S}(G)`$, which is an ordinal.

- (W1) [Theorem 4.8](https://arxiv.org/pdf/2108.02952#page=29). Let $`H`$ be a compactly generated, non-compact, $`\mathcal S`$-well-founded t.d.l.c.s.c. group and let $`R=\mathrm{Res}_\omega(H)`$. Let $`H_0`$ be the intersection of $`R`$ with all closed normal subgroups $`N`$ of $`R`$ such that $`R/N\in\mathcal S\setminus\mathcal E`$ and the normaliser of $`N`$ has finite index in $`H`$. Then $`\xi^{\mathcal S}(H_0)\lt\xi^{\mathcal S}(H)`$.
- (W2) [Lemma 4.7(i)](https://arxiv.org/pdf/2108.02952#page=29). If $`G`$ is $`\mathcal S`$-well-founded and $`H`$ is an open subgroup or a closed normal subgroup of $`G`$, then $`H`$ is $`\mathcal S`$-well-founded and $`\xi^{\mathcal S}(H)\le\xi^{\mathcal S}(G)`$.
- (W3) [Theorem 4.14(ii)](https://arxiv.org/pdf/2108.02952#page=32). If $`G`$ is $`\mathcal S`$-well-founded and $`N`$ is a closed normal subgroup of $`G`$, then $`G/N`$ is $`\mathcal S`$-well-founded and $`\xi^{\mathcal S}(G/N)\le\xi^{\mathcal S}(G)`$.

**Elementary groups.** Let $`\xi`$ be the decomposition rank on $`\mathcal E`$. The class $`\mathcal E`$ contains all second countable profinite groups and all countable discrete groups, and it is closed under closed subgroups, Hausdorff quotients and extensions. Countable discrete groups have rank at most 2.

- (R1) If $`H\ne\{1\}`$ is elementary and compactly generated, then $`\xi(\mathrm{Res}(H))\lt\xi(H)`$ ([Wesolek](https://arxiv.org/abs/1405.4851), Lemma 4.12).
- (R2) If $`H`$ is elementary, then $`\xi(L)\le\xi(H)`$ for closed subgroups $`L`$ of $`H`$ and $`\xi(H/N)\le\xi(H)`$ for closed normal subgroups $`N`$ of $`H`$ ([Reid and Wesolek](https://arxiv.org/abs/1601.07317), Proposition 3.5).
- (D) If $`H`$ is a compactly generated t.d.l.c. group with $`\mathrm{Res}(H)=\{1\}`$, then $`H`$ has a compact open normal subgroup ([Caprace and Monod](https://arxiv.org/abs/0811.4101), Corollary 4.1).

**Hyperbolic groups.** For a non-elementary subgroup $`H`$ of a hyperbolic group $`G`$ let $`E(H)`$ be the largest finite subgroup of $`G`$ that is normalised by $`H`$. If $`E(G)=\{1\}`$, then $`H`$ is called a *G-subgroup* if $`E(H)=\{1\}`$ (this is [Lemma 1.1](https://arxiv.org/pdf/math/0406126#page=2) of the paper by Minasyan in this special case).

- (H) [Minasyan, Theorem 1](https://arxiv.org/pdf/math/0406126#page=2), which extends a theorem of Ol'shanskii. Let $`G`$ be a non-elementary hyperbolic group with $`E(G)=\{1\}`$, and let $`H`$ be a G-subgroup. Let $`Q\subseteq G`$ be a quasiconvex subset such that $`H\not\subseteq P_1Q^{-1}QP_2`$ for all finite subsets $`P_1,P_2`$ of $`G`$. Then there is an epimorphism $`\varphi:G\to\bar G`$ such that $`\bar G`$ is a non-elementary hyperbolic group with $`E(\bar G)=\{1\}`$, $`\varphi`$ is injective on $`Q`$, $`\varphi(H)=\bar G`$, the centraliser of $`\varphi(q)`$ is $`\varphi(C_G(q))`$ for each $`q\in Q`$, and $`\varphi`$ induces a bijection between the conjugacy classes of elements of finite order of $`G`$ and of $`\bar G`$.

**Groups acting on trees.** We use Serre's theory, and [Tits' simplicity theorem](https://doi.org/10.1007/978-3-642-49197-2_18): if a group $`U`$ of automorphisms of a tree has the independence property (P), preserves no proper non-empty subtree and fixes no end, then the subgroup generated by the pointwise stabilisers of edges is trivial or simple.

## 3. The local group

**Proposition 2.** There is a countable group $`F`$ with a subgroup $`P=\langle a\rangle\times\langle c\rangle`$, where $`a`$ has order 2 and $`c`$ has order 3, such that

- (F1) $`P`$ is a maximal subgroup of $`F`$,
- (F2) there is a conjugate $`b`$ of $`a`$ in $`F`$ such that $`ab`$ has infinite order,
- (F3) $`F`$ is generated by the conjugates of $`a`$.

*Proof.* Let $`F_0=P*\langle t\rangle`$ with $`t`$ of infinite order, $`b=tat^{-1}`$ and $`X=\langle a,b\rangle`$. Then $`X`$ is infinite dihedral. We construct a sequence of epimorphisms $`F_0\to F_1\to F_2\to\cdots`$ such that each $`F_i`$ has the following properties. We use the same letters for the images of $`P`$, $`X`$, $`a`$, $`b`$ and $`c`$ in $`F_i`$.

1. $`F_i`$ is a non-elementary hyperbolic group and $`E(F_i)=\{1\}`$.
2. The map $`F_0\to F_i`$ is injective on $`P`$ and on $`X`$.
3. $`C_{F_i}(a)=C_{F_i}(c)=P`$.
4. Every element of finite order of $`F_i`$ is conjugate to an element of $`P`$.

These properties hold for the free product $`F_0`$. We draw two conclusions from them.

> (3.1) An infinite subgroup $`H`$ of $`F_i`$ normalises no non-trivial finite subgroup.

Suppose that $`H`$ normalises the finite group $`E\ne\{1\}`$. By 4, $`E`$ contains a conjugate of $`a`$ or of $`c`$. So $`C_{F_i}(E)`$ is finite by 3. But $`C_H(E)`$ has finite index in $`H`$, so $`H`$ is finite.

> (3.2) If $`w\in F_i\setminus P`$, then $`H=\langle P,w\rangle`$ is a G-subgroup of $`F_i`$.

Suppose first that $`H`$ is finite. By 4 its elements have order 1, 2, 3 or 6. So a Sylow 2-subgroup that contains $`a`$ is elementary abelian and lies in $`C(a)=P`$. It has order 2. Let $`T`$ be a Sylow 3-subgroup of $`H`$ that contains $`c`$, and let $`z\ne1`$ be in the centre of $`T`$. Then $`z\in C(c)=P`$, so $`\langle z\rangle=\langle c\rangle`$ and $`T\le C(c)=P`$. So $`T`$ has order 3, and $`|H|=6`$. This contradicts $`w\notin P`$. So $`H`$ is infinite. If $`H`$ is virtually cyclic, then it has a finite normal subgroup $`E`$ such that $`H/E`$ is infinite cyclic or infinite dihedral. These two groups have no element of order 3. So $`c\in E`$, which contradicts (3.1). So $`H`$ is non-elementary, and $`E(H)=\{1\}`$ by (3.1).

Now let $`H`$ be any G-subgroup of $`F_i`$ and let $`Q=P\cup X`$. This is a quasiconvex subset, since it is the union of a finite group and a virtually cyclic group. The set $`Q^{-1}Q`$ is a finite union of cosets of $`X`$. So if $`H\subseteq P_1Q^{-1}QP_2`$ with finite sets $`P_1,P_2`$, then $`H`$ is covered by finitely many cosets of groups $`H\cap gXg^{-1}`$. By a lemma of B. H. Neumann one of these groups has finite index in $`H`$, and $`H`$ is virtually cyclic, a contradiction. So (H) can be applied to $`F_i`$, $`H`$ and $`Q`$. The group $`\bar F_i`$ that we obtain has the properties 1 to 4 again, and it is the image of $`H`$.

The subgroup $`\langle a,tat^{-1},t^2at^{-2}\rangle`$ of $`F_0`$ is a free product of three groups of order 2. It is non-elementary, and by (3.1) it is a G-subgroup. Let $`F_1`$ be the quotient that (H) gives for this subgroup. So $`F_1`$ is generated by conjugates of $`a`$. Let $`F_0=\{w_1,w_2,\dots\}`$. For $`i\ge1`$, if the image of $`w_i`$ in $`F_i`$ lies in $`P`$, let $`F_{i+1}=F_i`$. Otherwise let $`F_{i+1}`$ be the quotient that (H) gives for the G-subgroup $`\langle P,w_i\rangle`$ of $`F_i`$.

Let $`F`$ be the direct limit of the groups $`F_i`$. Then $`P`$ and $`X`$ embed in $`F`$. So (F2) holds, and (F3) holds because it holds for $`F_1`$. Let $`w\in F\setminus P`$ be the image of $`w_i`$. The image of $`w_i`$ in $`F_i`$ does not lie in $`P`$. So $`F_{i+1}`$ is generated by $`P`$ and the image of $`w_i`$, and $`F=\langle P,w\rangle`$. Since $`F\ne P`$, this gives (F1). $`\square`$

We fix $`F`$, $`P`$, $`a`$, $`b`$ and $`X=\langle a,b\rangle`$ as in the proposition. So $`X`$ is infinite dihedral. Let $`Y=F/P`$, with the action of $`F`$ by left multiplication. For $`y\in Y`$ let $`F_y`$ be the stabiliser. It is a conjugate of $`P`$, so it contains exactly one involution $`a_y`$. Let $`D_y=\langle a_y\rangle`$. Clearly $`fD_yf^{-1}=D_{f(y)}`$ for $`f\in F`$.

**Lemma 3.** (a) If $`y\ne z`$, then $`a_z(y)\ne y`$.

(b) $`F`$ acts faithfully and primitively on the countably infinite set $`Y`$, and all orbits of $`F_y`$ on $`Y`$ are finite.

(c) There are an $`X`$-invariant subset $`Y'\subseteq Y`$ and a bijection $`Y'\to\mathbb Z`$ that carries the action of $`X`$ on $`Y'`$ to the action of the group $`\Delta`$ on $`\mathbb Z`$ that is generated by all reflections $`r_i:n\mapsto2i-n`$ with $`i\in\mathbb Z`$. If $`y\in Y'`$ corresponds to $`i`$, then $`X_y=D_y`$, and $`a_y`$ corresponds to $`r_i`$.

*Proof.* (a) Since $`ab`$ has infinite order, $`a`$ and $`b`$ do not commute, and $`C_F(a)\ne F`$. As $`P\le C_F(a)`$, (F1) gives $`C_F(a)=P`$. Now suppose that $`a_z(y)=y`$. Then $`a_z`$ is the unique involution $`a_y`$ of $`F_y`$. Let $`f\in F`$ with $`f(y)=z`$. Then $`fa_yf^{-1}=a_z=a_y`$. So $`f`$ lies in $`C_F(a_y)=F_y`$, and $`z=y`$.

(b) By (F1) the action is primitive. The set $`Y`$ is infinite because $`F`$ is infinite and $`P`$ is finite. So the orbits of $`F_y`$ are finite. By (a), $`a`$ is not in the kernel $`K`$ of the action. So $`K\le\langle c\rangle`$. Suppose that $`K=\langle c\rangle`$. Then $`F/K`$ has the maximal subgroup $`P/K`$, which is generated by the image $`\bar a`$ of $`a`$. The image $`\bar X=\langle\bar a,\bar b\rangle`$ of $`X`$ is infinite dihedral, because $`X`$ has no non-trivial finite normal subgroup. So the subgroup $`\langle\bar a,(\bar a\bar b)^2\rangle`$ lies strictly between $`P/K`$ and $`\bar X`$, a contradiction. So $`K=\{1\}`$.

(c) Let $`x=P\in Y`$. Then $`a=a_x`$, and $`b=a_y`$ for some $`y\in Y`$. Let $`Y'`$ be the union of the $`X`$-orbits of $`x`$ and $`y`$. The group $`X_x=X\cap P`$ is a finite subgroup of an infinite dihedral group and contains the reflection $`a`$. So $`X_x=\langle a\rangle=D_x`$, and in the same way $`X_y=D_y`$. By conjugation $`X_z=D_z`$ for all $`z\in Y'`$. By (a) the map $`z\mapsto a_z`$ is injective on $`Y'`$. Its image consists of all conjugates of $`a`$ and $`b`$ in $`X`$, and these are all reflections of $`X`$. Identify $`X`$ with $`\Delta`$ such that $`a=r_0`$ and $`b=r_1`$, and let $`z`$ correspond to $`i`$ if $`a_z=r_i`$. This map is equivariant, because $`gr_ig^{-1}=r_{g(i)}`$ for $`g\in\Delta`$. $`\square`$

The orbits of $`\Delta`$ on $`\mathbb Z`$ are the set of even and the set of odd numbers.

## 4. The group G

Let $`M`$ be the set of the six faces of a cube and let $`N\cong\mathrm{Sym}(4)`$ be its rotation group, which acts transitively on $`M`$. For $`j\in M`$ the stabiliser $`N_j`$ is cyclic of order 4. It fixes $`j`$ and the opposite face and no other face. The stabilisers $`N_j`$ generate $`N`$. We denote two opposite faces by $`1`$ and $`2`$. So $`N_1=N_2`$.

Let $`T`$ be the tree with a bipartition of its vertex set into $`A`$ and $`B`$, and with a map $`\mathrm{col}:A\cup B\to Y\cup M`$, such that the neighbours of each $`\beta\in B`$ are mapped bijectively onto $`Y`$ and the neighbours of each $`\alpha\in A`$ are mapped bijectively onto $`M`$. It is easy to see that this tree exists. The letters $`\alpha,\alpha',\dots`$ denote elements of $`A`$, and $`\beta,\beta',\dots`$ denote elements of $`B`$.

Let $`G`$ be the set of all automorphisms $`g`$ of $`T`$ with $`g(A)=A`$ and the following properties.

- For each $`\beta\in B`$ there is $`\sigma(g,\beta)\in F`$ such that $`\mathrm{col}(g(\alpha))=\sigma(g,\beta)(\mathrm{col}(\alpha))`$ for all neighbours $`\alpha`$ of $`\beta`$.
- For each $`\alpha\in A`$ there is $`\tau(g,\alpha)\in N`$ such that $`\mathrm{col}(g(\beta))=\tau(g,\alpha)(\mathrm{col}(\beta))`$ for all neighbours $`\beta`$ of $`\alpha`$.
- (L) If $`\beta`$ and $`\beta'`$ are neighbours of $`\alpha`$, then $`\sigma(g,\beta')\in\sigma(g,\beta)D_{\mathrm{col}(\alpha)}`$.

The elements $`\sigma(g,\beta)`$ and $`\tau(g,\alpha)`$ are unique, because $`F`$ and $`N`$ act faithfully. We have $`\sigma(gh,\beta)=\sigma(g,h(\beta))\,\sigma(h,\beta)`$, and similarly for $`\tau`$. For (L) and a product $`gh`$ let $`y=\mathrm{col}(\alpha)`$ and $`s=\sigma(h,\beta)`$. Then $`\sigma(h,\beta')\in sD_y`$ and $`\sigma(g,h(\beta'))\in\sigma(g,h(\beta))D_{s(y)}`$, and $`D_{s(y)}s=sD_y`$. So $`\sigma(gh,\beta')\in\sigma(gh,\beta)D_y`$. The argument for inverses is similar. So $`G`$ is a group.

**Extension property.** An element $`g`$ of $`G`$ can be constructed step by step. Choose $`\beta_0`$ and $`g(\beta_0)`$ in $`B`$ and $`\sigma(g,\beta_0)\in F`$ arbitrarily. This determines $`g`$ on the neighbours of $`\beta_0`$. If $`g`$ is known at $`\alpha`$ and at one neighbour $`\beta`$ of $`\alpha`$, then $`\tau(g,\alpha)`$ can be any element of $`N`$ that maps $`\mathrm{col}(\beta)`$ to $`\mathrm{col}(g(\beta))`$, and for the neighbours $`\beta'\ne\beta`$ of $`\alpha`$ one can choose $`\sigma(g,\beta')`$ arbitrarily in $`\sigma(g,\beta)D_{\mathrm{col}(\alpha)}`$. All these elements map $`\mathrm{col}(\alpha)`$ to $`\mathrm{col}(g(\alpha))`$, so the construction continues. Every choice gives an element of $`G`$. In particular:

- (4.1) $`G`$ is transitive on the set of edges of $`T`$, and hence on $`A`$ and on $`B`$. The maps $`\sigma(\cdot,\beta):G_\beta\to F`$ and $`\tau(\cdot,\alpha):G_\alpha\to N`$ are surjective homomorphisms.

For an edge $`\{u,w\}`$ of $`T`$ let $`T_{u,w}`$ be the connected component of $`T`$ without this edge that contains $`w`$. Let $`R(u,w)`$ be the group of all $`g\in G`$ that fix all vertices outside $`T_{u,w}`$. Such a $`g`$ fixes $`w`$ too.

- (4.2) The image of $`R(\alpha,\beta)`$ under $`\sigma(\cdot,\beta)`$ is $`D_{\mathrm{col}(\alpha)}`$, and the image of $`R(\beta,\alpha)`$ under $`\tau(\cdot,\alpha)`$ is $`N_{\mathrm{col}(\beta)}`$.

For the first claim note that $`\sigma(g,\beta')=1`$ for the other neighbours $`\beta'`$ of $`\alpha`$, so that $`\sigma(g,\beta)\in D_{\mathrm{col}(\alpha)}`$ by (L). The extension property shows that all these values occur.

**Topology.** We give $`G`$ the topology of pointwise convergence on the countable set $`A\cup B`$.

**Lemma 4.** $`G`$ is a t.d.l.c.s.c. group, and the stabilisers $`G_\alpha`$ are compact and open. The action of $`G`$ on $`A`$ is faithful, and $`G`$ is a closed subdegree-finite subgroup of $`\mathrm{Sym}(A)`$, with the same topology.

*Proof.* The group $`G`$ is closed in $`\mathrm{Sym}(A\cup B)`$. To see this, let $`g_n\in G`$ converge to a permutation $`g`$. Then $`g`$ is an automorphism of $`T`$. For $`\beta\in B`$ and one neighbour $`\alpha`$ of $`\beta`$ the values $`\sigma(g_n,\beta)(\mathrm{col}(\alpha))`$ are constant for large $`n`$, so $`\sigma(g_n,\beta)`$ lies in one coset of a finite group. A subsequence is constant, and its value has the property that is required of $`\sigma(g,\beta)`$. Since this holds for each subsequence and $`\sigma(g,\beta)`$ is unique, $`\sigma(g_n,\beta)=\sigma(g,\beta)`$ for large $`n`$. The same is true for $`\tau`$, and so (L) holds for $`g`$.

We show that the orbits of $`G_\alpha`$ on $`A\cup B`$ are finite. Then $`G_\alpha`$ is compact. We use induction on the distance from $`\alpha`$. Let $`w`$ be a vertex whose orbit is finite, and let $`w'`$ be a neighbour of $`w`$ that is farther from $`\alpha`$. It suffices that the orbit of $`w'`$ under the stabiliser of $`w`$ in $`G_\alpha`$ is finite. This is clear if $`w\in A`$. If $`w\in B`$, then this stabiliser fixes the neighbour $`\alpha_1`$ of $`w`$ in the direction of $`\alpha`$. So it acts on the neighbours of $`w`$ through a subgroup of the finite group $`F_{\mathrm{col}(\alpha_1)}`$.

An element that fixes all vertices in $`A`$ fixes each $`\beta\in B`$ too, because $`\beta`$ is the only common neighbour of any two of its neighbours. So the action on $`A`$ is faithful. The homomorphism $`G\to\mathrm{Sym}(A)`$ is continuous and injective, and the stabilisers of points of $`A`$ in $`G`$ are compact and open. So it is a homeomorphism onto a closed subgroup. $`\square`$

**Lemma 5.** $`G_\alpha`$ is a maximal subgroup of $`G`$. So $`G`$ acts primitively on $`A`$, and $`G`$ is compactly generated.

*Proof.* Let $`L`$ be a subgroup of $`G`$ with $`G_\alpha\lt L`$, and let $`g\in L\setminus G_\alpha`$ and $`\alpha'=g(\alpha)\ne\alpha`$. Then $`G_{\alpha'}\le L`$. Let $`\beta`$ and $`\alpha''`$ be the second and the third vertex on the path from $`\alpha`$ to $`\alpha'`$, and let $`y=\mathrm{col}(\alpha)`$ and $`z=\mathrm{col}(\alpha'')`$. So $`y\ne z`$. Let $`I`$ be the image of $`L\cap G_\beta`$ under the homomorphism $`\sigma(\cdot,\beta):G_\beta\to F`$. By (4.1), $`I`$ contains the image $`F_y`$ of $`G_\alpha\cap G_\beta`$. The group $`R(\alpha'',\beta)`$ fixes $`\alpha'`$ and $`\beta`$. So it lies in $`L\cap G_\beta`$, and by (4.2) $`I`$ contains $`a_z`$. By Lemma 3(a), $`a_z\notin F_y`$. As $`F_y`$ is maximal in $`F`$, we get $`I=F`$. The kernel of $`\sigma(\cdot,\beta)`$ on $`G_\beta`$ fixes $`\alpha`$, so it is contained in $`L`$. Hence $`G_\beta\le L`$. So $`L`$ contains $`G_\alpha`$ and $`G_\beta`$, which act transitively on the neighbours of $`\alpha`$ and of $`\beta`$. As $`T`$ is connected, $`L`$ is transitive on the edges of $`T`$, and therefore on $`A`$. With $`G_\alpha\le L`$ this gives $`L=G`$.

So $`G`$ is primitive on $`A`$. We have $`G=\langle G_\alpha,g\rangle`$ for each $`g\in G\setminus G_\alpha`$, so $`G`$ is compactly generated. $`\square`$

**Lemma 6.** $`G`$ is topologically simple and not discrete. So $`G\in\mathcal S`$.

*Proof.* For each finite set of vertices there is an edge $`\{\alpha,\beta\}`$ such that $`T_{\alpha,\beta}`$ does not meet the set. As $`R(\alpha,\beta)\ne\{1\}`$ by (4.2), $`G`$ is not discrete.

*Step 1. The groups $`R(u,w)`$ generate a dense subgroup of $`G`$.* Let $`J`$ be the closure of the group that they generate, and let $`\beta\in B`$. Let $`V`$ be the kernel of $`\sigma(\cdot,\beta)`$ on $`G_\beta`$. Each $`g\in V`$ fixes all neighbours $`\alpha`$ of $`\beta`$. It is the product of the elements $`g_\alpha`$ that agree with $`g`$ on $`T_{\beta,\alpha}`$ and are trivial elsewhere. We have $`g_\alpha\in R(\beta,\alpha)`$, because the local actions of $`g_\alpha`$ agree with those of $`g`$ at $`\beta`$ and on $`T_{\beta,\alpha}`$. The finite partial products converge to $`g`$. So $`V\le J`$. By (4.2) and (F3) the image of $`J\cap G_\beta`$ under $`\sigma(\cdot,\beta)`$ is $`F`$. So $`G_\beta\le J`$. By (4.2) the image of $`J\cap G_\alpha`$ under $`\tau(\cdot,\alpha)`$ contains all $`N_j`$ with $`j\in M`$, so it is $`N`$. Hence $`J`$ is transitive on the edges of $`T`$ and contains $`G_\beta`$. So $`J=G`$.

*Step 2. Hyperbolic elements.* Let $`H\ne\{1\}`$ be a closed normal subgroup of $`G`$. If $`H`$ fixes a vertex, then by (4.1) it fixes all of $`A`$ or all of $`B`$, and $`H`$ is trivial, a contradiction. The elements of $`G`$ preserve $`A`$ and $`B`$. So if $`H`$ has no hyperbolic element, then $`H`$ fixes exactly one end of $`T`$ ([Tits](https://doi.org/10.1007/978-3-642-49197-2_18)). This end is fixed by $`G`$, and so $`G_\beta`$ fixes the neighbour of $`\beta`$ in its direction. This contradicts (4.1). So $`H`$ contains a hyperbolic element $`h`$. Let $`\ell`$ be its axis.

*Step 3. $`H`$ contains all groups $`R(u,w)`$.* There is $`\beta\in B`$ that is not in $`T_{u,w}`$. Let $`y_0`$ be the colour of the neighbour of $`\beta`$ in the direction of $`T_{u,w}`$. Since $`G`$ is transitive on $`B`$, we may conjugate $`h`$ and assume that $`\ell`$ passes through $`\beta`$. Let $`y_1,y_2`$ be the colours of the neighbours of $`\beta`$ on $`\ell`$. As $`F`$ is transitive on $`Y`$, there is $`f\in F`$ with $`f^{-1}(y_0)\notin\{y_1,y_2\}`$. We conjugate $`h`$ by an element of $`G_\beta`$ with image $`f`$ and can assume that $`y_0\notin\{y_1,y_2\}`$. Then $`\ell`$ does not meet $`T_{u,w}`$, and all vertices of $`T_{u,w}`$ have the same projection to $`\ell`$. So the subtrees $`h^n(T_{u,w})`$ with $`n\in\mathbb Z`$ are pairwise disjoint. Let $`r\in R(u,w)`$. The elements $`h^nrh^{-n}`$ with $`n\ge0`$ have disjoint supports, so their product $`r'`$ exists as a limit of finite products, and it lies in $`G`$ because $`G`$ is closed. We get $`r'=r\cdot hr'h^{-1}`$. Hence $`r=r'hr'^{-1}h^{-1}`$ lies in $`H`$.

By Step 1 and Step 3, $`H=G`$. $`\square`$

## 5. A group with dihedral local actions

Let $`\mathcal T`$ be the tree in which each vertex has countably infinitely many neighbours, with a colouring of the edges by $`\mathbb Z`$ such that at each vertex every colour occurs exactly once. Let $`\Delta`$ be as in Lemma 3(c), and let $`\tilde\Delta`$ be the group of all isometries of $`\mathbb Z`$. It is generated by all maps $`n\mapsto m-n`$ with $`m\in\mathbb Z`$. Let $`\tilde U`$ be the group of all automorphisms $`h`$ of $`\mathcal T`$ that preserve the bipartition of the vertex set and have the following property. For each vertex $`v`$ there is $`s(h,v)\in\tilde\Delta`$ such that $`h`$ maps the edge of colour $`i`$ at $`v`$ to the edge of colour $`s(h,v)(i)`$ at $`h(v)`$. Let $`U`$ be the group of all $`h\in\tilde U`$ with $`s(h,v)\in\Delta`$ for all $`v`$. Both groups have the topology of pointwise convergence on the vertices. As in Lemma 4, they are t.d.l.c.s.c. groups, and the stabilisers of edges are compact and open.

Elements of $`U`$ can be constructed step by step: $`h(v)`$ and $`s(h,v)\in\Delta`$ are arbitrary for one vertex $`v`$ (with $`h(v)`$ in the class of $`v`$), and if $`v`$ and $`w`$ are joined by an edge of colour $`i`$, then $`s(h,w)`$ can be any element of $`s(h,v)\Delta_i=s(h,v)\{1,r_i\}`$. The same holds for $`\tilde U`$ and $`\tilde\Delta`$. We have $`\tilde\Delta_i=\{1,r_i\}=\Delta_i`$ for $`i\in\mathbb Z`$.

**Lemma 7.** For each edge $`e`$ of $`\mathcal T`$ we have $`\tilde U_e=U_e`$. Let $`U^+`$ be the group generated by all $`U_e`$. Then $`U^+`$ is an open normal subgroup of $`\tilde U`$, and $`U_v\le U^+`$ for each vertex $`v`$.

*Proof.* Let $`h\in\tilde U_e`$, let $`i`$ be the colour of $`e`$ and let $`v`$ be an end of $`e`$. Then $`h`$ fixes $`v`$, and $`s(h,v)\in\tilde\Delta_i\subseteq\Delta`$. If $`s(h,v')\in\Delta`$ and $`w'`$ is joined to $`v'`$ by an edge of colour $`j`$, then $`s(h,w')\in s(h,v')\tilde\Delta_j\subseteq\Delta`$. So $`h\in U`$. This proves the first claim, and $`U^+`$ is normal in $`\tilde U`$. The image of $`U_v\cap U^+`$ under the homomorphism $`s(\cdot,v):U_v\to\Delta`$ contains all $`r_i`$, so it is $`\Delta`$. The kernel fixes all edges at $`v`$ and lies in $`U^+`$. So $`U_v\le U^+`$. $`\square`$

**Lemma 8.** $`U^+`$ is topologically simple, not discrete and not compactly generated.

*Proof.* The group $`U`$ has the independence property (P): if $`h\in U`$ fixes a path $`C`$ pointwise, then for each vertex $`x`$ of $`C`$ the permutation that agrees with $`h`$ on the vertices whose projection to $`C`$ is $`x`$, and that fixes all other vertices, lies in $`U`$. Indeed its local action at $`x`$ is $`s(h,x)`$.

Let $`\mathcal T_1`$ be a non-empty subtree that is invariant under $`U^+`$, and suppose that $`\mathcal T_1\ne\mathcal T`$. Then there is an edge $`\{v,w\}`$ with $`v\in\mathcal T_1`$ and $`w\notin\mathcal T_1`$. By Lemma 7 there is $`g\in U^+`$ with $`g(w)=w`$ and $`g(v)\ne v`$. As $`\mathcal T_1`$ lies in the component of $`\mathcal T\setminus\{w\}`$ that contains $`v`$, the subtrees $`g(\mathcal T_1)`$ and $`\mathcal T_1`$ are disjoint, a contradiction. So $`U^+`$ preserves no proper non-empty subtree. The group $`U_v`$ fixes no neighbour of $`v`$, so $`U`$ fixes no end. By Tits' theorem $`U^+`$ is simple or trivial. It is not discrete, since for each finite set of vertices there is a non-trivial element of $`U`$ that fixes the set and an edge.

The group $`U^+`$ acts without inversions and is generated by vertex stabilisers. So the quotient graph $`\mathcal T/U^+`$ is a tree. The stabiliser of $`v`$ in $`U^+`$ is $`U_v`$, which acts on the edges at $`v`$ as $`\Delta`$ does on $`\mathbb Z`$, with two orbits. So each vertex of $`\mathcal T/U^+`$ has exactly two neighbours, and $`\mathcal T/U^+`$ is an infinite path. Suppose that $`U^+`$ is generated by a compact set $`C`$. The orbit $`Cv`$ is finite. Let $`\Lambda`$ be a finite subtree that contains $`v`$ and $`Cv`$. Then $`U^+\Lambda`$ is an invariant subtree. So it is $`\mathcal T`$, and $`\mathcal T/U^+`$ is finite, a contradiction. $`\square`$

**Lemma 9.** The group $`U^+`$ has a compactly generated, non-compact open subgroup $`H`$ with closed normal subgroups $`M_0\le H^+`$ such that $`M_0`$ is compact, $`H^+`$ is open in $`H`$ and $`H^+/M_0\cong U^+`$.

*Proof.* All elements of $`\Delta`$ preserve the parity of integers. So $`U`$ maps edges with even colours to edges with even colours. Let $`\mathcal T_0`$ be a connected component of the graph formed by all vertices and all edges with even colours, and let $`H`$ be the group of all $`h\in U^+`$ with $`h(\mathcal T_0)=\mathcal T_0`$. For each vertex $`v`$ of $`\mathcal T_0`$ we have $`U_v\le H`$. So $`H`$ is open.

Let $`e=\{v,w\}`$ be an edge of $`\mathcal T_0`$. The groups $`U_v`$ and $`U_w`$ act transitively on the edges with even colours at $`v`$ and at $`w`$. So $`\langle U_v,U_w\rangle`$ is transitive on the edges of $`\mathcal T_0`$. The stabiliser $`H_e`$ fixes $`v`$, because $`H`$ preserves the bipartition. So $`H=\langle U_v,U_w\rangle`$. The group $`U_v`$ is an extension of a compact group by the finitely generated group $`\Delta`$. Hence $`H`$ is compactly generated. It is not compact, because it has infinite orbits on the vertices.

Rename the colours of $`\mathcal T_0`$ by $`2i\mapsto i`$. Then $`\mathcal T_0`$ becomes a copy of $`\mathcal T`$, and the action of $`\Delta`$ on the even numbers becomes the action of $`\tilde\Delta`$ on $`\mathbb Z`$, because $`r_i`$ becomes $`n\mapsto i-n`$. So the restriction to $`\mathcal T_0`$ is a continuous homomorphism $`\rho:H\to\tilde U`$, where $`\tilde U`$ now acts on $`\mathcal T_0`$. Its kernel $`M_0`$ fixes an edge, so it is compact. Let $`e`$ be an edge of $`\mathcal T_0`$ and let $`h\in\tilde U_e`$. There is an element $`g\in U`$ that extends $`h`$: on $`\mathcal T_0`$ the local actions of $`g`$ are the elements of $`\Delta`$ that correspond to those of $`h`$, and at a vertex outside $`\mathcal T_0`$ the local action of $`g`$ is the one at the nearest vertex of $`\mathcal T_0`$. We have $`g\in U_e\le U^+`$, and so $`g\in H`$. Hence $`\tilde U_e\le\rho(H)`$ for each edge $`e`$ of $`\mathcal T_0`$. By Lemma 7, for the tree $`\mathcal T_0`$, the group $`\rho(H)`$ contains the open normal subgroup $`U^+`$ of $`\tilde U`$. Let $`H^+=\rho^{-1}(U^+)`$. This is an open normal subgroup of $`H`$ that contains $`M_0`$. The homomorphism $`H^+\to U^+`$ is surjective, and it is open because $`H^+`$ is σ-compact. $`\square`$

**Lemma 10.** $`U^+`$ is not elementary.

*Proof.* Let $`H`$, $`H^+`$ and $`M_0`$ be as in Lemma 9, and suppose that $`U^+`$ is elementary. Then $`H`$ is elementary and $`\xi(H)\le\xi(U^+)`$ by (R2). Let $`R'=\mathrm{Res}(H)`$. As $`H^+`$ is open and normal, $`R'\le H^+`$. The image of $`R'`$ in $`H^+/M_0\cong U^+`$ is closed and normal, because $`M_0`$ is compact. So it is $`\{1\}`$ or $`U^+`$. If it is $`U^+`$, then $`\xi(U^+)\le\xi(R')\lt\xi(H)\le\xi(U^+)`$ by (R2) and (R1), a contradiction. So $`R'\le M_0`$, and $`R'`$ is compact. By (D), $`H/R'`$ has a compact open normal subgroup. Its preimage $`W`$ is a compact open normal subgroup of $`H`$. The image of $`W\cap H^+`$ in $`U^+`$ is compact, open and normal. It is not trivial, because $`U^+`$ is not discrete. So it is $`U^+`$, and $`U^+`$ is compact. This contradicts Lemma 8. $`\square`$

**Proposition 11.** $`U`$ is not $`\mathcal S`$-well-founded.

*Proof.* Suppose that $`U`$ is $`\mathcal S`$-well-founded. By (W2), $`U^+`$ and the group $`H`$ of Lemma 9 are $`\mathcal S`$-well-founded and

```math
\xi^{\mathcal S}(H)\le\xi^{\mathcal S}(U^+). \tag{5.1}
```

Let $`R=\mathrm{Res}_\omega(H)`$. The group $`H/H^+`$ is discrete and countable, so it is elementary of finite rank, and $`R\le H^+`$. The image of $`R`$ in $`H^+/M_0\cong U^+`$ is closed and normal. Suppose that it is trivial. Then $`R\le M_0`$, and $`U^+`$ is isomorphic to a quotient of the closed subgroup $`H^+/R`$ of the elementary group $`H/R`$. This contradicts Lemma 10. So the image is $`U^+`$, and

```math
R/(R\cap M_0)\cong U^+ . \tag{5.2}
```

We claim that $`R`$ has no closed normal subgroup $`N_0`$ with $`R/N_0\in\mathcal S\setminus\mathcal E`$. Suppose that $`N_0`$ is such a subgroup. The image of $`R\cap M_0`$ in the topologically simple group $`R/N_0`$ is compact and normal. It is trivial, because $`R/N_0`$ is not elementary and hence not compact. So $`R\cap M_0\le N_0\lt R`$. Since $`U^+`$ is topologically simple, (5.2) gives $`N_0=R\cap M_0`$ and $`R/N_0\cong U^+`$. But $`U^+`$ is not compactly generated, a contradiction.

So the subgroup $`H_0`$ in (W1) is $`R`$, and $`\xi^{\mathcal S}(R)\lt\xi^{\mathcal S}(H)`$. By (5.2) and (W3), $`\xi^{\mathcal S}(U^+)\le\xi^{\mathcal S}(R)`$. Together we get $`\xi^{\mathcal S}(U^+)\lt\xi^{\mathcal S}(H)`$, which contradicts (5.1). $`\square`$

## 6. Proof of Theorem 1

**(a)** By Lemmas 4, 5 and 6, $`G`$ is a primitive closed subdegree-finite group of permutations of $`A`$, and it belongs to $`\mathcal S`$. We show that an open subgroup $`K`$ of $`G`$ has $`U`$ as a quotient. By (W2), (W3) and Proposition 11, $`G`$ is then not $`\mathcal S`$-well-founded.

Let $`Y'\subseteq Y`$ and $`X`$ be as in Lemma 3(c), and let $`1,2\in M`$ be the two opposite faces from Section 4. Let $`\beta_0\in B`$ be a vertex of colour 1, and let $`T'`$ be the connected component that contains $`\beta_0`$ of the subgraph of $`T`$ that is induced on the vertices with colours in $`Y'\cup\{1,2\}`$. So $`T'`$ is a subtree. The neighbours in $`T'`$ of a vertex $`\beta\in B\cap T'`$ are those with colours in $`Y'`$, and each $`\alpha\in A\cap T'`$ has exactly two neighbours in $`T'`$, with the colours 1 and 2. Let $`K`$ be the group of all $`g\in G`$ such that $`g(T')=T'`$, $`\mathrm{col}(g(\beta))=\mathrm{col}(\beta)`$ and $`\sigma(g,\beta)\in X`$ for all $`\beta\in B\cap T'`$.

*$`K`$ is open.* Let $`V`$ be the group of all $`g\in G`$ with $`g(\beta_0)=\beta_0`$ and $`\sigma(g,\beta_0)=1`$. It is the pointwise stabiliser of finitely many vertices, because the finite group $`F_y`$ acts faithfully on $`Y`$. So $`V`$ is open. We show that $`V\le K`$. Let $`g\in V`$. By induction on the distance from $`\beta_0`$ we show for all $`\beta\in B\cap T'`$ that $`g(\beta)\in T'`$, $`\mathrm{col}(g(\beta))=\mathrm{col}(\beta)`$ and $`\sigma(g,\beta)\in X`$. This is true for $`\beta_0`$. Suppose that it is true for $`\beta`$, let $`\alpha`$ be a neighbour of $`\beta`$ in $`T'`$ with colour $`y\in Y'`$, and let $`\beta'`$ be the other neighbour of $`\alpha`$ in $`T'`$. The colour of $`g(\alpha)`$ is $`\sigma(g,\beta)(y)\in Y'`$, so $`g(\alpha)\in T'`$. The element $`\tau(g,\alpha)`$ fixes the colour of $`\beta`$, which is 1 or 2. So it lies in $`N_1=N_2`$ and fixes the colour of $`\beta'`$ too. Therefore $`g(\beta')\in T'`$ has the same colour as $`\beta'`$. By (L), $`\sigma(g,\beta')\in\sigma(g,\beta)D_y`$, and $`D_y=X_y\le X`$ by Lemma 3(c). This completes the induction. The same is true for $`g^{-1}`$, so $`g(T')=T'`$ and $`g\in K`$.

*$`K`$ maps onto $`U`$.* Let $`\mathcal T`$ be the tree with the vertex set $`B\cap T'`$, in which two vertices are joined by an edge if they have a common neighbour in $`T'`$. The edges of $`\mathcal T`$ correspond to the elements of $`A\cap T'`$. We colour them by the elements of $`Y'`$, and with the bijection of Lemma 3(c) by the elements of $`\mathbb Z`$. Then $`\mathcal T`$ is the tree of Section 5. The colours 1 and 2 are the bipartition of its vertex set. The group $`K`$ acts on $`\mathcal T`$, and this gives a continuous homomorphism $`K\to U`$, with $`s(g,\beta)=\sigma(g,\beta)|_{Y'}`$. We show that it is surjective. Let $`h\in U`$. Then $`h`$ gives an automorphism of $`T'`$. For $`\beta\in B\cap T'`$ let $`\sigma(g,\beta)\in X`$ be the element that acts on $`Y'`$ as $`s(h,\beta)`$. If $`\beta`$ and $`\beta'`$ are the neighbours in $`T'`$ of $`\alpha`$, and $`y=\mathrm{col}(\alpha)`$, then $`\sigma(g,\beta)`$ and $`\sigma(g,\beta')`$ both map $`y`$ to $`\mathrm{col}(h(\alpha))`$. So $`\sigma(g,\beta)^{-1}\sigma(g,\beta')\in X_y=D_y`$, and (L) holds for this pair. By the extension property, with $`\tau(g,\alpha)=1`$ for $`\alpha\in A\cap T'`$, there is an element $`g\in G`$ with these local actions that agrees with $`h`$ on $`T'`$. So $`g\in K`$ is a preimage of $`h`$.

Since $`K`$ is σ-compact, the homomorphism $`K\to U`$ is open, and $`U`$ is a quotient of $`K`$ by a closed normal subgroup. This proves (a).

**(b)** The group $`G\wr C_2=(G\times G)\rtimes C_2`$ acts on $`A\times A`$. This action is primitive, because $`G`$ is primitive and not regular on $`A`$ ([Dixon and Mortimer](https://doi.org/10.1007/978-1-4612-0731-3), Lemma 2.7A). The stabiliser of $`(\alpha,\alpha)`$ is $`G_\alpha\wr C_2`$. It is compact and open, so $`G\wr C_2`$ is closed and subdegree-finite. The group $`G\times G`$ is a direct product of two non-compact, compactly generated groups. So it has one end, and so does $`G\wr C_2`$, in which it has index 2. If $`G\wr C_2`$ were $`\mathcal S`$-well-founded, then by (W2) and (W3) the open subgroup $`G\times G`$ and its quotient $`G`$ would be $`\mathcal S`$-well-founded, in contradiction to (a). $`\blacksquare`$

## 7. Remarks

1. The group $`G`$ has infinitely many ends, because it acts on $`T`$ with compact edge stabilisers. Theorem 1 does not cover the groups that are one-ended and in $`\mathcal S`$. In view of [Smith's structure theorem](https://arxiv.org/abs/1910.13624), Reid regards them as the base case. Our method does not reach them, because every group that acts on a tree as $`G`$ does has infinitely many ends.
2. By Reid's Theorem 1.7, groups acting on trees with property (P) are $`\mathcal S`$-well-founded if the local actions are $`\mathcal S`$-well-founded, primitive and not regular. The group $`G`$ does not have property (P), because of (L).
3. If $`D\ne\{1\}`$ is a normal $`p`$-subgroup of the point stabiliser of a *finite* primitive group and fixes only one point, then any two conjugates of $`D`$ are conjugate in the group that they generate. This follows from Sylow's theorem. So Lemma 3(c) has no analogue for finite groups $`F`$ with such $`D`$, and here an infinite group $`F`$ is used.
