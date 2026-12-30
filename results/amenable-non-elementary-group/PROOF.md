# An amenable locally compact group that is not elementary

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. Result

A *t.d.l.c.s.c. group* is a totally disconnected, locally compact, second countable Hausdorff group. [Wesolek's class](https://arxiv.org/abs/1405.4851) $`\mathcal E`$ of *elementary* groups is the smallest class of t.d.l.c.s.c. groups that contains the second countable profinite groups and the countable discrete groups and is closed under group extensions, closed subgroups, Hausdorff quotients and directed unions of open subgroups.

**Theorem 1.** For every prime $`p`$ there is a compactly generated amenable t.d.l.c.s.c. group that has a pro-$`p`$ compact open subgroup and is not elementary.

This answers two versions of a question of P. Wesolek.

- [Problem 9.6 of Caprace and Monod](https://arxiv.org/pdf/1801.05187#page=8): "Let $`G`$ be an amenable second countable tdlc group. Must $`G`$ be elementary?" The answer is no.
- [Problem 19.107 of the Kourovka Notebook](https://arxiv.org/abs/1401.0300): let $`\mathcal{AE}`$ be the smallest class of locally compact groups that contains the compact groups and the discrete amenable groups and is closed under closed subgroups, Hausdorff quotients, directed unions of open subgroups, and group extensions. "Is every amenable locally compact group an element of $`\mathcal{AE}`$?" The answer is no, by Theorem 1 and the next statement.

**Proposition 2.** Every t.d.l.c.s.c. group in $`\mathcal{AE}`$ is elementary.

The notes under both problems say that a compactly generated, topologically simple, non-discrete amenable t.d.l.c. group would settle the question. We do not know whether such a group exists. Theorem 1 gives a relation to [Problem 9.2 of Caprace and Monod](https://arxiv.org/pdf/1801.05187#page=8), which is also Problem 19.70 of the Kourovka Notebook. Let $`\mathcal S`$ be the class of non-discrete, compactly generated, topologically simple t.d.l.c. groups. Problem 9.2 asks whether every non-elementary t.d.l.c.s.c. group $`G`$ has closed subgroups $`K\trianglelefteq H`$ with $`H/K\in\mathcal S`$.

**Corollary 3.** Either Problem 9.2 has a negative answer, or for every prime $`p`$, $`\mathcal S`$ contains an amenable group with a pro-$`p`$ compact open subgroup.

*Proof.* Take $`G`$ from Theorem 1. If $`H/K\in\mathcal S`$ for closed subgroups $`K\trianglelefteq H`$ of $`G`$, then $`H/K`$ is amenable and has a pro-$`p`$ compact open subgroup. $`\square`$

**Method.** The proof has two parts. In Sections 3 to 6 we construct, for every countable ordinal $`\alpha`$, an elementary group of decomposition rank at least $`\alpha`$ that is amenable. The construction is the one in A. Henriksson's preprint [*Elementary totally disconnected locally compact groups of arbitrarily large countable decomposition rank*](https://doi.org/10.5281/zenodo.24958276) of 8 December 2026. We change one step (Lemma 7), so that amenability is visible, and we prove everything that we use. In Section 7 we show with the Kunen–Martin theorem that the ranks would be bounded by a countable ordinal if all amenable t.d.l.c.s.c. groups were elementary. The second part follows an idea of [Wesolek and Williams](https://arxiv.org/abs/1410.0975), who used descriptive set theory to show without a construction that some finitely generated amenable group is not elementary amenable. So Theorem 1 is a pure existence statement, and we do not describe a specific group.

## 2. Facts that we use

For a topological group $`G`$ let $`\mathrm{Res}(G)`$ be the intersection of all open normal subgroups of $`G`$. The *decomposition rank* $`\xi`$ assigns to every elementary group a countable ordinal, with $`\xi(\{1\})=1`$. We use the following facts.

- (R1) If $`G\ne\{1\}`$ is elementary and is the union of an increasing sequence $`O_1\le O_2\le\dots`$ of compactly generated open subgroups, then $`\xi(G)=\sup_i\xi(\mathrm{Res}(O_i))+1`$. In particular, $`\xi(\mathrm{Res}(O))\lt\xi(G)`$ for every compactly generated open subgroup $`O`$ of $`G`$.
- (R2) If $`G`$ is elementary, then $`\xi(H)\le\xi(G)`$ for all closed subgroups $`H`$ of $`G`$ and $`\xi(G/N)\le\xi(G)`$ for all closed normal subgroups $`N`$ of $`G`$.
- (E1) If $`G`$ is elementary, $`H`$ is a t.d.l.c.s.c. group and there is a continuous injective homomorphism $`H\to G`$, then $`H`$ is elementary.
- (E2) If $`H`$ is elementary, $`G`$ is a t.d.l.c.s.c. group and there is a continuous injective homomorphism $`H\to G`$ with dense normal image, then $`G`$ is elementary.

References: (R1) is Lemma 4.12, (E1) is Theorem 1.3(2) and (E2) is Theorem 1.4 of [Wesolek's paper](https://arxiv.org/abs/1405.4851). (R2) is Proposition 3.5 of [Reid and Wesolek](https://arxiv.org/abs/1601.07317).

Let $`\mathcal A`$ be the class of all elementary groups that are amenable. Compact groups and discrete amenable groups are amenable, and amenability passes to closed subgroups, quotients, extensions and directed unions of open subgroups. So $`\mathcal A`$ contains the second countable profinite groups and the countable discrete amenable groups and has the same closure properties as $`\mathcal E`$.

A *pair* $`(G,K)`$ consists of a t.d.l.c.s.c. group $`G`$ and a compact open subgroup $`K`$ of $`G`$. For a countable set $`I`$ let $`\prod'_I(G,K)`$ be the restricted product, that is, the group of all functions $`I\to G`$ with values in $`K`$ at all but finitely many points, where $`K^I`$ is a compact open subgroup with the product topology. It is a t.d.l.c.s.c. group. It is the directed union of the open subgroups $`G^E\times K^{I\setminus E}`$ for finite $`E\subseteq I`$. So $`G\in\mathcal A`$ implies $`\prod'_I(G,K)\in\mathcal A`$.

**Fact 4** ([Bourbaki, *General Topology*, Chapter III, §1.2](https://doi.org/10.1007/978-3-642-61701-0)). Let $`P`$ be a group with a generating set $`\Sigma=\Sigma^{-1}`$, and let $`K\le P`$ be a subgroup with a Hausdorff group topology. Suppose that for each $`s\in\Sigma`$ there is an open subgroup $`O_s`$ of $`K`$ with $`sO_ss^{-1}\subseteq K`$ such that $`x\mapsto sxs^{-1}`$ is a continuous map $`O_s\to K`$. Then $`P`$ has a unique group topology for which $`K`$ is an open subgroup with the given topology.

## 3. Split inclusions

A *split inclusion* $`(H,U)\to(G,K)`$ of pairs is a closed topological embedding $`H\to G`$, which we write as an inclusion, together with a continuous homomorphism $`r:K\to U`$ such that $`r|_U=\mathrm{id}`$, $`H\cap K=U`$ and $`H`$ normalises $`D=\ker r`$. Then $`K=D\rtimes U`$, and $`KH=DH=D\rtimes H`$ is an open subgroup of $`G`$. Let $`\pi:KH\to H`$ be the projection with kernel $`D`$. It extends $`r`$, so $`\pi(kh)=r(k)h`$ for $`k\in K`$ and $`h\in H`$. It is continuous because it is continuous on $`K`$.

- (S1) If $`h\in H`$ normalises $`U`$, then $`h`$ normalises $`K`$, because $`hDUh^{-1}=DU`$.
- (S2) If $`U`$ is not normal in $`H`$, then $`K`$ is not normal in $`G`$, because $`H\cap K=U`$.
- (S3) *Split inclusions $`(H,U)\to(G,K)`$ and $`(G,K)\to(M,N)`$ with retractions $`r:K\to U`$ and $`s:N\to K`$ compose to a split inclusion with retraction $`r\circ s`$.* Indeed $`H\cap N=H\cap(G\cap N)=H\cap K=U`$, and the kernel of $`r\circ s`$ is $`(\ker s)(\ker r)`$, since $`s`$ is the identity on $`K`$. The group $`H`$ normalises both factors.

**Lemma 5 (completion).** Let $`(H_i,U_i)\to(H_{i+1},U_{i+1})`$, $`i\ge0`$, be split inclusions with $`H_i\in\mathcal A`$. There are a pair $`(L,V)`$ with $`L\in\mathcal A`$ and split inclusions $`(H_i,U_i)\to(L,V)`$, compatible with the given ones, such that $`L=\bigcup_iVH_i`$. If all $`U_i`$ are pro-$`p`$, then $`V`$ is pro-$`p`$.

*Proof.* For $`j\ge i`$ let $`r_{ji}:U_j\to U_i`$ be the retraction of the composite split inclusion, and let $`\pi_{ji}:U_jH_i\to H_i`$ be the projection that extends it. Then $`r_{ji}r_{kj}=r_{ki}`$ for $`k\ge j\ge i`$. Let $`V=\lim_{\leftarrow} U_j`$ be the inverse limit with respect to the maps $`r_{ji}`$. This is a second countable profinite group, and it is pro-$`p`$ if all $`U_j`$ are.

Fix $`i`$. For $`k\ge j\ge i`$ the projection $`U_kH_j\to H_j`$ maps $`U_kH_i`$ onto $`U_jH_i`$ by $`uh\mapsto r_{kj}(u)h`$. Let $`L_i=\lim_{\leftarrow,\,j\ge i}U_jH_i`$ with respect to these homomorphisms, with the topology from the product $`\prod_{j\ge i}H_j`$. Its elements are sequences $`x=(x_j)_{j\ge i}`$. The map $`x\mapsto x_i`$ is a continuous homomorphism $`L_i\to H_i`$. It is the identity on the constant sequences $`(h)_{j\ge i}`$ with $`h\in H_i`$, which form a closed subgroup isomorphic to $`H_i`$. Its kernel is $`D_i=\lim_{\leftarrow,\,j\ge i}\ker r_{ji}`$, a compact group. So $`L_i=D_i\rtimes H_i`$ as a topological group. The preimage of $`U_i`$ in $`L_i`$ consists of the sequences with $`x_j\in(\ker r_{ji})U_i=U_j`$ for all $`j`$, so it is $`V`$. Hence $`V`$ is compact and open in $`L_i`$, and $`L_i=VH_i`$. As an extension of a compact group by $`H_i`$, the group $`L_i`$ is in $`\mathcal A`$.

If we omit the entry $`x_i`$ of $`x\in L_i`$, we get an element of $`L_{i+1}`$. This is an injective homomorphism $`L_i\to L_{i+1}`$, since $`x_i=\pi_{i+1,i}(x_{i+1})`$. It is the identity on the common open subgroup $`V`$, so it is an isomorphism onto an open subgroup. It maps constant sequences to constant sequences. Let $`L=\bigcup_iL_i`$, where all $`L_i`$ are open. Then $`L\in\mathcal A`$. The group $`H_i`$ is closed in $`L_i`$ and so in $`L`$. We have $`H_i\cap V=U_i`$. The map $`V\to U_i`$, $`x\mapsto x_i`$, is a retraction with kernel $`D_i`$, which $`H_i`$ normalises. So we have split inclusions $`(H_i,U_i)\to(L,V)`$. They are compatible with the given ones because $`r_{i+1,i}(x_{i+1})=x_i`$. $`\square`$

## 4. The rank increases

**Lemma 6.** Let $`(H,U)`$ be a pair such that $`H\in\mathcal A`$ is compactly generated and $`U`$ is not normal in $`H`$. There are a pair $`(S,K)`$ with $`S\in\mathcal A`$, a split inclusion $`(H,U)\to(S,K)`$ and an element $`t\in S`$ that normalises $`K`$ such that $`S=\langle K,H,t\rangle`$ and $`\xi(S)\ge\xi(H)+1`$. If $`U`$ is pro-$`p`$, then $`K`$ is pro-$`p`$.

*Proof.* *The tree.* Let $`X=H/U`$, a countable set on which $`H`$ acts, and let $`o=U\in X`$. For $`j\in\mathbb Z`$ a *vertex* of height $`j`$ is a sequence $`(x_i)_{i\gt j}`$ in $`X`$ with $`x_i=o`$ for all large $`i`$. Let $`\mathcal V`$ be the countable set of all vertices. For a vertex $`v`$ of height $`j`$ and $`x\in X`$ let $`v[x]`$ be the vertex of height $`j-1`$ that extends $`v`$ by the entry $`x_j=x`$. We say that a vertex $`w`$ is *below* $`v`$ if it extends $`v`$ and $`w\ne v`$. Let $`a_j`$ be the vertex of height $`j`$ with all entries $`o`$. So $`a_{j-1}=a_j[o]`$, and every vertex is below $`a_m`$ for all large $`m`$.

*The group $`P`$.* A *family* is a map $`h:\mathcal V\to H`$, $`v\mapsto h_v`$, with $`h_v\in U`$ for all but finitely many $`v`$. It defines a permutation $`\sigma_h`$ of $`\mathcal V`$ that preserves heights, by

```math
\sigma_h(a_m)=a_m\ \text{ for all large }m,\qquad \sigma_h(v[x])=\sigma_h(v)[h_vx].
```

This is consistent, because $`h_{a_m}\in U`$ fixes $`o`$ for all large $`m`$. The vertex $`\sigma_h(v)`$ depends only on the labels of $`h`$ at the vertices above $`v`$. For families $`g,h`$ let

```math
(gh)_v=g_{\sigma_h(v)}\,h_v. \tag{1}
```

This is a family. The rule for $`v[x]`$ gives $`\sigma_{gh}=\sigma_g\sigma_h`$, and so the product is associative. The family with all labels 1 is the identity, and $`(h^{-1})_{\sigma_h(v)}=h_v^{-1}`$ defines an inverse. So the families form a group $`P`$. Let $`K\le P`$ be the subgroup of all families with labels in $`U`$. The elements of $`\sigma_K`$ fix all $`a_j`$.

For $`v\in\mathcal V`$ and $`h\in H`$ let $`\iota_v(h)`$ be the family with label $`h`$ at $`v`$ and label 1 elsewhere. It moves only vertices below $`v`$. So $`\iota_v`$ is an injective homomorphism. Write $`H_v=\iota_v(H)`$ and $`U_v=\iota_v(U)`$. By (1) the following rules hold.

- (T1) If the family $`g`$ has label 1 at $`v`$ and at all vertices below $`v`$, then $`g\,\iota_v(h)\,g^{-1}=\iota_{\sigma_g(v)}(h)`$.
- (T2) If $`k\in K`$ and $`\sigma_k(v)=v`$, then $`\iota_v(h)\,k\,\iota_v(h)^{-1}`$ has the label $`hk_vh^{-1}`$ at $`v`$ and the label $`k_{w'}`$ with $`w'=\sigma_{\iota_v(h)}^{-1}(w)`$ at each $`w\ne v`$.
- (T3) The family $`\iota_{\sigma_h(v)}(h_v^{-1})\,h`$ has label 1 at $`v`$ and the same labels as $`h`$ elsewhere.

For (T1), let $`w'=\sigma_g^{-1}(w)`$. The label of the left side at $`w`$ is $`g_{\sigma(w')}\,\iota_v(h)_{w'}\,g_{w'}^{-1}`$ with $`\sigma=\sigma_{\iota_v(h)}`$. This is $`h`$ if $`w'=v`$. It is 1 if $`w'`$ is below $`v`$, because then $`\sigma(w')`$ is below $`v`$ too, and it is 1 for all other $`w'`$, because then $`\sigma(w')=w'`$. By (T3), $`P`$ is generated by $`K`$ and the groups $`H_v`$.

*The topology.* Give $`K=U^{\mathcal V}`$ the product topology. For $`k\in K`$ the vertex $`\sigma_k(v)`$ depends on finitely many labels of $`k`$ and is a locally constant function of them. So $`K`$ is a second countable profinite group. By (T2) the hypothesis of Fact 4 holds for $`s=\iota_v(h)`$ with $`O_s=\{k\in K:\sigma_k(v)=v,\ k_v\in U\cap h^{-1}Uh\}`$. Hence $`P`$ is a totally disconnected locally compact group with $`K`$ as a compact open subgroup. By (T3), and since $`H/U`$ is countable, $`P`$ is generated by $`K`$ and countably many elements. So $`P`$ is σ-compact, $`P/K`$ is countable, and $`P`$ is second countable. Each $`\iota_v`$ is a closed embedding, as it is one on $`U`$ and $`H_v\cap K=U_v`$. In the same way $`(h,h')\mapsto\iota_v(h)\iota_w(h')`$ is a closed embedding $`H\times H\to P`$ if $`v\ne w`$ have the same height.

*The shift.* Let $`t`$ move the entry of a vertex with index $`i`$ to the index $`i+1`$. This is a permutation of $`\mathcal V`$ that raises the height by 1, with $`t(v[x])=t(v)[x]`$ and $`t(a_j)=a_{j+1}`$. It acts on $`P`$ by $`(t\cdot h)_{t(v)}=h_v`$. This is an automorphism of the topological group $`P`$ that maps $`K`$ onto $`K`$. Let $`S=P\rtimes\langle t\rangle`$ with $`\langle t\rangle\cong\mathbb Z`$ discrete. Then $`t`$ normalises $`K`$ and $`t\,\iota_v(h)\,t^{-1}=\iota_{t(v)}(h)`$.

*$`S\in\mathcal A`$.* For $`n\ge1`$ let $`P_n`$ be the set of families that have labels in $`U`$ at all heights outside $`[-n,n]`$. It is an open subgroup, and $`P=\bigcup_nP_n`$. For $`c\in\mathbb Z`$ let $`N_c`$ be the set of all $`h\in P_n`$ with label 1 at all heights at least $`c`$. The permutation $`\sigma_h`$ of the vertices of height at least $`c`$ depends only on the labels at heights greater than $`c`$. So by (1) the restriction of families to the vertices of height at least $`c`$ is a homomorphism, and $`N_c`$ is a closed normal subgroup of $`P_n`$. The group $`N_{-n}`$ is compact. For $`-n\le c\le n`$ the group $`N_{c+1}/N_c`$ is isomorphic to $`\prod'(H,U)`$ over the vertices of height $`c`$, because elements of $`N_{c+1}`$ fix all vertices of height at least $`c`$. We have $`P_n=KN_{n+1}`$, so $`P_n/N_{n+1}`$ is compact. Hence $`P_n\in\mathcal A`$, and so $`P\in\mathcal A`$ and $`S\in\mathcal A`$.

*The split inclusion.* Identify $`H`$ with $`H_{a_0}`$. Then $`H\cap K=U_{a_0}`$. As $`\sigma_K`$ fixes $`a_0`$, the map $`k\mapsto\iota_{a_0}(k_{a_0})`$ is a continuous homomorphism $`K\to U_{a_0}`$ that is the identity on $`U_{a_0}`$. By (T2) its kernel is normalised by $`H_{a_0}`$.

*Generation.* Let $`S_0=\langle K,H_{a_0},t\rangle`$. It contains $`H_{a_j}=t^jH_{a_0}t^{-j}`$ for all $`j`$. Let $`v`$ have height $`k`$, say $`v=a_m[x_m][x_{m-1}]\cdots[x_{k+1}]`$, and choose $`h_j\in H`$ with $`h_jo=x_j`$ for $`k\lt j\le m`$. By (1) the product $`d=\iota_{a_m}(h_m)\,\iota_{a_{m-1}}(h_{m-1})\cdots\iota_{a_{k+1}}(h_{k+1})`$ is the family with label $`h_j`$ at $`a_j`$ for $`k\lt j\le m`$ and label 1 elsewhere, because each factor fixes the base vertices of the factors to its left. So $`\sigma_d(a_k)=v`$, and (T1) gives $`dH_{a_k}d^{-1}=H_v`$. Hence $`S_0`$ contains $`K`$ and all $`H_v`$, and $`S_0=S`$. In particular $`S`$ is compactly generated.

*The rank.* Let $`N`$ be an open normal subgroup of $`S`$. It contains all $`k\in K`$ whose labels at a certain finite set of vertices are 1. So it contains $`U_v`$ for all but finitely many $`v`$. The $`\langle t\rangle`$-orbits on $`\mathcal V`$ are infinite, so $`N`$ contains every $`U_v`$. Hence $`U_v\le\mathrm{Res}(S)`$ for all $`v`$. As $`U`$ is not normal in $`H`$, there are $`u\in U`$ and $`x\in X`$ with $`y=ux\ne x`$. Fix a vertex $`v`$ and let $`w=v[x]`$ and $`w'=v[y]`$. By (T1)

```math
\iota_v(u)\,\iota_w(h)\,\iota_v(u)^{-1}\,\iota_w(h)^{-1}=\iota_{w'}(h)\,\iota_w(h^{-1})\in\mathrm{Res}(S)\qquad(h\in H).
```

Let $`Q=\mathrm{Res}(S)\cap(H_{w'}H_w)`$. This is a closed subgroup of $`\mathrm{Res}(S)`$ and of $`H_{w'}H_w\cong H\times H`$. The projection of $`Q`$ to $`H_w\cong H`$ is a surjective continuous homomorphism between second countable locally compact groups, so it is open, and $`H`$ is a quotient of $`Q`$. By (R1) and (R2), $`\xi(H)\le\xi(Q)\le\xi(\mathrm{Res}(S))\lt\xi(S)`$.

*Pro-$`p`$.* Let $`U`$ be pro-$`p`$. For $`n\ge1`$ let $`K_n`$ be the group of all $`k\in K`$ with label 1 at all heights outside $`[-n,n]`$. As above, it has a finite series of closed normal subgroups whose factors are powers of $`U`$. So $`K_n`$ is pro-$`p`$. The union of the increasing sequence $`K_n`$ is dense in $`K`$. So every finite continuous quotient of $`K`$ is the image of some $`K_n`$ and is a $`p`$-group. $`\square`$

## 5. Compact generation

**Lemma 7.** Let $`(L,V)`$ be a pair with $`L\in\mathcal A`$. Suppose that $`L`$ is generated by $`V`$, a finite set $`F`$ and a sequence $`s_1,s_2,\dots`$ of elements that normalise $`V`$. There are a pair $`(C,W)`$ with $`C\in\mathcal A`$, a split inclusion $`(L,V)\to(C,W)`$ and elements $`b,c,f\in C`$ that normalise $`W`$ such that $`C=\langle W,F,b,c,f\rangle`$. If $`V`$ is pro-$`p`$, then $`W`$ is pro-$`p`$.

*Proof.* Let $`I=\mathbb Z^2`$, $`A=\prod'_I(L,V)`$ and $`W=V^I`$. The group $`\mathrm{Sym}(I)`$ acts on $`L^I`$ by $`(\pi\cdot\varphi)(x)=\varphi(\pi^{-1}x)`$, and we work in $`L^I\rtimes\mathrm{Sym}(I)`$. Let $`b(i,j)=(i+1,j)`$, let $`c(0,j)=(0,j+1)`$ and $`c(i,j)=(i,j)`$ for $`i\ne0`$, and let $`f\in L^I`$ be the function

```math
f(2^n,j)=s_n\quad(n\ge1,\ j\ge0),\qquad f(i,j)=1\ \text{ at all other points.}
```

Let $`C`$ be the group generated by $`A,b,c,f`$. The elements $`b,c,f`$ normalise $`W`$ and $`A`$, and they act on $`W`$ by homeomorphisms, since each $`s_n`$ normalises $`V`$. By Fact 4, with $`A`$ in the role of $`K`$ and the generating set $`A\cup\{b^{\pm1},c^{\pm1},f^{\pm1}\}`$, the group $`C`$ has a group topology for which $`A`$ is an open normal subgroup with its own topology. The group $`C/A`$ is discrete and countable. So $`C`$ is a t.d.l.c.s.c. group with $`W`$ as a compact open subgroup.

*$`C/A`$ is amenable.* Let $`B=\langle b,c\rangle\le\mathrm{Sym}(I)`$. The conjugates $`b^kcb^{-k}`$ shift different columns $`\{k\}\times\mathbb Z`$ and commute. So $`B`$ is an extension of an abelian group by a cyclic group. Let $`E=C\cap L^I`$. Then $`C/E\cong B`$, and $`E`$ is generated by $`A`$ and the functions $`\pi\cdot f`$ with $`\pi\in B`$. Each $`\pi\in B`$ has the form $`\pi(i,j)=(i+k,j+m_i)`$ with $`m_i=0`$ for all but finitely many $`i`$. Let $`f_k=b^k\cdot f`$. The functions $`\pi\cdot f`$ and $`f_k`$ differ at only finitely many points, so $`\pi\cdot f\in f_kA`$. Hence $`E`$ is generated by $`A`$ and the functions $`f_k`$, $`k\in\mathbb Z`$.

Let $`M`$ be the group of all elements of $`L`$ that normalise $`V`$. Let $`D`$ be the group of all functions $`\varphi\in L^I`$ such that there are elements $`n_i\in M`$, equal to 1 for all but finitely many $`i`$, with $`\varphi(i,j)=n_i`$ for $`j\ge0`$ and $`\varphi(i,j)=1`$ for $`j\lt0`$. Then $`D\cong\bigoplus_{\mathbb Z}M`$ as an abstract group, $`D`$ normalises $`A`$, and $`D\cap A`$ consists of the $`\varphi`$ with all $`n_i`$ in $`V`$. So $`DA/A\cong\bigoplus_{\mathbb Z}M/V`$. The discrete group $`M/V`$ is a quotient of the closed subgroup $`M`$ of the amenable group $`L`$, so it is amenable, and $`DA/A`$ is a discrete amenable group. On each column $`f_k`$ is constant for $`j\ge0`$ with a value in $`M`$, and it is 1 for $`j\lt0`$. So $`f_k`$ normalises $`D`$. Let $`k\ne l`$. If the commutator $`[f_k,f_l]`$ is not 1 on the column $`i`$, then $`i-k=2^n`$ and $`i-l=2^m`$ for some $`n,m\ge1`$. Then $`2^n-2^m=l-k\ne0`$, which determines $`n`$ and $`m`$. So $`[f_k,f_l]`$ is 1 outside one column, and it lies in $`D`$. Therefore $`(E\cap DA)/A`$ is an amenable normal subgroup of $`E/A`$ with abelian quotient. So $`E/A`$ is amenable, and $`C/A`$ is amenable, as an extension of $`E/A`$ by $`B`$. Since $`A\in\mathcal A`$, we get $`C\in\mathcal A`$.

*Generation.* Let $`\iota:L\to A`$ map $`l`$ to the function with value $`l`$ at $`(0,0)`$ and 1 elsewhere. Let $`g=b^{-2^n}\cdot f`$, so $`g(i,j)=f(i+2^n,j)`$. The function $`g\cdot(cg^{-1}c^{-1})`$ has the value $`g(x)g(c^{-1}x)^{-1}`$ at $`x`$. This is 1 outside the column $`0`$. At $`(0,j)`$ it is $`g(0,j)g(0,j-1)^{-1}`$, which is $`s_n`$ for $`j=0`$ and 1 for $`j\ne0`$. So $`\iota(s_n)\in\langle b,c,f\rangle`$ for all $`n`$. Hence $`C_0=\langle W,\iota(F),b,c,f\rangle`$ contains $`\iota(L)`$. The group $`B`$ is transitive on $`I`$, so $`C_0`$ contains the copies of $`L`$ at all points of $`I`$. Together with $`W`$ they generate $`A`$. So $`C_0=C`$.

*The split inclusion.* The map $`\iota`$ is a closed embedding with $`\iota(L)\cap W=\iota(V)`$. The retraction $`W\to\iota(V)`$ is given by the value at $`(0,0)`$. Its kernel is centralised by $`\iota(L)`$. $`\square`$

## 6. Amenable groups of large rank

**Proposition 8.** For every prime $`p`$ and every countable ordinal $`\alpha`$ there is a compactly generated group $`G\in\mathcal A`$ with a pro-$`p`$ compact open subgroup and $`\xi(G)\ge\alpha`$.

*Proof.* Fix $`p`$. By transfinite recursion on the countable ordinals $`\alpha`$ up to a given bound we construct pairs $`(G_\alpha,K_\alpha)`$, split inclusions $`(G_\beta,K_\beta)\to(G_\alpha,K_\alpha)`$ for $`\beta\lt\alpha`$ that are compatible with each other, and finite sets $`T_\alpha\subseteq G_\alpha`$ of elements that normalise $`K_\alpha`$, such that the following holds.

- (a) $`G_\alpha\in\mathcal A`$, $`K_\alpha`$ is pro-$`p`$ and not normal in $`G_\alpha`$, and $`\xi(G_\alpha)\ge\alpha`$.
- (b) $`G_\alpha=\langle K_\alpha,F,T_\alpha\rangle`$, where $`F=G_0`$ is a finite group.

*Start.* Let $`G_0=F`$ be the symmetric group on $`p+1`$ points, let $`K_0`$ be generated by a cycle of length $`p`$, and let $`T_0=\emptyset`$.

*Successors.* Apply Lemma 6 to $`(G_\alpha,K_\alpha)`$ and let $`(G_{\alpha+1},K_{\alpha+1})=(S,K)`$ and $`T_{\alpha+1}=T_\alpha\cup\{t\}`$. The elements of $`T_\alpha`$ normalise $`K_{\alpha+1}`$ by (S1). As $`S=\langle K,G_\alpha,t\rangle`$ and $`K_\alpha\le K_{\alpha+1}`$, (b) holds. By (S2) $`K_{\alpha+1}`$ is not normal.

*Limits.* Let $`\lambda`$ be a countable limit ordinal and choose $`\alpha_0\lt\alpha_1\lt\cdots`$ with supremum $`\lambda`$. Lemma 5 for the groups $`G_{\alpha_i}`$ gives a pair $`(L,V)`$. By (b), $`L=\bigcup_iVG_{\alpha_i}`$ is generated by $`V`$, $`F`$ and the countable set $`\bigcup_iT_{\alpha_i}`$, whose elements normalise $`V`$ by (S1). Lemma 7 gives $`(G_\lambda,K_\lambda)=(C,W)`$ and $`T_\lambda=\{b,c,f\}`$. For $`\beta\lt\lambda`$ we compose $`(G_\beta,K_\beta)\to(G_{\alpha_i},K_{\alpha_i})\to(L,V)\to(C,W)`$ for some $`i`$ with $`\alpha_i\ge\beta`$. By compatibility the result does not depend on $`i`$. By (R2) $`\xi(G_\lambda)\ge\xi(G_\beta)\ge\beta`$ for all $`\beta\lt\lambda`$, so $`\xi(G_\lambda)\ge\lambda`$. $`\square`$

## 7. Boundedness

Let $`\mathrm{Sym}(\mathbb N)`$ be the Polish group of all permutations of $`\mathbb N`$, and let $`\mathcal C`$ be the set of its closed subgroups. Let $`\mathcal C`$ carry the Effros Borel structure. It is generated by the sets $`\{M:M\cap N_\tau\ne\emptyset\}`$, where $`\tau`$ is an injective map from a finite subset of $`\mathbb N`$ to $`\mathbb N`$ and $`N_\tau`$ is the open set of all permutations that extend $`\tau`$. With this structure $`\mathcal C`$ is a standard Borel space, and there are Borel maps $`d_k:\mathcal C\to\mathrm{Sym}(\mathbb N)`$, $`k\in\mathbb N`$, such that $`\{d_k(M):k\in\mathbb N\}`$ is a dense subset of $`M`$ for every $`M\in\mathcal C`$ ([Kechris, *Classical Descriptive Set Theory*, Section 12](https://doi.org/10.1007/978-1-4612-4190-4); the closed subgroups are a Borel subset of the space of closed subsets, since it suffices to test products and inverses of the elements $`d_k(M)`$). The set $`\{(g,M):g\in M\}`$ is Borel, because $`g\in M`$ if and only if $`M`$ meets $`N_\tau`$ for all finite restrictions $`\tau`$ of $`g`$.

For a finite set $`a\subset\mathbb N`$ let $`M_{(a)}`$ be the pointwise stabiliser of $`a`$ in $`M`$. These groups form a neighbourhood base of 1 in $`M`$. The map $`M\mapsto M_{(a)}`$ is Borel, because $`M_{(a)}`$ meets $`N_\tau`$ if and only if $`\tau\cup\mathrm{id}_a`$ is an injective map and $`M`$ meets $`N_{\tau\cup\mathrm{id}_a}`$.

A closed subgroup of $`\mathrm{Sym}(\mathbb N)`$ is compact if and only if all its orbits on $`\mathbb N`$ are finite. So $`M\in\mathcal C`$ is locally compact if and only if all orbits of $`M_{(a)}`$ are finite for some finite set $`a`$. Every infinite t.d.l.c.s.c. group $`G`$ is isomorphic, as a topological group, to some $`M\in\mathcal C`$. To see this, let $`G`$ act on the disjoint union of the sets $`G/K_n`$, where $`K_1\ge K_2\ge\cdots`$ are compact open subgroups that form a neighbourhood base of 1. (The image is locally compact, and so it is closed.)

Fix a prime $`p`$. Let $`\mathcal M\subseteq\mathcal C`$ be the set of all $`M`$ that are amenable and have a pro-$`p`$ compact open subgroup.

**Lemma 9.** $`\mathcal M`$ is a Borel set.

*Proof.* The group $`M`$ has a pro-$`p`$ compact open subgroup if and only if $`M_{(a)}`$ is compact and pro-$`p`$ for some finite set $`a`$. Let $`g_k=d_k(M_{(a)})`$. The group $`M_{(a)}`$ is compact if and only if for each $`x\in\mathbb N`$ there is a finite set that contains $`g_k(x)`$ for all $`k`$. If it is compact, then it is pro-$`p`$ if and only if for all $`k`$ all finite orbits of $`\langle g_k\rangle`$ on $`\mathbb N`$ have a power of $`p`$ as their length. Indeed the restrictions of the $`g_k`$ to a finite $`M_{(a)}`$-invariant set $`Y`$ form the whole image of $`M_{(a)}`$ in $`\mathrm{Sym}(Y)`$, and a finite group is a $`p`$-group if and only if the order of each element is a power of $`p`$. These are Borel conditions.

For amenability let $`a`$ be a finite set, written as a tuple $`\bar a`$, such that $`U=M_{(a)}`$ is compact. Then $`M/U`$ is the orbit $`M\bar a`$. We claim that $`M`$ is amenable if and only if the following holds.

- $`(\ast)`$ For all $`m\ge1`$ and rational $`\varepsilon\gt0`$ there is a function $`\varphi:M\bar a\to\mathbb Q_{\ge0}`$ with finite support and $`\sum\varphi=1`$ that is constant on the $`U`$-orbits and satisfies $`\|d_k(M)\varphi-\varphi\|_1\lt\varepsilon`$ for all $`k\le m`$. Here $`(g\varphi)(z)=\varphi(g^{-1}z)`$.

Suppose that $`M`$ is amenable. By Reiter's condition there is $`\psi\ge0`$ in $`L^1(M)`$ with $`\|\psi\|_1=1`$ and $`\|g\psi-\psi\|_1\lt\varepsilon/8`$ for all $`g`$ in the compact set $`U\cup\{d_1(M),\dots,d_m(M)\}`$. If we replace $`\psi`$ by its average over the left translates by $`U`$, then it changes by at most $`\varepsilon/8`$ in norm. So the new $`\psi`$ is invariant under left translation by $`U`$ and satisfies $`\|d_k(M)\psi-\psi\|_1\lt3\varepsilon/8`$ for $`k\le m`$. Its image $`\varphi`$ in $`\ell^1(M/U)`$, whose value at $`gU`$ is the integral of $`\psi`$ over $`gU`$, is constant on the $`U`$-orbits and satisfies the same inequalities. The $`U`$-orbits on $`M/U`$ are finite. So we can approximate $`\varphi`$ by a function as in $`(\ast)`$.

Conversely suppose that $`(\ast)`$ holds, and let $`\varphi_m`$ be a function for $`m`$ and $`\varepsilon=1/m`$. Every $`g\in M`$ lies in $`d_k(M)U`$ for some $`k`$, since the elements $`d_k(M)`$ are dense and $`gU`$ is open. As $`\varphi_m`$ is constant on the $`U`$-orbits, $`g\varphi_m=d_k(M)\varphi_m`$. So $`\|g\varphi_m-\varphi_m\|_1\to0`$ for every $`g\in M`$, and a weak* limit point of the sequence $`\varphi_m`$ is an $`M`$-invariant mean $`\mu`$ on $`\ell^\infty(M/U)`$. For a bounded continuous function $`\theta`$ on $`M`$ let $`\tilde\theta(gU)=\int_U\theta(gu)\,du`$. Then $`\theta\mapsto\mu(\tilde\theta)`$ is a left-invariant mean, and $`M`$ is amenable. This proves the claim.

There are countably many functions with finite support from the set of tuples of length $`|a|`$ to $`\mathbb Q_{\ge0}`$. A tuple $`\bar z`$ lies in $`M\bar a`$ if and only if $`M`$ meets $`N_\tau`$ for the map $`\tau`$ with $`\tau(\bar a)=\bar z`$. A function is constant on the $`U`$-orbits if and only if it is invariant under all $`d_k(U)`$. So $`(\ast)`$ is a Borel condition. $`\square`$

For $`M',M\in\mathcal M`$ we write $`M'\prec M`$ if $`M'\ne\{1\}`$ and there is a compactly generated open subgroup $`O`$ of $`M`$ with $`M'\le\mathrm{Res}(O)`$.

**Lemma 10.** The relation $`\prec`$ is an analytic subset of $`\mathcal M\times\mathcal M`$.

*Proof.* Every compactly generated open subgroup of $`M`$ has the form $`O=\langle M_{(a)},h_1,\dots,h_n\rangle`$ with a finite set $`a`$ such that $`M_{(a)}`$ is compact and with $`h_1,\dots,h_n\in M`$. Conversely, all these groups are open and compactly generated. We show that the set of all $`(g,M,h_1,\dots,h_n)`$ with $`h_i\in M`$, $`M_{(a)}`$ compact and $`g\in\mathrm{Res}(O)`$ is Borel for fixed $`a`$ and $`n`$. Since $`\mathrm{Res}(O)`$ is closed, $`M'\le\mathrm{Res}(O)`$ holds if and only if $`d_k(M')\in\mathrm{Res}(O)`$ for all $`k`$. So the lemma follows by projection along $`(h_1,\dots,h_n)\in\mathrm{Sym}(\mathbb N)^n`$ and a countable union over $`a`$ and $`n`$.

Let $`\Delta`$ be the countable group generated by $`h_1,\dots,h_n`$ and all $`d_k(M_{(a)})`$. Its closure contains $`M_{(a)}`$ and all $`h_i`$, so $`\Delta`$ is dense in $`O`$. For a finite set $`b\supseteq a`$ let $`N_b`$ be the subgroup of $`O`$ generated by all $`O`$-conjugates of $`M_{(b)}`$. It is an open normal subgroup of $`O`$, and every open normal subgroup of $`O`$ contains $`N_b`$ for some $`b`$. Hence $`\mathrm{Res}(O)=\bigcap_bN_b`$. Let $`\Sigma_b\le N_b`$ be the countable group generated by all $`\delta\,d_k(M_{(b)})\,\delta^{-1}`$ with $`\delta\in\Delta`$ and $`k\in\mathbb N`$. Its closure contains $`\delta M_{(b)}\delta^{-1}`$ for all $`\delta\in\Delta`$, and so by continuity for all $`\delta\in O`$. So $`\Sigma_b`$ is dense in $`N_b`$. As $`M_{(b)}`$ is an open subgroup of $`N_b`$, we have $`g\in N_b`$ if and only if $`\sigma^{-1}g\in M_{(b)}`$ for some $`\sigma\in\Sigma_b`$. The elements of $`\Delta`$ and $`\Sigma_b`$ are given by countably many words, and each word is a Borel function of $`(M,h_1,\dots,h_n)`$. So the condition $`g\in\bigcap_bN_b`$ is Borel. $`\square`$

*Proof of Theorem 1.* Suppose that every group in $`\mathcal M`$ is elementary. If $`M'\prec M`$, then $`M\ne\{1\}`$, and (R1) and (R2) give $`\xi(M')\lt\xi(M)`$. So $`\prec`$ is well-founded. By the Kunen–Martin theorem ([Kechris, Theorem 31.1](https://doi.org/10.1007/978-1-4612-4190-4)) the rank of a well-founded analytic relation on a standard Borel space is countable. So there is a countable ordinal $`\gamma`$ with $`\rho(M)\le\gamma`$ for all $`M\in\mathcal M`$, where $`\rho(M)=\sup\{\rho(M')+1:M'\prec M\}`$.

We show $`\xi(M)\le\rho(M)+2`$ for all $`M\in\mathcal M`$ by induction on $`\rho(M)`$. This is clear for $`M=\{1\}`$. Let $`M\ne\{1\}`$ be the union of an increasing sequence of compactly generated open subgroups $`O_i`$, and let $`R_i=\mathrm{Res}(O_i)`$. This is a closed subgroup of $`M`$, and so it lies in $`\mathcal M`$. If $`R_i=\{1\}`$, then $`\xi(R_i)=1`$. Otherwise $`R_i\prec M`$, and by induction $`\xi(R_i)\le\rho(R_i)+2\le\rho(M)+1`$. So (R1) gives $`\xi(M)\le(\rho(M)+1)+1`$.

Hence $`\xi(M)\le\gamma+2`$ for all $`M\in\mathcal M`$. But by Proposition 8 there is a group $`G\in\mathcal A`$ with a pro-$`p`$ compact open subgroup and $`\xi(G)\ge\gamma+3`$. It is infinite, because nontrivial finite groups have rank 2. So it is isomorphic to a group in $`\mathcal M`$, which is a contradiction.

So some $`M\in\mathcal M`$ is not elementary. It is the union of an increasing sequence of compactly generated open subgroups. As $`\mathcal E`$ is closed under such unions, one of them is not elementary. This open subgroup is amenable and has a pro-$`p`$ compact open subgroup. $`\square`$

## 8. Proof of Proposition 2

We write $`L^\circ`$ for the connected component of 1 in a locally compact group $`L`$. For a σ-compact locally compact group $`L`$ let a *model* of $`L`$ be a quotient $`(L/L^\circ)/C`$ that is second countable, where $`C`$ is a compact normal subgroup of $`L/L^\circ`$. By the Kakutani–Kodaira theorem models exist, and for each sequence of neighbourhoods of 1 in $`L/L^\circ`$ there is one with $`C`$ contained in all of them. If $`C`$ and $`C'`$ define models, then so does $`CC'`$, and the kernel of $`(L/L^\circ)/C\to(L/L^\circ)/CC'`$ is profinite. As $`\mathcal E`$ is closed under quotients and extensions, one model of $`L`$ is elementary if and only if all models are.

- (M) *Let $`L`$ have elementary models, and let $`J`$ be a second countable totally disconnected locally compact quotient of $`L`$. Then $`J`$ is elementary.* Indeed $`J`$ is a quotient of $`L/L^\circ`$. Let $`C`$ define a model. The image of $`C`$ in $`J`$ is a compact normal subgroup, and the quotient of $`J`$ by it is a quotient of a model.

Call a locally compact group $`L`$ *good* if all σ-compact open subgroups of $`L`$ have elementary models. A t.d.l.c.s.c. group is a model of itself. So it suffices to show that all groups in $`\mathcal{AE}`$ are good. Compact groups are good, because their models are profinite. Discrete groups are good, because their σ-compact subgroups are countable, and quotients of countable discrete groups are countable and discrete. We check the four closure properties. An open subgroup of $`L`$ contains $`L^\circ`$ and is closed, every compact subset of $`L`$ lies in a σ-compact open subgroup, and open subgroups of σ-compact groups are σ-compact.

*Quotients.* A σ-compact open subgroup of $`L/N`$ is the image of a σ-compact open subgroup $`L_1`$ of $`L`$, because compact subsets of $`L/N`$ lift to compact subsets of $`L`$. By (M) its models are elementary, since they are quotients of $`L_1`$.

*Directed unions of open subgroups.* Let $`L`$ be the directed union of good open subgroups $`O_i`$, and let $`L_1\le L`$ be open and σ-compact. A σ-compact group is a Lindelöf space, so $`L_1`$ is the union of an increasing sequence of open subgroups $`L_1\cap O_{i_k}`$. Their images in a model of $`L_1`$ are open and, by (M), elementary. So the model is elementary.

*Closed subgroups.* Let $`A`$ be a closed subgroup of a good group $`L`$ and let $`A_1`$ be a σ-compact open subgroup of $`A`$. It lies in a σ-compact open subgroup $`L_1`$ of $`L`$, and it is closed in $`L_1`$. Let $`P`$ be a model of $`L_1`$, let $`\hat C`$ be the kernel of $`L_1\to P`$, and let $`E=A_1\cap\hat C`$. The group $`\hat C`$ is an extension of $`L^\circ`$ by a compact group. By the theorem of Gleason and Yamabe it has a compact normal subgroup $`C_0`$ such that $`\hat C/C_0`$ is a Lie group. So $`E_0=E\cap C_0`$ is a compact normal subgroup of $`E`$, and $`E/E_0`$ is isomorphic to a closed subgroup of $`\hat C/C_0`$, which is a σ-compact Lie group. Now let $`J`$ be a model of $`A_1`$, let $`F`$ be the closure of the image of $`E`$ in $`J`$ and let $`F_0`$ be the image of $`E_0`$. Then $`F\trianglelefteq J`$, and $`F_0`$ is a compact normal subgroup of $`F`$. The homomorphism $`E/E_0\to F/F_0`$ has dense normal image and is trivial on the connected component of the Lie group $`E/E_0`$, which is open. So its image is a countable dense normal subgroup of $`F/F_0`$, and $`F/F_0`$ is elementary by (E2) for this subgroup with the discrete topology. Hence $`F`$ is elementary. The group $`A_1/E`$ is σ-compact and has a continuous injective homomorphism to the second countable group $`P`$. So 1 is the intersection of countably many neighbourhoods in $`A_1/E`$, and by the Kakutani–Kodaira theorem $`A_1/E`$ is second countable. It is totally disconnected, and by (E1) it is elementary. So $`J/F`$ is elementary as a quotient of $`A_1/E`$, and $`J`$ is elementary.

*Extensions.* Let $`N`$ be a closed normal subgroup of $`L`$ such that $`N`$ and $`L/N`$ are good. Let $`L_1\le L`$ be open and σ-compact and let $`J`$ be a model of $`L_1`$. The group $`N_1=N\cap L_1`$ is an open σ-compact subgroup of $`N`$, and $`L_1/N_1`$ is isomorphic to an open σ-compact subgroup of $`L/N`$. Let $`F`$ be the closure of the image of $`N_1`$ in $`J`$. The quotient of $`N_1`$ by the kernel of $`N_1\to J`$ has a continuous injective homomorphism to $`J`$ with dense normal image in $`F`$. As before it is second countable and totally disconnected. By (M) it is elementary, and by (E2) $`F`$ is elementary. The group $`J/F`$ is a quotient of $`L_1/N_1`$, so it is elementary by (M). Hence $`J`$ is elementary. $`\square`$

## 9. Remarks

1. **What is new.** The groups of large rank are Henriksson's. The new points are that they can be chosen amenable (all steps except Lemma 7 preserve amenability without change), and that this together with the Kunen–Martin theorem gives a non-elementary amenable group. Wesolek already described elementary groups by well-founded trees, and he noted the analogy with elementary amenable groups.
2. **What is not covered.** We do not get a topologically simple example, and we do not decide whether $`\mathcal S`$ contains an amenable group (Problem 5.8 of Caprace and Monod, Problem 19.21 of the Kourovka Notebook). The groups of Lemma 6 contain elements that normalise no compact open subgroup. (Take $`y=t^{-1}\iota_{a_0}(h)`$ with $`h\in H`$ such that $`U`$ moves the point $`hU`$ of $`X`$. The group $`K`$ fixes $`a_{-1}`$, and $`y^n`$ maps $`a_{-1}`$ to the vertex below it with $`n`$ further entries, all equal to $`hU`$. The labels of an element of $`K`$ at different vertices can be chosen independently, so the $`K`$-orbit of the coset $`y^nK`$ has at least $`2^n`$ elements.) So nothing follows for groups all of whose closed subgroups are unimodular (Problem 9.4) or for groups of subexponential growth (Problem 9.7).
