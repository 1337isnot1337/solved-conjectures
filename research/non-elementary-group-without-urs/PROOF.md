# A non-elementary group without nontrivial uniformly recurrent subgroups

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. Result

All groups called t.d.l.c.s.c. are totally disconnected, locally compact, second countable and Hausdorff. For such a group $`G`$ let $`\mathrm{Sub}(G)`$ be the space of closed subgroups with the Chabauty topology. It is compact and metrisable, and $`G`$ acts on it by conjugation. A *uniformly recurrent subgroup* is a minimal nonempty closed $`G`$-invariant subset of $`\mathrm{Sub}(G)`$. The sets $`\{1\}`$ and $`\{G\}`$ are the trivial ones. *Elementary* is meant in the sense of [Wesolek](https://arxiv.org/abs/1405.4851).

[Problem 9.5 of Caprace and Monod](https://arxiv.org/pdf/1801.05187#page=8) reads: "Characterise the tdlc group $`G`$ such that the only minimal closed invariant subsets of the Chabauty space $`\mathrm{Sub}(G)`$ are $`\{1\}`$ and $`\{G\}`$. Are they all elementary?" Le Boudec and Matte Bon call the second sentence an "intermediate problem" in [their paper on such groups](https://arxiv.org/pdf/1709.06733#page=3).

**Theorem.** There is a topologically simple t.d.l.c.s.c. group $`S`$ that is not elementary and has no uniformly recurrent subgroups other than $`\{1\}`$ and $`\{S\}`$.

So the answer to the question is no. For every prime $`p\ge5`$ the group $`S`$ can be chosen with a closed subgroup that has $`\mathrm{SL}_2(\mathbb Q_p)`$ as a quotient.

**Conventions.** $`[x,y]=xyx^{-1}y^{-1}`$. Groups act from the left. A *compact space* is compact and Hausdorff, and actions on spaces are continuous. The basic open sets of $`\mathrm{Sub}(G)`$ are the sets of all $`X`$ with $`X\cap P=\emptyset`$ and $`X\cap V_1\ne\emptyset,\dots,X\cap V_r\ne\emptyset`$, for $`P\subseteq G`$ compact and $`V_1,\dots,V_r\subseteq G`$ open. In particular, for compact $`P`$ the set of all $`X`$ with $`X\cap P\ne\emptyset`$ is closed.

## 2. Wreath powers

We use the construction in Section 3 of [*Topologically simple elementary groups of large rank*](https://github.com/1337isnot1337/solved-conjectures/blob/ae691bc04f72f0ada1011e1ef57bf20d6420fd2c/research/simple-elementary-groups-rank/PROOF.md), cited as [S]. There the starting group $`H`$ is assumed to be elementary. This is used only to show that the new groups are elementary. We drop it and call a nontrivial t.d.l.c.s.c. group $`H`$ *admissible* if it is topologically perfect and acts faithfully and transitively on a countable set $`Z`$ with open point stabilisers. We now recall the construction.

Let $`\Lambda=\mathbb Z[1/2]\cap(0,1)`$, and let $`Q`$ be the commutator subgroup of Thompson's group $`F`$. The group $`Q`$ is countable, infinite and simple. It consists of the elements of $`F`$ that are the identity near 0 and near 1. For $`\lambda_1<\dots<\lambda_n`$ and $`\lambda_1'<\dots<\lambda_n'`$ in $`\Lambda`$ there is $`q\in Q`$ with $`q\lambda_r=\lambda_r'`$ for all $`r`$ ([Cannon, Floyd and Parry, Section 4](https://doi.org/10.5169/seals-87877)).

Let $`H`$ be admissible, acting on $`Z`$. Fix $`o\in Z`$ and a compact open subgroup $`U\le H`$ that fixes $`o`$.

* $`\Omega`$ is the set of functions $`z:\Lambda\to Z`$ of finite support $`\{\lambda:z_\lambda\ne o\}`$, and $`I`$ is the set of indices $`i=(\lambda,s)`$, where $`\lambda\in\Lambda`$ is the level of $`i`$ and $`s:\{\kappa>\lambda\}\to Z`$ has finite support. We write $`z|\lambda`$ for the restriction to $`\{\kappa>\lambda\}`$ and 0 for functions with constant value $`o`$. The cone of $`i`$ is $`\Omega_i=\{z:z|\lambda=s\}`$. Cones of different indices of the same level are disjoint.
* $`N`$ is the group of all permutations $`g`$ of $`\Omega`$ of the form $`(gz)_\lambda=g(\lambda,z|\lambda)z_\lambda`$ with labels $`g(i)\in H`$, almost all in $`U`$. It acts on $`I`$ and preserves levels, $`g\Omega_i=\Omega_{gi}`$, and

```math
(gh)(i)=g(hi)\,h(i),\qquad (gwg^{-1})(gi)=g(wi)\,w(i)\,g(i)^{-1}. \tag{1}
```

* $`W`$ is the group of all $`g\in N`$ with all labels in $`U`$, with the product topology of $`U^I`$. It is a compact open subgroup of $`N`$ and fixes $`0\in\Omega`$. The actions of $`N`$ on the countable sets $`\Omega`$ and $`I`$ have open point stabilisers. So $`W`$ has finite orbits on $`I`$.
* $`h^{[i]}`$ is the element with label $`h\in H`$ at $`i`$ and 1 elsewhere. The map $`h\mapsto h^{[i]}`$ is a topological isomorphism from $`H`$ onto a closed subgroup $`H^{[i]}`$. The element $`h^{[i]}`$ fixes all points outside $`\Omega_i`$ and all indices whose level is at least the level of $`i`$.
* The group $`Q`$ acts on $`\Omega`$ and $`I`$ by moving levels, $`q(\lambda,s)=(q\lambda,s\circ q^{-1})`$. It fixes $`0\in\Omega`$, it normalises $`N`$ and $`W`$, and $`qh^{[i]}q^{-1}=h^{[qi]}`$. The group $`H'=N\rtimes Q`$ acts faithfully on $`\Omega`$, $`N`$ is open and $`Q`$ is discrete.
* [S, Lemma 4]: $`N`$ is transitive on $`\Omega`$ and on the indices of each level, and the subgroups $`H^{[i]}`$ generate a dense subgroup of $`N`$.
* [S, Proposition 5]: $`H'`$ is admissible with its action on $`\Omega`$. Every nontrivial closed normal subgroup of $`H'`$ contains $`N`$. For $`i=(\lambda,0)`$ let

```math
L_i=\{g\in N: g(j)\in U\text{ for all } j\ne i\},\qquad \pi_i:L_i\to H,\quad \pi_i(g)=g(i).
```

Then $`L_i`$ is an open subgroup of $`N`$, it fixes $`i`$, and $`\pi_i`$ is a continuous open surjective homomorphism with compact kernel.

Second countability of $`N`$ is shown in the proof of [S, Lemma 3], and it does not use that $`H`$ is elementary.

An *ancestor* of $`j=(\lambda,s)`$ is an index $`(\kappa,s|\kappa)`$ with $`\kappa`$ in the support of $`s`$. There are finitely many. An ancestor of an ancestor of $`j`$ is an ancestor of $`j`$. If $`w\in W`$ has label 1 at all ancestors of $`j`$, then $`wj=j`$, because $`(ws)_\kappa=w(\kappa,s|\kappa)s_\kappa`$ and $`U`$ fixes $`o`$.

## 3. Groups without cocompact subgroups

**Property (F).** A t.d.l.c.s.c. group $`A`$ has property (F) if every action of $`A`$ on a nonempty compact space $`Y`$ for which some compact open subgroup of $`A`$ has only finitely many orbits is trivial. Two compact open subgroups are commensurable, so the choice of the subgroup does not matter.

Suppose that $`A`$ has (F), $`U\le A`$ is compact and open, and $`D\le A`$ is a subgroup such that $`A`$ is a finite union of double cosets $`UgD`$. Then $`D`$ is dense in $`A`$. Indeed, $`A/\overline D`$ is compact with finitely many $`U`$-orbits, so $`A`$ acts trivially on it. In particular $`A`$ has no proper closed subgroup of finite index.

**Lemma 1.** Let $`f`$ be a finite perfect group, $`c\ge1`$ and $`2^m>c!`$. Every subgroup of index at most $`c`$ in $`f^m`$ contains one of the $`m`$ direct factors.

*Proof.* The subgroup contains a normal subgroup $`R`$ of index at most $`c!`$. Let $`f_r`$ be the image of the $`r`$-th factor in $`f^m/R`$. These groups are perfect and commute pairwise. If $`f_r\le f_1\cdots f_{r-1}`$, then $`f_r`$ commutes with itself, so it is abelian and perfect, hence trivial. If all $`f_r`$ were nontrivial, the chain $`f_1<f_1f_2<\dots`$ would be strict and $`f^m/R`$ would have order at least $`2^m`$. So some $`f_r`$ is trivial. $`\square`$

**Lemma 2.** Let $`H`$ be admissible, with $`o`$ and $`U`$ as in Section 2. Suppose that one of the following holds.

* (a) $`H`$ has property (F).
* (b) $`H`$ has no proper closed subgroup of finite index, and there is a compact open subgroup $`K\le H`$ that fixes $`o`$ such that $`U`$ is normal in $`K`$, $`K/U`$ is perfect, and every closed subgroup $`D\le K`$ with $`DU=K`$ equals $`K`$.

Then $`H'`$ has property (F).

*Proof.* Let $`H'`$ act on a nonempty compact space $`Y`$, and suppose that $`W`$ has $`c<\infty`$ orbits. The group $`Q`$ normalises $`W`$, so it permutes these orbits. It has no proper subgroup of finite index. So

```math
qWy=Wy\qquad(q\in Q,\ y\in Y). \tag{2}
```

Call a finite set $`E\subset I`$ *closed* if it contains the ancestors of its elements, and let $`W_E=\{w\in W:w(j)=1\text{ for all }j\in E\}`$. By the remark on ancestors its elements fix $`E`$ pointwise, and by (1) $`W_E`$ is a closed subgroup. We show

```math
W_Ey=Wy\qquad\text{for all }y\in Y\text{ and all finite closed }E. \tag{3}
```

We use induction on $`|E|`$. The case $`E=\emptyset`$ is clear. Let $`E\ne\emptyset`$, let $`j=(\lambda,s)`$ be an element of $`E`$ of lowest level, and let $`E_0=E\setminus\{j\}`$. This set is closed, since ancestors have higher levels. Let $`h\in H`$ and $`g=h^{[j]}`$. It fixes $`E`$ pointwise. Let $`w\in W_E`$ and $`e\in I`$. By (1) the label of $`gwg^{-1}`$ at $`ge`$ is $`g(we)w(e)g(e)^{-1}`$. For $`e=j`$ this is $`h\cdot1\cdot h^{-1}=1`$. For $`e\ne j`$ we have $`we\ne j`$, and it is $`w(e)\in U`$, which is 1 if $`e\in E`$. So $`H^{[j]}`$ normalises $`W_E`$. Every $`w\in W_{E_0}`$ fixes $`j`$, and $`w(u^{[j]})^{-1}\in W_E`$ for $`u=w(j)`$. So

```math
W_{E_0}=W_EU^{[j]}. \tag{4}
```

Hence $`H`$ acts through $`h\mapsto h^{[j]}`$ on the compact space $`Y/W_E`$, and by (4) and the induction hypothesis the $`U`$-orbits there are the images of the $`W`$-orbits of $`Y`$. There are at most $`c`$ of them. We claim that

```math
U^{[j]}y\subseteq W_Ey\qquad(y\in Y). \tag{5}
```

Then $`Wy=W_{E_0}y=W_EU^{[j]}y=W_Ey`$, which proves (3).

In case (a) the action of $`H`$ on $`Y/W_E`$ is trivial, and (5) follows.

In case (b) it is enough to show that $`K^{[j]}`$ preserves every $`W`$-orbit on $`Y`$. Then in $`Y/W_E`$ every $`K`$-orbit is a $`U`$-orbit. So the stabiliser $`D`$ of a point in $`K`$ is a closed subgroup with $`UD=K`$, hence $`D=K`$, and (5) follows.

Let $`2^m>c!`$, choose $`\lambda=\kappa_1>\kappa_2>\dots>\kappa_m`$ in $`\Lambda`$ and let $`j_r=(\kappa_r,s_r)`$, where $`s_r`$ extends $`s`$ by the value $`o`$. All $`j_r`$ have the same ancestors as $`j`$. Let $`B`$ be the set of these ancestors and $`B'=B\cup\{j_1,\dots,j_m\}`$. Both are closed. As $`B\subseteq E_0`$, we have $`W_{E_0}\le W_B\le W`$, so $`W_By=Wy`$ for all $`y`$. For $`k=(k_1,\dots,k_m)\in K^m`$ let $`\theta(k)\in N`$ have label $`k_r`$ at $`j_r`$ for all $`r`$ and label 1 elsewhere. Since $`K`$ fixes $`o`$ and $`(s_r)_{\kappa_t}=o`$ for $`t<r`$, the element $`\theta(k)`$ fixes $`B'`$ pointwise. By (1) $`\theta`$ is a homomorphism, and as before $`\theta(K^m)`$ normalises $`W_{B'}`$ and $`W_B=W_{B'}\theta(U^m)`$. So $`K^m`$ acts on $`Y/W_{B'}`$, and the $`U^m`$-orbits are the images of the $`W`$-orbits of $`Y`$.

Let $`y\in Y`$, let $`\bar y`$ be its image in $`Y/W_{B'}`$ and $`D`$ its stabiliser in $`K^m`$. The $`U^m`$-orbits in $`K^m\bar y`$ correspond to the cosets of $`U^mD`$ in $`K^m`$. So $`U^mD/U^m`$ has index at most $`c`$ in $`(K/U)^m`$. By Lemma 1 there is $`r`$ such that $`U^mD`$ contains the $`r`$-th factor $`K`$ of $`K^m`$. Therefore $`K^{[j_r]}y\subseteq W_By=Wy`$. The set $`C=W_{B\cup\{j_r\}}K^{[j_r]}`$ is a group that contains $`W_B`$, as in (4), and $`Cy\subseteq Wy=W_By\subseteq Cy`$. So $`Wy=Cy`$ is invariant under $`K^{[j_r]}`$. Choose $`q\in Q`$ that maps $`\kappa_r`$ to $`\lambda`$ and fixes the support of $`s`$ pointwise. Then $`qj_r=j`$ and $`K^{[j]}=qK^{[j_r]}q^{-1}`$. By (2) $`K^{[j]}`$ preserves $`Wy`$. This proves (5) and (3).

Every finite subset of $`I`$ lies in a finite closed set, so the groups $`W_E`$ form a directed family with trivial intersection. Let $`y'\in Wy`$. By (3) the compact sets $`\{w\in W_E:wy=y'\}`$ are nonempty, so they have a common element, which is 1. Hence $`y'=y`$, $`W`$ acts trivially, and $`Y`$ is finite. In both cases $`H`$ has no proper closed subgroup of finite index. So every $`H^{[i]}`$ acts trivially on $`Y`$, and so does $`N`$. The infinite simple group $`Q`$ also acts trivially on the finite set $`Y`$. $`\square`$

**The starting group.** Let $`p\ge5`$ be a prime, $`P=\mathrm{SL}_2(\mathbb Q_p)`$, $`K=\mathrm{SL}_2(\mathbb Z_p)`$, and let $`U`$ be the kernel of $`K\to\mathrm{SL}_2(\mathbb F_p)`$. We use the following facts.

* $`P`$ is generated by its upper and lower unitriangular subgroups, which are isomorphic to the divisible group $`\mathbb Q_p`$ and lie in $`[P,P]`$. So $`P`$ is perfect and has no proper subgroup of finite index.
* $`K/U\cong\mathrm{SL}_2(\mathbb F_p)`$ is perfect, and every closed subgroup $`D\le K`$ with $`DU=K`$ equals $`K`$ (Serre, *Abelian $`l`$-adic representations and elliptic curves*, Chapter IV, 3.4, Lemma 3).
* $`P`$ is not elementary. Its quotient $`\mathrm{PSL}_2(\mathbb Q_p)`$ is compactly generated, topologically simple and not discrete, and such a group is not elementary ([Wesolek, Proposition 6.3](https://arxiv.org/abs/1405.4851)). Quotients of elementary groups are elementary.

Let $`P`$ act on a countable set $`Z_0`$ faithfully with open point stabilisers, for example on the disjoint union of the sets $`P/U_k`$ for a basis $`(U_k)`$ of identity neighbourhoods consisting of compact open subgroups. Let $`Z=(Z_0\times\mathbb N)\cup\{o\}`$, where $`P`$ acts on the first factor and fixes $`o`$. Let $`D`$ be the discrete group of finitary even permutations of $`Z`$ and $`H_1=D\rtimes P`$. As in the proof of [S, Lemma 1], $`H_1`$ is admissible with its action on $`Z`$: a nontrivial element of $`P`$ moves infinitely many points, so the action is faithful, and $`D`$ is transitive and perfect. A closed subgroup of finite index in $`H_1`$ contains the infinite simple group $`D`$, and it is $`H_1`$ because $`P`$ has no proper subgroup of finite index. The group $`K`$ is compact and open in $`H_1`$ and fixes $`o`$. So $`H_1`$ satisfies (b) of Lemma 2 with these $`o`$, $`U`$ and $`K`$.

**The sequence.** For $`n\ge1`$ let $`H_{n+1}=(H_n)'=N_{n+1}\rtimes Q_{n+1}`$, where $`H_n`$ acts on $`Z_n`$ and the construction uses a point $`o_n\in Z_n`$ and a compact open subgroup $`U_n\le H_n`$. For $`n=1`$ these are $`Z,o,U`$ from above. For $`n\ge2`$ the set $`Z_n`$ is the set $`\Omega`$ of the previous step, $`o_n=0`$, and $`U_n`$ is the group $`W`$ of the previous step. By Lemma 2 and induction:

> (6) For $`n\ge2`$ the group $`A=H_n`$ has property (F). It contains an infinite simple group $`Q_n`$ that normalises $`U_n`$ and satisfies $`Q_n\cap U_n=1`$. Every nontrivial closed normal subgroup of $`H_n`$ contains $`N_n`$, $`U_n\le N_n`$, and $`H_n=N_nQ_n`$.

## 4. Closed invariant sets of subgroups

**Proposition 3.** Let $`n\ge2`$ and $`A=H_n`$, and let $`A'=N\rtimes Q=H_{n+1}`$ be constructed with $`o=o_n`$ and $`U=U_n`$. Let $`\mathcal X`$ be a nonempty closed $`A'`$-invariant subset of $`\mathrm{Sub}(A')`$ with $`\{1\}\notin\mathcal X`$, and let $`i=(\lambda,0)`$ with $`\lambda\in\Lambda`$. Then there is $`X\in\mathcal X`$ with $`\pi_i(X\cap L_i)=A`$.

*Proof.* If the statement holds for one $`\lambda`$, it holds for all, because $`qL_iq^{-1}=L_{qi}`$, $`\pi_{qi}(qgq^{-1})=\pi_i(g)`$, and $`Q`$ is transitive on $`\Lambda`$.

**Step 1: displacing sets.** We say that a compact set $`P\subset A'`$ *displaces* a cone $`\Omega_j`$ if $`p\Omega_j\cap\Omega_j=\emptyset`$ for all $`p\in P`$. Then it displaces every smaller cone. We call $`P`$ a *piece* if it displaces some cone.

There is a neighbourhood of $`\{1\}`$ in $`\mathrm{Sub}(A')`$ that is disjoint from $`\mathcal X`$. It contains a basic neighbourhood, given by a compact set $`P`$ and open sets $`V_r`$. As it contains $`\{1\}`$, we have $`1\notin P`$ and $`1\in V_r`$ for all $`r`$. So $`X\cap P\ne\emptyset`$ for all $`X\in\mathcal X`$.

$`P`$ *is a finite union of pieces.* Let $`p=nq\in P`$ with $`n\in N`$ and $`q\in Q`$. Since $`p\ne1`$, there is $`z\in\Omega`$ with $`pz\ne z`$. Choose $`\mu\in\Lambda`$ below the supports of $`z`$ and $`pz`$ such that $`q`$ is the identity on $`(0,\mu]`$, and let $`j=(\mu,z|\mu)`$. Then $`pj=(\mu,(pz)|\mu)\ne j`$ has the same level as $`j`$, so $`p\Omega_j=\Omega_{pj}`$ is disjoint from $`\Omega_j`$. The same holds for all $`p'`$ in the open and closed set $`\{p':p'j=pj\}`$. By compactness finitely many such sets cover $`P`$.

Let $`m`$ be the least number such that there are pieces $`P_1,\dots,P_m`$ with $`X\cap(P_1\cup\dots\cup P_m)\ne\emptyset`$ for all $`X\in\mathcal X`$. Then $`m\ge1`$. Fix such pieces and let $`P_r`$ displace the cone $`\Omega_{j_r}`$. Cones are infinite, and a finite set of points can be separated by cones at a low level. So we may replace the $`\Omega_{j_r}`$ by smaller cones that are pairwise disjoint.

**Step 2: a single piece suffices for a special $`X`$.** Let $`\Gamma`$ be the group of all $`g\in A'`$ that fix every point outside $`\Omega_{j_1}`$. We claim that there is $`X\in\mathcal X`$ with

```math
X\cap g^{-1}P_1g\ne\emptyset\qquad\text{for all }g\in\Gamma. \tag{7}
```

The group $`\Gamma`$ is closed in $`A'`$, so it is a union of compact sets $`O_1\subseteq O_2\subseteq\cdots`$ such that every element lies in some $`O_t`$. For $`r\ge2`$ the set $`P_r^t=\bigcup_{g\in O_t}g^{-1}P_rg`$ is compact, and it displaces $`\Omega_{j_r}`$: for $`g\in\Gamma`$ and $`p\in P_r`$ the set $`g^{-1}pg\Omega_{j_r}=g^{-1}p\Omega_{j_r}`$ is disjoint from $`g^{-1}\Omega_{j_r}=\Omega_{j_r}`$. By the choice of $`m`$ there is $`X_t\in\mathcal X`$ that is disjoint from $`P_2^t\cup\dots\cup P_m^t`$. For $`g\in O_t`$ the group $`gX_tg^{-1}`$ lies in $`\mathcal X`$ and meets $`P_1\cup\dots\cup P_m`$. So $`X_t`$ meets some $`g^{-1}P_rg`$, and here $`r=1`$. Let $`X\in\mathcal X`$ be a limit of a subsequence of $`(X_t)`$. For $`g\in\Gamma`$ all but finitely many $`X_t`$ meet the compact set $`g^{-1}P_1g`$, so $`X`$ does too.

Let $`\lambda_0`$ be the level of $`j_1`$. Choose $`g\in N`$ with $`gj_1=(\lambda_0,0)`$. Replacing $`X`$ by $`gXg^{-1}`$, $`P_1`$ by $`gP_1g^{-1}`$ and $`\Gamma`$ by $`g\Gamma g^{-1}`$ we may assume

```math
j_1=(\lambda_0,0).
```

**Step 3: two families of elements.** For $`\mu\in\Lambda`$ let $`A'_\mu`$ be the open subgroup of all $`nq\in A'`$ such that $`q`$ is the identity on $`(0,\mu]`$. For $`g=nq\in A'_\mu`$ and an index $`j`$ of level at most $`\mu`$ let $`g(j)=n(qj)`$. Then

```math
(gz)_\kappa=g(\kappa,z|\kappa)\,z_\kappa\qquad(\kappa\le\mu),
```

and so the formulas (1) hold for elements of $`A'_\mu`$ and indices of level at most $`\mu`$. Let $`M_\mu`$ be the subgroup of all $`g\in A'_\mu`$ with $`g(j)\in U`$ for all $`j`$ of level at most $`\mu`$. It contains $`W`$. The compact set $`P_1`$ lies in finitely many cosets $`Wn_rq_r`$. For all small $`\mu`$ the $`q_r`$ are the identity on $`(0,\mu]`$ and the labels of the $`n_r`$ at levels at most $`\mu`$ lie in $`U`$. Fix $`\mu<\lambda_0`$ with $`P_1\subseteq M_\mu`$ and let $`i=(\mu,0)`$. Then $`\Omega_i\subseteq\Omega_{j_1}`$.

The set of all indices $`j`$ with $`pj\in P_1i`$ for some $`p\in P_1`$ is finite, since $`P_1`$ is compact and $`I`$ is discrete. For $`\kappa\in\Lambda`$ with $`\mu<\kappa<\lambda_0`$ and $`h\in A`$ with $`ho\ne o`$ let $`g_0=h^{[(\kappa,0)]}\in\Gamma`$. Then $`g_0i=(\mu,s)`$, where $`s`$ has support $`\{\kappa\}`$. These indices are different for different $`\kappa`$. So we can choose $`g_0`$ such that $`i'=g_0i`$ satisfies

```math
P_1i\cap P_1i'=\emptyset. \tag{8}
```

The labels of $`g_0`$ at levels at most $`\mu`$ are 1. So $`P_2:=g_0^{-1}P_1g_0\subseteq M_\mu`$. (The former $`P_2`$ is no longer needed.) Let $`p\in P_1`$. The cone $`p\Omega_{i'}=\Omega_{pi'}`$ lies in $`p\Omega_{j_1}`$, which is disjoint from $`\Omega_{j_1}`$, and so $`g_0`$ fixes it pointwise. Hence $`g_0^{-1}pg_0i=pi'`$. This shows that $`P_2i=P_1i'`$, and that neither $`P_1i`$ nor $`P_2i`$ contains $`i`$. Let

```math
I_*=\{i\}\cup P_1i\cup P_2i,
```

a finite set of indices of level $`\mu`$. By (8) this is a disjoint union.

For every $`\alpha\in A`$ the elements $`\alpha^{[i]}`$ and $`g_0\alpha^{[i]}`$ lie in $`\Gamma`$. By (7) we can choose $`p_{1,\alpha}\in P_1`$ and $`p_{2,\alpha}\in P_2`$ with

```math
x_{c,\alpha}:=(\alpha^{[i]})^{-1}\,p_{c,\alpha}\,\alpha^{[i]}\in X\qquad(c=1,2).
```

Let $`W_*`$ be the open subgroup of all $`w\in W`$ that fix $`I_*`$ pointwise. The set $`P_c`$ is contained in finitely many cosets $`W_*p`$. So for $`c=1,2`$ the group $`A`$ is a finite union of sets $`Y_{c,1},Y_{c,2},\dots`$ such that $`p_{c,\alpha}p_{c,\beta}^{-1}\in W_*`$ whenever $`\alpha,\beta`$ lie in the same set $`Y_{c,l}`$.

**Step 4: labels.** Let $`\alpha,\beta\in Y_{c,l}`$, $`v=p_{c,\alpha}p_{c,\beta}^{-1}\in W_*`$ and

```math
x=x_{c,\alpha}x_{c,\beta}^{-1}=(\alpha^{[i]})^{-1}\,p_{c,\alpha}\,(\alpha\beta^{-1})^{[i]}\,p_{c,\beta}^{-1}\,\beta^{[i]}\in X.
```

Modulo $`N`$ this is $`v`$, so $`x\in N`$. The elements $`\alpha^{[i]}`$ and $`\beta^{[i]}`$ act trivially on functions on $`\{\kappa>\mu\}`$. So $`x`$ acts on these functions, and on the indices of level $`\mu`$, in the same way as $`v`$. Hence the labels of $`x`$ at levels above $`\mu`$ are those of $`v`$ and lie in $`U`$, and $`x`$ fixes $`I_*`$ pointwise. At levels below $`\mu`$ all five factors have labels in $`U`$, so $`x`$ does too. Let $`j`$ have level $`\mu`$. The index $`p_{c,\beta}^{-1}j`$ equals $`i`$ if and only if $`j=i_x:=p_{c,\beta}i`$. We have $`i_x\in P_ci`$, so $`i_x\ne i`$, and $`p_{c,\alpha}i=vi_x=i_x`$. By (1)

```math
x(i)=\alpha^{-1}v(i)\beta,\qquad x(i_x)\in U\alpha\beta^{-1}U,\qquad x(j)=v(j)\in U\quad(j\ne i,i_x). \tag{9}
```

Let $`G_*`$ be the set of all $`g\in N`$ that fix $`I_*`$ pointwise and have $`g(j)\in U`$ for all $`j\notin I_*`$. By (1) this is a group, and $`g\mapsto g(j)`$ is a homomorphism $`G_*\to A`$ for each $`j\in I_*`$. For $`c=1,2`$ let $`X_c\le X\cap G_*`$ be the group generated by all elements $`x`$ as above. By (9)

```math
g(j)\in U\qquad\text{for }g\in X_c\text{ and }j\in I_*\setminus(\{i\}\cup P_ci). \tag{10}
```

*The group $`A_1=\{g(i):g\in X_1\}`$ is dense in $`A`$.* For each nonempty $`Y_{1,l}`$ fix $`\beta_l\in Y_{1,l}`$. If $`\alpha\in Y_{1,l}`$, then (9) with $`\beta=\beta_l`$ gives $`\alpha\in U\beta_lA_1`$. So $`A`$ is a finite union of double cosets $`U\beta_lA_1`$, and the claim follows from property (F), see (6).

**Step 5: many elements in $`X\cap L_i`$.** Write $`Q_A=Q_n\le A`$. It normalises $`U`$, so $`Q_AU`$ is a group in which $`U`$ is normal, and $`Q_AU/U\cong Q_A`$. We claim

```math
X\cap L_i\text{ contains an element with label in }qU\text{ at }i,\text{ for every }q\in Q_A. \tag{11}
```

For $`c=1,2`$ let $`X_c^Q`$ be the group generated by the elements $`x`$ in Step 4 with $`\alpha,\beta\in Q_A\cap Y_{c,l}`$ for some $`l`$. By (9) their labels at $`i`$ and at the points of $`P_ci`$ lie in $`Q_AU`$, and $`x(i)\in\alpha^{-1}\beta U`$. For each of the two values of $`c`$ let $`Q'\le Q_A`$ be the image of $`X_c^Q`$ under $`g\mapsto g(i)U`$. It contains $`\alpha^{-1}\beta`$ for all $`\alpha,\beta\in Q_A\cap Y_{c,l}`$. So $`Q_A`$ is a union of finitely many cosets $`\beta Q'`$. As $`Q_A`$ is infinite and simple, $`Q'=Q_A`$.

Let $`s,t\in Q_A`$. Choose $`g\in X_1^Q`$ with $`g(i)\in sU`$ and $`h\in X_2^Q`$ with $`h(i)\in tU`$. Consider $`[g,h]\in X\cap G_*`$. Its label at $`i`$ lies in $`[s,t]U`$. For $`j\in P_1i`$ we have $`g(j)\in Q_AU`$ and, by (10) and (8), $`h(j)\in U`$, so the label $`[g(j),h(j)]`$ lies in $`U`$. The same holds for $`j\in P_2i`$ with the roles exchanged. So $`[g,h]\in X\cap L_i`$. The set of $`q\in Q_A`$ for which (11) holds is a subgroup, it contains all commutators, and $`Q_A`$ is perfect. This proves (11).

**Step 6: conclusion.** Let $`J=\pi_i(X\cap L_i)`$. It is a closed subgroup of $`A`$, because $`\pi_i`$ is a closed map. We show $`J=A`$.

*$`J`$ is commensurated by $`A_1`$.* Let $`g\in X_1`$ and $`a=g(i)`$. The group $`L_i`$ acts on the indices of level $`\mu`$ through its labels at higher levels, which lie in $`U`$. So its orbits there are orbits of $`W`$, which are finite. Hence the subgroup $`L_i\cap G_*`$ of all elements of $`L_i`$ that fix $`I_*`$ pointwise is open and has finite index in $`L_i`$. For $`j\in I_*\setminus\{i\}`$ the map $`k\mapsto k(j)`$ is a homomorphism $`L_i\cap G_*\to U`$, and $`U\cap g(j)^{-1}Ug(j)`$ has finite index in $`U`$. So the open subgroup

```math
L^g=\{k\in L_i\cap G_*: g(j)k(j)g(j)^{-1}\in U\text{ for all }j\in I_*\setminus\{i\}\}
```

has finite index in $`L_i`$. For $`k\in L^g`$ the element $`gkg^{-1}`$ lies in $`G_*`$, and all its labels outside $`i`$ lie in $`U`$. So $`gkg^{-1}\in L_i`$, and $`\pi_i(gkg^{-1})=a\pi_i(k)a^{-1}`$. Therefore $`J^g=\pi_i(X\cap L^g)`$ is a closed subgroup of finite index in $`J`$ with $`aJ^ga^{-1}\le J`$. So $`J\cap a^{-1}Ja`$ has finite index in $`J`$ for all $`a\in A_1`$. Using $`a^{-1}`$ as well, $`J\cap a^{-1}Ja`$ has finite index in both $`J`$ and $`a^{-1}Ja`$.

*A normal subgroup.* For a t.d.l.c.s.c. group $`G`$ let $`R(G)`$ be the intersection of all closed subgroups of finite index. If $`G_1\le G`$ is closed of finite index, then $`R(G_1)=R(G)`$. So $`a^{-1}R(J)a=R(a^{-1}Ja)=R(J\cap a^{-1}Ja)=R(J)`$ for $`a\in A_1`$. The normaliser in $`A`$ of the closed subgroup $`R(J)`$ is closed and contains the dense subgroup $`A_1`$. So $`R(J)`$ is a closed normal subgroup of $`A`$.

*$`R(J)\cap Uq\ne\emptyset`$ for every $`q\in Q_A`$.* Let $`J_1\le J`$ be closed of finite index. The group $`J\cap UQ_A`$ maps onto $`UQ_A/U\cong Q_A`$ by (11). So the image of its subgroup $`J_1\cap UQ_A`$ has finite index in $`Q_A`$, and it is $`Q_A`$. Hence $`J_1\cap Uq\ne\emptyset`$. The groups $`J_1`$ are directed under intersection and $`Uq`$ is compact, so the claim follows.

For $`q\ne1`$ we have $`1\notin Uq`$. So $`R(J)\ne1`$, and by (6) $`N_n\le R(J)`$. In particular $`U\le R(J)`$, and then $`Q_A\le R(J)`$ by the last claim. So $`R(J)=A`$ and $`J=A`$. $`\square`$

## 5. The group $`S`$

*Proof of the Theorem.* We take the limit of the groups $`H_n`$ as in [S, Section 4]. For $`n\ge1`$ let $`\pi_n:L_n\to H_n`$ be the map $`\pi_i`$ on the open subgroup $`L_i\le N_{n+1}`$ of $`H_{n+1}`$, for a fixed $`i=(\lambda,0)`$. By [S, Section 4], which uses only [S, Proposition 5], there are t.d.l.c.s.c. groups $`S_1\le S_2\le\cdots`$, each open in the next, and continuous open and closed surjective homomorphisms $`\rho_n:S_n\to H_n`$ with compact kernels $`C_n`$ such that

```math
\rho_{n+1}(S_n)=L_n,\qquad S_n=\rho_{n+1}^{-1}(L_n),\qquad \pi_n\circ\rho_{n+1}=\rho_n\text{ on }S_n,\qquad C_1\ge C_2\ge\cdots.
```

Every identity neighbourhood of $`S=\bigcup_nS_n`$ contains $`C_n`$ for all large $`n`$, and $`S`$ is topologically simple.

*$`S`$ is not elementary.* The group $`\rho_1^{-1}(P)`$ is a closed subgroup of $`S`$ with quotient $`P=\mathrm{SL}_2(\mathbb Q_p)`$. The class of elementary groups is closed under closed subgroups and quotients ([Wesolek, Theorem 1.3](https://arxiv.org/abs/1405.4851)), and $`P`$ is not elementary.

*$`S`$ has no other uniformly recurrent subgroups.* Let $`\mathcal X`$ be a uniformly recurrent subgroup of $`S`$ with $`\mathcal X\ne\{1\}`$. By minimality $`\{1\}\notin\mathcal X`$. As in Step 1 there is a compact set $`P_0\subset S`$ with $`1\notin P_0`$ and $`X\cap P_0\ne\emptyset`$ for all $`X\in\mathcal X`$. For all large $`n`$ we have $`P_0\subseteq S_{n+1}`$ and $`P_0\cap C_{n+1}=\emptyset`$. Let $`n\ge2`$ be such a number and let $`\mathcal X_n\subseteq\mathrm{Sub}(H_{n+1})`$ be the closure of

```math
\{\rho_{n+1}(X\cap S_{n+1}):X\in\mathcal X\}.
```

This set is nonempty and invariant under $`H_{n+1}=\rho_{n+1}(S_{n+1})`$. All its elements meet the compact set $`\rho_{n+1}(P_0)`$, which does not contain 1. So $`\{1\}\notin\mathcal X_n`$. By Proposition 3 there is $`\tilde X\in\mathcal X_n`$ with $`\pi_n(\tilde X\cap L_n)=H_n`$. Let $`X^{(r)}\in\mathcal X`$ with $`\rho_{n+1}(X^{(r)}\cap S_{n+1})\to\tilde X`$. After passing to a subsequence, $`X^{(r)}`$ converges to some $`X_n\in\mathcal X`$.

We have $`\tilde X\subseteq\rho_{n+1}(X_n\cap S_{n+1})`$. Indeed, let $`\tilde x\in\tilde X`$. There are $`x_r\in X^{(r)}\cap S_{n+1}`$ with $`\rho_{n+1}(x_r)\to\tilde x`$. The map $`\rho_{n+1}`$ is proper, so a subsequence of $`(x_r)`$ converges to some $`x\in S_{n+1}`$. Then $`x\in X_n`$ and $`\rho_{n+1}(x)=\tilde x`$.

Let $`h\in H_n`$. Choose $`\tilde x\in\tilde X\cap L_n`$ with $`\pi_n(\tilde x)=h`$ and $`x\in X_n\cap S_{n+1}`$ with $`\rho_{n+1}(x)=\tilde x`$. Then $`x\in\rho_{n+1}^{-1}(L_n)=S_n`$ and $`\rho_n(x)=h`$. So $`\rho_n(X_n\cap S_n)=H_n`$, that is,

```math
S_n=(X_n\cap S_n)\,C_n .
```

This holds for all large $`n`$. Let $`x\in S`$. For large $`n`$ we have $`x\in S_n`$, so $`x=x_nc_n`$ with $`x_n\in X_n`$ and $`c_n\in C_n`$. As $`c_n\to1`$, we get $`x_n\to x`$. So $`x`$ lies in every limit point of the sequence $`(X_n)`$. Hence $`X_n\to S`$ and $`S\in\mathcal X`$. By minimality $`\mathcal X=\{S\}`$. $`\square`$

## 6. Remarks

1. **What is not covered.** The first sentence of Problem 9.5 asks for a characterisation of the groups without nontrivial uniformly recurrent subgroups. The Theorem does not give one. It shows that such a characterisation cannot be found within the elementary groups.
2. **Compact generation.** $`S`$ is a strictly increasing union of open subgroups, so it is not compactly generated. The question of Le Boudec and Matte Bon for compactly generated groups that are not discrete is not touched.
3. **The role of (F).** If $`A`$ has a proper closed subgroup $`D`$ with $`A=UD`$, then the elements of $`N`$ with all labels in $`D`$ form together with $`Q`$ a proper closed cocompact subgroup of $`A'`$. Its conjugates form a compact invariant set, and there is a nontrivial uniformly recurrent subgroup. The choice of $`K`$ and $`U`$ in $`\mathrm{SL}_2(\mathbb Z_p)`$ excludes this at the first step, and Lemma 2 excludes it at all later steps.
4. **Other starting groups.** The proof works for every t.d.l.c.s.c. group $`P`$ in place of $`\mathrm{SL}_2(\mathbb Q_p)`$ that is topologically perfect, has no proper closed subgroup of finite index and has compact open subgroups $`U\le K`$ as in Lemma 2(b). The group $`S`$ that we get is topologically simple and has no nontrivial uniformly recurrent subgroups. It is not elementary if $`P`$ is not elementary.
