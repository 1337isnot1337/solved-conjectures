# A totally disconnected locally compact group that is not [Sim]-well-founded

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. The question and the answer

"T.d.l.c.s.c." means totally disconnected, locally compact and second countable. In [*A class of well-founded totally disconnected locally compact groups*](https://arxiv.org/abs/2108.02952), Reid defines a partial order $`\ll_{\mathsf S}`$ on the set of compactly generated open subgroups of a group, for every class $`\mathsf S`$ of groups with a property called (S). A group is *$`\mathsf S`$-well-founded* if this order is well-founded. Let $`[\mathrm{Sim}]`$ be the class of all topologically simple t.d.l.c.s.c. groups. Property (S) forces the non-elementary groups in $`\mathsf S`$ to be topologically simple, so $`[\mathrm{Sim}]`$ is the largest choice if elementary groups are disregarded. Reid asks:

> [Question 1.14](https://arxiv.org/pdf/2108.02952#page=7). Is every t.d.l.c.s.c. group $`[\mathrm{Sim}]`$-well-founded?

**Theorem 1.** Let $`G`$ be the compactly generated t.d.l.c.s.c. group of [this proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-elementary-group-without-simple-sections/PROOF.md), which is not elementary and has no section that is non-discrete, compactly generated and topologically simple. Then $`G`$ is not $`[\mathrm{Sim}]`$-well-founded. More generally, $`G`$ is not $`\mathsf S`$-well-founded for any class $`\mathsf S`$ with property (S).

So the answer to Question 1.14 is no.

**Method.** A compactly generated $`\mathsf S`$-well-founded group has a certain closed characteristic subgroup $`G_0`$ of smaller rank. We show that every simple quotient that enters the definition of $`G_0`$ is trivial on many commutators, so that $`G_0\ne\{1\}`$. Every non-trivial closed normal subgroup of this kind contains a subgroup that maps onto $`G`$ again. So its rank cannot be smaller.

## 2. What we use

**From Reid's paper.** Let $`\mathcal E`$ be the class of elementary t.d.l.c.s.c. groups. For a compactly generated t.d.l.c.s.c. group $`G`$ let $`\mathrm{Res}_\omega(G)`$ be the smallest closed normal subgroup whose quotient is elementary of finite rank. It is contained in $`\mathrm{Res}(G)`$, the intersection of all open normal subgroups. Fix a class $`\mathsf S`$ with property (S). By part (a) of [this property](https://arxiv.org/pdf/2108.02952#page=12), the groups in $`\mathsf S\setminus\mathcal E`$ are topologically simple. By Lemma 2.18 the class $`[\mathrm{Sim}]`$ has property (S). Every $`\mathsf S`$-well-founded group $`G`$ has a rank $`\xi^{\mathsf S}(G)`$, which is an ordinal. A closed subgroup $`H`$ of $`G`$ is a *RIO subgroup* if every compactly generated open subgroup of $`H`$ is an intersection of open subgroups of $`G`$. Open subgroups and closed normal subgroups are RIO subgroups, and a RIO subgroup of a RIO subgroup is a RIO subgroup.

- (W1) [Theorem 4.8](https://arxiv.org/pdf/2108.02952#page=29). Let $`G`$ be a compactly generated, non-compact, $`\mathsf S`$-well-founded t.d.l.c.s.c. group and let $`R=\mathrm{Res}_\omega(G)`$. Let $`G_0`$ be the intersection of $`R`$ with all closed normal subgroups $`M`$ of $`R`$ such that $`R/M\in\mathsf S\setminus\mathcal E`$ and the normaliser of $`M`$ has finite index in $`G`$. Then $`G_0`$ is characteristic in $`G`$ and $`\xi^{\mathsf S}(G_0)\lt\xi^{\mathsf S}(G)`$.
- (W2) [Lemma 4.7(i)](https://arxiv.org/pdf/2108.02952#page=29). If $`G`$ is $`\mathsf S`$-well-founded and $`H`$ is a RIO subgroup of $`G`$, then $`H`$ is $`\mathsf S`$-well-founded and $`\xi^{\mathsf S}(H)\le\xi^{\mathsf S}(G)`$.
- (W3) [Theorem 4.14(ii)](https://arxiv.org/pdf/2108.02952#page=32). If $`G`$ is $`\mathsf S`$-well-founded and $`N`$ is a closed normal subgroup of $`G`$, then $`G/N`$ is $`\mathsf S`$-well-founded and $`\xi^{\mathsf S}(G/N)\le\xi^{\mathsf S}(G)`$.

The class $`\mathcal E`$ contains all abelian t.d.l.c.s.c. groups and is closed under extensions. So all solvable t.d.l.c.s.c. groups are elementary (use the closures of the derived subgroups).

**From the earlier proof.** We use the notation of [Sections 3 to 6](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/non-elementary-group-without-simple-sections/PROOF.md). The group $`G`$ acts faithfully on a countable forest $`X=I\times\mathcal V(X)`$ with open vertex stabilisers. The children of a vertex $`y`$ are the vertices $`y[x]`$ with $`x\in X`$, and every vertex has a height in $`\mathbb Z`$, which drops by 1 from a vertex to its children. The connected components of the forest are indexed by $`I=\mathbb Z\times\mathbb Z`$. For $`g\in G`$ and $`y\in X`$ the label $`g_y\in G`$ is given by $`g(y[x])=g(y)[g_y(x)]`$, and $`g\mapsto g_y`$ is a continuous homomorphism on the stabiliser of $`y`$. The element $`\iota_y(h)`$ has label $`h`$ at $`y`$ and fixes all vertices that are not strictly below $`y`$. There are spine vertices $`(i;a_m)`$ with $`i\in I`$ and $`m\in\mathbb Z`$, of height $`m`$, with $`(i;a_m)[o]=(i;a_{m-1})`$, where $`o\in X`$ is itself a spine vertex. The group is $`G=\langle W,F,b,c,t,f\rangle`$ with a compact open subgroup $`W`$. We need the following facts.

- (G1) $`G`$ is compactly generated and not elementary (Sections 5 and 6).
- (G2) $`\langle b,c,t\rangle`$ is transitive on the set of spine vertices. We have $`\iota_y(G)\le G`$ for every spine vertex $`v`$ and $`y\in\{v,v[1],v[2]\}`$ (Lemma 5 and its proof).
- (G3) $`W`$, $`F`$, $`b`$, $`c`$ and $`f`$ preserve all heights, and $`t`$ raises all heights by 1. The group $`W`$ acts trivially on $`I`$.
- (G4) $`F=\mathrm{Sym}(\{o,1,2\})`$, and $`u\in F\cap W`$ is the element that exchanges $`1`$ and $`2`$. We have $`u=\iota_*(u)`$ for the spine vertex $`*=((0,-1);a_0)`$. For any choice of elements $`h_y\in W`$, $`y\in X`$, there is exactly one element of $`W`$ with the labels $`h_y`$ (Lemma 3(a)).
- (G5) If $`N`$ is a normal subgroup of $`G`$ and $`\iota_v(u)\in N`$ for a spine vertex $`v`$, then $`\iota_{v[2]}(h)\,\iota_{v[1]}(h^{-1})\in N`$ for all $`h\in G`$. This is the computation (6.1), which holds for every normal subgroup that contains $`\iota_v(u)`$.

We write $`[x,y]=xyx^{-1}y^{-1}`$, and $`[A,A]`$ is the abstract group generated by all commutators of elements of $`A`$.

## 3. Rigid stabilisers

**Lemma 2.** (a) $`G`$ is transitive on $`X`$.

(b) $`\mathrm{Res}(G)`$ acts trivially on $`I`$ and preserves all heights.

(c) $`u=[g,h]`$ for some $`g,h\in G`$.

*Proof.* (a) Let $`\Omega=Go`$. By (G2) it contains all spine vertices, and it contains $`1`$ and $`2`$ because of $`F`$. The set $`X`$ is the union of sets $`X_0\subseteq X_1\subseteq\cdots`$ with $`X_0=\{o,1,2\}`$ and $`X_{n+1}=I\times\mathcal V(X_n)`$. So each $`x\in X_{n+1}`$ has the form $`x=(i;a_m)[x_1]\cdots[x_k]`$ with $`x_j\in X_n`$. If $`X_n\subseteq\Omega`$, choose $`h_j\in G`$ with $`h_j(o)=x_j`$ and let $`v_j=(i;a_{m-j})`$. The element

```math
\iota_{v_0}(h_1)\,\iota_{v_1}(h_2)\cdots\iota_{v_{k-1}}(h_k)
```

lies in $`G`$ by (G2). It maps $`v_k=v_0[o]\cdots[o]`$ to $`x`$, since the factors, from right to left, replace the last entry $`o`$ by $`x_k`$, the entry before it by $`x_{k-1}`$, and so on. So $`x\in\Omega`$.

(b) By (G3) the action of $`G`$ on $`I`$ has an open kernel. Also by (G3) there is a homomorphism $`G\to\mathbb Z`$ such that each $`g\in G`$ raises all heights by the image of $`g`$. Its kernel contains $`W`$ and is open.

(c) By (G4) there is $`w\in W`$ with label $`u`$ at the vertices $`((0,q);a_0)`$ with $`q\ge0`$ and trivial labels elsewhere. The element $`c`$ has trivial labels, maps $`((0,q);a_0)`$ to $`((0,q+1);a_0)`$ for all $`q\in\mathbb Z`$ and fixes the other vertices $`(i;a_0)`$. So $`cw^{-1}c^{-1}`$ has the label $`u^{-1}`$ at $`((0,q);a_0)`$ for $`q\ge1`$ and trivial labels elsewhere. Both $`w`$ and $`cw^{-1}c^{-1}`$ fix the vertices $`(i;a_0)`$, so $`[w,c]=w\cdot cw^{-1}c^{-1}`$ has the label $`u`$ at $`((0,0);a_0)`$ and trivial labels elsewhere. Hence $`[w,c]=\iota_{((0,0);a_0)}(u)`$. As $`c^{-1}`$ has trivial labels and maps $`((0,0);a_0)`$ to $`*`$, conjugation by $`c^{-1}`$ gives $`[c^{-1}wc,c]=\iota_*(u)=u`$. $`\square`$

For $`z\in X`$ let $`G[z]`$ be the group of all $`g\in G`$ that fix every vertex that is not strictly below $`z`$. The following is clear.

- (3.1) $`gG[z]g^{-1}=G[g(z)]`$ for $`g\in G`$. If $`z\ne z'`$ have the same height, then $`G[z]`$ and $`G[z']`$ commute, because no vertex is strictly below both.
- (3.2) The elements of $`G[z]`$ fix all vertices whose height is at least the height of $`z`$.
- (3.3) $`G[z]`$ is not solvable. For a spine vertex $`v`$ the group $`G[v]`$ contains $`\iota_v(G)\cong G`$, and $`G`$ is not solvable because it is not elementary. By (3.1) and Lemma 2(a) the statement follows for all $`z`$.

**Lemma 3.** Let $`N\ne\{1\}`$ be a normal subgroup of $`G`$ that is contained in $`\mathrm{Res}(G)`$. Then $`N`$ fixes no vertex, and $`[G[z],G[z]]\le N`$ for all $`z\in X`$.

*Proof.* The set of vertices that are fixed by $`N`$ is $`G`$-invariant. It is not $`X`$, so it is empty by Lemma 2(a). Let $`z\in X`$ and choose $`g\in N`$ with $`g(z)\ne z`$. By Lemma 2(b), $`g(z)`$ and $`z`$ have the same height. Let $`r,s\in G[z]`$ and $`a=grg^{-1}`$. By (3.1), $`a`$ commutes with all elements of $`G[z]`$. The element $`ar^{-1}=g\cdot rg^{-1}r^{-1}`$ lies in $`N`$, and so does

```math
[ar^{-1},s]=a\,(r^{-1}sr)\,a^{-1}s^{-1}=r^{-1}srs^{-1}=[r^{-1},s].
```

These commutators generate $`[G[z],G[z]]`$. $`\square`$

## 4. Simple quotients

Let $`R=\mathrm{Res}_\omega(G)`$. Since $`G/R`$ is elementary and $`G`$ is not, $`R\ne\{1\}`$. Since $`R\le\mathrm{Res}(G)`$, Lemma 3 applies to $`R`$. For $`z\in X`$ let $`R[z]=R\cap G[z]`$ and $`D_z=[R[z],R[z]]`$. By Lemma 3, $`[G[z],G[z]]\le R[z]`$. So $`D_z`$ contains the second derived subgroup of $`G[z]`$, and (3.3) gives $`D_z\ne\{1\}`$.

**Lemma 4.** Let $`M`$ be a closed normal subgroup of $`R`$ such that $`S=R/M`$ is topologically simple and not elementary. Then $`D_z\le M`$ for all $`z\in X`$.

*Proof.* Let $`\varphi:R\to S`$ be the quotient map. Suppose that $`D_{z_1}\not\le M`$ for some $`z_1\in X`$. By Lemma 3 there is $`r\in R`$ with $`z_2=r(z_1)\ne z_1`$. Then $`D_{z_2}=rD_{z_1}r^{-1}\not\le M`$, since $`M`$ is normal in $`R`$. By Lemma 2(b), $`z_1`$ and $`z_2`$ have the same height $`j`$.

Let $`T`$ be the group of all $`g\in R`$ that fix all vertices of height at least $`j`$. It is normal in $`R`$, because $`R`$ preserves heights. By (3.2) it contains $`R[z_1]`$ and $`R[z_2]`$. So $`\varphi(T)`$ is a non-trivial normal subgroup of $`S`$, and it is dense. The elements of $`T`$ fix $`z_1`$ and $`z_2`$, and therefore $`T`$ normalises $`R[z_1]`$ and $`R[z_2]`$ by (3.1). For $`k=1,2`$ let $`A_k`$ be the closure of $`\varphi(R[z_k])`$ in $`S`$. The normaliser of $`A_k`$ in $`S`$ is closed and contains the dense subgroup $`\varphi(T)`$. So $`A_k`$ is a closed normal subgroup of $`S`$. It is not trivial, because $`D_{z_k}\not\le M`$. Hence $`A_1=A_2=S`$. By (3.1), $`R[z_1]`$ and $`R[z_2]`$ commute, and so $`A_1`$ and $`A_2`$ commute. Therefore $`S`$ is abelian, and then it is elementary. This is a contradiction. $`\square`$

## 5. Proof of Theorem 1

Let $`\mathsf S`$ be a class with property (S), and suppose that $`G`$ is $`\mathsf S`$-well-founded. The group $`G`$ is not compact, because compact groups are elementary. Let $`G_0\le R`$ be the subgroup in (W1). It is a closed normal subgroup of $`G`$, and

```math
\xi^{\mathsf S}(G_0)\lt\xi^{\mathsf S}(G). \tag{5.1}
```

The quotients $`R/M`$ in the definition of $`G_0`$ belong to $`\mathsf S\setminus\mathcal E`$, so they are topologically simple and not elementary. By Lemma 4, $`G_0`$ contains $`D_z\ne\{1\}`$. So Lemma 3 applies to $`G_0`$ and gives $`[G[z],G[z]]\le G_0`$ for all $`z\in X`$.

Let $`v`$ be a spine vertex. By Lemma 2(c), $`\iota_v(u)`$ is a commutator of two elements of $`\iota_v(G)\le G[v]`$. So $`\iota_v(u)\in G_0`$, and by (G5)

```math
\iota_{v[2]}(h)\,\iota_{v[1]}(h^{-1})\in G_0\qquad\text{for all }h\in G. \tag{5.2}
```

Let $`Q`$ be the group of all $`g\in G_0`$ that fix every vertex that is not strictly below $`v[1]`$ or $`v[2]`$. It is a closed subgroup, and it is normalised by the open subgroup $`O`$ of all elements of $`G_0`$ that fix $`v[1]`$ and $`v[2]`$. Also $`Q\le O`$. So $`Q`$ is a closed normal subgroup of an open subgroup of $`G_0`$, and it is a RIO subgroup of $`G_0`$. The elements of $`Q`$ fix $`v[2]`$. So $`g\mapsto g_{v[2]}`$ is a continuous homomorphism $`Q\to G`$. By (5.2) it is surjective. Since $`Q`$ is σ-compact, the homomorphism is open, and $`G`$ is isomorphic to a quotient of $`Q`$ by a closed normal subgroup. Now (W2) and (W3) give

```math
\xi^{\mathsf S}(G)\le\xi^{\mathsf S}(Q)\le\xi^{\mathsf S}(G_0),
```

which contradicts (5.1). So $`G`$ is not $`\mathsf S`$-well-founded. $`\blacksquare`$

## 6. Remarks

1. Reid notes that a positive answer to Question 1.14 would imply a positive answer to Question 1.12, whether every Noetherian t.d.l.c.s.c. group is well-founded. Theorem 1 closes this route, but it does not answer Question 1.12. The group $`G`$ is not Noetherian, because the open subgroup $`H`$ of all elements that preserve heights is not compactly generated. For $`n\ge0`$ let $`H_n`$ be the set of all $`g\in H`$ whose labels at all vertices of height at least $`n`$ lie in $`W`$. Then $`H`$ is the union of the increasing sequence of the proper open subgroups $`H_n`$.
2. We do not know whether $`G`$ has a section that is topologically simple and not elementary. Such a section would not be compactly generated.
