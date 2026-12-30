# A non-elementary group without simple sections

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. Result

A *t.d.l.c.s.c. group* is a totally disconnected, locally compact, second countable Hausdorff group. [Wesolek's class](https://arxiv.org/abs/1405.4851) $`\mathcal E`$ of *elementary* groups is the smallest class of t.d.l.c.s.c. groups that contains the second countable profinite groups and the countable discrete groups and is closed under group extensions, closed subgroups, Hausdorff quotients and directed unions of open subgroups. Let $`\mathcal S`$ be the class of all non-discrete, compactly generated, topologically simple, totally disconnected locally compact groups.

**Theorem 1.** There is a compactly generated t.d.l.c.s.c. group $`G`$ that is not elementary and has no closed subgroups $`N\trianglelefteq H`$ with $`H/N\in\mathcal S`$.

The group is given by explicit generators in Section 5. The theorem answers the same question in three places, each time with no.

- [Problem 9.2 of Caprace and Monod](https://arxiv.org/pdf/1801.05187#page=8): "Let $`G`$ be a second countable tdlc group that is not elementary. Must there exist closed subgroup $`H`$, $`K`$ of $`G`$ with $`K`$ normal in $`H`$ such that $`H/K`$ belongs to $`\mathcal S`$?"
- [Problem 19.70 of the Kourovka Notebook](https://arxiv.org/abs/1401.0300), by P. Wesolek and P.-E. Caprace: "Let $`G`$ be a non-elementary tdlcsc group. Is there a compactly generated closed subgroup $`H\leqslant G`$ such that $`H`$ has a continuous quotient in $`\mathcal S`$?"
- [Question 1.1 of Reid](https://arxiv.org/pdf/2108.02952#page=4), who asks whether the class of all t.d.l.c.s.c. groups satisfies the "elementary dichotomy". This is the same statement.

**Method.** The group $`G`$ acts on a countable set $`X`$ that is a forest in which the children of every vertex are again indexed by $`X`$. The local action of an element of $`G`$ at a vertex lies in $`G`$ again. In Section 6 we show that the intersection of the open normal subgroups of $`G`$ has a closed subgroup that maps continuously onto $`G`$. This contradicts the rank inequality for elementary groups. In Sections 7 to 9 we start with a section $`S\in\mathcal S`$ of $`G`$ and show that one can pass to the local action at a suitable vertex without losing $`S`$. This can be repeated infinitely often. The word length does not grow, and it drops unless the element lies in a small subgroup. In the end $`S`$ would come from this small subgroup, and that makes $`S`$ elementary.

## 2. Facts that we use

For a topological group $`G`$ let $`\mathrm{Res}(G)`$ be the intersection of all open normal subgroups of $`G`$. The *decomposition rank* $`\xi`$ assigns to every elementary group a countable ordinal.

- (R1) If $`G\ne\{1\}`$ is elementary and compactly generated, then $`\xi(\mathrm{Res}(G))\lt\xi(G)`$.
- (R2) If $`G`$ is elementary, then $`\xi(H)\le\xi(G)`$ for all closed subgroups $`H`$ of $`G`$ and $`\xi(G/N)\le\xi(G)`$ for all closed normal subgroups $`N`$ of $`G`$.
- (E1) If $`R`$ is elementary, $`Q`$ is a t.d.l.c.s.c. group and there is a continuous injective homomorphism $`Q\to R`$, then $`Q`$ is elementary.
- (E2) If $`Q`$ is elementary, $`R`$ is a t.d.l.c.s.c. group and there is a continuous injective homomorphism $`Q\to R`$ with dense normal image, then $`R`$ is elementary.
- (D) In a compactly generated totally disconnected locally compact group whose open normal subgroups have trivial intersection, the compact open normal subgroups form a basis of neighbourhoods of $`1`$.

References: (R1) is Lemma 4.12, (E1) is Theorem 1.3(2) and (E2) is Theorem 1.4 of [Wesolek's paper](https://arxiv.org/abs/1405.4851). (R2) is Proposition 3.5 of [Reid and Wesolek](https://arxiv.org/abs/1601.07317). (D) is Corollary 4.1 of [Caprace and Monod, *Decomposing locally compact groups into simple pieces*](https://arxiv.org/abs/0811.4101).

A continuous surjective homomorphism from a $`\sigma`$-compact locally compact group onto a locally compact group is open. We use this without mention.

**Lemma 2.** Let $`S\in\mathcal S`$ be second countable. Then $`S`$ is not compact, not elementary and has trivial centre. No quotient of a compactly generated residually discrete t.d.l.c.s.c. group is isomorphic to $`S`$. Every open subgroup of finite index in $`S`$ is equal to $`S`$.

*Proof.* A topologically simple profinite group is finite, and $`S`$ is not discrete. So $`S`$ is not compact. The only open normal subgroup of $`S`$ is $`S`$, because $`\{1\}`$ is not open. This gives the last statement, since an open subgroup of finite index contains an open normal subgroup. It also gives $`\mathrm{Res}(S)=S`$, so $`S`$ is not elementary by (R1). The centre is closed and normal. If it were not trivial, then $`S`$ would be abelian. Then all its compact open subgroups would be normal, so $`S`$ would be compact or discrete, which is excluded. Finally, let $`P`$ be compactly generated and residually discrete, and let $`P\to S`$ be a continuous open surjection. By (D) the images of the compact open normal subgroups of $`P`$ are compact open normal subgroups of $`S`$, so $`S`$ would be compact. $`\square`$

## 3. The set $`X`$

Let $`\Xi=\{o,1,2\}`$ and $`I=\mathbb Z\times\mathbb Z`$, and put $`i_*=(0,-1)\in I`$.

For a set $`Y`$ with a base point $`o`$ let $`\mathcal V(Y)`$ be the set of all sequences $`v=(v_l)_{l\gt j}`$ with $`j\in\mathbb Z`$ and $`v_l\in Y`$ for all integers $`l\gt j`$, such that $`v_l=o`$ for all but finitely many $`l`$. The number $`j`$ is the *height* of $`v`$. For $`y\in Y`$ let $`v[y]`$ be the sequence of height $`j-1`$ that extends $`v`$ by $`v_j=y`$. For $`m\in\mathbb Z`$ let $`a_m`$ be the sequence of height $`m`$ with all entries $`o`$. So $`a_{m-1}=a_m[o]`$, and every $`v\in\mathcal V(Y)`$ has the form $`a_m[y_1][y_2]\cdots[y_k]`$ for every sufficiently large $`m`$, with $`k=m-j`$.

We want a set $`X\supseteq\Xi`$ with $`X=I\times\mathcal V(X)`$, in which each $`\xi\in\Xi`$ is the element $`(i_*;a_0[\xi])`$. Put $`X_0=\Xi`$ and $`X_{n+1}=I\times\mathcal V(X_n)`$. Embed $`X_0`$ in $`X_1`$ by $`\xi\mapsto(i_*;a_0[\xi])`$, and embed $`X_{n+1}`$ in $`X_{n+2}`$ by applying the embedding $`X_n\to X_{n+1}`$ to all entries. The base point $`o`$ of $`X_0`$ is mapped to $`(i_*;a_{-1})`$, and we take the image of $`o`$ as the base point of each $`X_n`$. The embeddings respect base points, so they are well defined. Let $`X`$ be the union of the chain $`X_0\subseteq X_1\subseteq\cdots`$. A sequence in $`\mathcal V(X)`$ has only finitely many entries different from $`o`$, so $`X=I\times\mathcal V(X)`$. The set $`X`$ is countable. The *rank* of $`x\in X`$ is the least $`n`$ with $`x\in X_n`$.

> (3.1) If $`x=(i;v)\in X\setminus\Xi`$, then all entries of $`v`$ have smaller rank than $`x`$.

We now regard $`X`$ as a forest. For $`y=(i;v)\in X`$ and $`x\in X`$ put $`y[x]=(i;v[x])`$. This is a *child* of $`y`$, and $`y`$ is its *parent*. Every element of $`X`$ is $`y[x]`$ for exactly one pair $`(y,x)\in X\times X`$. The *height* of $`(i;v)`$ is the height of $`v`$. The connected components of the forest are the sets $`X^{(i)}=\{i\}\times\mathcal V(X)`$ for $`i\in I`$, because any two vertices of $`X^{(i)}`$ lie below $`(i;a_m)`$ for large $`m`$. The vertices $`(i;a_m)`$ are called *spine* vertices. With $`*=(i_*;a_0)`$ we have

> (3.2) $`\xi=*[\xi]`$ for all $`\xi\in\Xi`$. In particular $`o=*[o]=(i_*;a_{-1})`$ is a spine vertex.

**Labels.** Let $`P`$ be the group of all permutations of $`X`$ that map parents to parents. An element $`g\in P`$ maps the children of $`y`$ bijectively to the children of $`g(y)`$. So there is a unique permutation $`g_y\in\mathrm{Sym}(X)`$, the *label* of $`g`$ at $`y`$, with

```math
g(y[x])=g(y)[g_y(x)]\qquad(x\in X).
```

The labels satisfy

```math
(gh)_y=g_{h(y)}\,h_y ,\qquad (g^{-1})_y=\bigl(g_{g^{-1}(y)}\bigr)^{-1}. \tag{3.3}
```

An element $`g\in P`$ permutes the components, so $`P`$ acts on $`I`$, and on each component $`g`$ changes all heights by the same integer. An element of $`P`$ is determined on $`X^{(i)}`$ by its labels at the vertices of $`X^{(i)}`$ and by its value at one spine vertex $`(i;a_m)`$ for each large $`m`$.

For $`y\in X`$ and $`h\in\mathrm{Sym}(X)`$ let $`\iota_y(h)\in P`$ be the element with

```math
\iota_y(h)\bigl(y[x_1][x_2]\cdots[x_k]\bigr)=y[h(x_1)][x_2]\cdots[x_k]\qquad(k\ge1)
```

that fixes all vertices that are not strictly below $`y`$. Its label at $`y`$ is $`h`$ and all other labels are trivial. The map $`\iota_y`$ is an injective homomorphism. By (3.3),

> (3.4) if $`g\in P`$ has trivial labels at $`y`$ and at all vertices below $`y`$, then $`g\,\iota_y(h)\,g^{-1}=\iota_{g(y)}(h)`$.

Permutation groups on countable sets carry the topology of pointwise convergence. Point stabilisers are open in this topology.

## 4. The compact group $`W`$ and four permutations

Let $`F=\mathrm{Sym}(\Xi)`$ and let $`F_0`$ be the stabiliser of $`o`$ in $`F`$. So $`F_0`$ has order 2 and its non-trivial element $`u`$ exchanges $`1`$ and $`2`$.

**The action of $`F`$.** We extend the action of $`g\in F`$ from $`\Xi`$ to $`X`$ by recursion on the rank. If $`x\notin\Xi`$ has the form $`*[x_1]\cdots[x_k]`$ with $`k\ge1`$, then $`g(x)=*[g(x_1)][x_2]\cdots[x_k]`$, where $`x_1`$ has smaller rank by (3.1). All vertices that are not strictly below $`*`$ are fixed. By (3.2) the formula also holds for $`x=\xi\in\Xi`$. So $`F`$ acts faithfully on $`X`$ and

```math
g=\iota_*(g)\qquad(g\in F). \tag{4.1}
```

Here and later $`g\in F`$ denotes the permutation of $`X`$.

**The group $`W`$.** Call a set $`T\subseteq P`$ *admissible* if every $`w\in T`$ has the following three properties.

1. For every $`i\in I`$ the element $`w`$ fixes $`(i;a_m)`$ for all sufficiently large $`m`$.
2. $`w(\Xi)=\Xi`$ and $`w(o)=o`$.
3. $`w_y\in T`$ for all $`y\in X`$.

Let $`W`$ be the union of all admissible sets. It is admissible, so it is the largest admissible set. To prove that some permutations belong to $`W`$ it is enough to put them into an admissible set.

If $`w\in W`$, then $`w_y(o)=o`$ for all $`y`$ by 3 and 2. So if $`w`$ fixes $`(i;a_m)`$ then it fixes $`(i;a_m)[o]=(i;a_{m-1})`$. Together with 1 this shows that $`W`$ fixes all spine vertices. Hence $`W`$ acts trivially on $`I`$ and preserves all heights. By (3.2), for $`w\in W`$ and $`\xi\in\Xi`$ we have $`w(\xi)=*[w_*(\xi)]`$. Since $`w_*(\xi)\in\Xi`$, this gives

> (4.2) $`w(\xi)=w_*(\xi)`$ for all $`w\in W`$ and $`\xi\in\Xi`$.

**Lemma 3.** (a) $`W`$ is a compact subgroup of $`\mathrm{Sym}(X)`$, and $`w\mapsto(w_y)_{y\in X}`$ is a homeomorphism from $`W`$ onto $`W^X`$.

(b) $`F\cap W=F_0`$, and $`\iota_y(W)\le W`$ for all $`y\in X`$.

(c) $`W^\flat=\{w\in W: w|_\Xi=1\}`$ is an open subgroup of $`W`$ that is normalised by $`F`$. The group $`\langle W,F\rangle`$ is equal to $`W^\flat F`$.

*Proof.* (a) By (3.3) the sets $`\{ww':w,w'\in W\}`$ and $`\{w^{-1}:w\in W\}`$ are admissible. So $`W`$ is a group.

The orbits of $`W`$ on $`X`$ are finite. We show this by induction on the rank. Orbits of elements of $`\Xi`$ lie in $`\Xi`$. If $`x=(i;a_m)[x_1]\cdots[x_k]\notin\Xi`$, then $`Wx`$ is contained in the set of all $`(i;a_m)[x_1']\cdots[x_k']`$ with $`x_l'\in Wx_l`$, which is finite by (3.1) and induction. So the closure $`\overline W`$ of $`W`$ in $`\mathrm{Sym}(X)`$ is a compact group. If a sequence $`w_n\in W`$ converges to $`w`$ and $`y\in X`$, then the labels $`(w_n)_y`$ converge to $`w_y`$. Therefore $`\overline W`$ is admissible, and $`W=\overline W`$ is compact. This also shows that $`w\mapsto(w_y)_y`$ is continuous. It is injective because $`W`$ fixes the spine vertices. It remains to show that it is surjective.

Let $`h_y\in W`$ for $`y\in X`$. Since $`h_y(o)=o`$, there is exactly one map $`w:X\to X`$ that fixes all spine vertices and satisfies $`w(y[x])=w(y)[h_y(x)]`$ for all $`x,y\in X`$. It is bijective, because it preserves heights, fixes spine vertices and maps the children of $`y`$ bijectively to those of $`w(y)`$. So $`w\in P`$ has the labels $`h_y`$. By (3.2) it acts on $`\Xi`$ as $`h_*`$. Hence $`W\cup\{w\}`$ is admissible and $`w\in W`$.

(b) Every $`g\in F_0`$ fixes the spine vertices, since by (4.1) only vertices strictly below $`*`$ are moved and $`g(o)=o`$. The labels of $`g`$ are $`g`$ and $`1`$. So $`F_0`$ is admissible and $`F_0\le W`$. If $`g\in F\cap W`$ then $`g(o)=o`$, so $`g\in F_0`$. If $`h\in W`$, then by (a) there is $`w\in W`$ with label $`h`$ at $`y`$ and trivial labels elsewhere. Both $`w`$ and $`\iota_y(h)`$ fix $`(i;a_m)`$ for all $`i`$ and all large $`m`$, and they have the same labels. So $`\iota_y(h)=w\in W`$.

(c) $`W^\flat`$ is open because $`\Xi`$ is finite. Let $`g\in F`$, $`w\in W^\flat`$ and $`w'=gwg^{-1}`$. By (4.1) the only non-trivial label of $`g`$ is at $`*`$, and $`*`$ is fixed by $`g`$ and by $`w`$. So (3.3) gives $`w'_*=g\,w_*\,g^{-1}`$ and $`w'_y=w_{g^{-1}(y)}`$ for $`y\ne *`$. By (4.2) we have $`w_*\in W^\flat`$. The element $`w'`$ fixes $`(i;a_m)`$ for all $`i\in I`$ and $`m\ge0`$, and it acts trivially on $`\Xi`$. So $`W\cup\bigcup_{g\in F}gW^\flat g^{-1}`$ is admissible. Hence $`w'\in W`$, and $`w'\in W^\flat`$. This proves the first statement. By (b) every element of $`W`$ agrees on $`\Xi`$ with an element of $`F_0\le W`$, so $`W=W^\flat F_0`$, which gives the second one. $`\square`$

**Four more permutations.** We define $`b,c,t\in P`$ with trivial labels. For $`(l,q)\in I`$ and $`v\in\mathcal V(X)`$ put

```math
b(l,q;v)=(l+1,q;v),\qquad c(0,q;v)=(0,q+1;v),\qquad c(l,q;v)=(l,q;v)\ \text{ for } l\ne0,
```

and $`t(i;v)=(i;t(v))`$ for $`i\in I`$, where $`t`$ raises heights by 1: it maps a sequence $`(v_l)_{l\gt j}`$ to $`(v_{l-1})_{l\gt j+1}`$. So $`t(i;a_m)=(i;a_{m+1})`$. All three maps send spine vertices to spine vertices.

Let $`s_0=b`$, $`s_1=c`$, $`s_2=t`$ and $`s_3=f`$, where $`f\in P`$ is the permutation that acts trivially on $`I`$, fixes all $`(i;a_m)`$ with $`m\ge0`$ and has the following labels. Its label at $`(l,q;a_0)`$ is $`s_l`$ if $`0\le l\le3`$ and $`q\ge0`$. All other labels are trivial. In other words,

```math
f\bigl((l,q;a_0)[x_1][x_2]\cdots[x_k]\bigr)=(l,q;a_0)[s_l(x_1)][x_2]\cdots[x_k]\qquad(0\le l\le3,\ q\ge0,\ k\ge1)
```

and $`f`$ fixes all other vertices. For $`l=3`$ this is a recursion on the rank by (3.1), because $`f`$ fixes the component of $`i_*=(0,-1)`$ pointwise and $`\Xi\subseteq X^{(i_*)}`$. The inverse is given by the same recursion with $`s_l^{-1}`$. So $`f`$ is well defined.

**Lemma 4.** $`b`$, $`c`$, $`t`$ and $`f`$ normalise $`W`$.

*Proof.* Let $`s\in\{b,c,t\}`$, $`w\in W`$ and $`w'=sws^{-1}`$ or $`w'=s^{-1}ws`$. The labels of $`w'`$ are labels of $`w`$ by (3.3), so they lie in $`W`$. Also $`w'`$ fixes all spine vertices. By (3.2), $`w'`$ acts on $`\Xi`$ as its label at $`*`$, which is an element of $`W`$. So $`W\cup sWs^{-1}\cup s^{-1}Ws`$ is admissible and therefore equal to $`W`$.

Now let $`w'=fwf^{-1}`$ with $`w\in W`$. The vertices $`y`$ at which $`f`$ has a non-trivial label are spine vertices of height $`0`$. They are fixed by $`f`$ and $`w`$. So (3.3) gives $`w'_y=f_y\,w_y\,f_y^{-1}`$ for these $`y`$ and $`w'_y=w_{f^{-1}(y)}`$ for all others. Hence every label of $`w'`$ lies in $`W`$, in $`sWs^{-1}=W`$ with $`s\in\{b,c,t\}`$, or in $`fWf^{-1}`$. The same holds for $`f^{-1}wf`$ with $`f^{-1}Wf`$. These elements fix $`(i;a_m)`$ for $`m\ge0`$, and they act on $`\Xi`$ like $`w`$, since $`f`$ fixes $`X^{(i_*)}`$ pointwise. So $`W\cup fWf^{-1}\cup f^{-1}Wf`$ is admissible and equal to $`W`$. $`\square`$

## 5. The group $`G`$

Let $`G=\langle W,F,b,c,t,f\rangle\le P`$. Every element of the generating set $`W\cup F\cup\{b^{\pm1},c^{\pm1},t^{\pm1},f^{\pm1}\}`$ conjugates an open subgroup of $`W`$ ($`W^\flat`$ or $`W`$) homeomorphically onto a subgroup of $`W`$, by Lemmas 3(c) and 4. So $`G`$ has a unique group topology for which $`W`$, with its compact topology, is an open subgroup ([Bourbaki, *General Topology*, Chapter III, §1.2](https://doi.org/10.1007/978-3-642-61701-0)). We always use this topology. It is totally disconnected and locally compact, and it is finer than the topology of pointwise convergence. In particular all stabilisers $`G_y`$ with $`y\in X`$ are open. The group $`G`$ is generated by the compact set $`W\cup F\cup\{b,c,t,f\}`$. So it is compactly generated and $`\sigma`$-compact, and since $`W`$ is second countable, $`G`$ is second countable.

> (5.1) All labels of elements of $`G`$ belong to $`G`$. For $`y\in X`$ the map $`G_y\to G`$, $`g\mapsto g_y`$, is a continuous homomorphism.
>
> (5.2) Let $`g\in G`$ and $`i\in I`$. Then $`g_y\in W`$ for all but finitely many $`y\in X^{(i)}`$, and $`g`$ maps $`(i;a_m)`$ to a spine vertex for all sufficiently large $`m`$.

For (5.1), the labels of the generators are elements of $`W`$, elements of $`F`$, and $`1,b,c,t,f`$, and (3.3) gives the first statement. The second one follows from (3.3) and the continuity of the labels on $`W`$. For (5.2), both statements hold for the generators and their inverses. By (3.3) they pass to products.

**Lemma 5.** Let $`v=(i;a_m)`$ be a spine vertex. For $`y\in\{v,v[1],v[2]\}`$ we have $`\iota_y(G)\le G`$. The map $`(h,h')\mapsto\iota_{v[1]}(h)\,\iota_{v[2]}(h')`$ is an isomorphism of topological groups from $`G\times G`$ onto a closed subgroup of $`G`$.

*Proof.* For $`0\le l\le3`$ the element $`c_l=b^lcb^{-l}`$ maps $`(l,q;v)`$ to $`(l,q+1;v)`$ and fixes the components of all $`(l',q)`$ with $`l'\ne l`$. It has trivial labels. So $`c_lf^{-1}c_l^{-1}`$ has the same labels as $`f^{-1}`$, except that its label at $`(l,0;a_0)`$ is trivial. All non-trivial labels are at the vertices $`(i;a_0)`$, which lie in different components and are fixed. Therefore

```math
f\cdot c_l\,f^{-1}\,c_l^{-1}=\iota_{(l,0;a_0)}(s_l)\in G .
```

The group $`\langle b,c,t\rangle`$ has trivial labels. It acts transitively on the set of all spine vertices, because $`c_l`$ and $`b`$ generate a transitive group on $`I`$ and $`t`$ shifts the heights. By (3.4) we get $`\iota_v(s)\in G`$ for all $`s\in\{b,c,t,f\}`$. In the same way, (4.1) gives $`\iota_v(F)\le G`$ from $`\iota_*(F)=F`$. By Lemma 3(b) also $`\iota_v(W)\le W`$. So $`\iota_v(G)\le G`$ for every spine vertex $`v`$.

The vertex $`v[o]`$ is a spine vertex too. For $`\xi\in\{1,2\}`$ choose $`g\in F`$ with $`g(o)=\xi`$. The labels of $`\iota_v(g)\in G`$ at $`v[o]`$ and below are trivial. So (3.4) gives $`\iota_{v[\xi]}(G)=\iota_v(g)\,\iota_{v[o]}(G)\,\iota_v(g)^{-1}\le G`$.

Let $`\Phi`$ be the map in the last statement. It is an injective homomorphism because $`v[1]`$ and $`v[2]`$ are different vertices with the same parent. It is continuous because its restriction to $`W\times W`$ is a continuous map to $`W`$ by Lemma 3. Its image is the set of all $`g\in G`$ that fix every vertex that is not strictly below $`v[1]`$ or $`v[2]`$ and have trivial labels at all vertices other than $`v[1]`$ and $`v[2]`$. Indeed, such a $`g`$ is $`\Phi(g_{v[1]},g_{v[2]})`$, with labels in $`G`$ by (5.1). This set is closed, and the inverse map $`g\mapsto(g_{v[1]},g_{v[2]})`$ is continuous by (5.1). $`\square`$

## 6. $`G`$ is not elementary

Let $`N`$ be an open normal subgroup of $`G`$. By Lemma 3(a) there is a finite set $`E\subseteq X`$ such that $`N`$ contains all $`w\in W`$ with $`w_y=1`$ for all $`y\in E`$. So $`\iota_{(i;a_0)}(W)\le N`$ for all but finitely many $`i\in I`$. The group $`\langle b,c\rangle`$ acts transitively on $`I`$, preserves heights and has trivial labels. By (3.4) and since $`N`$ is normal, $`\iota_{(i;a_0)}(W)\le N`$ for all $`i\in I`$.

Fix $`i\in I`$ and put $`v=(i;a_0)`$. We have shown that $`\iota_v(W)\le\mathrm{Res}(G)`$. In particular $`\iota_v(u)\in\mathrm{Res}(G)`$ for the element $`u\in F_0\le W`$ that exchanges $`1`$ and $`2`$. For every $`h\in G`$ we get from (3.4), since $`\iota_v(u)`$ has trivial labels below $`v`$,

```math
\iota_v(u)\,\iota_{v[1]}(h)\,\iota_v(u)^{-1}\,\iota_{v[1]}(h)^{-1}=\iota_{v[2]}(h)\,\iota_{v[1]}(h^{-1})\in\mathrm{Res}(G). \tag{6.1}
```

Let $`Q`$ be the intersection of $`\mathrm{Res}(G)`$ with the closed subgroup $`\iota_{v[1]}(G)\,\iota_{v[2]}(G)`$ from Lemma 5. Then $`Q`$ is closed in $`\mathrm{Res}(G)`$. The projection to the second factor is a continuous homomorphism $`Q\to G`$, and it is surjective by (6.1). So $`G`$ is isomorphic to a quotient of $`Q`$.

Suppose that $`G`$ is elementary. Then (R2) and (R1) give $`\xi(G)\le\xi(Q)\le\xi(\mathrm{Res}(G))\lt\xi(G)`$, which is a contradiction. So $`G`$ is not elementary.

## 7. Two lemmas on homomorphisms onto a simple group

For the rest of the proof we assume that $`G`$ has closed subgroups $`N\trianglelefteq H`$ with $`S=H/N\in\mathcal S`$, and we derive a contradiction. The group $`S`$ is second countable. Since $`S`$ is compactly generated, there is a compactly generated open subgroup $`J`$ of $`H`$ with $`JN=H`$: take the subgroup generated by a compact open subgroup of $`H`$ and finitely many further elements. Let $`\varphi:J\to S`$ be the restriction of the quotient map. It is continuous, surjective and open.

If $`J'`$ is an open subgroup of finite index in $`J`$, then $`J'`$ is compactly generated, and $`\varphi(J')`$ is an open subgroup of finite index in $`S`$. So $`\varphi(J')=S`$ by Lemma 2. Everything in this section holds for $`J'`$ instead of $`J`$.

We use several times that a non-trivial normal subgroup of $`S`$ is dense, and that a subgroup of $`S`$ that is normalised by an open subgroup and by a dense subgroup of $`S`$ is normal.

**Lemma 6.** Let $`Q`$ be a closed subgroup of $`J`$ such that $`\varphi(Q)`$ is normal in $`S`$. Suppose that one of the following holds.

(a) There is a continuous homomorphism $`\psi`$ from $`Q`$ to an elementary group with $`\ker\psi\le\ker\varphi`$.

(b) $`\varphi`$ is trivial on an open subgroup of $`Q`$.

(c) $`Q/(Q\cap\ker\varphi)`$ is elementary.

Then $`\varphi(Q)=\{1\}`$.

*Proof.* In case (a), $`Q/\ker\psi`$ is elementary by (E1). The group $`Q/(Q\cap\ker\varphi)`$ is a quotient of it, so we are in case (c). In case (b), $`Q/(Q\cap\ker\varphi)`$ is discrete and countable, so we are in case (c) again. In case (c), $`\varphi`$ induces a continuous injective homomorphism from $`Q/(Q\cap\ker\varphi)`$ to $`S`$ with image $`\varphi(Q)`$. If $`\varphi(Q)\ne\{1\}`$, then the image is dense and normal, and $`S`$ is elementary by (E2). This contradicts Lemma 2. $`\square`$

**Lemma 7.** Let $`C`$ be a closed normal subgroup of $`J`$ with $`\varphi(C)\ne\{1\}`$. Let $`Z`$ be a countable set on which $`J`$ acts with open point stabilisers. For each $`z\in Z`$ let $`\lambda_z`$ be a continuous homomorphism from $`C`$ to a t.d.l.c.s.c. group with a given compact open subgroup $`V_z`$, and let $`\Lambda_z=\ker\lambda_z`$. For $`E\subseteq Z`$ put $`C_E=\{x\in C:\lambda_z(x)\in V_z\text{ for all }z\in Z\setminus E\}`$. Assume:

1. For finite $`E`$ the group $`C_E`$ is open in $`C`$, and $`C`$ is the union of the groups $`C_E`$ with $`E`$ finite.
2. $`g\Lambda_zg^{-1}=\Lambda_{gz}`$ for all $`g\in J`$ and $`z\in Z`$. There is a compact open subgroup $`U`$ of $`J`$ with $`gC_Eg^{-1}=C_{gE}`$ for all $`g\in U`$ and $`E\subseteq Z`$.
3. $`\varphi\bigl(\bigcap_{z\in Z}\Lambda_z\bigr)=\{1\}`$.

Then the set $`\mathcal K=\{z\in Z:\varphi(\Lambda_z)=\{1\}\}`$ is finite, not empty and invariant under $`J`$. In particular the stabiliser in $`J`$ of each $`z\in\mathcal K`$ has finite index in $`J`$.

*Proof.* The group $`\varphi(C)`$ is normal in $`S`$ and not trivial, so it is dense. The group $`\varphi(U)`$ is open. Since $`S`$ is compactly generated, it is generated by $`\varphi(U)`$ and a finite set, which we can choose in $`\varphi(C)`$. By 1 this finite set lies in $`\varphi(C_E)`$ for some finite $`E\subseteq Z`$. The orbits of $`U`$ on $`Z`$ are finite, so we can enlarge $`E`$ and assume that $`E`$ is invariant under $`U`$. We fix this set $`E`$. By 2, $`U`$ normalises $`C_E`$. So $`\varphi(C_E)\varphi(U)`$ is a group and

```math
\varphi(C_E)\,\varphi(U)=S. \tag{7.1}
```

In particular $`\varphi(C_E)`$ is normal in $`S`$. It is not trivial because $`S`$ is not compact. So it is dense in $`S`$.

For $`D\subseteq E`$ let $`C_E(D)=C_E\cap\bigcap_{z\in D}\Lambda_z`$. This is a closed subgroup of $`J`$ that is normal in $`C_E`$. The pointwise stabiliser $`U_E`$ of $`E`$ in $`U`$ is open, and by 2 it normalises $`C_E(D)`$. So $`\varphi(C_E(D))`$ is normalised by the dense subgroup $`\varphi(C_E)`$ and the open subgroup $`\varphi(U_E)`$. Hence $`\varphi(C_E(D))`$ is normal in $`S`$ for every $`D\subseteq E`$.

The maps $`\lambda_z`$ with $`z\in Z\setminus E`$ define a continuous homomorphism from $`C_E(E)`$ to the compact group $`\prod_{z\in Z\setminus E}V_z`$. Its kernel is contained in $`\bigcap_{z\in Z}\Lambda_z`$. By 3 and Lemma 6(a), $`\varphi(C_E(E))=\{1\}`$. Let $`D\subseteq E`$ be a minimal subset with $`\varphi(C_E(D))=\{1\}`$. Then $`D\ne\varnothing`$, because $`C_E(\varnothing)=C_E`$. Suppose that $`D`$ is the disjoint union of non-empty sets $`D_1`$ and $`D_2`$. By minimality the groups $`\varphi(C_E(D_1))`$ and $`\varphi(C_E(D_2))`$ are not trivial, so they are dense in $`S`$. The groups $`C_E(D_1)`$ and $`C_E(D_2)`$ are normal in $`C_E`$, so their commutators lie in $`C_E(D_1)\cap C_E(D_2)=C_E(D)`$. Therefore two dense subgroups of $`S`$ commute with each other, and $`S`$ is abelian. This contradicts Lemma 2. So $`D=\{z\}`$ for some $`z\in Z`$, and $`\varphi`$ is trivial on the open subgroup $`C_E\cap\Lambda_z`$ of $`\Lambda_z`$. The group $`\varphi(\Lambda_z)`$ is normalised by the dense group $`\varphi(C)`$ and, by 2, by the image of the stabiliser of $`z`$ in $`J`$, which is open. So it is normal in $`S`$, and Lemma 6(b) gives $`\varphi(\Lambda_z)=\{1\}`$. This shows that $`\mathcal K`$ is not empty.

By 2, $`\mathcal K`$ is invariant under $`J`$. We show that $`\mathcal K\subseteq E`$. If $`z\in\mathcal K\setminus E`$, then $`\lambda_z`$ maps $`C_E`$ to the compact group $`V_z`$, and the kernel is contained in $`\Lambda_z\le\ker\varphi`$. Since $`\varphi(C_E)`$ is normal in $`S`$, Lemma 6(a) gives $`\varphi(C_E)=\{1\}`$. This is a contradiction. $`\square`$

## 8. Passing to a local action

**Proposition 8.** Let $`J'`$ be an open subgroup of finite index in $`J`$, and let $`\rho:J'\to G`$ be a continuous homomorphism with $`\ker\rho\le\ker\varphi`$. Then there are $`i\in I`$ and $`y\in X^{(i)}`$ with the following properties.

(a) If $`x\in J'`$ and $`\rho(x)`$ fixes every vertex of $`X^{(i)}`$, then $`\varphi(x)=1`$.

(b) The group $`J''=\{x\in J':\rho(x)(y)=y\}`$ is open and has finite index in $`J`$. The map $`\rho'':J''\to G`$, $`x\mapsto\rho(x)_y`$, is a continuous homomorphism with $`\ker\rho''\le\ker\varphi`$.

*Proof.* We let $`J'`$ act on $`X`$ and on $`I`$ through $`\rho`$, and we write $`x_y`$ for $`\rho(x)_y`$. All point stabilisers are open. We fix a compact open subgroup $`U`$ of $`J'`$ with $`\rho(U)\le W`$.

**Step 1: a component.** For $`g\in P`$ and $`i\in I`$ let $`g|_i`$ be the restriction of $`g`$ to $`X^{(i)}`$, and let $`W|_i`$ be the set of all $`w|_i`$ with $`w\in W`$. Let $`A`$ be the set of all $`g\in G`$ that act trivially on $`I`$ and satisfy $`g|_i\in W|_i`$ for all but finitely many $`i\in I`$. This is a subgroup that contains $`W`$, so it is open and closed. It is normal in $`G`$. Indeed, for each generator $`h`$ of $`G`$ and for all but at most one $`i\in I`$, conjugation by $`h`$ maps $`W|_i`$ onto $`W|_{h(i)}`$. For $`h\in W`$ and $`h\in\{b,c,t,f\}`$ this follows from $`hWh^{-1}=W`$, and an element $`h\in F`$ is trivial on all components except $`X^{(i_*)}`$.

Let $`C=\rho^{-1}(A)`$. This is an open normal subgroup of $`J'`$. If $`\varphi(C)=\{1\}`$, then $`\ker\varphi`$ is open and $`S`$ is discrete, which is excluded. We apply Lemma 7 to $`J'`$, $`C`$ and $`Z=I`$. For $`i\in I`$ let $`A_{(i)}=\{g\in A:g|_i=1\}`$, let $`\lambda_i`$ be the composition of $`\rho:C\to A`$ with $`A\to A/A_{(i)}`$, and let $`V_i`$ be the image of $`W`$ in $`A/A_{(i)}`$. Then $`\lambda_i(x)\in V_i`$ if and only if $`\rho(x)|_i\in W|_i`$, and $`\Lambda_i=\{x\in C:\rho(x)|_i=1\}`$. Assumption 1 holds by the definition of $`A`$ and because $`\rho^{-1}(W)\le C_E`$. The first part of assumption 2 is clear. The second one holds because $`\rho(U)\le W`$ acts trivially on $`I`$ and normalises $`W`$. The intersection of all $`\Lambda_i`$ is $`\ker\rho\le\ker\varphi`$, so assumption 3 holds.

So there is $`i\in I`$ with $`\varphi(\Lambda_i)=\{1\}`$ whose stabiliser $`B`$ in $`J'`$ has finite index. The stabiliser is open. Let $`R=\{x\in B:\rho(x)|_i=1\}`$. The groups $`R`$ and $`C`$ are normal in $`B`$, so their commutators lie in $`R\cap C=\Lambda_i`$. Hence $`\varphi(R)`$ commutes with the dense group $`\varphi(C)`$, and $`\varphi(R)=\{1\}`$ by Lemma 2. An element of $`J'`$ that fixes $`X^{(i)}`$ pointwise belongs to $`R`$. This proves (a) for this $`i`$ and every $`y\in X^{(i)}`$.

**Step 2: a height.** We have $`\varphi(B)=S`$. Let $`\sigma:B\to\mathbb Z`$ be the homomorphism such that $`\rho(x)`$ raises heights in $`X^{(i)}`$ by $`\sigma(x)`$, and let $`B^0=\ker\sigma`$. This is an open normal subgroup of $`B`$, so $`\varphi(B^0)`$ is an open normal subgroup of $`S`$. Hence $`\varphi(B^0)=S`$. For $`c\in\mathbb Z`$ let

```math
C_c=\{x\in B^0:\rho(x)\text{ fixes all vertices of }X^{(i)}\text{ of height at least }c\}.
```

These are closed normal subgroups of $`B^0`$ with $`C_c\le C_{c+1}`$, and

```math
gC_cg^{-1}=C_{c+\sigma(g)}\qquad(g\in B). \tag{8.1}
```

We claim that there is $`c\in\mathbb Z`$ with $`\varphi(C_c)=\{1\}\ne\varphi(C_{c+1})`$.

For $`n\ge1`$ let $`B_n`$ be the set of all $`x\in B^0`$ such that $`\rho(x)`$ fixes $`(i;a_m)`$ for all $`m\ge n`$ and $`x_y\in W`$ for all $`y\in X^{(i)}`$ whose height $`j`$ satisfies $`|j|\ge n`$. By (3.3) this is a subgroup. It contains $`\rho^{-1}(W)\cap B`$, so it is open. By (5.2) the group $`B^0`$ is the increasing union of the $`B_n`$. So $`S`$ is the increasing union of the open subgroups $`\varphi(B_n)`$. Since $`S`$ is compactly generated, $`\varphi(B_n)=S`$ for some $`n`$, which we fix.

*The height $`-n`$.* Let $`x\in C_{-n}\cap B_n`$. The labels of $`\rho(x)`$ at the vertices of $`X^{(i)}`$ of height greater than $`-n`$ are trivial, and those at the remaining vertices of $`X^{(i)}`$ lie in $`W`$. By Lemma 3(a) there is a unique element $`\psi(x)\in W`$ that has the same labels as $`\rho(x)`$ on $`X^{(i)}`$ and trivial labels on all other components. It agrees with $`\rho(x)`$ on $`X^{(i)}`$, because both fix $`(i;a_m)`$ for large $`m`$. So $`\psi`$ is a homomorphism from $`C_{-n}\cap B_n`$ to the compact group $`W`$. It is continuous, because it is continuous on the open subgroup of all $`x`$ with $`\rho(x)\in W`$ by Lemma 3(a). Its kernel lies in $`R\le\ker\varphi`$. Since $`\varphi(C_{-n}\cap B_n)`$ is normal in $`\varphi(B_n)=S`$, Lemma 6(a) gives $`\varphi(C_{-n}\cap B_n)=\{1\}`$. The group $`C_{-n}\cap B_n`$ is open in $`C_{-n}`$, and $`\varphi(C_{-n})`$ is normal in $`\varphi(B^0)=S`$. So $`\varphi(C_{-n})=\{1\}`$ by Lemma 6(b).

*The height $`n`$.* For $`x\in B_n`$ let $`\psi(x)`$ be the element of $`W`$ whose labels at the vertices of $`X^{(i)}`$ of height greater than $`n`$ are those of $`\rho(x)`$ and whose other labels are trivial. It agrees with $`\rho(x)`$ on all vertices of $`X^{(i)}`$ of height at least $`n`$. As $`\rho(x)`$ preserves heights, (3.3) shows that $`\psi:B_n\to W`$ is a homomorphism, and it is continuous as before. Its kernel is $`C_n\cap B_n`$. If $`\varphi(C_n)=\{1\}`$, then Lemma 6(a) gives $`\varphi(B_n)=\{1\}`$, which is false. So $`\varphi(C_n)\ne\{1\}`$.

Since $`\varphi(C_{-n})=\{1\}\ne\varphi(C_n)`$ and the groups $`C_c`$ increase with $`c`$, there is exactly one $`c`$ as claimed. By (8.1), $`\varphi(C_{c+\sigma(g)})=\varphi(g)\varphi(C_c)\varphi(g)^{-1}`$ for $`g\in B`$, and the same holds for $`c+1`$. So $`c+\sigma(g)`$ has the same property as $`c`$, and $`\sigma(g)=0`$ for all $`g\in B`$. Thus $`B=B^0`$.

**Step 3: a vertex.** We apply Lemma 7 to $`B`$, the normal subgroup $`C_{c+1}`$ and the set $`Z`$ of all vertices of $`X^{(i)}`$ of height $`c+1`$. The group $`B`$ acts on $`Z`$, because it preserves heights. The group $`C_{c+1}`$ fixes every $`y\in Z`$. So $`\lambda_y(x)=x_y`$ defines a continuous homomorphism $`\lambda_y:C_{c+1}\to G`$ by (5.1), and we take $`V_y=W`$.

Assumption 1 holds by (5.2) and because the groups $`(C_{c+1})_E`$ contain $`C_{c+1}\cap\rho^{-1}(W)`$. For $`g\in B`$, $`x\in C_{c+1}`$ and $`y\in Z`$, (3.3) gives $`(gxg^{-1})_{g(y)}=g_y\,x_y\,g_y^{-1}`$. This implies the first part of assumption 2. If $`\rho(g)\in W`$ then $`g_y\in W`$, so the second part holds for $`U\cap B`$. The intersection of the kernels is the set of all $`x\in C_{c+1}`$ whose labels at the vertices of height $`c+1`$ are trivial. These are the elements that fix all vertices of height at least $`c`$, so the intersection is $`C_c`$, and $`\varphi(C_c)=\{1\}`$.

So there is $`y\in Z`$ such that $`B_y=\{x\in B:\rho(x)(y)=y\}`$ has finite index in $`B`$ and $`\varphi(\Lambda_y)=\{1\}`$ for $`\Lambda_y=\{x\in C_{c+1}:x_y=1\}`$. An element of $`J'`$ that fixes $`y`$ fixes $`i`$, so $`B_y=J''`$. This group is open and has finite index in $`J`$. By (5.1), $`\rho''`$ is a continuous homomorphism. The groups $`\ker\rho''`$ and $`C_{c+1}`$ are normal in $`J''`$, so their commutators lie in $`\ker\rho''\cap C_{c+1}=\Lambda_y`$. Hence $`\varphi(\ker\rho'')`$ commutes with the dense group $`\varphi(C_{c+1})`$, and it is trivial by Lemma 2. $`\square`$

## 9. End of the proof

**The sequence of local actions.** Let $`J_0=J`$ and let $`\rho_0:J_0\to G`$ be the inclusion. We apply Proposition 8 again and again. This gives vertices $`y_k\in X^{(i_k)}`$, open subgroups $`J=J_0\ge J_1\ge J_2\ge\cdots`$ of finite index and continuous homomorphisms $`\rho_k:J_k\to G`$ with $`\ker\rho_k\le\ker\varphi`$ such that

```math
J_{k+1}=\{x\in J_k:\rho_k(x)(y_k)=y_k\},\qquad \rho_{k+1}(x)=\rho_k(x)_{y_k}\quad(x\in J_{k+1}). \tag{9.1}
```

Let $`D`$ be the intersection of all open subgroups of finite index in $`J`$. It is a closed normal subgroup of $`J`$ that is contained in all $`J_k`$. The group $`J/D`$ is compactly generated and residually discrete. If $`\varphi(D)=\{1\}`$, then $`S`$ is a quotient of $`J/D`$, which contradicts Lemma 2. So

> (9.2) $`\varphi(D)`$ is normal in $`S`$ and not trivial.

**The length.** For $`g\in G`$ let $`\ell(g)`$ be the least number of letters from $`F\cup\{b^{\pm1},c^{\pm1},t^{\pm1},f^{\pm1}\}`$ in a word that represents $`g`$ and has letters in $`W\cup F\cup\{b^{\pm1},c^{\pm1},t^{\pm1},f^{\pm1}\}`$. Letters from $`W`$ are not counted. Let $`Y=\langle W,F,f\rangle`$. This is an open subgroup of $`G`$.

> (9.3) If $`g\in G`$ and $`y\in X`$, then $`\ell(g_y)\le\ell(g)`$. If $`g\notin Y`$, then $`\ell(g_y)\lt\ell(g)`$.

To see this, take a word $`g=g_1g_2\cdots g_n`$ with $`\ell(g)`$ counted letters. By (3.3), $`g_y`$ is a product of labels of $`g_1,\dots,g_n`$ in this order. The labels of a letter from $`W`$ lie in $`W`$. The labels of $`g_j\in F`$ are $`g_j`$ and $`1`$. The labels of $`f^{\pm1}`$ are $`1`$ and $`b^{\pm1},c^{\pm1},t^{\pm1},f^{\pm1}`$. The labels of $`b^{\pm1},c^{\pm1},t^{\pm1}`$ are trivial. This gives the first statement. If $`g\notin Y`$, then the word contains one of the letters $`b^{\pm1},c^{\pm1},t^{\pm1}`$, whose label is trivial, and the inequality is strict.

Let $`x\in D`$. By (9.1) and (9.3) the numbers $`\ell(\rho_k(x))`$ do not increase with $`k`$, and they decrease at every $`k`$ with $`\rho_k(x)\notin Y`$. So $`\rho_k(x)\in Y`$ for all but finitely many $`k`$. Hence $`D`$ is the union of the increasing sequence of closed subgroups

```math
D^{(k)}=\{x\in D:\rho_m(x)\in Y\text{ for all }m\ge k\}.
```

By the Baire category theorem one of them has an interior point. So there is $`k_0`$ such that $`D^{(k)}`$ is open in $`D`$ for all $`k\ge k_0`$.

**The group $`Y`$ on one component.** The group $`Y`$ acts trivially on $`I`$. Let $`i\in I`$ and let $`Y_{(i)}`$ be the subgroup of all elements of $`Y`$ that fix $`X^{(i)}`$ pointwise. Then $`Y/Y_{(i)}`$ is elementary:

- If $`i=i_*`$, then $`f\in Y_{(i)}`$. So $`Y/Y_{(i)}`$ is generated by the image of $`\langle W,F\rangle=W^\flat F`$ and is compact.
- If $`i\ne i_*`$, then $`F\le Y_{(i)}`$. So $`Y/Y_{(i)}`$ is generated by the images of $`W`$ and $`f`$. Since $`f`$ normalises $`W`$, the image of $`W`$ is a compact open normal subgroup with a cyclic quotient.

**Conclusion.** Let $`k\ge k_0`$. We consider the homomorphism $`\psi:D^{(k)}\to Y/Y_{(i_k)}`$ that is induced by $`\rho_k`$. If $`x\in\ker\psi`$, then $`\rho_k(x)`$ fixes $`X^{(i_k)}`$ pointwise, so $`\varphi(x)=1`$ by Proposition 8(a). Hence $`D^{(k)}/\ker\psi`$ is elementary by (E1), and so is its quotient $`D^{(k)}/(D^{(k)}\cap\ker\varphi)`$. The group $`D/(D\cap\ker\varphi)`$ is the increasing union of the open subgroups $`D^{(k)}(D\cap\ker\varphi)/(D\cap\ker\varphi)\cong D^{(k)}/(D^{(k)}\cap\ker\varphi)`$ with $`k\ge k_0`$. So $`D/(D\cap\ker\varphi)`$ is elementary. By (9.2) and Lemma 6(c), $`\varphi(D)=\{1\}`$. This contradicts (9.2). So $`G`$ has no section in $`\mathcal S`$, and Theorem 1 is proved. $`\blacksquare`$

## 10. Remarks

1. The proof shows more: every t.d.l.c.s.c. group that has a continuous injective homomorphism to $`G`$ has no section in $`\mathcal S`$. In Sections 7 to 9 the inclusion $`\rho_0`$ is only used as a continuous homomorphism with $`\ker\rho_0\le\ker\varphi`$.
2. Caprace and Monod write that a positive answer to Problem 9.2 would make their Problems 5.8 and 9.6 equivalent. Problem 5.8 asks whether a group in $`\mathcal S`$ can be amenable, and Problem 9.6 asks whether every amenable t.d.l.c.s.c. group is elementary. Theorem 1 shows that this link is not available.
3. We do not know whether $`G`$ is amenable. We also do not know whether $`G`$ has a section that is topologically simple and not elementary but not compactly generated. This is related to [Question 1.14 of Reid](https://arxiv.org/pdf/2108.02952#page=7).
