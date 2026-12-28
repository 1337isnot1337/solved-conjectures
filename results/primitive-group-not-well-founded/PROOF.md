# Primitive groups with finite suborbits that are not well-founded

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. The question and the answer

"T.d.l.c.s.c." means totally disconnected, locally compact and second countable. Let $`\mathcal E`$ be [Wesolek's class](https://arxiv.org/abs/1405.4851) of elementary t.d.l.c.s.c. groups, and let $`\mathcal S`$ be the class of all t.d.l.c. groups that are non-discrete, compactly generated and topologically simple. In [*A class of well-founded totally disconnected locally compact groups*](https://arxiv.org/abs/2108.02952), Reid defines a partial order on the compactly generated open subgroups of a group, and calls the group *$`\mathcal S`$-well-founded* if this order is well-founded. A permutation group is *subdegree-finite* if all orbits of all point stabilisers are finite. Reid asks:

> [Question 1.13](https://arxiv.org/pdf/2108.02952#page=7). Let $`G`$ be a primitive closed subdegree-finite group. Must $`G`$ be $`\mathcal S`$-well-founded? What if we also assume $`G`$ is in $`\mathcal S`$ and/or one-ended?

**Theorem 1.** There is a primitive closed subdegree-finite group $`G`$ of permutations of a countable set that belongs to $`\mathcal S`$, has exactly one end, and is not $`\mathcal S`$-well-founded.

So the answer is no in all versions of the question.

**Outline.** $`G`$ acts on a CAT(0) square complex $`X`$ and is primitive on one class $`A`$ of vertices. The links of the vertices in $`A`$ are copies of the incidence graph of the affine plane of order 3. The links of the other vertices are infinite graphs $`L(3)`$ and $`L(4)`$, on which groups $`F(3)`$ and $`F(4)`$ act with finite maximal vertex stabilisers. We obtain these groups with a theorem of Minasyan on quotients of hyperbolic groups (Section 3). In the affine plane, the pointwise stabiliser of a line also preserves every parallel line. This is used to find a subtree of $`X`$ whose stabiliser in $`G`$ contains an open subgroup $`K`$ that acts on the subtree like a universal group $`U`$ with infinite local actions (Section 8). A normal subgroup $`U^+`$ of $`U`$ is topologically simple but not compactly generated, and it is a quotient of a normal subgroup of one of its own compactly generated open subgroups (Section 7). This is impossible in an $`\mathcal S`$-well-founded group.

## 2. Facts that are used

For a compactly generated t.d.l.c.s.c. group $`H`$ let $`\mathrm{Res}(H)`$ be the intersection of all open normal subgroups. Let $`\mathrm{Res}_\omega(H)`$ be the smallest closed normal subgroup $`N`$ such that $`H/N`$ is elementary of finite rank. It exists by [Definition 1.2](https://arxiv.org/pdf/2108.02952#page=4) of Reid's paper.

**From Reid's paper.** By Lemma 2.18 the theory applies to the class $`\mathcal S`$. Every $`\mathcal S`$-well-founded group $`G`$ has a rank $`\xi^{\mathcal S}(G)`$, which is an ordinal.

- (W1) [Theorem 4.8](https://arxiv.org/pdf/2108.02952#page=29) and its proof. Let $`H`$ be a compactly generated, non-compact, $`\mathcal S`$-well-founded t.d.l.c.s.c. group and let $`R=\mathrm{Res}_\omega(H)`$. Let $`H_0`$ be the intersection of $`R`$ with all closed normal subgroups $`N`$ of $`R`$ such that $`R/N\in\mathcal S\setminus\mathcal E`$ and the normaliser of $`N`$ has finite index in $`H`$. Then $`\xi^{\mathcal S}(H_0)\lt\xi^{\mathcal S}(H)`$.
- (W2) [Lemma 4.7(i)](https://arxiv.org/pdf/2108.02952#page=29). If $`G`$ is $`\mathcal S`$-well-founded and $`H`$ is an open subgroup or a closed normal subgroup of $`G`$, then $`H`$ is $`\mathcal S`$-well-founded and $`\xi^{\mathcal S}(H)\le\xi^{\mathcal S}(G)`$.
- (W3) [Theorem 4.14(ii)](https://arxiv.org/pdf/2108.02952#page=32). If $`G`$ is $`\mathcal S`$-well-founded and $`N`$ is a closed normal subgroup of $`G`$, then $`G/N`$ is $`\mathcal S`$-well-founded and $`\xi^{\mathcal S}(G/N)\le\xi^{\mathcal S}(G)`$.

**Elementary groups.** Let $`\xi`$ be the decomposition rank on $`\mathcal E`$. The class $`\mathcal E`$ contains all second countable profinite groups and all countable discrete groups, and it is closed under closed subgroups, Hausdorff quotients and extensions. Countable discrete groups have rank at most 2.

- (R1) If $`H\ne\{1\}`$ is elementary and compactly generated, then $`\xi(\mathrm{Res}(H))\lt\xi(H)`$ ([Wesolek](https://arxiv.org/abs/1405.4851), Lemma 4.12).
- (R2) If $`H`$ is elementary, then $`\xi(L)\le\xi(H)`$ for closed subgroups $`L`$ of $`H`$ and $`\xi(H/N)\le\xi(H)`$ for closed normal subgroups $`N`$ of $`H`$ ([Reid and Wesolek](https://arxiv.org/abs/1601.07317), Proposition 3.5).
- (D) If $`H`$ is a compactly generated t.d.l.c. group with $`\mathrm{Res}(H)=\{1\}`$, then $`H`$ has a compact open normal subgroup ([Caprace and Monod](https://arxiv.org/abs/0811.4101), Corollary 4.1).

**Hyperbolic groups.** For a non-elementary subgroup $`H`$ of a hyperbolic group $`G`$ let $`E(H)`$ be the largest finite subgroup of $`G`$ that is normalised by $`H`$. If $`E(G)=\{1\}`$, then $`H`$ is called a *G-subgroup* if $`E(H)=\{1\}`$ (this is [Lemma 1.1](https://arxiv.org/pdf/math/0406126#page=2) of the paper by Minasyan in this special case).

- (H) [Minasyan, Theorem 1](https://arxiv.org/pdf/math/0406126#page=2), which extends a theorem of Ol'shanskii. Let $`G`$ be a non-elementary hyperbolic group with $`E(G)=\{1\}`$, and let $`H`$ be a G-subgroup. Let $`Q\subseteq G`$ be a quasiconvex subset such that $`H\not\subseteq S_1Q^{-1}QS_2`$ for all finite subsets $`S_1,S_2`$ of $`G`$. Then there is an epimorphism $`\varphi:G\to\bar G`$ with the following properties. $`\bar G`$ is a non-elementary hyperbolic group, $`E(\bar G)=\{1\}`$ and $`\varphi(H)=\bar G`$. The map $`\varphi`$ is injective on $`Q`$, and it maps quasiconvex subsets of $`Q`$ to quasiconvex subsets of $`\bar G`$. Two elements of $`Q`$ are conjugate in $`G`$ if and only if their images are conjugate in $`\bar G`$. The centraliser of $`\varphi(x)`$ is $`\varphi(C_G(x))`$ for each $`x\in Q`$. Finally, $`\varphi`$ induces a bijection between the conjugacy classes of elements of finite order of $`G`$ and of $`\bar G`$.

**Groups acting on trees.** We use Serre's theory, and [Tits' simplicity theorem](https://doi.org/10.1007/978-3-642-49197-9_18): if a group $`U`$ of automorphisms of a tree has the independence property (P), preserves no proper non-empty subtree and fixes no end, then the subgroup generated by the pointwise stabilisers of edges is trivial or simple.

**Square complexes.** All square complexes in this paper are connected and have the property that the link of each vertex $`x`$ is a graph without loops, multiple edges and triangles. We regard the neighbours of $`x`$ as the vertices of the link $`\mathrm{Lk}(x)`$. Two neighbours $`u,v`$ are adjacent in $`\mathrm{Lk}(x)`$ if there is a square $`(x,u,y,v)`$. It is then unique, and $`y`$ is the vertex *opposite* to $`x`$ in it. A simply connected square complex of this kind is CAT(0) ([Bridson and Haefliger](https://doi.org/10.1007/978-3-662-12494-9), Theorems II.4.1 and II.5.20). Let $`d`$ be the distance in the 1-skeleton of a CAT(0) square complex. The 1-skeleton is a median graph in which each cycle of length 4 bounds a square ([Chepoi](https://doi.org/10.1006/aama.1999.0677), Theorem 6.1). In particular it is bipartite, and two vertices have at most two common neighbours. For vertices $`z\ne o`$ let $`V(z,o)`$ be the set of all neighbours of $`z`$ that are closer to $`o`$ than $`z`$.

- (C1) $`V(z,o)`$ has one or two elements. If it has two elements $`w_1,w_2`$, then there is a square $`(z,w_1,x,w_2)`$, and $`d(x,o)=d(z,o)-2`$. So $`w_1`$ and $`w_2`$ are adjacent in $`\mathrm{Lk}(z)`$.

  For the proof let $`w_1\ne w_2`$ be in $`V(z,o)`$ and let $`x`$ be the median of $`w_1,w_2,o`$. Since $`w_1`$ and $`w_2`$ have the same distance from $`o`$, $`x`$ is a common neighbour of $`w_1`$ and $`w_2`$ that is closer to $`o`$. The cycle $`z,w_1,x,w_2`$ bounds a square. Three elements of $`V(z,o)`$ would give a triangle in $`\mathrm{Lk}(z)`$.
- (C2) Let $`x_0,\dots,x_n`$ be a path such that for $`0\lt i\lt n`$ the vertices $`x_{i-1}`$ and $`x_{i+1}`$ are distinct and not adjacent in $`\mathrm{Lk}(x_i)`$. If $`o`$ is a vertex with $`x_0\in V(x_1,o)`$, then $`d(x_i,o)=d(x_0,o)+i`$ for all $`i`$. If $`o=x_0`$, then moreover $`V(x_i,o)=\{x_{i-1}\}`$ for $`i\ge1`$.

  Indeed, if $`x_{i-1}\in V(x_i,o)`$, then $`x_{i+1}\notin V(x_i,o)`$ by (C1), so $`x_i\in V(x_{i+1},o)`$. This proves the first claim. For the second claim suppose that $`V(x_{i+1},o)=\{x_i,w\}`$ with $`w\ne x_i`$ and $`i\ge1`$. Then there is a square $`(x_{i+1},x_i,x,w)`$ with $`x\in V(x_i,o)=\{x_{i-1}\}`$. So $`x_{i-1}`$ and $`x_{i+1}`$ are adjacent in $`\mathrm{Lk}(x_i)`$, a contradiction.

## 3. The groups F(q)

The *closed star* of a vertex $`w`$ of a graph is the set $`\mathrm{st}(w)`$ that consists of $`w`$ and its neighbours.

Let $`q\in\{3,4\}`$, so that $`r=q-1`$ is a prime number. Let $`V`$ be the additive group and $`H`$ the multiplicative group of the field $`\mathbb F_q`$. The group $`V\rtimes H`$ of all maps $`x\mapsto hx+v`$ acts on $`\mathbb F_q`$. For $`q=3`$ it is $`\mathrm{Sym}(3)`$, for $`q=4`$ it is $`\mathrm{Alt}(4)`$. The group $`H`$ is the stabiliser of 0. It acts regularly on $`\mathbb F_q\setminus\{0\}`$, and it is a maximal subgroup of $`V\rtimes H`$. Let $`D`$ be a copy of $`H`$, with an isomorphism $`h\mapsto\bar h`$, and let

```math
P=(V\rtimes H)\times D,\qquad C=H\times D,\qquad E_0=C\rtimes\langle\tau\rangle,\quad \tau^2=1,\quad \tau h\tau=\bar h\ (h\in H).
```

Let $`\Lambda=V\times D`$. This is a subgroup of $`P`$ of index $`r`$, and it is cyclic of order 6 if $`q=3`$. We amalgamate $`P`$ and $`E_0`$ along $`C`$, and let $`F_0=(P*_CE_0)*\langle t\rangle`$, where $`t`$ has infinite order.

**Proposition 2.** There is an epimorphism from $`F_0`$ to a group $`F`$ that is injective on $`P`$ and on $`E_0`$, such that the following holds. (We use the same letters for the images of $`P`$, $`E_0`$ and their elements and subgroups in $`F`$.)

- (F1) $`F`$ is infinite, $`P`$ is a maximal subgroup of $`F`$, and $`\tau\notin P`$.
- (F2) $`C_F(d)=P`$ for each $`d\in D\setminus\{1\}`$. If $`x\in P`$ is conjugate in $`F`$ to an element of $`D\setminus\{1\}`$, then $`x\in D`$ or $`x`$ is conjugate in $`P`$ to an element of $`H`$.
- (F3) The subgroup of $`F`$ that is generated by $`\Lambda`$ and $`t\Lambda t^{-1}`$ is the free product $`\Lambda*t\Lambda t^{-1}`$.

*Proof.* *The group $`F_0`$.* Let $`X_0=P*_CE_0`$, and let $`\mathbf T`$ be the graph with vertex set $`X_0/P`$ in which $`gP`$ and $`g\tau P`$ are adjacent for all $`g\in X_0`$. This is the Bass–Serre tree of the amalgam, where the vertices of type $`E_0`$ are regarded as midpoints of edges. Let $`y_0`$ be the vertex $`P`$ and $`y_1=\tau P`$. The neighbours of $`y_0`$ correspond to $`P/C`$ and so to $`\mathbb F_q`$, and $`P`$ acts on them through $`V\rtimes H`$. The kernel is $`D`$. The stabiliser of $`y_1`$ is $`\tau P\tau`$, and $`D=\tau H\tau`$ acts on the neighbours of $`y_1`$ as $`H`$ acts on the neighbours of $`y_0`$. So $`D`$ fixes $`y_0`$ and acts regularly on the other neighbours of $`y_1`$. As $`D`$ is normal in $`P`$, the same is true for all neighbours of $`y_0`$ in place of $`y_1`$. This gives the following sets of fixed vertices in $`\mathbf T`$.

- (3.1) An element $`d\in D\setminus\{1\}`$ fixes exactly $`\mathrm{st}(y_0)`$. An element $`h\in H\setminus\{1\}`$ fixes exactly $`\mathrm{st}(y_1)`$. An element $`c\in C\setminus(H\cup D)`$ fixes exactly $`y_0`$ and $`y_1`$. An element of $`P`$ whose component in $`V\rtimes H`$ is in $`V\setminus\{1\}`$ fixes exactly $`y_0`$. An element of $`E_0\setminus C`$ exchanges $`y_0`$ and $`y_1`$.

Each element of $`P`$ is in $`D`$, or it is conjugate in $`P`$ to an element of $`C\setminus D`$, or its component in $`V\rtimes H`$ is in $`V\setminus\{1\}`$. Each element of finite order of $`F_0`$ is conjugate to an element of $`P\cup E_0`$, and centralisers and conjugacy in $`X_0`$ of non-trivial elements of $`X_0`$ do not change in the free product $`F_0`$. The centraliser of an element preserves its set of fixed vertices, or the unique edge that it inverts. So (3.1) gives the following.

- (3.2) In $`F_0`$ each non-trivial element of finite order has a finite centraliser. We have $`C(d)=P`$ for $`d\in D\setminus\{1\}`$, $`C(v)=V\times D`$ for $`v\in V\setminus\{1\}`$, and $`C(c)\le E_0`$ for $`c\in C\setminus(H\cup D)`$. If $`x\in P`$ is conjugate to an element of $`D\setminus\{1\}`$, then $`x\in D`$ or $`x`$ is conjugate in $`P`$ to an element of $`H`$. No element $`d\in D\setminus\{1\}`$ is conjugate to an element $`d'\in D`$ with $`d'\ne d`$.

For the last claim note that an element that conjugates $`d`$ to $`d'`$ fixes $`y_0`$, so it lies in $`P`$ and centralises $`d`$.

Let $`E=\langle\Lambda,t\Lambda t^{-1}\rangle`$. This is the free product $`\Lambda*t\Lambda t^{-1}`$, because $`F_0`$ contains the free product $`X_0*tX_0t^{-1}`$.

- (3.3) If $`e\in E`$ has infinite order and $`f\in F_0`$ satisfies $`fef^{-1}\in E`$, then $`f\in E`$.

To see this, let $`\Theta`$ be the graph with vertex set $`F_0/X_0`$ and edge set $`F_0`$, where the edge $`g\in F_0`$ joins $`gX_0`$ and $`gtX_0`$. This is the Bass–Serre tree of $`F_0`$ as an HNN extension of $`X_0`$ over the trivial group. The group $`\Lambda`$ fixes the vertex $`X_0`$ and $`t\Lambda t^{-1}`$ fixes the vertex $`tX_0`$. So the edges $`g\in E`$ form a subtree $`\Theta_E`$, which is invariant under $`E`$. The stabilisers of its vertices in $`E`$ are the conjugates of $`\Lambda`$ and $`t\Lambda t^{-1}`$ in $`E`$. So they are finite, and $`e`$ and $`fef^{-1}`$ have axes in $`\Theta_E`$. If $`g\in E`$ is an edge of the axis of $`e`$, then $`fg`$ is an edge of the axis of $`fef^{-1}`$. So $`fg\in E`$ and $`f\in E`$.

*The sequence of quotients.* Let $`Q=P\cup E_0\cup E\subseteq F_0`$. We construct epimorphisms $`F_0\to F_1\to F_2\to\cdots`$ such that each $`F_i`$ has the following properties.

1. $`F_i`$ is a non-elementary hyperbolic group and $`E(F_i)=\{1\}`$.
2. The map $`F_0\to F_i`$ is injective on $`Q`$, and the images of $`Q`$ and $`E`$ are quasiconvex.
3. Two elements of $`Q`$ are conjugate in $`F_0`$ if and only if their images are conjugate in $`F_i`$. For $`x\in Q`$ the centraliser of the image of $`x`$ is the image of $`C_{F_0}(x)`$.
4. Every element of finite order of $`F_i`$ is conjugate to an element of the image of $`P\cup E_0`$.

They hold for $`F_0`$, which is virtually free, so that $`E`$ is quasiconvex. A finite normal subgroup of $`F_0`$ is trivial, because non-trivial elements of finite order have finite centralisers. We use the same letters for elements and subsets of $`Q`$ and their images in $`F_i`$. By 3 and 4, (3.2) and (3.3) hold in $`F_i`$ too. For (3.3) let $`fef^{-1}=e'\in E`$ with $`f\in F_i`$. By 3 there is $`g\in F_0`$ with $`geg^{-1}=e'`$ in $`F_0`$, and $`g\in E`$ by (3.3) in $`F_0`$. The element $`g^{-1}f`$ centralises $`e`$ in $`F_i`$. By 3 it lies in the image of $`C_{F_0}(e)`$, which is contained in $`E`$ by (3.3). So $`f\in E`$.

> (3.4) An infinite subgroup $`M`$ of $`F_i`$ normalises no non-trivial finite subgroup.

If $`M`$ normalises the finite group $`Z\ne\{1\}`$, then a subgroup of finite index of $`M`$ centralises $`Z`$, in contradiction to (3.2).

> (3.5) $`P`$ is not properly contained in a finite subgroup of $`F_i`$.

Suppose that $`P\lt M`$ and $`M`$ is finite. Let $`p`$ be the prime number with $`\{p,r\}=\{2,3\}`$. So $`V`$ is a $`p`$-group, and $`C\cong C_r\times C_r`$. By 4 the order of each element of $`M`$ has only the prime factors 2 and 3. So $`M`$ is solvable by Burnside's theorem. For a prime number $`s`$ let $`O_s(M)`$ be the largest normal $`s`$-subgroup of $`M`$. We have $`O_p(P)=V`$ and $`O_r(P)=D`$. Let $`d`$ be a generator of $`D`$.

Suppose that $`R=O_r(M)\ne\{1\}`$. The $`r`$-group $`\langle d\rangle`$ acts on $`R`$, so $`C_R(d)=R\cap P`$ is not trivial. It is a normal $`r`$-subgroup of $`P`$, so it is $`D`$. In particular $`d\in R`$, and the centre of $`R`$ lies in $`C_R(d)=D`$. So $`D`$ is the centre of $`R`$, and $`R\le C(d)=P`$. We get $`R=D`$. So $`D`$ is normal in $`M`$. By the last claim in (3.2) $`M`$ centralises $`d`$, and $`M\le P`$, a contradiction.

So $`O_r(M)=\{1\}`$. Let $`S=O_p(M)`$. As $`M`$ is solvable, $`C_M(S)\le S`$. The group $`C_S(d)=S\cap P`$ is a normal $`p`$-subgroup of $`P`$, so it is contained in $`V`$. It is $`\{1\}`$ or $`V`$, because $`H`$ acts irreducibly on $`V`$. Suppose that $`V\le S`$. Let $`z\ne1`$ be in the centre of $`S`$. Then $`z`$ centralises $`V`$, so $`z\in V\times D`$ by (3.2), and $`z\in V`$. Hence $`S\le C(z)=V\times D`$ and $`S=V`$. Then $`D\le C_M(S)\le S`$, a contradiction. So $`C_S(d)=\{1\}`$. The same argument applies to the conjugates $`P'=\tau P\tau`$, $`V'=\tau V\tau`$ and $`D'=\tau D\tau=H`$: for a generator $`d'`$ of $`H`$ the group $`C_S(d')=S\cap P'`$ is normalised by $`C\le M\cap P'`$. It is contained in $`V'`$, the unique Sylow $`p`$-subgroup of $`P'`$, and it is $`\{1\}`$ or $`V'`$, because $`D`$ acts irreducibly on $`V'`$. If $`V'\le S`$, then $`S=V'`$ as before, and $`H\le C_M(S)\le S`$, a contradiction. So $`C_S(d')=\{1\}`$. Finally let $`c\in C\setminus(H\cup D)`$. By (3.2) $`C_S(c)`$ is a $`p`$-subgroup of $`E_0`$, a group of order $`2r^2`$. If $`p=3`$, it is trivial. If $`p=2`$, then $`C`$ is normal in $`E_0`$ and normalises $`C_S(c)`$, so $`C_S(c)`$ centralises $`C`$. As $`C_{E_0}(C)=C`$, it is trivial. So $`C_S(c)=\{1\}`$ for all $`c\in C\setminus\{1\}`$. But the $`p`$-group $`S`$ is generated by these centralisers, because $`C`$ is an abelian $`r`$-group that is not cyclic. So $`S=\{1\}`$, and the solvable group $`M`$ is trivial, a contradiction.

> (3.6) Let $`w\in F_i\setminus P`$ and $`M=\langle P,w\rangle`$. Then $`M`$ is a G-subgroup of $`F_i`$, and $`M\not\subseteq S_1Q^{-1}QS_2`$ for all finite subsets $`S_1,S_2`$ of $`F_i`$.

By (3.5), $`M`$ is infinite. If $`M`$ is virtually cyclic, then it has a finite normal subgroup such that the quotient is infinite cyclic or infinite dihedral. By (3.4) this finite subgroup is trivial. But then all finite subgroups of $`M`$ have order at most 2, a contradiction. So $`M`$ is non-elementary, and $`E(M)=\{1\}`$ by (3.4). The set $`S_1Q^{-1}QS_2`$ is contained in a finite union of cosets of conjugates of $`E`$, because $`P\cup E_0`$ is finite. If this set contains $`M`$, then by a lemma of B. H. Neumann there is $`g\in F_i`$ such that $`M\cap gEg^{-1}`$ has finite index in $`M`$. So $`M`$ has a normal subgroup $`M'`$ of finite index with $`M'\le gEg^{-1}`$. The infinite group $`M'`$ contains an element $`geg^{-1}`$ of infinite order, with $`e\in E`$. For $`x\in P`$ we have $`xgeg^{-1}x^{-1}\in M'\le gEg^{-1}`$. So $`g^{-1}xg\in E`$ by (3.3). Hence $`g^{-1}Pg`$ is a finite subgroup of $`E=\Lambda*t\Lambda t^{-1}`$. Its order is at most $`|\Lambda|\lt|P|`$, a contradiction.

Let $`F_0=\{w_1,w_2,\dots\}`$. For $`i\ge0`$, if the image of $`w_{i+1}`$ in $`F_i`$ lies in $`P`$, let $`F_{i+1}=F_i`$. Otherwise let $`F_{i+1}`$ be the quotient that (H) gives for the group $`F_i`$, the G-subgroup $`\langle P,w_{i+1}\rangle`$ and the image of $`Q`$. By (H) it has the properties 1 to 4.

*The limit.* Let $`F`$ be the direct limit of the groups $`F_i`$. Then $`Q`$ embeds in $`F`$. So $`F`$ is infinite, $`\tau\notin P`$, and (F3) holds. Let $`w\in F\setminus P`$ be the image of $`w_{i+1}`$. The image of $`w_{i+1}`$ in $`F_i`$ does not lie in $`P`$. So $`F_{i+1}`$ is generated by $`P`$ and the image of $`w_{i+1}`$, and $`F=\langle P,w\rangle`$. This proves (F1). If two elements of $`P`$ are conjugate in $`F`$, or if an element of $`F`$ centralises $`d`$, then this is true in $`F_i`$ for large $`i`$. So (F2) follows from (3.2) in the groups $`F_i`$. $`\square`$

We fix a group $`F(q)=F`$ for each $`q\in\{3,4\}`$. Let $`L(q)`$ be the graph with vertex set $`F/P`$ in which $`gP`$ and $`g\tau P`$ are adjacent for all $`g\in F`$. The group $`F`$ acts on it by left multiplication. For a vertex $`y=gP`$ let $`D_y=gDg^{-1}`$. This is well-defined, since $`D`$ is normal in $`P`$.

**Lemma 3.** (a) $`L(q)`$ is an infinite connected graph without triangles. Each vertex has exactly $`q`$ neighbours. $`F`$ acts faithfully on it, and transitively on the ordered pairs of adjacent vertices. The stabiliser $`F_y`$ acts on the $`q`$ neighbours of $`y`$ as $`V\rtimes H`$ on $`\mathbb F_q`$, and $`D_y`$ is the pointwise stabiliser of $`\mathrm{st}(y)`$.

(b) If $`y`$ and $`y'`$ are adjacent, then $`F_y\cap F_{y'}=D_y\times D_{y'}`$, and $`D_y`$ acts regularly on the neighbours of $`y'`$ other than $`y`$.

(c) $`F`$ acts primitively on the vertices of $`L(q)`$.

(d) An element $`d\in D_y\setminus\{1\}`$ fixes no vertices outside $`\mathrm{st}(y)`$.

(e) $`L(q)`$ remains connected if one vertex or two adjacent vertices are removed.

*Proof.* (c) is (F1). We have $`C\le P\cap\tau P\tau`$, and $`C`$ is a maximal subgroup of $`P`$. If $`P=\tau P\tau`$, then $`P`$ is normal in $`F=\langle P,\tau\rangle`$, and $`|F:P|=2`$, a contradiction. So $`P\cap\tau P\tau=C`$.

(a), (b) The adjacency relation is symmetric because $`\tau^2=1`$. The neighbours of $`y_0=P`$ are the vertices $`x\tau P`$ with $`x\in P`$. They correspond to $`P/C`$, that is, to $`\mathbb F_q`$, and $`D`$ is the kernel of the action of $`P`$ on them. The stabiliser of the connected component of $`y_0`$ contains $`P`$ and $`\tau`$, so it is $`F`$, and $`L(q)`$ is connected. Let $`y_1=\tau P`$. Then $`D_{y_1}=\tau D\tau=H`$ and $`F_{y_0}\cap F_{y_1}=C=H\times D`$. The group $`D=\tau H\tau`$ acts on the neighbours of $`y_1`$ as $`H`$ does on those of $`y_0`$. This proves (b). An element that fixes all vertices lies in $`D_{y_0}\cap D_{y_1}=\{1\}`$. The group $`V\rtimes H`$ is 2-transitive on $`\mathbb F_q`$. So if there is a triangle, then any two neighbours of any vertex are adjacent, and the connected graph $`L(q)`$ has only $`q+1`$ vertices, a contradiction.

(d) Suppose that $`d`$ fixes the vertex $`z\ne y`$. By (F2), applied to the conjugate $`F_z`$ of $`P`$, there is a vertex $`u\in\mathrm{st}(z)`$ with $`d\in D_u`$. Then $`F_u=C_F(d)=F_y`$. By (F1) and because $`F`$ is infinite, $`F_y`$ is its own normaliser. So $`y=u\in\mathrm{st}(z)`$, and $`z\in\mathrm{st}(y)`$.

(e) Let $`y`$ be a vertex. Every component of $`L(q)\setminus\{y\}`$ contains a neighbour of $`y`$. Since $`F_y`$ is 2-transitive on the neighbours of $`y`$, either all of them lie in the same component, or no two of them do. In the second case the same is true for all vertices, and $`L(q)`$ has no cycle. So it is a tree. Then the subgroup of $`F`$ that preserves the two classes of the bipartition has index 2 and contains $`P`$, in contradiction to (F1). So $`L(q)\setminus\{y\}`$ is connected. Now let $`y,y'`$ be adjacent and let $`Z`$ be a component of $`L(q)\setminus\{y,y'\}`$. As $`L(q)\setminus\{y'\}`$ is connected, $`Z`$ contains a neighbour of $`y`$. In the same way $`Z`$ contains a neighbour of $`y'`$. The group $`D_y`$ fixes the first neighbour, so it preserves $`Z`$. By (b), $`Z`$ contains all neighbours of $`y'`$ other than $`y`$. So $`Z`$ is unique. $`\square`$

## 4. The affine plane of order 3

Let $`\Pi`$ be the incidence graph of the affine plane over $`\mathbb F_3`$. Its vertices are the 9 points $`p\in\mathbb F_3^2`$ and the 12 lines $`\ell`$, and $`p`$ and $`\ell`$ are adjacent if $`p\in\ell`$. So points have 4 neighbours and lines have 3 neighbours. We call $`\{p,\ell\}`$ with $`p\in\ell`$ a *flag*. Let $`N=\mathbb F_3^2\rtimes\mathrm{SL}_2(3)`$, a group of order 216. For a vertex $`v`$ of $`\Pi`$ let $`D_v`$ be the pointwise stabiliser of $`\mathrm{st}(v)`$ in $`N`$. For a line $`\ell`$ with direction vector $`u`$ let $`\lambda`$ be an affine function with zero set $`\ell`$.

**Lemma 4.** (a) $`N`$ is transitive on flags. $`N_p`$ acts on the 4 neighbours of $`p`$ as $`\mathrm{Alt}(4)`$, and $`D_p`$ has order 2 and is generated by $`x\mapsto2p-x`$. $`N_\ell`$ acts on the 3 neighbours of $`\ell`$ as $`\mathrm{Sym}(3)`$, and $`D_\ell`$ has order 3 and consists of the maps $`x\mapsto x+k\lambda(x)u`$ with $`k\in\mathbb F_3`$.

(b) If $`\{p,\ell\}`$ is a flag, then $`N_p\cap N_\ell=D_p\times D_\ell`$. $`D_p`$ acts regularly on the neighbours of $`\ell`$ other than $`p`$, and $`D_\ell`$ acts regularly on the neighbours of $`p`$ other than $`\ell`$.

(c) Every subgroup $`R`$ of $`N`$ with $`N_p\cap N_\ell\lt R`$ contains $`N_p`$ or $`N_\ell`$.

(d) If a non-trivial element of $`D_v`$ fixes both elements of a flag, then $`v`$ belongs to the flag.

(e) The groups $`D_v`$ generate $`N`$.

(f) $`\Pi`$ remains connected if one vertex or a flag is removed.

(g) Let $`\ell_1,\ell_2`$ be two different parallel lines with the direction vector $`u`$. The group $`J=D_{\ell_1}D_{\ell_2}`$ has order 9 and preserves $`\ell_1`$ and $`\ell_2`$. It acts on each of them by translations by multiples of $`u`$, and the resulting homomorphism from $`J`$ to the product of the two groups of translations is bijective. If an element of $`N`$ maps $`\ell_1`$ to itself and acts on it as a translation, then it lies in $`J`$. The same is true for $`\ell_2`$.

*Proof.* (a), (b) We may take $`p=0`$ and $`\ell=\mathbb F_3u`$. Then $`N_p=\mathrm{SL}_2(3)`$ acts on the 4 lines through 0 as $`\mathrm{PSL}_2(3)\cong\mathrm{Alt}(4)`$ with kernel $`\{\pm1\}`$. The group $`N_\ell`$ has order $`216/12=18`$. It contains the translation by $`u`$ and $`-1`$, which generate $`\mathrm{Sym}(3)`$ on $`\ell`$. So the kernel has order 3, and it contains the given maps. The group $`N_p\cap N_\ell`$ has order 6, so it is $`D_p\times D_\ell`$. The rest is clear.

(c) Let $`p=0`$, $`\ell=\mathbb F_3u`$ and $`D_\ell=\langle c\rangle`$. Let $`W`$ be the group of translations in $`R`$. If $`W\ne\{1\}`$, then the 3-group $`\langle c\rangle`$ centralises a non-trivial element of $`W`$. This is a translation by $`\pm u`$. So $`R`$ contains $`-1`$, $`c`$ and the translation by $`u`$, and $`N_\ell\le R`$. If $`W=\{1\}`$, then each element of $`R`$ commutes with $`-1`$, because the commutator is a translation. So $`R\le\mathrm{SL}_2(3)`$. As $`N_p\cap N_\ell`$ is maximal in $`\mathrm{SL}_2(3)`$, $`R=N_p`$.

(d) Let $`g\in D_v\setminus\{1\}`$ fix the flag $`\{p,\ell\}`$. If $`v`$ is a point, then $`v`$ is the only point that is fixed by $`g`$, so $`p=v`$. If $`v`$ is a line, then the points that are fixed by $`g`$ are those on $`v`$, and the lines that are fixed by $`g`$ are $`v`$ and the lines parallel to $`v`$. So $`p\in v\cap\ell`$, and $`\ell`$ is equal or parallel to $`v`$. Hence $`\ell=v`$.

(e) The products of two elements of order 2 from groups $`D_p`$ give all translations, and the groups $`D_\ell`$ with $`0\in\ell`$ generate $`\mathrm{SL}_2(3)`$.

(f) Let $`\{p,\ell\}`$ be a flag, and let $`x\ne x'`$ be points other than $`p`$. If the line $`xx'`$ is not $`\ell`$, it joins them in $`\Pi\setminus\{p,\ell\}`$. Otherwise take a point $`x''\notin\ell`$ and the lines $`xx''`$ and $`x''x'`$. Each line other than $`\ell`$ contains a point other than $`p`$. So $`\Pi\setminus\{p,\ell\}`$ is connected, and so are $`\Pi\setminus\{p\}`$ and $`\Pi\setminus\{\ell\}`$.

(g) Let $`\lambda`$ be an affine function with zero set $`\ell_1`$ and let $`s\ne0`$ be its value on $`\ell_2`$. The elements of $`D_{\ell_1}`$ and $`D_{\ell_2}`$ are the maps $`x\mapsto x+k\lambda(x)u`$ and $`x\mapsto x+k(\lambda(x)-s)u`$. They commute, $`D_{\ell_1}`$ acts on $`\ell_2`$ as the group of translations by multiples of $`u`$, and $`D_{\ell_2}`$ acts on $`\ell_1`$ in the same way. This proves the first claims. The elements of $`N_{\ell_1}`$ that act on $`\ell_1`$ as translations form a subgroup of index 2 in $`N_{\ell_1}`$. It has order 9 and contains $`J`$. $`\square`$

## 5. The square complex X

We consider square complexes with three types of vertices, $`\mathcal A`$, $`\mathcal B_3`$ and $`\mathcal B_4`$. For a vertex $`x`$ we define a model graph $`M_x`$ and a group $`R_x`$ of automorphisms of $`M_x`$. If $`x`$ has type $`\mathcal A`$, then $`M_x=\Pi`$ and $`R_x=N`$. If $`x`$ has type $`\mathcal B_q`$, then $`M_x=L(q)`$ and $`R_x=F(q)`$. A *chart* at $`x`$ is an isomorphism $`c_x:\mathrm{Lk}(x)\to M_x`$. We require that all neighbours of vertices of type $`\mathcal B_q`$ have type $`\mathcal A`$, and that the chart at a vertex of type $`\mathcal A`$ maps neighbours of type $`\mathcal B_4`$ to points and neighbours of type $`\mathcal B_3`$ to lines.

An edge between a vertex $`\alpha`$ of type $`\mathcal A`$ and a vertex $`\beta`$ of type $`\mathcal B_q`$ is contained in $`q`$ squares. They correspond to the neighbours of $`\beta`$ in $`\mathrm{Lk}(\alpha)`$ and also to the neighbours of $`\alpha`$ in $`\mathrm{Lk}(\beta)`$. In both links the stabiliser of the vertex induces on these $`q`$ squares the group $`\mathrm{Alt}(4)`$ if $`q=4`$ and $`\mathrm{Sym}(3)`$ if $`q=3`$, by Lemmas 3(a) and 4(a).

For $`q=4`$ the charts at the two ends of the edge have to be coordinated. An *orientation* of a set with four elements is one of the two classes of its linear orders modulo even permutations. The group $`N`$ is transitive on the points of $`\Pi`$, and $`N_p`$ acts on the four neighbours of $`p`$ as $`\mathrm{Alt}(4)`$. So we can choose an orientation of the set of neighbours of each point of $`\Pi`$ such that $`N`$ preserves this family of orientations. In the same way we choose an $`F(4)`$-invariant family of orientations of the sets of neighbours of all vertices of $`L(4)`$. We fix these two families. Let $`\{\alpha,\beta\}`$ be an edge with $`\alpha`$ of type $`\mathcal A`$ and $`\beta`$ of type $`\mathcal B_4`$. Each of the charts $`c_\alpha`$ and $`c_\beta`$ gives an orientation of the set of the four squares that contain the edge. We require of the charts:

- (O) For each edge between a vertex of type $`\mathcal A`$ and a vertex of type $`\mathcal B_4`$ these two orientations are equal.

**Lemma 5.** There is a simply connected square complex $`X`$ with types and charts as above at all vertices, such that (O) holds.

*Proof.* For a graph $`M`$ let $`\mathrm C(M)`$ be the square complex with a vertex $`c`$, a vertex $`x_u`$ for each vertex $`u`$ of $`M`$, a vertex $`x_e`$ for each edge $`e`$ of $`M`$, and a square $`(c,x_u,x_e,x_v)`$ for each edge $`e=\{u,v\}`$ of $`M`$. So $`\mathrm{Lk}(c)=M`$. The link of $`x_u`$ is the star with the centre $`c`$ and the leaves $`x_e`$ with $`u\in e`$, and the link of $`x_e`$ is one edge. $`\mathrm C(M)`$ is contractible.

We construct simply connected square complexes $`Y_0\subset Y_1\subset\cdots`$ and a level $`|x|\in\{0,1,2,\dots\}`$ for each vertex $`x`$, such that $`Y_n`$ has the following properties.

1. Each vertex of level at most $`n`$ has a chart, and (O) holds for all edges between two such vertices.
2. For each vertex $`z`$ of level $`n+1`$ one of the following is true. Either $`\mathrm{Lk}(z)`$ is a star with a centre $`w`$ of level $`n`$. Or there are two adjacent vertices $`w_1,w_2`$ of level $`n`$ in $`\mathrm{Lk}(z)`$, and $`\mathrm{Lk}(z)`$ is the union of two stars with the centres $`w_1`$ and $`w_2`$, which have only the edge $`\{w_1,w_2\}`$ in common. The number of leaves of each star is the number of neighbours that its centre must have in $`M_z`$ by its type.
3. All other vertices have level $`n+2`$. The link of such a vertex is one edge, and its ends have level $`n+1`$.

Let $`Y_0=\mathrm C(\Pi)`$, where $`c`$ has type $`\mathcal A`$ and level 0, $`x_u`$ has level 1 and $`x_e`$ has level 2. Let $`Y_n`$ be given and let $`z`$ be a vertex of level $`n+1`$. As $`M_z`$ has no triangles, and is transitive on adjacent pairs with given types, there is an injective map $`j`$ from $`\mathrm{Lk}(z)`$ to $`M_z`$ that preserves types and adjacency, such that the centres of the stars in 2 are mapped to vertices all of whose neighbours are in the image. We can also achieve (O) for the edges between $`z`$ and the centres. Indeed, for each centre $`w`$ such that $`\{z,w\}`$ is an edge as in (O), the star of $`w`$ in $`\mathrm{Lk}(z)`$ has four leaves. At least three of them are not centres. If we change $`j`$ by exchanging the images of two of these three leaves, then the orientation that comes from $`z`$ changes. If there are two centres, this can be done for each of them without an effect on the other one, because the two stars have only the edge between the centres in common. The complex $`Y_n`$ is CAT(0), so two vertices of $`Y_n`$ have at most two common neighbours. Hence the squares of $`Y_n`$ that contain $`z`$ form a subcomplex that is isomorphic to $`\mathrm C(\mathrm{Lk}(z))`$. We attach $`\mathrm C(M_z)`$ to $`Y_n`$ along this subcomplex, by means of $`j`$. We do this for all $`z`$ of level $`n+1`$. The new vertices $`x_u`$ get level $`n+2`$ and the new vertices $`x_e`$ get level $`n+3`$. The result is $`Y_{n+1}`$. It is simply connected by van Kampen's theorem. Two vertices of level $`n+1`$ are not adjacent, so property 1 holds by the choice of $`j`$. A vertex $`y`$ of level $`n+2`$ of $`Y_n`$ has the link $`\{z_1,z_2\}`$ in $`Y_n`$. In $`Y_{n+1}`$ it is a neighbour of $`z_1`$ and of $`z_2`$, and its link is the union of two stars with the centres $`z_1`$ and $`z_2`$ as in 2. If $`y`$ is a new vertex of level $`n+2`$, it belongs to $`\mathrm C(M_z)`$ for only one $`z`$, and its link is a star with the centre $`z`$. The new vertices of level $`n+3`$ have the links required in 3. In all cases the numbers of leaves are right, because an edge between vertices of types $`\mathcal A`$ and $`\mathcal B_q`$ belongs to $`q`$ squares in the models at both ends. Let $`X`$ be the union of all $`Y_n`$. $`\square`$

We fix $`X`$ and the charts $`c_x`$. $`X`$ is a CAT(0) square complex. Let $`A`$ be the set of vertices of type $`\mathcal A`$ and $`B_q`$ the set of vertices of type $`\mathcal B_q`$. For vertices $`x,x'`$ of the same type an isomorphism $`\mu:\mathrm{Lk}(x)\to\mathrm{Lk}(x')`$ is called *admissible* if $`c_{x'}\mu c_x^{-1}\in R_x`$. Compositions and inverses of admissible isomorphisms are admissible. An automorphism $`g`$ of $`X`$ that preserves types induces an isomorphism $`g_x:\mathrm{Lk}(x)\to\mathrm{Lk}(g(x))`$ for each vertex $`x`$. Let $`G`$ be the group of all type-preserving automorphisms $`g`$ of $`X`$ such that $`g_x`$ is admissible for all vertices $`x`$. We have $`(gh)_x=g_{h(x)}h_x`$. For adjacent vertices $`w,z`$ let $`D_w(z)`$ be the group of all admissible automorphisms of $`\mathrm{Lk}(z)`$ that fix $`\mathrm{st}(w)`$ pointwise. In the chart $`c_z`$ this is the group $`D_{c_z(w)}`$ of Section 3 or 4.

**Lemma 6** (extension). Let $`o,o'`$ be vertices of the same type and let $`\mu:\mathrm{Lk}(o)\to\mathrm{Lk}(o')`$ be admissible. Then there is $`g\in G`$ with $`g(o)=o'`$ and $`g_o=\mu`$. All such $`g`$ are obtained by the following step-by-step construction. Let the level of $`x`$ be $`d(o,x)`$. If $`g_w`$ is known for all $`w`$ of level at most $`n`$, then $`g`$ is known on all vertices of level at most $`n+1`$. Let $`z`$ have level $`n+1`$.

- If $`V(z,o)=\{w\}`$, then $`g_w`$ prescribes the values of $`g_z`$ on $`\mathrm{st}(w)`$, and $`g_z`$ can be any admissible isomorphism with these values. The possible $`g_z`$ form a coset $`\nu D_w(z)`$.
- If $`V(z,o)=\{w_1,w_2\}`$, then $`g_{w_1}`$ and $`g_{w_2}`$ prescribe the values of $`g_z`$ on $`\mathrm{st}(w_1)\cup\mathrm{st}(w_2)`$, and there is exactly one admissible isomorphism with these values.

*Proof.* Let $`w\in V(z,o)`$. The neighbours $`v`$ of $`w`$ in $`\mathrm{Lk}(z)`$ correspond to the squares $`(z,w,s,v)`$, and to the neighbours $`s`$ of $`z`$ in $`\mathrm{Lk}(w)`$. So $`g_w`$ determines the images of these squares, and this is the prescription for $`g_z`$ on $`\mathrm{st}(w)`$. Let $`q`$ be the number of these squares. If $`q=4`$, then this prescription preserves the orientations of the sets of four squares at the edge $`\{w,z\}`$ and at its image: this is true for the orientations that come from the charts at $`w`$ and at $`g(w)`$, because $`g_w`$ is admissible, and by (O) the charts at the other ends give the same orientations. The group $`R_z`$ is transitive on vertices of a given type. So there is an admissible isomorphism $`\nu`$ that maps $`w`$ to $`g(w)`$. It also preserves the orientations if $`q=4`$. So on the $`q`$ squares $`\nu`$ differs from the prescription by an element of $`\mathrm{Alt}(4)`$ if $`q=4`$, and by an element of $`\mathrm{Sym}(3)`$ if $`q=3`$. The stabiliser of a vertex in $`R_z`$ induces this whole group. So there is an admissible isomorphism with the prescribed values on $`\mathrm{st}(w)`$. This proves the claim if $`V(z,o)=\{w\}`$.

Now let $`V(z,o)=\{w_1,w_2\}`$. By (C1) there is a square $`(z,w_1,x,w_2)`$, where $`x`$ has level $`n-1`$. Since $`g`$ maps this square to a square, the two prescriptions agree on $`w_1`$ and $`w_2`$. The group $`R_z`$ is transitive on pairs of adjacent vertices of given types. So there is an admissible $`\nu`$ that has the prescribed values on $`w_1`$ and $`w_2`$. As before, the prescribed values on the neighbours of $`w_1`$ differ from those of $`\nu`$ by an element of $`\mathrm{Alt}(4)`$ or $`\mathrm{Sym}(3)`$. It fixes the point $`w_2`$. By Lemmas 3(b) and 4(b) the group $`D_{w_2}(z)`$ induces exactly the stabiliser of this point, and it acts faithfully on the neighbours of $`w_1`$ and trivially on $`\mathrm{st}(w_2)`$. The same is true with $`w_1`$ and $`w_2`$ exchanged. So there is exactly one element $`\rho`$ of $`D_{w_1}(z)\times D_{w_2}(z)`$, the stabiliser of $`w_1`$ and $`w_2`$, such that $`\nu\rho`$ has all prescribed values.

Let such choices be made for all vertices. For $`y`$ of level $`n+2`$ let $`g(y)=g_z(y)`$ with $`z\in V(y,o)`$. If $`V(y,o)=\{z_1,z_2\}`$, then there is a square $`(y,z_1,w,z_2)`$ with $`w`$ of level $`n`$. Its image is the square that contains the corner $`g(z_1),g(w),g(z_2)`$. By the prescriptions both $`g_{z_1}(y)`$ and $`g_{z_2}(y)`$ are the vertex of this square opposite to $`g(w)`$. So $`g(y)`$ is well-defined. We obtain a map $`g:X\to X`$ that maps edges to edges and squares to squares and induces the isomorphisms $`g_x`$ on the links. So it is a covering, and hence an automorphism, because $`X`$ is simply connected. $`\square`$

In particular, $`G`$ is transitive on $`A`$, on $`B_3`$ and on $`B_4`$, and $`g\mapsto g_x`$ is a homomorphism from $`G_x`$ onto the group of all admissible automorphisms of $`\mathrm{Lk}(x)`$.

For adjacent vertices $`w,z`$ let $`X(w|z)`$ be the set of all vertices $`x`$ with $`d(x,w)\lt d(x,z)`$. As the 1-skeleton is bipartite, the set of vertices is the disjoint union of $`X(w|z)`$ and $`X(z|w)`$. Let $`\Delta(w,z)`$ be the group of all $`g\in G`$ with $`g(x)=x`$ and $`g_x=1`$ for all $`x\in X(w|z)`$.

**Lemma 7.** (a) The map $`g\mapsto g_z`$ is a homomorphism from $`\Delta(w,z)`$ onto $`D_w(z)`$.

(b) For each finite set $`\Phi`$ of vertices and all adjacent $`w,z`$ there is $`g\in G`$ with $`g(\Phi)\subseteq X(w|z)`$.

*Proof.* (a) If $`g\in\Delta(w,z)`$, then $`g_w=1`$, so $`g`$ preserves all squares that contain $`w`$, and $`g_z\in D_w(z)`$. Now let $`\delta\in D_w(z)`$. We use Lemma 6 with $`o=o'=w`$ and $`\mu=1`$. We can choose $`g_z=\delta`$, because $`V(z,w)=\{w\}`$. Let $`x\in X(w|z)`$, $`x\ne w`$, and $`v\in V(x,w)`$. Then $`d(v,w)=d(x,w)-1\le d(x,z)-2\le d(v,z)-1`$, so $`v\in X(w|z)`$. By induction on the level we see that $`g_x=1`$ is a possible choice for all $`x\in X(w|z)`$.

(b) Let $`x_0\in A`$, and let $`\varrho`$ be a number such that all elements of $`\Phi`$ have distance at most $`\varrho`$ from $`x_0`$. In $`\Pi`$ and in $`L(q)`$ there is for each vertex another vertex that is not adjacent to it. So there is a path $`z=u_{-1},w=u_0,u_1,\dots,u_k`$ with $`k\ge\varrho`$ and $`u_k\in A`$ such that $`u_{i-1}`$ and $`u_{i+1}`$ are distinct and not adjacent in $`\mathrm{Lk}(u_i)`$ for $`0\le i\lt k`$. Let $`x`$ be a vertex that is not in $`X(w|z)`$. Then $`z\in V(w,x)`$. By (C2) $`d(u_k,x)=d(z,x)+k+1\gt\varrho`$. So $`X(w|z)`$ contains all vertices with distance at most $`\varrho`$ from $`u_k`$. Let $`g\in G`$ with $`g(x_0)=u_k`$. Then $`g(\Phi)\subseteq X(w|z)`$. $`\square`$

## 6. The group G

We give $`G`$ the topology of pointwise convergence on the countable set of vertices of $`X`$.

**Lemma 8.** $`G`$ is a non-discrete t.d.l.c.s.c. group. For $`\alpha\in A`$ the stabiliser $`G_\alpha`$ is compact and open, and all its orbits on vertices are finite. The action of $`G`$ on $`A`$ is faithful, and $`G`$ is a closed subdegree-finite subgroup of $`\mathrm{Sym}(A)`$, with the same topology.

*Proof.* *Closed.* Let $`g_n\in G`$ converge to a permutation $`g`$ of the vertices. Then $`g`$ is a type-preserving automorphism of $`X`$. Let $`\beta\in B_q`$. For large $`n`$ the vertex $`g_n(\beta)=g(\beta)`$ is constant, and the image of one neighbour of $`\beta`$ is constant. So $`(g_n)_\beta`$ lies in a coset of a finite group, and a subsequence is constant. Hence $`g_\beta`$ is admissible. The same is true for vertices in $`A`$, because $`N`$ is finite. So $`g\in G`$.

*Orbits.* Let the level of $`x`$ be $`d(\alpha,x)`$. We show by induction on the level that the orbits of $`G_\alpha`$ are finite. Let $`y`$ have level $`n+1`$ and $`z\in V(y,\alpha)`$. The orbit of $`z`$ is finite, so it suffices that the orbit of $`y`$ under $`G_\alpha\cap G_z`$ is finite. This is clear if $`z\in A`$. If $`z\in B_q`$, then $`n\ge1`$, and $`G_\alpha\cap G_z`$ preserves $`V(z,\alpha)`$, which has one or two elements. So a subgroup of index at most 2 fixes a vertex of $`\mathrm{Lk}(z)`$, and it acts on $`\mathrm{Lk}(z)`$ through a finite group.

So $`G_\alpha`$ is compact and open. By Lemma 7(b) there are for each finite set $`\Phi`$ of vertices adjacent vertices $`w,z`$ with $`\Phi\subseteq X(w|z)`$. The non-trivial group $`\Delta(w,z)`$ fixes $`\Phi`$ pointwise. So $`G`$ is not discrete.

*The action on $`A`$.* The infinite graph $`\mathrm{Lk}(\beta)`$ with $`\beta\in B_q`$ has two different vertices $`\alpha,\alpha'`$ that are not adjacent. If $`\alpha`$ and $`\alpha'`$ had a second common neighbour in $`X`$, then there would be a cycle of length 4, and $`\alpha`$ and $`\alpha'`$ would be adjacent in $`\mathrm{Lk}(\beta)`$. So $`\beta`$ is the only common neighbour of $`\alpha`$ and $`\alpha'`$, and an element that fixes all vertices in $`A`$ is trivial. The homomorphism $`G\to\mathrm{Sym}(A)`$ is continuous and injective, and the stabilisers of points of $`A`$ in $`G`$ are compact and open. So it is a homeomorphism onto a closed subgroup. $`\square`$

**Lemma 9.** $`G`$ acts primitively on $`A`$. So $`G_\alpha`$ is a maximal subgroup of $`G`$, and $`G`$ is compactly generated.

*Proof.* Let $`\sim`$ be a $`G`$-invariant equivalence relation on $`A`$ that is not equality. Among the pairs $`\alpha\sim\alpha'`$ with $`\alpha\ne\alpha'`$ we choose one with minimal distance. The distance is an even number $`2n`$.

*The case $`n=1`$.* Then $`\alpha`$ and $`\alpha'`$ have a common neighbour $`\beta\in B_q`$. By Lemma 3(c), all neighbours of $`\beta`$ are equivalent. As $`G`$ is transitive on $`B_q`$, any two vertices in $`A`$ with a common neighbour in $`B_q`$ are equivalent. Let $`q'`$ be the other element of $`\{3,4\}`$, let $`\beta'\in B_{q'}`$ and let $`\alpha_1,\alpha_2`$ be adjacent in $`\mathrm{Lk}(\beta')`$. The vertex opposite to $`\beta'`$ in the square with the corner $`\alpha_1,\beta',\alpha_2`$ is in $`B_q`$. So $`\alpha_1\sim\alpha_2`$. As $`\mathrm{Lk}(\beta')`$ is connected, all neighbours of $`\beta'`$ are equivalent. So any two vertices in $`A`$ with a common neighbour are equivalent, and all elements of $`A`$ are equivalent, since $`X`$ is connected.

*The case $`n\ge2`$.* We derive a contradiction. Suppose first that $`V(\alpha,\alpha')=\{\beta\}`$. Let $`w\in V(\beta,\alpha')`$. So $`d(w,\alpha')=2n-2`$ and $`w\ne\alpha`$. If $`w`$ and $`\alpha`$ were adjacent in $`\mathrm{Lk}(\beta)`$, then there would be a square $`(\beta,\alpha,\beta',w)`$. We would have $`d(\beta',\alpha')\le2n-1`$ and so $`\beta'\in V(\alpha,\alpha')`$, a contradiction. So $`\alpha\notin\mathrm{st}(w)`$. Let $`g\in\Delta(w,\beta)`$ with $`g_\beta\ne1`$. We have $`\alpha'\in X(w|\beta)`$, so $`g(\alpha')=\alpha'`$. By Lemma 3(d), $`g(\alpha)\ne\alpha`$. Hence $`\alpha\sim\alpha'=g(\alpha')\sim g(\alpha)`$, and $`\alpha`$ and $`g(\alpha)`$ have the common neighbour $`\beta`$. So $`d(\alpha,g(\alpha))=2\lt2n`$, in contradiction to the choice of the pair.

Now suppose that $`V(\alpha,\alpha')=\{\beta_1,\beta_2\}`$. Then there is a square $`(\alpha,\beta_1,\alpha'',\beta_2)`$ with $`d(\alpha'',\alpha')=2n-2\gt0`$. Let $`v\in V(\alpha'',\alpha')`$. Then $`v\notin\{\beta_1,\beta_2\}`$, because $`\beta_1`$ and $`\beta_2`$ have distance $`2n-1`$ from $`\alpha'`$. We call the edges of $`\mathrm{Lk}(\alpha'')`$ flags. So $`\{\beta_1,\beta_2\}`$ is a flag. For a flag $`f`$ let $`\omega(f)\in A`$ be the opposite vertex to $`\alpha''`$ in the square given by $`f`$. The map $`\omega`$ is injective, because two vertices have at most two common neighbours. Let $`g\in\Delta(v,\alpha'')`$ with $`g_{\alpha''}\ne1`$. Then $`g(\alpha')=\alpha'`$, because $`\alpha'\in X(v|\alpha'')`$. By Lemma 4(d) $`g`$ does not fix the flag $`\{\beta_1,\beta_2\}`$. So $`g(\alpha)\ne\alpha`$ and $`\alpha\sim\alpha'\sim g(\alpha)`$. The relation $`\omega(f)\sim\omega(f')`$ on the set of flags of $`\mathrm{Lk}(\alpha'')`$ is invariant under $`G_{\alpha''}`$, which acts as $`N`$, and we have seen that it is not equality. The stabiliser $`R`$ of the class of the flag $`f`$ is strictly larger than the stabiliser of $`f`$. By Lemma 4(c) $`R`$ contains the stabiliser of one of the two elements of $`f`$. So there is a flag $`f'\ne f`$ that has an element $`\beta`$ in common with $`f`$ such that $`\omega(f)\sim\omega(f')`$. Then $`\omega(f)`$ and $`\omega(f')`$ are different neighbours of $`\beta`$, and their distance is $`2\lt2n`$, a contradiction.

So $`G`$ is primitive on $`A`$, and $`G=\langle G_\alpha,g\rangle`$ for each $`g\in G\setminus G_\alpha`$. $`\square`$

**Lemma 10.** $`G`$ is topologically simple. So $`G\in\mathcal S`$.

*Proof.* Let $`H\ne\{1\}`$ be a closed normal subgroup of $`G`$. By Lemma 9, $`H`$ is transitive on $`A`$, so $`G=HG_\alpha`$ and $`G/H`$ is compact. Suppose that $`H\ne G`$. Then $`G/H`$ is a non-trivial profinite group. So $`G`$ has an open normal subgroup $`M\ne G`$ of finite index. It contains the pointwise stabiliser $`G_{(\Phi)}`$ of a finite set $`\Phi`$ of vertices.

*Step 1. $`\Delta(w,z)\le M`$ for all adjacent $`w,z`$.* By Lemma 7(b) there is $`g\in G`$ with $`g(\Phi)\subseteq X(w|z)`$. So $`\Delta(w,z)\le G_{(g(\Phi))}=gG_{(\Phi)}g^{-1}\le M`$.

*Step 2. $`G_\alpha\le M`$ for $`\alpha\in A`$.* Let the level of $`x`$ be $`d(\alpha,x)`$. We first show the following.

> (6.1) Let $`z`$ have level $`n+1`$ and let $`V(z,\alpha)=\{w\}`$. Then each $`x\in X(z|w)`$ has the level $`n+1+d(z,x)`$.

We have $`z\in V(w,x)`$. So there is a geodesic $`w,z=x_0,x_1,\dots,x_m=x`$. Suppose that the level does not increase in each step. Among all geodesics that start with $`w,z`$ and contain a step from $`x_i`$ to a vertex $`x_{i+1}`$ of smaller level we choose one with minimal $`i`$. As $`V(z,\alpha)=\{w\}`$ and $`x_1\ne w`$, we have $`i\ge1`$. By the minimality of $`i`$, $`x_{i-1}\in V(x_i,\alpha)`$. Since $`x_{i+1}`$ is another element of $`V(x_i,\alpha)`$, there is a square $`(x_i,x_{i-1},y,x_{i+1})`$ with $`y\in V(x_{i-1},\alpha)`$. If $`i=1`$, then $`y=w`$, and $`w`$ is adjacent to $`x_2`$, but $`d(w,x_2)=3`$. If $`i\ge2`$, then $`w,x_0,\dots,x_{i-1},y`$ is a geodesic, because $`d(w,y)\ge d(w,x_{i+1})-1=i+1`$. Its last step goes to a smaller level. This contradicts the minimality of $`i`$, and (6.1) is proved.

Now let $`g\in G_\alpha`$. By Step 1, Lemma 7(a) and Lemma 4(e), the image of $`M\cap G_\alpha`$ under $`g\mapsto g_\alpha`$ contains all $`D_w(\alpha)`$, so it is the full group of admissible automorphisms of $`\mathrm{Lk}(\alpha)`$. So we may multiply $`g`$ by an element of $`M`$ and assume that $`g_\alpha=1`$. Let $`g^{(0)}=g`$. We construct $`g^{(1)},g^{(2)},\dots`$ in $`Mg\cap G_\alpha`$ such that $`g^{(n)}_x=1`$ for all $`x`$ of level at most $`n`$.

Suppose that $`g^{(n)}`$ is given. It fixes all vertices $`z`$ of level $`n+1`$, and $`g^{(n)}_z`$ fixes $`\mathrm{st}(w)`$ pointwise for each $`w\in V(z,\alpha)`$. If $`V(z,\alpha)`$ has two elements, then $`g^{(n)}_z=1`$ by the uniqueness in Lemma 6. Let $`z_1,z_2,\dots`$ be the vertices $`z`$ of level $`n+1`$ for which $`V(z,\alpha)`$ has only one element. For $`z=z_i`$ and $`V(z,\alpha)=\{w\}`$ there is by Lemma 7(a) an element $`h_i\in\Delta(w,z)`$ with $`(h_i)_z=g^{(n)}_z`$. By (6.1), $`X(z|w)`$ contains no vertex of level at most $`n+1`$ except $`z`$. So $`h_i`$ fixes all vertices $`x`$ of level at most $`n+1`$, and $`(h_i)_x=1`$ if $`x\ne z`$. In particular $`h_i`$ preserves the level. For a vertex $`x`$ let $`I(x)`$ be the set of all $`i`$ such that $`z_i`$ lies on a geodesic from $`\alpha`$ to $`x`$. It is finite by (C1). We have $`I(h_k(x))=I(x)`$ for all $`k`$, because $`h_k`$ fixes $`\alpha`$ and all vertices of level $`n+1`$. If $`h_i(x)\ne x`$, then $`x\in X(z_i|w)`$ for $`w\in V(z_i,\alpha)`$, and $`i\in I(x)`$ by (6.1). So on each $`x`$ the products $`h_1h_2\cdots h_i`$ and their inverses do not change any more when $`i`$ is larger than all elements of $`I(x)`$. Hence the products converge for $`i\to\infty`$ to an element $`h`$ of $`G`$. We have $`h\in M`$ by Step 1, because $`M`$ is closed. For $`g^{(n+1)}=h^{-1}g^{(n)}`$ we get $`g^{(n+1)}_x=1`$ for all $`x`$ of level at most $`n+1`$.

The elements $`g^{(n)}`$ converge to 1, and they lie in $`Mg`$, which is closed. So $`g\in M`$.

So $`M`$ contains $`G_\alpha`$. The normal subgroup $`M`$ is not trivial, so it is transitive on $`A`$ by Lemma 9. Hence $`M=G`$, a contradiction. $`\square`$

**Lemma 11.** $`G`$ has exactly one end.

*Proof.* Let $`\Gamma`$ be the graph with vertex set $`A`$ in which two vertices are adjacent if they are opposite to each other in a square of $`X`$. It is locally finite, because $`\Pi`$ is finite. If $`\alpha,\alpha'\in A`$ have a common neighbour $`\beta`$, then they are joined by a path in $`\mathrm{Lk}(\beta)`$, and this is a path in $`\Gamma`$. So $`\Gamma`$ is connected. $`G`$ acts transitively on its vertices, with compact open stabilisers. So $`G`$ has as many ends as $`\Gamma`$ ([Krön and Möller](https://doi.org/10.1007/s00209-007-0190-8)). $`\Gamma`$ is infinite, since $`G`$ is not compact by Lemmas 8 and 10. Let $`\Phi`$ be a finite set of vertices of $`\Gamma`$. We show that $`\Gamma\setminus\Phi`$ has exactly one infinite component. Let the level of $`x`$ be its distance from a fixed vertex $`o\in A`$, and let $`m`$ be a number such that all elements of $`\Phi`$ have level at most $`m`$.

For each vertex $`x`$ of level $`k`$ the graph $`\mathrm{Lk}(x)\setminus V(x,o)`$ is connected, by (C1) and Lemmas 3(e) and 4(f). (Here $`V(o,o)=\varnothing`$.) Its vertices have level $`k+1`$. If $`u,v`$ are two adjacent vertices of it, then the vertex $`y`$ opposite to $`x`$ in the square $`(x,u,y,v)`$ has level $`k+2`$. Otherwise its level is $`k`$ and $`V(u,o)=\{x,y\}`$, and by (C1) the fourth vertex $`v`$ of the square has level $`k-1`$, a contradiction.

*Any two vertices of level greater than $`m`$ are joined by a path in the 1-skeleton of $`X`$ all of whose vertices have level greater than $`m`$.* We take a path that joins them. Let $`k`$ be the smallest level of its vertices, and suppose that $`k\le m`$. Let $`x`$ be a vertex of the path of level $`k`$. Its two neighbours $`u,v`$ in the path have level $`k+1`$. We replace $`x`$ by a path from $`u`$ to $`v`$ that comes from a path in $`\mathrm{Lk}(x)\setminus V(x,o)`$. Its vertices have the levels $`k+1`$ and $`k+2`$. After finitely many steps the path has no vertex of level $`k`$, and we continue with $`k+1`$.

Now let $`\alpha,\alpha'\in A`$ have level greater than $`m+1`$. We take a path in $`X`$ from $`\alpha`$ to $`\alpha'`$ all of whose vertices have level greater than $`m+1`$. If $`\alpha_1,\beta,\alpha_2`$ are consecutive vertices of it with $`\alpha_1,\alpha_2\in A`$, then $`\alpha_1`$ and $`\alpha_2`$ are joined by a path in $`\mathrm{Lk}(\beta)`$. The vertices of $`\mathrm{Lk}(\beta)`$ have level greater than $`m`$. So $`\alpha`$ and $`\alpha'`$ are joined by a path in $`\Gamma\setminus\Phi`$. Hence there is a component $`\Gamma_\infty`$ of $`\Gamma\setminus\Phi`$ that contains all vertices of level greater than $`m+1`$.

Let $`\alpha_0\in A\setminus\Phi`$ be a vertex that is not in $`\Gamma_\infty`$. For each $`\alpha\in A`$ the graph $`\mathrm{Lk}(\alpha)\setminus V(\alpha,o)`$ contains an edge. So $`\alpha`$ has a neighbour in $`\Gamma`$ whose level is larger by 2. We get a path $`\alpha_0,\alpha_1,\alpha_2,\dots`$ in $`\Gamma`$ with increasing levels. Its first $`m+2`$ vertices must contain an element of $`\Phi`$. So the distance in $`\Gamma`$ from $`\alpha_0`$ to $`\Phi`$ is at most $`m+2`$. There are only finitely many such vertices $`\alpha_0`$. $`\square`$

## 7. Groups with infinite local actions on a tree

Let $`E`$ be a group that acts faithfully on a countably infinite set $`S`$ such that all point stabilisers $`E_c`$, $`c\in S`$, are finite. So $`E`$ is countable. Let $`\mathcal T_S`$ be the tree with a colouring of the edges by $`S`$ such that at each vertex every colour occurs exactly once. Let $`U(E,S)`$ be the group of all automorphisms $`h`$ of $`\mathcal T_S`$ that preserve each of the two classes of the bipartition and have the following property. For each vertex $`v`$ there is $`s(h,v)\in E`$ such that $`h`$ maps the edge of colour $`c`$ at $`v`$ to the edge of colour $`s(h,v)(c)`$ at $`h(v)`$, for all $`c\in S`$. With the topology of pointwise convergence on the vertices this is a t.d.l.c.s.c. group, and the stabilisers of edges are compact and open. This is proved like Lemma 8, because the groups $`E_c`$ are finite.

Elements of $`U(E,S)`$ can be constructed step by step: $`h(v)`$ and $`s(h,v)\in E`$ are arbitrary for one vertex $`v`$ (with $`h(v)`$ in the class of $`v`$), and if $`v`$ and $`w`$ are joined by an edge of colour $`c`$, then $`s(h,w)`$ can be any element of $`s(h,v)E_c`$. Let $`U^+(E,S)`$ be the group generated by the stabilisers $`U(E,S)_e`$ of all edges $`e`$. It is an open normal subgroup of $`U(E,S)`$.

**Lemma 12.** (a) If $`E'`$ is a subgroup of $`E`$ that contains $`E_c`$ for all $`c\in S`$, then $`U(E',S)_e=U(E,S)_e`$ for each edge $`e`$. So $`U^+(E',S)=U^+(E,S)`$.

(b) If $`E`$ is generated by the groups $`E_c`$, then $`U(E,S)_v\le U^+(E,S)`$ for each vertex $`v`$.

*Proof.* (a) Let $`h\in U(E,S)_e`$, let $`c`$ be the colour of $`e`$ and let $`v`$ be an end of $`e`$. Then $`h`$ fixes $`v`$, and $`s(h,v)\in E_c\le E'`$. If $`s(h,v')\in E'`$ and $`w'`$ is joined to $`v'`$ by an edge of colour $`c'`$, then $`s(h,w')\in s(h,v')E_{c'}\subseteq E'`$. So $`h\in U(E',S)`$.

(b) The image of $`U(E,S)_v\cap U^+(E,S)`$ under the homomorphism $`s(\cdot,v)`$ contains all $`E_c`$, so it is $`E`$. The kernel of $`s(\cdot,v)`$ on $`U(E,S)_v`$ fixes all edges at $`v`$ and lies in $`U^+(E,S)`$. $`\square`$

**Lemma 13.** Suppose that $`E`$ is generated by the groups $`E_c`$, that $`E`$ has no fixed point in $`S`$, and that $`E`$ has at least two orbits on $`S`$. Then $`U^+=U^+(E,S)`$ is topologically simple, not discrete and not compactly generated.

*Proof.* Let $`U=U(E,S)`$. It has the independence property (P): if $`h\in U`$ fixes a path pointwise, then for each vertex $`x`$ of the path the permutation that agrees with $`h`$ on the vertices whose projection to the path is $`x`$, and that fixes all other vertices, lies in $`U`$. Indeed its local action at $`x`$ is $`s(h,x)`$, because this element fixes the colours of the edges of the path at $`x`$.

Let $`\mathcal T_1`$ be a non-empty subtree that is invariant under $`U^+`$, and suppose that $`\mathcal T_1\ne\mathcal T_S`$. Then there is an edge $`\{v,w\}`$ with $`v\in\mathcal T_1`$ and $`w\notin\mathcal T_1`$. By Lemma 12(b) and because $`E`$ has no fixed point, there is $`g\in U^+`$ with $`g(w)=w`$ and $`g(v)\ne v`$. As $`\mathcal T_1`$ lies in the component of $`\mathcal T_S\setminus\{w\}`$ that contains $`v`$, the subtrees $`g(\mathcal T_1)`$ and $`\mathcal T_1`$ are disjoint, a contradiction. So $`U^+`$ preserves no proper non-empty subtree. The group $`U_v`$ fixes no neighbour of $`v`$, so $`U`$ fixes no end. By Tits' theorem $`U^+`$ is simple or trivial.

There is $`c\in S`$ with $`E_c\ne\{1\}`$. Let $`\Phi`$ be a finite set of vertices. Then there is an edge $`\{v,w\}`$ of colour $`c`$ such that $`\Phi`$ lies in the component of $`v`$ of the tree without this edge. There is $`h\in U`$ that fixes all vertices of this component and satisfies $`s(h,w)\in E_c\setminus\{1\}`$. So $`U^+`$ is not discrete.

The group $`U^+`$ acts without inversions and is generated by vertex stabilisers. So the quotient graph $`\mathcal T_S/U^+`$ is a tree. The stabiliser of $`v`$ in $`U^+`$ is $`U_v`$, which acts on the edges at $`v`$ as $`E`$ does on $`S`$. So each vertex of $`\mathcal T_S/U^+`$ has at least two neighbours, and $`\mathcal T_S/U^+`$ is infinite. Suppose that $`U^+`$ is generated by a compact set $`Z`$. The orbit $`Zv`$ is finite. Let $`\Lambda_0`$ be a finite subtree that contains $`v`$ and $`Zv`$. Then $`U^+\Lambda_0`$ is an invariant subtree. So it is $`\mathcal T_S`$, and $`\mathcal T_S/U^+`$ is finite, a contradiction. $`\square`$

From now on let $`E=\Lambda_1*\Lambda_2`$, where $`\Lambda_1`$ and $`\Lambda_2`$ are isomorphic finite groups of even order, and let $`S`$ be the disjoint union of $`E/\Lambda_1`$ and $`E/\Lambda_2`$ with the action by left multiplication. The kernel of this action is contained in $`\Lambda_1\cap\Lambda_2=\{1\}`$. The stabilisers are the conjugates of $`\Lambda_1`$ and $`\Lambda_2`$. They generate $`E`$, and they are finite and non-trivial. $`E`$ has two orbits on $`S`$ and no fixed point. So Lemmas 12 and 13 can be applied. Let $`U=U(E,S)`$ and $`U^+=U^+(E,S)`$.

**Lemma 14.** The group $`U^+`$ has a compactly generated, non-compact open subgroup $`H`$ with closed normal subgroups $`M_0\le H^+`$ such that $`M_0`$ is compact, $`H^+`$ is open in $`H`$ and $`H^+/M_0\cong U^+`$.

*Proof.* Let $`b\in\Lambda_2`$ be an element of order 2. Let

```math
\hat E=\langle\Lambda_1,b\rangle\cong\Lambda_1*\langle b\rangle,\qquad E^\circ=\langle\Lambda_1,b\Lambda_1b\rangle\cong\Lambda_1*b\Lambda_1b.
```

So $`E^\circ`$ is a normal subgroup of index 2 in $`\hat E`$, and $`\hat E=E^\circ\cup E^\circ b`$. Let $`c_1\in S`$ be the coset $`\Lambda_1`$ and let $`S^\circ=\hat Ec_1`$. For $`c=xc_1\in S^\circ`$ with $`x\in\hat E`$ we have $`E_c=x\Lambda_1x^{-1}\le E^\circ`$. The group $`E^\circ`$ has two orbits on $`S^\circ`$, those of $`c_1`$ and of $`bc_1`$, because $`\Lambda_1\le E^\circ`$ and $`b\notin E^\circ`$. The stabilisers of $`c_1`$ and $`bc_1`$ are $`\Lambda_1`$ and $`b\Lambda_1b`$. As $`\Lambda_1\cong\Lambda_2`$, there is an isomorphism $`E^\circ\to E`$ that maps $`\Lambda_1`$ to $`\Lambda_1`$ and $`b\Lambda_1b`$ to $`\Lambda_2`$, and a compatible bijection $`S^\circ\to S`$. So

```math
U^+(E^\circ,S^\circ)\cong U^+(E,S)=U^+ . \tag{7.1}
```

In particular $`E^\circ`$ and $`\hat E`$ act faithfully on $`S^\circ`$. For $`\hat E`$ note that the kernel lies in $`E_{c_1}=\Lambda_1\le E^\circ`$.

Let $`\mathcal T^\circ`$ be a connected component of the graph formed by all vertices of $`\mathcal T_S`$ and all edges with colours in $`S^\circ`$. This is a copy of $`\mathcal T_{S^\circ}`$. Let $`H`$ be the group of all $`h\in U^+`$ with $`h(\mathcal T^\circ)=\mathcal T^\circ`$ and $`s(h,v)\in\hat E`$ for all $`v\in\mathcal T^\circ`$. If $`v\in\mathcal T^\circ`$, $`h\in U^+`$, $`h(v)\in\mathcal T^\circ`$ and $`s(h,v)\in\hat E`$, then $`h\in H`$: the element $`h`$ maps edges of $`\mathcal T^\circ`$ at $`v`$ to edges of $`\mathcal T^\circ`$, because $`\hat E`$ preserves $`S^\circ`$, and if $`w`$ is joined to $`v`$ by an edge of colour $`c\in S^\circ`$, then $`s(h,w)\in s(h,v)E_c\subseteq\hat E`$. So the claim follows by induction, applied to $`h`$ and to $`h^{-1}`$. In particular $`H`$ contains the group of all $`h\in U_v`$ with $`s(h,v)=1`$. This group is open: as $`\Lambda_1\cap\Lambda_2=\{1\}`$, it is the pointwise stabiliser of $`v`$ and of the two neighbours of $`v`$ that belong to the colours $`\Lambda_1`$ and $`\Lambda_2`$ in $`S`$. So $`H`$ is open.

Let $`\{v,w\}`$ be an edge of $`\mathcal T^\circ`$. By Lemma 12(b), $`U_v\le U^+`$. So $`H_v`$ is the group of all $`h\in U_v`$ with $`s(h,v)\in\hat E`$. It is an extension of a compact group by the finitely generated group $`\hat E`$, so it is compactly generated. As $`\hat E`$ is transitive on $`S^\circ`$, $`H_v`$ and $`H_w`$ act transitively on the edges of $`\mathcal T^\circ`$ at $`v`$ and at $`w`$. So $`\langle H_v,H_w\rangle`$ is transitive on the edges of $`\mathcal T^\circ`$. An element of $`H`$ that preserves the edge $`\{v,w\}`$ fixes $`v`$. So $`H=\langle H_v,H_w\rangle`$ is compactly generated. It is not compact, because it has infinite orbits on the vertices.

The restriction to $`\mathcal T^\circ`$ is a continuous homomorphism $`\rho:H\to U(\hat E,S^\circ)`$. Its kernel $`M_0`$ is contained in the stabiliser of an edge, so it is compact. Let $`e`$ be an edge of $`\mathcal T^\circ`$ and let $`h\in U(\hat E,S^\circ)_e`$. There is an element $`g\in U`$ that extends $`h`$: for $`v\in\mathcal T^\circ`$ let $`s(g,v)\in\hat E`$ be the element $`s(h,v)`$, and at a vertex outside $`\mathcal T^\circ`$ let the local action of $`g`$ be the one at the nearest vertex of $`\mathcal T^\circ`$. We have $`g\in U_e\le U^+`$, and so $`g\in H`$. Hence $`\rho(H)`$ contains $`U^+(\hat E,S^\circ)`$. By Lemma 12(a) this is $`U^+(E^\circ,S^\circ)`$, an open normal subgroup of $`U(\hat E,S^\circ)`$. Let $`H^+`$ be its preimage under $`\rho`$. This is an open normal subgroup of $`H`$ that contains $`M_0`$. The homomorphism $`H^+\to U^+(E^\circ,S^\circ)`$ is surjective, and it is open because $`H^+`$ is σ-compact. So $`H^+/M_0\cong U^+`$ by (7.1). $`\square`$

**Lemma 15.** $`U^+`$ is not elementary.

*Proof.* Let $`H`$, $`H^+`$ and $`M_0`$ be as in Lemma 14, and suppose that $`U^+`$ is elementary. Then $`H`$ is elementary and $`\xi(H)\le\xi(U^+)`$ by (R2). Let $`R'=\mathrm{Res}(H)`$. As $`H^+`$ is open and normal, $`R'\le H^+`$. The image of $`R'`$ in $`H^+/M_0\cong U^+`$ is closed and normal, because $`M_0`$ is compact. So it is $`\{1\}`$ or $`U^+`$. If it is $`U^+`$, then $`\xi(U^+)\le\xi(R')\lt\xi(H)\le\xi(U^+)`$ by (R2) and (R1), a contradiction. So $`R'\le M_0`$, and $`R'`$ is compact. By (D), $`H/R'`$ has a compact open normal subgroup. Its preimage $`W`$ is a compact open normal subgroup of $`H`$. The image of $`W\cap H^+`$ in $`U^+`$ is compact, open and normal. It is not trivial, because $`U^+`$ is not discrete. So it is $`U^+`$, and $`U^+`$ is compact. This contradicts Lemma 13. $`\square`$

**Proposition 16.** $`U`$ is not $`\mathcal S`$-well-founded.

*Proof.* Suppose that $`U`$ is $`\mathcal S`$-well-founded. By (W2), $`U^+`$ and the group $`H`$ of Lemma 14 are $`\mathcal S`$-well-founded and

```math
\xi^{\mathcal S}(H)\le\xi^{\mathcal S}(U^+). \tag{7.2}
```

Let $`R=\mathrm{Res}_\omega(H)`$. The group $`H/H^+`$ is discrete and countable, so it is elementary of finite rank, and $`R\le H^+`$. The image of $`R`$ in $`H^+/M_0\cong U^+`$ is closed and normal. Suppose that it is trivial. Then $`R\le M_0`$, and $`U^+`$ is isomorphic to a quotient of the closed subgroup $`H^+/R`$ of the elementary group $`H/R`$. This contradicts Lemma 15. So the image is $`U^+`$, and

```math
R/(R\cap M_0)\cong U^+ . \tag{7.3}
```

We claim that $`R`$ has no closed normal subgroup $`N_0`$ with $`R/N_0\in\mathcal S\setminus\mathcal E`$. Suppose that $`N_0`$ is such a subgroup. The image of $`R\cap M_0`$ in the topologically simple group $`R/N_0`$ is compact and normal. It is trivial, because $`R/N_0`$ is not elementary and hence not compact. So $`R\cap M_0\le N_0\lt R`$. Since $`U^+`$ is topologically simple, (7.3) gives $`N_0=R\cap M_0`$ and $`R/N_0\cong U^+`$. But $`U^+`$ is not compactly generated, a contradiction.

So the subgroup $`H_0`$ in (W1) is $`R`$, and $`\xi^{\mathcal S}(R)\lt\xi^{\mathcal S}(H)`$. By (7.3) and (W3), $`\xi^{\mathcal S}(U^+)\le\xi^{\mathcal S}(R)`$. Together we get $`\xi^{\mathcal S}(U^+)\lt\xi^{\mathcal S}(H)`$, which contradicts (7.2). $`\square`$

## 8. An open subgroup of G that maps onto U

Let $`q=3`$ and $`F=F(3)`$, with the subgroups $`P`$, $`V`$, $`D`$, $`\Lambda=V\times D`$ and the element $`t`$ of Section 3. So $`P\cong\mathrm{Sym}(3)\times C_2`$, and $`\Lambda`$ is cyclic of order 6. Let $`\Lambda_1=\Lambda`$, $`\Lambda_2=t\Lambda t^{-1}`$ and $`E=\langle\Lambda_1,\Lambda_2\rangle\le F`$. By (F3), $`E=\Lambda_1*\Lambda_2`$. Let $`y_1`$ and $`y_2`$ be the vertices $`P`$ and $`tP`$ of $`L(3)`$, and let $`S=Ey_1\cup Ey_2`$. We fix two different parallel lines $`\ell_1,\ell_2`$ of $`\Pi`$ and their direction vector $`u`$.

**Lemma 17.** (a) $`E_{y_1}=\Lambda_1`$ and $`E_{y_2}=\Lambda_2`$, and $`Ey_1\ne Ey_2`$. So $`E`$ acts on $`S`$ as on the set with the same name in Section 7.

(b) No two vertices in $`S`$ are adjacent in $`L(3)`$.

(c) For each $`c\in S`$ there is a cyclic order on the three neighbours of $`c`$ in $`L(3)`$, such that $`E`$ preserves this family of cyclic orders. If $`f\in F`$ maps $`c\in S`$ to an element of the $`E`$-orbit of $`c`$ and maps the cyclic order at $`c`$ to the one at $`f(c)`$, then $`f\in E`$.

*Proof.* (a) The finite subgroup $`E\cap P`$ of $`E`$ contains $`\Lambda_1`$, which is a maximal finite subgroup of the free product. So $`E_{y_1}=E\cap P=\Lambda_1`$, and similarly $`E_{y_2}=E\cap tPt^{-1}=\Lambda_2`$. The groups $`\Lambda_1`$ and $`\Lambda_2`$ are not conjugate in $`E`$, so the orbits are different.

(b) Different elements $`c,c'`$ of $`S`$ have different stabilisers in $`E`$, because $`\Lambda_1`$ and $`\Lambda_2`$ are their own normalisers in $`E`$ and are not conjugate. The stabilisers are conjugates of free factors, so $`E_c\cap E_{c'}=\{1\}`$. They contain $`D_c`$ and $`D_{c'}`$, because $`D\le\Lambda`$. If $`c`$ and $`c'`$ are adjacent, then a non-trivial element of $`D_{c'}`$ commutes with $`D_c`$ by Lemma 3(b). But the centraliser in $`E`$ of a non-trivial element of $`E_c`$ is contained in $`E_c`$, a contradiction.

(c) The group $`E_c`$ is a conjugate of $`\Lambda=V\times D`$ and acts on the neighbours of $`c`$ as a cyclic group of order 3. So it preserves their cyclic orders. We choose a cyclic order at $`y_1`$ and one at $`y_2`$ and transport them with $`E`$. For the second claim let $`x\in E`$ with $`x(c)=f(c)`$. Then $`x^{-1}f\in F_c`$ preserves the cyclic order at $`c`$. The elements of $`F_c`$ with this property form a subgroup of index 2, which contains $`E_c`$, and $`|F_c:E_c|=2`$. So $`x^{-1}f\in E_c`$. $`\square`$

The three points of $`\ell_j`$ have the cyclic order $`(x,x+u,x+2u)`$. By Lemma 4(g), the elements of $`N`$ that map $`\ell_1`$ to itself and preserve its cyclic order form the group $`J`$. They also map $`\ell_2`$ to itself and preserve its cyclic order. The same is true if $`\ell_1`$ and $`\ell_2`$ are exchanged.

**A subtree of X.** We replace charts $`c_x`$ by $`\nu c_x`$ with $`\nu\in R_x`$. This does not change the admissible isomorphisms or $`G`$, and (O) stays true. For an edge $`\{\alpha,\beta\}`$ with $`\alpha\in A`$, $`\beta\in B_3`$ the neighbours of $`c_\alpha(\beta)`$ in $`\Pi`$ and the neighbours of $`c_\beta(\alpha)`$ in $`L(3)`$ correspond to the three squares that contain the edge. If $`c_\alpha(\beta)\in\{\ell_1,\ell_2\}`$ and $`c_\beta(\alpha)\in S`$, we call the charts *compatible* at this edge if this correspondence preserves the cyclic orders.

We choose a vertex $`\beta_0\in B_3`$ and construct a subtree $`Z`$ of $`X`$ with vertices in $`A\cup B_3`$, a number $`j(\beta)\in\{1,2\}`$ for $`\beta\in Z\cap B_3`$ and charts at the vertices of $`Z`$, starting from $`\beta_0`$ with $`j(\beta_0)=1`$.

- If $`\beta\in Z\cap B_3`$, then the neighbours of $`\beta`$ in $`Z`$ are the vertices $`\alpha`$ with $`c_\beta(\alpha)\in S`$.
- Let $`\alpha`$ be such a neighbour, reached from $`\beta`$, let $`c=c_\beta(\alpha)`$ and $`j=j(\beta)`$. We choose the chart at $`\alpha`$ such that $`c_\alpha(\beta)=\ell_j`$ and such that the charts are compatible at $`\{\alpha,\beta\}`$. This is possible, because $`N`$ is transitive on the lines and $`N_{\ell_j}`$ induces $`\mathrm{Sym}(3)`$ on the points of $`\ell_j`$. Let $`j'`$ be the other element of $`\{1,2\}`$. Then $`\alpha`$ has exactly two neighbours in $`Z`$, $`\beta`$ and the vertex $`\beta'`$ with $`c_\alpha(\beta')=\ell_{j'}`$. We let $`j(\beta')=j'`$ and choose the chart at $`\beta'`$ such that $`c_{\beta'}(\alpha)=c`$ and such that the charts are compatible at $`\{\alpha,\beta'\}`$.

Two different neighbours in $`Z`$ of a vertex $`x\in Z`$ are not adjacent in $`\mathrm{Lk}(x)`$, by Lemma 17(b) and because $`\ell_1`$ and $`\ell_2`$ are not adjacent in $`\Pi`$. So by (C2) each path without backtracking in this construction is a geodesic of $`X`$, and for $`x\in Z\setminus\{\beta_0\}`$ the set $`V(x,\beta_0)`$ has only one element, the previous vertex of the path. In particular $`Z`$ is a subtree of $`X`$. For $`\alpha\in Z\cap A`$ let $`c(\alpha)\in S`$ be the common value of $`c_\beta(\alpha)`$ and $`c_{\beta'}(\alpha)`$ for its two neighbours $`\beta,\beta'`$ in $`Z`$.

Let $`\mathcal T`$ be the tree with the vertex set $`Z\cap B_3`$, in which two vertices are joined by an edge if they have a common neighbour in $`Z`$. Its edges correspond to the elements of $`Z\cap A`$, and we colour them by $`c(\alpha)\in S`$. Then $`\mathcal T`$ is the tree $`\mathcal T_S`$, and $`j`$ gives the bipartition.

For $`g\in G`$ and vertices $`x`$ let $`\sigma(g,x)=c_{g(x)}g_xc_x^{-1}\in R_x`$. Let $`K`$ be the group of all $`g\in G`$ such that $`g(Z)=Z`$, $`j(g(\beta))=j(\beta)`$ and $`\sigma(g,\beta)\in E`$ for all $`\beta\in Z\cap B_3`$.

**Lemma 18.** $`K`$ is an open subgroup of $`G`$, and $`U(E,S)`$ is isomorphic to a quotient of $`K`$ by a closed normal subgroup.

*Proof.* *$`K`$ is open.* Let $`g\in G`$ with $`g(\beta_0)=\beta_0`$ and $`\sigma(g,\beta_0)=1`$. The set of these elements is open, because it contains the pointwise stabiliser of $`\beta_0`$ and of finitely many of its neighbours: the stabiliser of a vertex of $`L(3)`$ in $`F`$ is finite and acts faithfully. We show that $`g\in K`$. For this we show by induction along $`Z`$ that $`g(\beta)\in Z`$, $`j(g(\beta))=j(\beta)`$ and $`\sigma(g,\beta)\in E`$ for all $`\beta\in Z\cap B_3`$. This is true for $`\beta_0`$. Suppose that it is true for $`\beta`$, and let $`\alpha`$ be a neighbour of $`\beta`$ in $`Z`$, $`c=c(\alpha)`$, $`x=\sigma(g,\beta)\in E`$ and $`j=j(\beta)`$. Then $`c_{g(\beta)}(g(\alpha))=x(c)\in S`$, so $`g(\alpha)\in Z`$. We have $`c_\alpha(\beta)=\ell_j=c_{g(\alpha)}(g(\beta))`$, so $`\sigma(g,\alpha)`$ maps $`\ell_j`$ to itself. As $`x`$ preserves the cyclic orders at the elements of $`S`$, and the charts are compatible at the edges of $`Z`$, $`\sigma(g,\alpha)`$ preserves the cyclic order of $`\ell_j`$. So $`\sigma(g,\alpha)\in J`$, and it maps $`\ell_{j'}`$ to itself and preserves its cyclic order, where $`j'\ne j`$. Let $`\beta'`$ be the other neighbour of $`\alpha`$ in $`Z`$. Then $`c_{g(\alpha)}(g(\beta'))=\ell_{j'}`$, so $`g(\beta')\in Z`$ and $`j(g(\beta'))=j'=j(\beta')`$. The element $`\sigma(g,\beta')\in F`$ maps $`c=c_{\beta'}(\alpha)`$ to $`c_{g(\beta')}(g(\alpha))=c(g(\alpha))=x(c)`$, and it maps the cyclic order at $`c`$ to the one at $`x(c)`$. By Lemma 17(c), $`\sigma(g,\beta')\in E`$. This completes the induction. The same is true for $`g^{-1}`$. So $`g(Z)=Z`$ and $`g\in K`$.

*The map to $`U(E,S)`$.* The group $`K`$ acts on $`\mathcal T`$, and this gives a continuous homomorphism $`K\to U(E,S)`$ with local actions $`\sigma(g,\beta)`$. We show that it is surjective. Let $`h\in U(E,S)`$. Then $`h`$ gives a type-preserving automorphism of $`Z`$ that we also denote by $`h`$. We construct $`g\in G`$ with Lemma 6, where $`o=\beta_0`$ and $`o'=h(\beta_0)`$, such that $`g`$ agrees with $`h`$ on $`Z`$ and $`\sigma(g,\beta)=s(h,\beta)`$ for all $`\beta\in Z\cap B_3`$. This prescribes $`\mu=g_{\beta_0}`$. For $`\alpha\in Z\cap A`$ with the neighbours $`\beta,\beta'`$ in $`Z`$ the elements $`s(h,\beta)`$ and $`s(h,\beta')`$ map $`c(\alpha)`$ to $`c(h(\alpha))`$ and preserve the cyclic orders. So they give, by compatibility of the charts, permutations of the points of $`\ell_{j(\beta)}`$ and of $`\ell_{j(\beta')}`$ that preserve the cyclic orders. These are translations. By Lemma 4(g) there is a unique $`\sigma(g,\alpha)\in J`$ that induces both. We use these values for the vertices of $`Z`$. They are allowed in Lemma 6: for $`x\in Z\setminus\{\beta_0\}`$ the set $`V(x,\beta_0)`$ contains only the previous vertex $`w`$ of $`Z`$, and the value at $`x`$ agrees on $`\mathrm{st}(w)`$ with the prescription given by the value at $`w`$. For all other vertices we choose any values that are allowed. The resulting element $`g\in G`$ agrees with $`h`$ on $`Z`$. So $`g\in K`$, and $`g`$ is a preimage of $`h`$.

The group $`K`$ is an open subgroup of the σ-compact group $`G`$, so it is σ-compact, and the homomorphism $`K\to U(E,S)`$ is open. $`\square`$

## 9. Proof of Theorem 1

By Lemmas 8 to 11, $`G`$ is a primitive closed subdegree-finite group of permutations of the countable set $`A`$, it belongs to $`\mathcal S`$, and it has exactly one end. Suppose that $`G`$ is $`\mathcal S`$-well-founded. By (W2), the open subgroup $`K`$ is $`\mathcal S`$-well-founded, and by (W3) and Lemma 18 so is $`U(E,S)`$. This contradicts Proposition 16. $`\blacksquare`$

## 10. Remarks

1. In view of [Smith's structure theorem](https://arxiv.org/abs/1910.13624), Reid regards the groups that are one-ended and in $`\mathcal S`$ as the base case of the question. So Theorem 1 excludes a positive answer in this case too.
2. The complex $`X`$ is not locally finite. The stabilisers of the vertices in $`A`$ are compact, but the stabilisers of the vertices in $`B_q`$ are extensions of compact groups by the infinite groups $`F(q)`$. The infinite group $`F(3)`$ is needed in Section 8, because it contains $`E`$.
