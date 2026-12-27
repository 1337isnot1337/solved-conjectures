# Minimal actions with prescribed sequence entropy

## 1. Statement

Actions of a countable group $`\Gamma`$ on a compact metrizable space $`X`$ by homeomorphisms are written $`(g,x)\mapsto gx`$. We write $`h^*(X)`$ for the topological sequence entropy, the supremum of the topological entropies along all sequences in $`\Gamma`$. A set $`J\subset\Gamma`$ is an **independence set** for a tuple $`(A_1,\dots,A_k)`$ of subsets of $`X`$ if for every finite $`J'\subset J`$ and every $`\omega:J'\to\{1,\dots,k\}`$ there is $`p\in X`$ with $`sp\in A_{\omega(s)}`$ for all $`s\in J'`$. A tuple $`(p_1,\dots,p_k)`$ of points is an **IN-tuple** (an **IT-tuple**) if for all neighbourhoods $`A_i`$ of $`p_i`$ the tuple $`(A_1,\dots,A_k)`$ has independence sets of every finite size (has an infinite independence set). By a theorem of Huang and Ye, see Theorem 4.14 of the survey cited below,

```math
h^*(X)=\log\sup\{k:\text{there is an IN-tuple of }k\text{ different points}\}. \tag{1}
```

An action is **tame** if it has no IT-pair of different points.

**Theorem 1.** Let $`\Gamma`$ be a countable group with infinitely many subgroups of finite index, and let $`k\ge2`$. There are minimal uniquely ergodic actions of $`\Gamma`$ on compact metrizable spaces $`X`$ and $`X'`$ with

```math
h^*(X)=h^*(X')=\log k
```

such that $`X`$ is a tame subshift contained in $`\{0,\dots,k-1\}^\Gamma`$, and $`X'`$ has an IT-tuple of $`k`$ different points. If $`\Gamma`$ is infinite and residually finite, both actions can be chosen to be free.

**Theorem 2.** Let $`\Gamma`$ be a finitely generated group that has a minimal action on a compact metrizable space with an invariant Borel probability measure and with $`0<h^*(X)<\infty`$. Then $`\Gamma`$ has infinitely many subgroups of finite index.

**Theorem 3.** Let $`\Gamma`$ be a finitely generated group that has a free minimal action on a compact metrizable space with an invariant Borel probability measure and with $`h^*(X)<\infty`$. Then $`\Gamma`$ has a finite normal subgroup $`N`$ such that $`\Gamma/N`$ is residually finite.

**Corollary 4.** Let $`\Gamma`$ be a finitely generated amenable group and $`k\ge2`$. Then $`\Gamma`$ has a minimal action with $`h^*(X)=\log k`$ if and only if $`\Gamma`$ has infinitely many subgroups of finite index.

*Proof.* Every action of an amenable group on a compact space has an invariant probability measure. So this follows from Theorems 1 and 2. $`\square`$

**The source questions.** García-Ramos and Li ([arXiv 2401.10012](https://arxiv.org/abs/2401.10012), Question 4.19) ask whether every infinite finitely generated residually finite group has for every $`k`$ a minimal action with $`h^*(X)=\log k`$. By Theorem 1 the answer is yes. (For $`k=1`$ take a single point.)

Gómez, León-Torres and Muñoz-López ([arXiv 2504.00960](https://arxiv.org/abs/2504.00960), Theorem 1.2) construct for every $`m\ge2`$ free minimal subshifts of zero entropy with $`\log m\le h^*(X)<\infty`$ for groups that contain some $`\mathbb Z^r`$ with finite index. In Question 5.2 they ask whether this holds for polycyclic groups, solvable groups or finitely generated groups of subexponential growth.

**Corollary 5.** For infinite polycyclic groups the answer to Question 5.2 is yes, with $`h^*(X)=\log m`$. There are finitely generated solvable groups, and finitely generated groups of subexponential growth, for which it is no.

*Proof.* Polycyclic groups are residually finite (Hirsch), and Theorem 1 applies. For the entropy see Remark 1 in Section 6. By a theorem of P. Hall (*Finiteness conditions for soluble groups*, Proc. London Math. Soc. 4, 1954, Theorem 6) there is a finitely generated solvable group whose centre is isomorphic to $`\mathbb Q`$. By a theorem of Bartholdi and Erschler (*Imbeddings into groups of intermediate growth*, Groups Geom. Dyn. 8, 2014) there is a finitely generated group of subexponential growth that contains $`\mathbb Q`$. Let $`\Gamma`$ be a finitely generated group of one of these two kinds. It is amenable. Suppose it has a free minimal action with $`h^*(X)<\infty`$. By Theorem 3 there is a finite normal subgroup $`N`$ such that $`\Gamma/N`$ is residually finite. As $`\mathbb Q`$ is torsion-free, $`\mathbb Q\cap N`$ is trivial, and $`\mathbb Q`$ embeds in $`\Gamma/N`$. But $`\mathbb Q`$ is not residually finite, because a divisible group has no finite quotient except the trivial group. This is a contradiction. $`\square`$

**Earlier work.** Fuhrmann and Kwietniak ([arXiv 1902.10780](https://arxiv.org/abs/1902.10780)) constructed tame non-null and non-tame almost automorphic extensions of equicontinuous actions by semicocycles, and they include $`\{0,1\}`$-valued examples over odometers of residually finite groups. The constructions in Section 3 are of the same kind, with $`k`$ values and exact control of the sequence entropy.

## 2. Extensions of an odometer

Let $`\Gamma`$ be a countable group with infinitely many subgroups of finite index. Every subgroup of finite index contains a normal subgroup of finite index. If there were a smallest normal subgroup of finite index, all subgroups of finite index would contain it, and there would be only finitely many. As the intersection of two normal subgroups of finite index has finite index, there is a sequence $`\Gamma_1\supsetneq\Gamma_2\supsetneq\cdots`$ of normal subgroups of finite index. If $`\Gamma`$ is infinite and residually finite, we choose it with $`\bigcap_n\Gamma_n=\{e\}`$.

Let $`K`$ be the closure of the image of $`\Gamma`$ in the compact group $`\prod_n\Gamma/\Gamma_n`$ and let $`\iota:\Gamma\to K`$ be the natural homomorphism, with kernel $`N=\bigcap_n\Gamma_n`$. The group $`K`$ is compact, metrizable, totally disconnected and infinite. So it has no isolated points and is uncountable. The closures $`V_n`$ of $`\iota(\Gamma_n)`$ are open and closed normal subgroups of $`K`$ and form a base of neighbourhoods of $`1`$. The group $`\Gamma`$ acts on $`K`$ by $`gy=\iota(g)y`$. This action is minimal, it preserves a metric $`d`$ on $`K`$, and the Haar measure is its only invariant probability measure. The sets $`\iota(\Gamma)y`$ are the orbits.

**Data.** Let $`D\subset K`$ be a compact set and $`f:K\setminus D\to\{0,\dots,k-1\}`$ a continuous (that is, locally constant) function with the following properties.

> (D1) $`1\in D`$, and every orbit $`\iota(\Gamma)y`$ meets $`D`$ in at most one point.
>
> (D2) For every neighbourhood $`V`$ of $`1`$ and every $`i\in\{0,\dots,k-1\}`$ there is $`y\in V\setminus D`$ with $`f(y)=i`$.

The set $`D`$ has empty interior. Otherwise there would be $`y`$ and $`g\in\Gamma\setminus N`$ with $`\iota(g)`$ close to $`1`$ such that $`y`$ and $`\iota(g)y`$ are both in $`D`$. So $`K_0=K\setminus\iota(\Gamma)D`$ is the complement of a countable union of compact sets with empty interior, and it is dense in $`K`$. It is invariant.

The group $`\Gamma`$ acts on $`\Sigma=\{0,\dots,k-1\}^\Gamma`$ by $`(hx)(g)=x(h^{-1}g)`$. For $`y\in K_0`$ let $`x_y\in\Sigma`$, $`x_y(g)=f(\iota(g)^{-1}y)`$. Then $`x_{hy}=hx_y`$ for $`h\in\Gamma`$. Let

```math
X=\overline{\{(y,x_y):y\in K_0\}}\subset K\times\Sigma .
```

This is a compact $`\Gamma`$-invariant set.

**Lemma 6.**

1. If $`(y,x)\in X`$ and $`\iota(g)^{-1}y\notin D`$, then $`x(g)=f(\iota(g)^{-1}y)`$. Also $`x(gn)=x(g)`$ for all $`g\in\Gamma`$ and $`n\in N`$.
2. For every $`y\in K`$ there are at least one and at most $`k`$ points $`(y,x)\in X`$. For $`y\in K_0`$ there is exactly one.
3. For every $`i\in\{0,\dots,k-1\}`$ there is a point $`(1,z^i)\in X`$ with $`z^i(g)=i`$ for $`g\in N`$ and $`z^i(g)=f(\iota(g)^{-1})`$ for $`g\in\Gamma\setminus N`$.
4. The action on $`X`$ is minimal and uniquely ergodic. If $`N`$ is trivial, it is free.
5. $`h^*(X)\le\log k`$, with equality if $`\big((1,z^0),\dots,(1,z^{k-1})\big)`$ is an IN-tuple.

*Proof.* 1. Both statements are clear for the points $`(y,x_y)`$ with $`y\in K_0`$. The first one passes to limits because $`f`$ is continuous on the open set $`K\setminus D`$, and the second one passes to limits.

2. The projection $`X\to K`$ is onto because $`K_0`$ is dense. Let $`\iota(g)^{-1}y`$ and $`\iota(g')^{-1}y`$ be in $`D`$. They are in the same orbit, so by (D1) they are equal and $`g^{-1}g'\in N`$. So the set of all $`g`$ with $`\iota(g)^{-1}y\in D`$ is empty or a coset of $`N`$. By part 1, $`x`$ is determined by $`y`$ outside this coset and is constant on it. If $`y\in K_0`$, the set is empty.

3. By (D2) and since $`K_0`$ is dense, there are $`y_r\in K_0`$ with $`y_r\to1`$ and $`f(y_r)=i`$. A limit $`(1,x)`$ of a subsequence of $`(y_r,x_{y_r})`$ has $`x(e)=i`$. By (D1) we have $`\iota(g)^{-1}\notin D`$ for $`g\notin N`$. So part 1 gives the values of $`x`$.

4. Let $`M\subset X`$ be nonempty, closed and invariant. Its projection to $`K`$ is all of $`K`$, since the action on $`K`$ is minimal. By part 2 it contains $`(y,x_y)`$ for all $`y\in K_0`$, and so $`M=X`$. By (D1) the sets $`\iota(g)D`$ for different $`\iota(g)`$ are pairwise disjoint. There are infinitely many of them and they have the same Haar measure, so this measure is $`0`$, and $`K_0`$ has full Haar measure. An invariant probability measure on $`X`$ projects to the Haar measure and is therefore concentrated on $`\{(y,x_y):y\in K_0\}`$, where the projection is injective. So it is unique. If $`N`$ is trivial, then $`\Gamma`$ acts freely on $`K`$ and hence on $`X`$.

5. By (1) and part 2 it suffices to show that all points of an IN-tuple have the same projection to $`K`$. Suppose the projections $`y,y'`$ of two of its points are different. Let $`r=d(y,y')/4`$ and let $`A,A'\subset X`$ be the sets of points whose projections have distance less than $`r`$ from $`y`$ and $`y'`$, respectively. There is an independence set $`\{s,t\}`$ of two elements for $`(A,A')`$. So there are $`p,p'\in X`$ with $`sp,tp,sp'\in A`$ and $`tp'\in A'`$. Let $`q,q'`$ be the projections of $`p,p'`$. Then $`d(q,q')=d(sq,sq')<2r`$ and $`d(q,q')=d(tq,tq')>d(y,y')-2r=2r`$, a contradiction. $`\square`$

## 3. Proof of Theorem 1

**The space $`X`$.** Let $`D=\{1\}`$. Then (D1) holds, and $`K_0=K\setminus\iota(\Gamma)`$. We choose integers $`1\le m_1<m_2<\cdots`$ and for every $`n\ge1`$ a set $`S_n\subset\Gamma_{m_n}`$ with $`n`$ elements on which $`\iota`$ is injective, as follows. Suppose $`m_n`$ is chosen. As $`\iota(\Gamma_{m_n})`$ is infinite, $`S_n`$ exists. The set $`V_{m_n}`$ is uncountable, and orbits are countable. So we can choose for all $`\omega\in\{0,\dots,k-1\}^{S_n}`$ points $`y_{n,\omega}\in V_{m_n}\setminus\iota(\Gamma)`$ in pairwise different orbits. The points

```math
\iota(s)^{-1}y_{n,\omega}\in V_{m_n}\setminus\{1\},\qquad s\in S_n,\ \omega\in\{0,\dots,k-1\}^{S_n},
```

are pairwise different. Let $`m_{n+1}>m_n`$ be such that none of them is in $`V_{m_{n+1}}`$.

Now $`K\setminus\{1\}`$ is the disjoint union of the open and closed sets $`K\setminus V_{m_1}`$ and $`V_{m_n}\setminus V_{m_{n+1}}`$, $`n\ge1`$. Let $`f=0`$ on the first set, and on $`V_{m_n}\setminus V_{m_{n+1}}`$ let $`f`$ be a locally constant function with values in $`\{0,\dots,k-1\}`$ and

```math
f(\iota(s)^{-1}y_{n,\omega})=\omega(s)\qquad\text{for all }s\in S_n\text{ and }\omega .
```

(D2) holds, since every value $`i`$ is taken on every set $`V_{m_n}\setminus V_{m_{n+1}}`$.

*Sequence entropy.* We show $`h^*(X)=\log k`$. We verify the condition in part 5 of Lemma 6. Let $`F\subset\Gamma`$ be finite, $`l\ge1`$, and let $`A_i`$ be the set of all $`(y,x)\in X`$ with $`y\in V_l`$ and $`x=z^i`$ on $`F`$. Such sets $`A_i`$ form a base of neighbourhoods of $`(1,z^i)`$. Let $`n`$ be so large that $`m_n\ge l`$ and that for every $`g\in F\setminus N`$ the function $`f`$ is defined and constant on $`\iota(g)^{-1}V_{m_n}`$. We show that $`\{s^{-1}:s\in S_n\}`$ is an independence set for $`(A_0,\dots,A_{k-1})`$. Let $`\omega\in\{0,\dots,k-1\}^{S_n}`$, $`y=y_{n,\omega}`$ and $`p=(y,x_y)\in X`$. Let $`s\in S_n`$. Then $`s^{-1}p=(\iota(s)^{-1}y,\,x')`$ with $`x'(g)=x_y(sg)=f(\iota(g)^{-1}\iota(s)^{-1}y)`$. We have $`\iota(s)^{-1}y\in V_{m_n}\subset V_l`$. For $`g\in F\cap N`$ we get $`x'(g)=f(\iota(s)^{-1}y)=\omega(s)=z^{\omega(s)}(g)`$. For $`g\in F\setminus N`$ we get $`x'(g)=f(\iota(g)^{-1})=z^{\omega(s)}(g)`$, by the choice of $`n`$. So $`s^{-1}p\in A_{\omega(s)}`$ for all $`s\in S_n`$. As $`n`$ can be arbitrarily large, $`\big((1,z^0),\dots,(1,z^{k-1})\big)`$ is an IN-tuple.

*Tameness.* The action on $`X`$ is tame. Suppose $`(p,p')`$ is an IT-pair with $`p\ne p'`$. It is an IN-pair, so by the proof of part 5 of Lemma 6 both points have the same projection to $`K`$. So $`p=(y,x)`$, $`p'=(y,x')`$ with $`x(g)\ne x'(g)`$ for some $`g`$. The set of IT-pairs is invariant under $`\Gamma`$, so we may assume $`g=e`$. Let $`i=x(e)`$, $`i'=x'(e)`$. The sets $`\{(y,x)\in X:x(e)=i\}`$ and $`\{(y,x)\in X:x(e)=i'\}`$ are open and closed and have an infinite independence set $`J`$. By compactness, for every $`\omega:J\to\{i,i'\}`$ there is $`(y_\omega,x_\omega)\in X`$ with $`x_\omega(s^{-1})=\omega(s)`$ for all $`s\in J`$. By part 1 of Lemma 6 the elements $`\iota(s)`$, $`s\in J`$, are pairwise different. Let $`s_1,s_2,\dots\in J`$ be different elements such that $`\iota(s_l)`$ converges to some $`\kappa\in K`$. Suppose $`\kappa y_\omega\ne1`$. Then $`\iota(s_l)y_\omega\ne1`$ for all large $`l`$ and $`x_\omega(s_l^{-1})=f(\iota(s_l)y_\omega)`$, which is eventually constant in $`l`$ because $`f`$ is locally constant near $`\kappa y_\omega`$. So for each of the infinitely many different restrictions of maps $`\omega`$ to $`\{s_1,s_2,\dots\}`$ that are not eventually constant we have $`y_\omega=\kappa^{-1}`$. This gives infinitely many points of $`X`$ over $`\kappa^{-1}`$, in contradiction to part 2 of Lemma 6.

*Subshift.* We show that the projection $`X\to\Sigma`$ is injective. Then $`X`$ is isomorphic to its image, a closed invariant subset of $`\Sigma`$. Let $`(y,x),(y',x)\in X`$ with $`y\ne y'`$, and let $`c=y^{-1}y'\ne1`$. For all $`g\in\Gamma`$ with $`\iota(g)\ne y,y'`$ we have $`f(\iota(g)^{-1}y)=x(g)=f(\iota(g)^{-1}y')`$. So $`f(t)=f(tc)`$ for all $`t`$ in a dense subset of $`K`$. For $`t`$ near $`1`$ the value $`f(tc)=f(c)`$ is constant. But by (D2) every value is taken by $`f`$ on a nonempty open subset of every neighbourhood of $`1`$. As $`k\ge2`$, this is a contradiction.

**The space $`X'`$.** The relation $`\{(y,y')\in K^2:y'\in\iota(\Gamma)y\}`$ is a countable union of graphs of homeomorphisms, which are closed sets with empty interior. So it is meager. By a theorem of Mycielski (Kechris, *Classical Descriptive Set Theory*, 19.1) there is a Cantor set $`C\subset K`$ whose points lie in pairwise different orbits. We may assume $`C\cap\iota(\Gamma)=\emptyset`$, because otherwise we can replace $`C`$ by a smaller Cantor set. Let $`C_1,C_2,\dots`$ be pairwise disjoint nonempty open and closed subsets of $`C`$. For every $`n`$ choose $`c\in C_n`$ and $`g_n\in\Gamma`$ with $`\iota(g_n)c\in V_n`$. This is possible as $`\iota(\Gamma)`$ is dense. By making $`C_n`$ smaller, we may assume that $`D_n=\iota(g_n)C_n\subset V_n`$. Let

```math
D=\{1\}\cup\bigcup_{n\ge1}D_n .
```

This set is compact. Different points of $`D`$ lie in different orbits. So (D1) holds.

For every $`n`$ let $`\delta_n:\{0,\dots,k-1\}^{\mathbb N}\to D_n`$ be a homeomorphism, and let $`s_{n,1},s_{n,2},\dots\in\Gamma_n`$ be such that the elements $`\iota(s_{n,l})`$, $`l\ge1`$, are pairwise different and different from $`1`$ and converge to $`1`$ as $`l\to\infty`$. For $`n,l\ge1`$ and $`i\in\{0,\dots,k-1\}`$ let

```math
P_{n,l,i}=\{\iota(s_{n,l})^{-1}\delta_n(\omega):\omega_l=i\}\subset V_n .
```

These sets are compact. They are pairwise disjoint and disjoint from $`D`$. Indeed, the orbit of a point $`\iota(s_{n,l})^{-1}\delta_n(\omega)`$ determines the point $`\delta_n(\omega)`$ of $`D`$, hence $`n`$ and $`\omega`$. The point itself then determines $`\iota(s_{n,l})\ne1`$, hence $`l`$, and $`i=\omega_l`$.

They are locally finite in $`K\setminus D`$. Let $`y`$ be a limit of points of sets $`P_{n_r,l_r,i_r}`$ with pairwise different $`(n_r,l_r,i_r)`$. If the numbers $`n_r`$ are unbounded, then $`y=1\in D`$. Otherwise we may assume that $`n_r=n`$ is constant and $`l_r\to\infty`$. Then $`\iota(s_{n,l_r})\to1`$ and $`y\in D_n\subset D`$.

The set $`K\setminus D`$ is a countable disjoint union of compact open sets, and each of these meets only finitely many of the sets $`P_{n,l,i}`$. So there is a locally constant function $`f:K\setminus D\to\{0,\dots,k-1\}`$ with $`f=i`$ on $`P_{n,l,i}`$ for all $`n,l,i`$. (D2) holds since $`P_{n,l,i}\subset V_n\setminus D`$. Let $`X'`$ be the space of Section 2 for these data.

*IT-tuple.* We show that the points $`(1,z^0),\dots,(1,z^{k-1})`$ form an IT-tuple. Let $`F`$, $`l_0`$ and $`A_i=\{(y,x)\in X':y\in V_{l_0},\ x=z^i\text{ on }F\}`$ be as before. For $`g\in F\setminus N`$ we have $`\iota(g)^{-1}\notin D`$ by (D1). So there is $`n\ge l_0`$ such that $`\iota(g)^{-1}V_n\cap D=\emptyset`$ and $`f`$ is constant on $`\iota(g)^{-1}V_n`$ for all $`g\in F\setminus N`$. We show that $`J=\{s_{n,l}^{-1}:l\ge1\}`$ is an independence set. Let $`\omega\in\{0,\dots,k-1\}^{\mathbb N}`$, and let $`p=(y,x)`$ be a point of $`X'`$ with $`y=\delta_n(\omega)`$. Let $`s=s_{n,l}`$. Then $`s^{-1}p=(\iota(s)^{-1}y,x')`$ with $`x'(g)=x(sg)`$, and $`\iota(s)^{-1}y\in V_n\subset V_{l_0}`$. For $`g\in F\cap N`$ we have $`\iota(sg)^{-1}y=\iota(s)^{-1}y\in P_{n,l,\omega_l}`$, which is disjoint from $`D`$. So $`x'(g)=\omega_l=z^{\omega_l}(g)`$. For $`g\in F\setminus N`$ we have $`\iota(sg)^{-1}y\in\iota(g)^{-1}V_n`$, and $`x'(g)=f(\iota(g)^{-1})=z^{\omega_l}(g)`$. So $`s_{n,l}^{-1}p\in A_{\omega_l}`$ for all $`l\ge1`$.

An IT-tuple is an IN-tuple. So $`h^*(X')=\log k`$ by part 5 of Lemma 6. $`\blacksquare`$

## 4. Proof of Theorem 2

Let $`\Gamma`$ act on $`X`$ as in Theorem 2, let $`\Gamma\curvearrowright X_{\mathrm{eq}}`$ be its maximal equicontinuous factor, and let $`\nu`$ be the invariant probability measure of $`X_{\mathrm{eq}}`$. Let $`h^*(X)=\log(k-1)`$ with $`2<k<\infty`$. By Theorem 4.16 of García-Ramos and Li, for $`\nu`$-almost every point of $`X_{\mathrm{eq}}`$ the fibre in $`X`$ has at most $`k-1`$ points.

Suppose $`X_{\mathrm{eq}}`$ is finite. By minimality every point has positive measure, so all fibres are finite and $`X`$ is finite. But an action on a finite space has $`h^*(X)=0`$. So $`X_{\mathrm{eq}}`$ is infinite. The closure $`E`$ of the image of $`\Gamma`$ in the group of homeomorphisms of $`X_{\mathrm{eq}}`$ is a compact group, because the action is equicontinuous. It acts transitively on $`X_{\mathrm{eq}}`$, so $`E`$ is infinite.

If every finite-dimensional unitary representation of $`E`$ has a finite image, then by the Peter–Weyl theorem the intersection of the kernels of these representations is trivial. As $`E`$ is infinite, there are infinitely many different kernels. They are open subgroups of finite index, and the image of $`\Gamma`$ is dense in $`E`$. So their preimages are infinitely many different subgroups of finite index in $`\Gamma`$. Otherwise there is a finite-dimensional unitary representation of $`E`$ with infinite image. The image of $`\Gamma`$ is dense in it. So it is an infinite finitely generated linear group. By Malcev’s theorem it is residually finite, and an infinite residually finite group has infinitely many subgroups of finite index. Their preimages in $`\Gamma`$ are infinitely many subgroups of finite index. $`\blacksquare`$

## 5. Proof of Theorem 3

We use the same notation. By Theorem 4.16 of García-Ramos and Li there is a point $`y\in X_{\mathrm{eq}}`$ with a finite nonempty fibre $`P\subset X`$. Let $`N`$ be the kernel of $`\Gamma\to E`$. The elements of $`N`$ fix $`y`$ and permute the points of $`P`$. The action on $`X`$ is free, so $`|N|\le|P|<\infty`$. The group $`\Gamma/N`$ is a finitely generated subgroup of the compact group $`E`$. By the Peter–Weyl theorem every nontrivial element of $`\Gamma/N`$ has a nontrivial image in some finite-dimensional unitary representation. The image of $`\Gamma/N`$ in it is a finitely generated linear group, which is residually finite by Malcev’s theorem. So $`\Gamma/N`$ is residually finite. $`\blacksquare`$

## 6. Remarks

1. If $`\Gamma`$ is infinite and amenable, the actions in Theorem 1 have topological entropy $`0`$. Their only invariant probability measure is isomorphic to the Haar measure of $`K`$ with the translation action of $`\Gamma`$, by part 4 of Lemma 6. This is an isometric action on a compact group, it has entropy $`0`$, and the variational principle applies.

2. For an infinite finitely generated amenable group without proper subgroups of finite index, such as the simple groups of Juschenko and Monod, every minimal action on a space with more than one point has infinite sequence entropy. Indeed, let $`h^*(X)<\infty`$. The proof of Theorem 2 shows that $`X_{\mathrm{eq}}`$ is finite, hence a single point because $`\Gamma`$ has no proper subgroup of finite index. Then $`X`$ is finite by Theorem 4.16 of the survey, and it is a single point for the same reason.

3. The action $`X`$ is tame and has an IN-tuple of $`k`$ different points. So for all infinite residually finite groups it is an example as asked for in Question 5.4 of Gómez, León-Torres and Muñoz-López, and it is minimal. The action $`X'`$ with $`k=2`$ has an IT-pair of different points but no IT-triple of different points. Their Question 5.3 asks whether there is a group for which this is impossible. Such a group cannot have infinitely many subgroups of finite index.
