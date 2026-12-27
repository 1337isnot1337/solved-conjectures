# The possible sets of topological entropies

## 1. Statement

For a nonempty compact metrizable space $`X`$ let $`C(X,X)`$ be the set of continuous maps $`X\to X`$ and $`\mathrm{Homeo}(X)`$ the set of homeomorphisms. Put

```math
\mathrm{Ent}(X)=\{h(T):T\in C(X,X)\},\qquad \mathrm{Ent}_{\mathrm h}(X)=\{h(T):T\in\mathrm{Homeo}(X)\},
```

where $`h`$ is topological entropy. These are subsets of $`[0,\infty]`$. We write $`\mathbb N=\{1,2,\dots\}`$, and $`n\cdot\infty=\infty`$ for $`n\in\mathbb N`$. A subset of a Polish space is analytic if it is empty or a continuous image of $`\mathbb N^{\mathbb N}`$.

**Theorem 1.** For a set $`A\subset[0,\infty]`$ the following are equivalent.

1. $`A=\mathrm{Ent}(X)`$ for some nonempty compact metrizable space $`X`$.
2. $`A=\mathrm{Ent}_{\mathrm h}(X)`$ for some nonempty compact metrizable space $`X`$.
3. $`A`$ is analytic, $`0\in A`$, and $`na\in A`$ for all $`a\in A`$ and $`n\in\mathbb N`$.

If 3 holds, there is one continuum $`X`$ with $`\mathrm{Ent}(X)=\mathrm{Ent}_{\mathrm h}(X)=A`$.

Snoha, Ye and Zhang ([arXiv 1810.00497](https://arxiv.org/abs/1810.00497), Question 9.5) ask what the possibilities for $`\mathrm{Ent}(X)`$ are, and whether every $`A\ni0`$ that is closed under multiples occurs. García-Ramos and Li ([arXiv 2401.10012](https://arxiv.org/abs/2401.10012), Question 5.10) ask the second question for actions of $`\mathbb Z`$, that is, for $`\mathrm{Ent}_{\mathrm h}(X)`$.

**Corollary 2.** Not every $`A\subset[0,\infty]`$ that contains $`0`$ and is closed under multiples occurs. Every such set that is a Borel set occurs, in particular every countable one.

*Proof.* Borel sets are analytic. Let $`P\subset(1,2)`$ be a set that is not analytic, for example the complement in $`(1,2)`$ of an analytic set that is not Borel. Put $`A=\{0\}\cup\bigcup_{n\ge1}nP`$. This set contains $`0`$ and is closed under multiples. Since $`nP\subset(n,2n)`$, we have $`A\cap(1,2)=P`$. If $`A`$ were analytic, so would be $`P`$. So $`A`$ does not occur, by Theorem 1. $`\square`$

## 2. Necessity

Let $`X`$ be nonempty compact metrizable with metric $`d`$. The space $`C(X,X)`$ with the uniform metric is Polish. The space $`\mathrm{Homeo}(X)`$ is Polish with the metric $`\sup d(Sx,Tx)+\sup d(S^{-1}x,T^{-1}x)`$, and its inclusion into $`C(X,X)`$ is continuous.

For an open cover $`\mathcal U`$ let $`N(\mathcal U)`$ be the least number of members that cover $`X`$. Fix a finite open cover $`\mathcal U`$ and $`n,m\in\mathbb N`$. The set of all $`T\in C(X,X)`$ with

```math
N\big(\mathcal U\vee T^{-1}\mathcal U\vee\dots\vee T^{-(n-1)}\mathcal U\big)\le m
```

is open. Indeed, let $`X=\bigcup_{l\le m}W_l`$ with $`W_l=\bigcap_{i<n}T^{-i}U_{l,i}`$ and $`U_{l,i}\in\mathcal U`$. Choose compact sets $`Q_l\subset W_l`$ that cover $`X`$. The compact set $`T^iQ_l`$ lies in the open set $`U_{l,i}`$. If $`S`$ is uniformly close enough to $`T`$, then $`S^i`$ is uniformly close to $`T^i`$ for $`i<n`$, and $`S^iQ_l\subset U_{l,i}`$. So $`S`$ belongs to the set.

Hence $`T\mapsto N(\bigvee_{i<n}T^{-i}\mathcal U)`$ is a Borel function on $`C(X,X)`$, and so is $`h(T,\mathcal U)=\lim_n\frac1n\log N(\bigvee_{i<n}T^{-i}\mathcal U)`$. Let $`\mathcal U_1,\mathcal U_2,\dots`$ be finite open covers whose members have diameters at most $`1,\frac12,\frac13,\dots`$. Then $`h(T)=\sup_kh(T,\mathcal U_k)`$ is a Borel function $`C(X,X)\to[0,\infty]`$, and also a Borel function on $`\mathrm{Homeo}(X)`$. The image of a Polish space under a Borel map into a Polish space is analytic. So $`\mathrm{Ent}(X)`$ and $`\mathrm{Ent}_{\mathrm h}(X)`$ are analytic. They contain $`h(\mathrm{id})=0`$ and are closed under multiples because $`h(T^n)=nh(T)`$. This proves that 1 implies 3 and that 2 implies 3.

From now on let $`A`$ be a set as in 3.

## 3. A function on the group

Let $`G=\mathbb Z^{\mathbb N}`$ with the product topology, written additively, with coordinates $`g_1,g_2,\dots`$. For $`g\in G`$ and $`j\ge1`$ let $`g|_j=(g_1,\dots,g_j)\in\mathbb Z^j`$. Let $`e_1,e_2,\dots`$ be the unit vectors, and let $`G_0\subset G`$ be the subgroup that they generate.

Let $`\mathcal N=\mathbb Z^{\{2,3,\dots\}}`$. This space is homeomorphic to $`\mathbb N^{\mathbb N}`$. Since $`A`$ is analytic and not empty, there is a continuous map $`f:\mathcal N\to[0,\infty]`$ with $`f(\mathcal N)=A`$. For $`\sigma\in\mathcal N`$ and $`j\ge1`$ let $`\sigma|_j=(\sigma_2,\dots,\sigma_j)`$ and let $`[\sigma|_j]\subset\mathcal N`$ be the set of all sequences that begin with $`\sigma|_j`$.

**The map $`\theta`$.** For $`g\in G`$ with $`g_1\ne0`$ define $`\theta(g)\in\mathcal N`$ as follows. For $`i\ge2`$ let $`\theta(g)_i=g_i/g_1`$ if $`g_1`$ divides all of $`g_2,\dots,g_i`$, and $`\theta(g)_i=0`$ otherwise. The entries $`\theta(g)_2,\dots,\theta(g)_j`$ depend only on $`g|_j`$, and we use the same definition for elements of $`\mathbb Z^j`$ with nonzero first coordinate. Clearly

```math
\theta(ag)=\theta(g)\quad(a\in\mathbb Z\setminus\{0\}),\qquad \theta(1,\sigma_2,\sigma_3,\dots)=\sigma .
```

**The function $`F`$.** Let $`F(g)=|g_1|\,f(\theta(g))`$ if $`g_1\ne0`$, and $`F(g)=0`$ if $`g_1=0`$. Then

```math
F(G)=A. \tag{1}
```

Indeed $`F(1,\sigma)=f(\sigma)`$ gives all of $`A`$, and all values of $`F`$ are in $`A`$ since $`A`$ contains $`0`$ and is closed under multiples.

**Decomposition of $`F`$.** For $`\sigma\in\mathcal N`$ and $`j\ge1`$ let

```math
\alpha_0=0,\qquad \alpha_j(\sigma)=\min\big(j,\ \inf f([\sigma|_j])\big).
```

These numbers are finite, $`\alpha_j(\sigma)`$ depends only on $`\sigma|_j`$, and $`0\le\alpha_1(\sigma)\le\alpha_2(\sigma)\le\cdots`$. As $`f`$ is continuous, $`\alpha_j(\sigma)\to f(\sigma)`$, also when $`f(\sigma)=\infty`$.

Let $`U_j`$ be the set of all $`u\in\mathbb Z^j`$ with $`u_1>0`$ and $`\gcd(u_1,\dots,u_j)=1`$, and let $`U=\bigsqcup_jU_j`$, a countable set. For $`u\in U_j`$ let

```math
c_u=u_1\big(\alpha_j(\theta(u))-\alpha_{j-1}(\theta(u))\big)\in[0,\infty).
```

Let $`g_1\ne0`$. For every $`j`$ there are a unique $`u_j\in U_j`$ and a unique integer $`a_j\ne0`$ with $`g|_j=a_ju_j`$. As $`\theta(g)`$ and $`\theta(u_j)`$ have the same entries up to index $`j`$, we get $`|a_j|c_{u_j}=|g_1|\big(\alpha_j(\theta(g))-\alpha_{j-1}(\theta(g))\big)`$ and

```math
\sum_{j\ge1}|a_j|\,c_{u_j}=F(g). \tag{2}
```

## 4. An action with the right entropies

**The pieces.** For $`u\in U`$ with $`c_u>0`$ let $`(D_u,S_u)`$ be a uniquely ergodic subshift whose invariant measure $`\mu_u`$ makes it isomorphic to a Bernoulli shift of entropy $`c_u`$. It exists by the Jewett–Krieger theorem. If $`c_u=0`$, let $`D_u`$ be a single point. By the variational principle $`h(S_u)=c_u`$, and so $`h(S_u^a)=|a|c_u`$ for all $`a\in\mathbb Z`$. For $`a\ne0`$ the transformation $`S_u^a`$ is mixing for $`\mu_u`$.

Let $`u\in U_j`$. The entries of $`u`$ have greatest common divisor $`1`$, so there is a subgroup $`M_u\subset\mathbb Z^j`$ with $`\mathbb Z^j=\mathbb Zu\oplus M_u`$. Let $`Y_u=(M_u\times D_u)\cup\{\infty_u\}`$ be the one-point compactification of $`M_u\times D_u`$, where $`M_u`$ is discrete. (If $`M_u`$ is trivial, $`\infty_u`$ is an isolated point.) The group $`\mathbb Z^j`$ acts on $`Y_u`$ by homeomorphisms that fix $`\infty_u`$ and satisfy

```math
(au+m)\cdot(m',x)=(m+m',S_u^ax)\qquad(a\in\mathbb Z,\ m,m'\in M_u,\ x\in D_u).
```

The group $`G`$ acts on $`Y_u`$ through $`g\mapsto g|_j`$. Let $`\widehat{\mathbb Z}=\mathbb Z\cup\{\infty\}`$ be the one-point compactification of $`\mathbb Z`$, on which $`\mathbb Z`$ acts by translation, fixing $`\infty`$. Let $`G`$ act on

```math
\Pi=\widehat{\mathbb Z}^{\,\mathbb N}\times\prod_{u\in U}Y_u
```

in each factor, where $`g`$ acts on the $`i`$-th factor $`\widehat{\mathbb Z}`$ as translation by $`g_i`$. The space $`\Pi`$ is compact, metrizable and zero-dimensional. In each factor the action factors through a discrete quotient of $`G`$, so the action $`G\times\Pi\to\Pi`$ is jointly continuous. Let $`\pi:\Pi\to\widehat{\mathbb Z}^{\,\mathbb N}`$ be the projection. We write $`\pi_i(b)`$ for the $`i`$-th coordinate of $`\pi(b)`$.

**The base point.** Consider finitely many $`u_1\in U_1,\dots,u_J\in U_J`$ and nonzero integers $`a_1,\dots,a_J`$. A product of mixing transformations is mixing, so $`S_{u_1}^{a_1}\times\dots\times S_{u_J}^{a_J}`$ is ergodic for $`\mu_{u_1}\otimes\dots\otimes\mu_{u_J}`$ and almost every point is generic for this measure. There are countably many such choices. Hence almost every $`x=(x_u)_{u\in U}`$ for the product measure $`\bigotimes_u\mu_u`$ has the following property, and we fix one such $`x`$.

> (3) For all $`J`$, all $`u_j\in U_j`$ and all $`a_j\in\mathbb Z\setminus\{0\}`$, $`j\le J`$, the point $`(x_{u_1},\dots,x_{u_J})`$ is generic for $`\mu_{u_1}\otimes\dots\otimes\mu_{u_J}`$ under $`S_{u_1}^{a_1}\times\dots\times S_{u_J}^{a_J}`$.

Let $`z\in\Pi`$ be the point with $`\pi(z)=(0,0,\dots)`$ and with coordinate $`(0,x_u)\in M_u\times D_u`$ in $`Y_u`$. Let $`B`$ be the closure of $`Gz`$. This is a compact zero-dimensional $`G`$-invariant set. If $`g\in G`$, then the elements $`(g_1,\dots,g_n,0,0,\dots)`$ of $`G_0`$ converge to $`g`$. So $`G_0z`$ is dense in $`B`$.

**Lemma 3.** We have $`\pi(gz)=g`$ for $`g\in G`$. If $`b\in B`$ and $`\pi(b)=c\in\mathbb Z^{\mathbb N}`$, then $`b=cz`$.

*Proof.* The first statement is clear. Let $`g_nz\to b`$. Then $`g_n=\pi(g_nz)\to c`$ in $`\widehat{\mathbb Z}^{\,\mathbb N}`$. As all coordinates of $`c`$ are integers, $`g_n\to c`$ in $`G`$, and $`g_nz\to cz`$. $`\square`$

**Proposition 4.** For every $`g\in G`$ the homeomorphism $`b\mapsto gb`$ of $`B`$ has topological entropy $`F(g)`$.

*Proof.* *Upper bound.* The entropy of $`g`$ on $`B`$ is at most the sum of its entropies on the factors of $`\Pi`$. On $`\widehat{\mathbb Z}`$ it acts as a translation, and every ergodic measure is a point mass, so the entropy is $`0`$. Let $`u\in U_j`$ and $`g|_j=au+m`$ with $`m\in M_u`$. If $`m\ne0`$, then the sets $`\{m'\}\times D_u`$ are moved to $`\{m'+m\}\times D_u`$, no invariant probability measure charges them, and the entropy on $`Y_u`$ is $`0`$. If $`m=0`$, then each $`\{m'\}\times D_u`$ is invariant and carries $`S_u^a`$, and the entropy on $`Y_u`$ is $`|a|c_u`$.

If $`g_1=0`$, then $`g|_j=au`$ with $`u_1>0`$ implies $`a=0`$, so all entropies are zero and $`F(g)=0`$. If $`g_1\ne0`$, then for each $`j`$ the only $`u\in U_j`$ with $`g|_j\in\mathbb Zu`$ is $`u_j`$. So the sum is $`\sum_j|a_j|c_{u_j}=F(g)`$ by (2).

*Lower bound.* Let $`g_1\ne0`$ and $`J\ge1`$. Let $`\nu`$ be a limit of a subsequence of the measures $`\frac1N\sum_{n<N}\delta_{g^nz}`$, where $`g^nz`$ is the image of $`z`$ under the $`n`$-th power of $`g`$. It is a $`g`$-invariant probability measure on $`B`$. The coordinate of $`g^nz`$ in $`Y_{u_j}`$ is $`(0,S_{u_j}^{na_j}x_{u_j})`$. By (3) the projection of $`\nu`$ to $`Y_{u_1}\times\dots\times Y_{u_J}`$ is the product of the measures $`\delta_0\otimes\mu_{u_j}`$. The entropy of $`g`$ for this projection is $`\sum_{j\le J}|a_j|c_{u_j}`$. So $`h_\nu(g)\ge\sum_{j\le J}|a_j|c_{u_j}`$ for some invariant measure $`\nu`$, for every $`J`$. The variational principle and (2) give entropy at least $`F(g)`$ on $`B`$. $`\square`$

By (1) and Proposition 4 the entropies of the elements of $`G`$ on $`B`$ form the set $`A`$. It remains to replace $`B`$ by a space that has essentially no other continuous self-maps.

## 5. Tools from continuum theory

A continuum is a compact connected metrizable space. It is nondegenerate if it has more than one point. A **Cook continuum** is a nondegenerate continuum $`\mathcal C`$ such that every continuous map $`\psi:K\to\mathcal C`$ from a subcontinuum $`K\subset\mathcal C`$ is constant or satisfies $`\psi(x)=x`$ for all $`x\in K`$. Maćkowiak (*Singular arc-like continua*, Dissertationes Math. 257, 1986, Corollary 6.2 and the discussion after it) constructed an arc-like Cook continuum. See also Snoha, Ye and Zhang, Section 1. We fix such a $`\mathcal C`$. Arc-like continua are embeddable in the plane, no arc-like continuum in the plane separates it, and nondegenerate subcontinua of arc-like continua are arc-like.

We use the boundary bumping theorem in this form. If $`Q`$ is a proper closed subset of a continuum $`K`$, then every component of $`Q`$ meets the closure of $`K\setminus Q`$.

There are infinitely many pairwise disjoint nonempty open sets in $`\mathcal C`$, and each contains a nondegenerate continuum. So $`\mathcal C`$ contains infinitely many pairwise disjoint nondegenerate subcontinua. One of them we call $`L`$. Let $`I`$ be a countably infinite set. Inside the others we choose pairwise disjoint nondegenerate continua $`K_a`$, $`a\in I`$, and different points $`p_a,q_a\in K_a`$ such that $`K_a`$ is irreducible between $`p_a`$ and $`q_a`$. That is, no proper subcontinuum of $`K_a`$ contains both points. This is possible because, by Zorn’s lemma, any two points of a continuum lie in a minimal subcontinuum that contains both. By the definition of a Cook continuum:

> (4) If $`K`$ is a subcontinuum of some $`K_a`$, then every continuous map $`K\to L`$ and every continuous map $`K\to K_{a'}`$ with $`a'\ne a`$ is constant, and every nonconstant continuous map $`K\to K_a`$ is the inclusion.

**Lemma 5.** The set $`K_a\setminus\{p_a,q_a\}`$ is connected and dense in $`K_a`$.

*Proof.* It is dense since a nondegenerate continuum has no isolated points. Write $`K,p,q`$ for $`K_a,p_a,q_a`$, and suppose $`K\setminus\{p,q\}=V\sqcup V'`$ with $`V,V'`$ nonempty and open in $`K\setminus\{p,q\}`$. They are open in $`K`$. The closed set $`V\cup\{p,q\}=K\setminus V'`$ is a proper subset of $`K`$. The closure of its complement $`V'`$ meets it only in $`\{p,q\}`$. By boundary bumping each of its components contains $`p`$ or $`q`$. By irreducibility no component contains both. So $`V\cup\{p,q\}=V_p\sqcup V_q`$ with two components, which are closed, $`p\in V_p`$ and $`q\in V_q`$. In the same way $`V'\cup\{p,q\}=V'_p\sqcup V'_q`$. Then $`K`$ is the union of the closed sets $`V_p\cup V'_p`$ and $`V_q\cup V'_q`$. They are disjoint, because $`V_p\cap V'_q`$ and $`V'_p\cap V_q`$ are contained in $`\{p,q\}`$ and contain neither $`p`$ nor $`q`$. This contradicts the connectedness of $`K`$. $`\square`$

Let $`\overline K_a`$ be the quotient of $`K_a`$ in which $`p_a`$ and $`q_a`$ are identified to one point $`\ast_a`$, and let $`\kappa_a:K_a\to\overline K_a`$ be the quotient map.

**Lemma 6.** Let $`a,a'\in I`$ and let $`\psi:K_a\to\overline K_{a'}`$ be continuous. Then $`\psi`$ is constant, or $`a=a'`$ and $`\psi=\kappa_a`$.

*Proof.* Suppose $`\psi`$ is not constant. Let $`W=\psi^{-1}(\overline K_{a'}\setminus\{\ast_{a'}\})`$. This is a nonempty open subset of $`K_a`$. The map $`\kappa_{a'}`$ is a homeomorphism from $`K_{a'}\setminus\{p_{a'},q_{a'}\}`$ to $`\overline K_{a'}\setminus\{\ast_{a'}\}`$. Let $`\tilde\psi=\kappa_{a'}^{-1}\circ\psi:W\to K_{a'}`$, which is continuous and omits the values $`p_{a'},q_{a'}`$. If $`W=K_a`$, then (4) shows that $`a=a'`$ and $`\tilde\psi`$ is the identity, since it is not constant. This is impossible as the value $`p_a`$ is omitted. So $`W\ne K_a`$.

Let $`x\in W`$. Choose open neighbourhoods $`O_1\supset O_2\supset\cdots`$ of $`\ast_{a'}`$ whose closures intersect in $`\{\ast_{a'}\}`$ and with $`\psi(x)\notin O_1`$. The closed set $`Q_n=\psi^{-1}(\overline K_{a'}\setminus O_n)`$ is a proper subset of $`K_a`$. The component $`C_n`$ of $`x`$ in $`Q_n`$ contains a point $`y_n`$ of the closure of $`\psi^{-1}(O_n)`$, and $`\psi(y_n)\in\overline{O_n}`$. If $`\tilde\psi`$ were constant on $`C_n`$ for all $`n`$, then $`\psi(x)=\psi(y_n)\in\overline{O_n}`$ for all $`n`$, and $`\psi(x)=\ast_{a'}`$, a contradiction. So $`\tilde\psi`$ is not constant on some continuum $`C_n\ni x`$. By (4) we get $`a=a'`$ and $`\tilde\psi(x)=x`$.

So $`a=a'`$, $`W\subset K_a\setminus\{p_a,q_a\}`$ and $`\psi=\kappa_a`$ on $`W`$. Hence $`W`$ is the set of all $`x\in K_a\setminus\{p_a,q_a\}`$ with $`\psi(x)=\kappa_a(x)`$, and this set is closed in $`K_a\setminus\{p_a,q_a\}`$. It is also open and not empty. By Lemma 5 we have $`W=K_a\setminus\{p_a,q_a\}`$, and $`\psi=\kappa_a`$ on a dense set, hence everywhere. $`\square`$

**Paths near $`L`$.** We regard $`L`$ as a subset of the plane $`\mathbb R^2`$. Fix two different points $`y_0,y_1\in L`$.

**Lemma 7.** There are continuous maps $`\beta_n:[0,1]\to\mathbb R^2`$, $`n=0,1,2,\dots`$, such that $`\beta_n=y_0`$ on $`[0,\frac13]`$ and $`\beta_n=y_1`$ on $`[\frac23,1]`$, and such that $`\sup_t\mathrm{dist}(\beta_n(t),L)\to0`$ and $`\sup_t|\beta_{n+1}(t)-\beta_n(t)|\to0`$ as $`n\to\infty`$.

*Proof.* As $`L`$ is a continuum that does not separate the plane, there are closed topological discs $`\Delta_1\supset\Delta_2\supset\cdots`$ with intersection $`L`$. Let $`\gamma_k`$ be a path in $`\Delta_k`$ that is $`y_0`$ on $`[0,\frac13]`$ and $`y_1`$ on $`[\frac23,1]`$. Both $`\gamma_k`$ and $`\gamma_{k+1}`$ are paths in the disc $`\Delta_k`$. So there is a homotopy in $`\Delta_k`$ from $`\gamma_k`$ to $`\gamma_{k+1}`$ through paths that are $`y_0`$ on $`[0,\frac13]`$ and $`y_1`$ on $`[\frac23,1]`$. By uniform continuity there are finitely many paths of this homotopy, beginning with $`\gamma_k`$ and ending with $`\gamma_{k+1}`$, of which any two consecutive ones have uniform distance less than $`\frac1k`$. Write these finite lists for $`k=1,2,\dots`$ one after the other. Since $`\bigcap\Delta_k=L`$, the largest distance from $`L`$ of a point in $`\Delta_k`$ tends to $`0`$. $`\square`$

Let $`\Delta\subset\mathbb R^2`$ be a closed disc that contains $`L`$ and all $`\beta_n([0,1])`$. For $`a\in I`$ choose a continuous function $`\lambda_a:K_a\to[0,1]`$ with $`\lambda_a(p_a)=0`$ and $`\lambda_a(q_a)=1`$.

## 6. The continuum

**Edges.** Let the index set $`I`$ be the set of all elements $`e_j`$ and $`e_j+e_{j+1}`$, $`j\ge1`$, of $`G_0`$. In any enumeration of $`I`$ these elements tend to $`0`$ in $`G`$. The support of $`a\in I`$ is $`\{j\}`$ or $`\{j,j+1\}`$. For $`b\in B`$ let

```math
N_a(b)=\sum_{i\in\mathrm{supp}\,a}|\pi_i(b)|\in\{0,1,2,\dots\}\cup\{\infty\}.
```

This is a continuous function of $`b`$ with values in the one-point compactification of $`\{0,1,\dots\}`$. For $`g\in G`$ we have $`N_a(gb)=\infty`$ if and only if $`N_a(b)=\infty`$, and otherwise

```math
|N_a(gb)-N_a(b)|\le\sum_{i\in\mathrm{supp}\,a}|g_i|. \tag{5}
```

Let $`E_a`$ be the closure in $`B\times K_a\times\Delta`$ of the set

```math
E'_a=\{(b,x,\beta_{N_a(b)}(\lambda_a(x))):b\in Gz,\ x\in K_a\}.
```

The sets $`\{b:N_a(b)=n\}`$ with $`n<\infty`$ are open and closed, and $`Gz`$ is dense in $`B`$. By Lemma 7 this gives the following description of the points $`(b,x,y)`$ of $`E_a`$.

> (6) If $`N_a(b)=n<\infty`$, then $`(b,x,y)\in E_a`$ if and only if $`y=\beta_n(\lambda_a(x))`$. If $`N_a(b)=\infty`$ and $`(b,x,y)\in E_a`$, then $`y\in L`$, and $`y=y_0`$ if $`\lambda_a(x)<\frac13`$, and $`y=y_1`$ if $`\lambda_a(x)>\frac23`$.

As $`E_a`$ is compact and $`Gz`$ is dense, for all $`b\in B`$ and $`x\in K_a`$ there is at least one $`y`$ with $`(b,x,y)\in E_a`$. For $`x=p_a`$ it is only $`y_0`$, and for $`x=q_a`$ it is only $`y_1`$.

**The space.** Let $`\mathcal Q`$ be the one-point compactification of the disjoint union of the compact spaces $`K_a\times\Delta`$, $`a\in I`$, with added point $`\ast`$. Let

```math
Z=(B\times\{\ast\})\cup\bigcup_{a\in I}E_a\subset B\times\mathcal Q .
```

This is a compact metrizable space, in which every $`E_a`$ is open and closed. The set

```math
R=(B\times\{\ast\})\cup\bigcup_{a\in I}\{(b,p_a,y_0),(b,q_a,y_1):b\in B\}
```

is closed in $`Z`$. Define $`\tau:R\to B`$ by $`\tau(b,\ast)=b`$, $`\tau(b,p_a,y_0)=b`$ and $`\tau(b,q_a,y_1)=ab`$, where $`ab`$ is the image of $`b`$ under $`a\in G_0`$. The map $`\tau`$ is continuous. The only case to check is a sequence $`(b_k,q_{a_k},y_1)\to(b,\ast)`$ with $`a_k\to\infty`$ in $`I`$. Then $`a_k\to0`$ in $`G`$, and $`a_kb_k\to b`$ because the action is jointly continuous.

Let $`X`$ be the quotient of $`Z`$ in which two points of $`R`$ are identified if they have the same image under $`\tau`$. This equivalence relation is closed, so $`X`$ is compact and metrizable. The map $`b\mapsto\hat b=[(b,\ast)]`$ is an embedding $`B\to X`$ with image $`\widehat B=[R]`$. Let $`E_a^\circ\subset X`$ be the image of the set of all $`(b,x,y)\in E_a`$ with $`x\notin\{p_a,q_a\}`$. This set is open in $`X`$, we can use the coordinates $`(b,x,y)`$ on it, and

```math
X=\widehat B\sqcup\bigsqcup_{a\in I}E_a^\circ .
```

In words, for every $`b`$ and $`a`$ there is an edge of type $`a`$ from $`\hat b`$ to $`\widehat{ab}`$. If $`N_a(b)<\infty`$, this edge is a copy of $`K_a`$, given by the continuous map

```math
\phi_{a,b}:K_a\to X,\qquad \phi_{a,b}(x)=[(b,x,\beta_{N_a(b)}(\lambda_a(x)))],\qquad \phi_{a,b}(p_a)=\hat b,\quad \phi_{a,b}(q_a)=\widehat{ab}.
```

**$`X`$ is a continuum.** Let $`X_0`$ be the union of the sets $`\phi_{a,gz}(K_a)`$ over $`a\in I`$ and $`g\in G_0`$. It is connected, because $`G_0`$ is generated by the elements $`e_j\in I`$. It is dense in $`X`$, because $`G_0z`$ is dense in $`Gz`$ and, with $`N_a`$ locally constant on $`Gz`$, every point of $`E'_a`$ is a limit of points $`(b,x,\beta_{N_a(b)}(\lambda_a(x)))`$ with $`b\in G_0z`$. So $`X`$ is a continuum.

**The homeomorphisms $`T_g`$.** Let $`g\in G`$. Define $`T_g`$ on $`Z`$ by $`T_g(b,\ast)=(gb,\ast)`$ and, for $`(b,x,y)\in E_a`$,

```math
T_g(b,x,y)=\begin{cases}(gb,x,\beta_{N_a(gb)}(\lambda_a(x)))&\text{if }N_a(b)<\infty,\\(gb,x,y)&\text{if }N_a(b)=\infty.\end{cases}
```

We check that $`T_g`$ is continuous on $`E_a`$ as a map to $`B\times K_a\times\Delta`$. Near a point with $`N_a(b)<\infty`$ the numbers $`N_a(b)`$ and $`N_a(gb)`$ are locally constant, and the claim is clear. Let $`(b_k,x_k,y_k)\to(b,x,y)`$ in $`E_a`$ with $`N_a(b)=\infty`$. It suffices to consider the case that all $`N_a(b_k)`$ are finite. They tend to $`\infty`$. The third coordinate of $`T_g(b_k,x_k,y_k)`$ is $`\beta_{N_a(gb_k)}(\lambda_a(x_k))`$, and $`y_k=\beta_{N_a(b_k)}(\lambda_a(x_k))`$. By (5) and Lemma 7 their distance tends to $`0`$. So $`T_g(b_k,x_k,y_k)\to(gb,x,y)`$.

The map $`T_g`$ sends $`E'_a`$ to itself, so it sends the closure $`E_a`$ to itself. On the dense set of all points of $`E'_a`$, $`a\in I`$, we have $`T_gT_{g'}=T_{g+g'}`$. If a sequence of points of $`E_{a_k}`$ with $`a_k\to\infty`$ converges to $`(b,\ast)`$, then its image converges to $`(gb,\ast)`$. So $`T_g`$ is a homeomorphism of $`Z`$ with inverse $`T_{-g}`$. Finally $`T_g(b,p_a,y_0)=(gb,p_a,y_0)`$ and $`T_g(b,q_a,y_1)=(gb,q_a,y_1)`$ by (6), and $`agb=gab`$. So $`T_g`$ maps $`R`$ to itself with $`\tau\circ T_g=g\circ\tau`$ on $`R`$, and it induces a homeomorphism of $`X`$, again called $`T_g`$. It satisfies

```math
T_g\hat b=\widehat{gb},\qquad T_g\circ\phi_{a,b}=\phi_{a,gb}\quad\text{if }N_a(b)<\infty. \tag{7}
```

**Proposition 8.** For every $`g\in G`$ the entropy of $`T_g`$ on $`X`$ is $`F(g)`$.

*Proof.* On the invariant closed set $`\widehat B`$ the map $`T_g`$ is conjugate to $`g`$ on $`B`$, which has entropy $`F(g)`$ by Proposition 4. Let $`\nu`$ be an ergodic $`T_g`$-invariant probability measure on $`X`$ that is not concentrated on $`\widehat B`$. The sets $`E_a^\circ`$ are invariant, so $`\nu(E_a^\circ)=1`$ for some $`a`$. The coordinate $`x`$ is invariant under $`T_g`$, so it is constant almost surely. The set $`\{N_a(b)=\infty\}`$ is invariant, so it has measure $`0`$ or $`1`$. If it has measure $`0`$, then $`y`$ is determined by $`b`$ and $`x`$. If it has measure $`1`$, then the coordinate $`y`$ is invariant and constant almost surely. In both cases the projection $`(b,x,y)\mapsto b`$ is injective on a Borel set of full measure. So $`\nu`$ has the same entropy as its image, a $`g`$-invariant measure on $`B`$, and $`h_\nu(T_g)\le F(g)`$. The claim follows from the variational principle. $`\square`$

## 7. All continuous self-maps

For $`a\in I`$ let $`\rho_a:X\to\overline K_a`$ be the map with $`\rho_a=\kappa_a(x)`$ at the points $`(b,x,y)`$ of $`E_a^\circ`$ and $`\rho_a=\ast_a`$ elsewhere. It is continuous, since it is induced by the map $`Z\to\overline K_a`$ that is $`\kappa_a(x)`$ on the open and closed set $`E_a`$ and $`\ast_a`$ elsewhere.

**Lemma 9.** Let $`a\in I`$ and let $`\varphi:K_a\to X`$ be continuous. Then $`\varphi`$ is constant, or $`\varphi=\phi_{a,b}`$ for some $`b\in B`$ with $`N_a(b)<\infty`$.

*Proof.* By Lemma 6 every map $`\rho_{a'}\circ\varphi`$ is constant, except that possibly $`\rho_a\circ\varphi=\kappa_a`$.

*Case 1: $`\rho_a\circ\varphi=\kappa_a`$.* Then $`\varphi`$ maps $`K_a\setminus\{p_a,q_a\}`$ into $`E_a^\circ`$, and $`\varphi(x)=(b(x),x,y(x))`$ there with continuous functions $`b(x)`$ and $`y(x)`$. The set $`K_a\setminus\{p_a,q_a\}`$ is connected and $`B`$ is zero-dimensional, so $`b(x)=b`$ is constant. Suppose $`N_a(b)=\infty`$. By (6) we have $`y(x)\in L`$, $`y(x)=y_0`$ near $`p_a`$ and $`y(x)=y_1`$ near $`q_a`$. So $`y`$ extends to a continuous map $`K_a\to L`$ with the two values $`y_0\ne y_1`$. This contradicts (4). So $`N_a(b)<\infty`$, and by (6) $`\varphi=\phi_{a,b}`$ on the dense set $`K_a\setminus\{p_a,q_a\}`$, hence everywhere.

*Case 2: all $`\rho_{a'}\circ\varphi`$ are constant.* If $`\varphi(K_a)\subset\widehat B`$, then $`\varphi`$ is constant because $`B`$ is zero-dimensional. Otherwise $`\varphi(K_a)`$ meets some $`E_{a'}^\circ`$. Then $`\rho_{a'}\circ\varphi`$ is constant with a value other than $`\ast_{a'}`$, so $`\varphi(K_a)\subset E_{a'}^\circ`$ and the coordinate $`x`$ is constant on $`\varphi(K_a)`$. The coordinate $`b`$ is constant since $`B`$ is zero-dimensional. If $`N_{a'}(b)<\infty`$, then $`y`$ is constant by (6). If $`N_{a'}(b)=\infty`$, then $`y`$ gives a continuous map $`K_a\to L`$, which is constant by (4). $`\square`$

**Proposition 10.** Every continuous map $`T:X\to X`$ is constant or equal to $`T_c`$ for some $`c\in G`$.

*Proof.* Let $`T`$ be continuous. For $`a\in I`$ and $`g\in G_0`$ let $`\varepsilon_a(g)=0`$ if $`T\circ\phi_{a,gz}`$ is constant and $`\varepsilon_a(g)=1`$ otherwise. By Lemma 9:

> (8) If $`\varepsilon_a(g)=1`$, then there is $`b\in B`$ with $`N_a(b)<\infty`$, $`T\circ\phi_{a,gz}=\phi_{a,b}`$, $`T(\widehat{gz})=\hat b`$ and $`T(\widehat{agz})=\widehat{ab}`$. If $`\varepsilon_a(g)=0`$, then $`T(\widehat{gz})=T(\widehat{agz})`$.

*Step 1: squares.* Let $`g\in G_0`$ and $`j\ge1`$, and write $`e=e_j`$, $`e'=e_{j+1}`$, $`d=e+e'`$. We claim that the five numbers

```math
\delta_1=\varepsilon_e(g),\quad\delta_2=\varepsilon_{e'}(g+e),\quad\delta_3=\varepsilon_{e'}(g),\quad\delta_4=\varepsilon_e(g+e'),\quad\delta_5=\varepsilon_d(g)
```

are equal. They belong to the edges between the four points $`\widehat{gz}`$, $`\widehat{(g+e)z}`$, $`\widehat{(g+e')z}`$, $`\widehat{(g+d)z}`$. Suppose at least one of them is $`1`$. By (8) two of the four points are mapped into $`\widehat B`$, and again by (8) all four are. Let $`T(\widehat{gz})=\hat w`$ with $`w\in B`$. Following the three ways from $`\widehat{gz}`$ to $`\widehat{(g+d)z}`$ we get from (8) that $`T(\widehat{(g+d)z})=\hat v`$ with

```math
v=(\delta_1e+\delta_2e')w=(\delta_3e'+\delta_4e)w=(\delta_5d)w. \tag{9}
```

The images of the four points have the form $`\widehat{hw}`$ with $`h\in\{0,e,e',d\}`$. So for each $`i`$ their $`i`$-th coordinates $`\pi_i`$ are all finite or all infinite.

Suppose $`\pi_j(w)=\infty`$. Then $`N_e=N_d=\infty`$ at the four images, and (8) gives $`\delta_1=\delta_4=\delta_5=0`$. By (9) $`v=w=(\delta_2e')w=(\delta_3e')w`$. If $`\pi_{j+1}(w)`$ is finite, this gives $`\delta_2=\delta_3=0`$. If $`\pi_{j+1}(w)=\infty`$, then $`N_{e'}=\infty`$ at the four images and again $`\delta_2=\delta_3=0`$. So all five numbers are $`0`$, a contradiction. In the same way $`\pi_{j+1}(w)=\infty`$ is impossible. So both coordinates are finite. Comparing the coordinates $`\pi_j`$ and $`\pi_{j+1}`$ in (9) we get $`\delta_1=\delta_4=\delta_5`$ and $`\delta_2=\delta_3=\delta_5`$. So all five numbers are $`1`$. This proves the claim.

*Step 2: all $`\varepsilon_a(g)`$ are equal.* By Step 1, $`\varepsilon_{e_j}(g)=\varepsilon_{e_j+e_{j+1}}(g)=\varepsilon_{e_{j+1}}(g)`$ for all $`j`$. So $`\varepsilon_a(g)=\varepsilon(g)`$ does not depend on $`a`$. Again by Step 1, $`\varepsilon(g+e_j)=\varepsilon_{e_{j+1}}(g+e_j)=\varepsilon(g)`$ for all $`j\ge1`$ and all $`g\in G_0`$. So $`\varepsilon`$ is constant on $`G_0`$.

*Step 3.* If $`\varepsilon=0`$, then $`T`$ is constant on every set $`\phi_{a,gz}(K_a)`$, hence on their connected union $`X_0`$, hence on $`X`$.

Let $`\varepsilon=1`$. By (8) $`T(\hat z)=\hat w`$ with $`N_a(w)<\infty`$ for all $`a\in I`$. So all coordinates of $`c=\pi(w)`$ are finite, $`c\in G`$, and $`w=cz`$ by Lemma 3. If $`T(\widehat{gz})=\widehat{gcz}`$ for some $`g\in G_0`$, then (8) gives $`T(\widehat{(g+e_j)z})=\widehat{(g+e_j)cz}`$ for all $`j`$, and, applied to $`g-e_j`$, also $`T(\widehat{(g-e_j)z})=\widehat{(g-e_j)cz}`$. So $`T(\widehat{gz})=\widehat{gcz}`$ for all $`g\in G_0`$. By (8) and (7)

```math
T\circ\phi_{a,gz}=\phi_{a,gcz}=T_c\circ\phi_{a,gz}\qquad(a\in I,\ g\in G_0).
```

So $`T=T_c`$ on the dense set $`X_0`$, and $`T=T_c`$. $`\square`$

**End of the proof of Theorem 1.** The constant maps have entropy $`0`$. By Propositions 8 and 10 and by (1),

```math
\mathrm{Ent}(X)=\{0\}\cup F(G)=A .
```

The space $`X`$ has more than one point, so constant maps are not homeomorphisms, and $`\mathrm{Homeo}(X)=\{T_g:g\in G\}`$. So $`\mathrm{Ent}_{\mathrm h}(X)=F(G)=A`$. Hence 3 implies 1 and 2, with the same continuum $`X`$. $`\blacksquare`$

## 8. Remarks

1. The theorem uses three known results as they stand: the Jewett–Krieger theorem, the variational principle, and the existence of an arc-like Cook continuum.

2. The third coordinate $`y`$ in the edges is needed for maps that are not injective. Without it the space may have continuous self-maps that send $`\hat z`$ to a point $`\hat b`$ with infinite coordinates $`\pi_i(b)`$, and their entropies are not controlled.

3. The questions are about single spaces. The theorem does not say which sets occur for spaces of a given kind, such as one-dimensional continua or manifolds.
