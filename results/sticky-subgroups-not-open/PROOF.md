# A commensurated subgroup that is infinite and not open

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. The question and the answer

A *t.d.l.c. group* is a totally disconnected, locally compact Hausdorff group. Let $`\mathcal S`$ be the class of all t.d.l.c. groups that are non-discrete, compactly generated and topologically simple.

Let $`U`$ be a profinite group. An *envelope* of $`U`$ is a t.d.l.c. group that contains $`U`$ as an open subgroup. Suppose that no nontrivial element of $`U`$ has an open centraliser in $`U`$. The abstract commensurator $`\mathrm{Comm}(U)`$ is the group of all isomorphisms between open subgroups of $`U`$, where two of them are identified if they agree on an open subgroup. It contains $`U`$ as the group of inner automorphisms. Barnea, Ershov and Weigel ([*Abstract commensurators of profinite groups*](https://arxiv.org/abs/0810.2060), Trans. Amer. Math. Soc. 363 (2011)) call a closed subgroup $`N`$ of $`U`$ *sticky* if $`N\cap gNg^{-1}`$ has finite index in $`N`$ and in $`gNg^{-1}`$ for all $`g\in\mathrm{Comm}(U)`$. They ask:

> [Question 3](https://arxiv.org/pdf/0810.2060#page=16). Let $`G`$ be a profinite group with a compactly generated topologically simple envelope. Is it true that every infinite sticky subgroup of $`G`$ is open?

**Theorem 1.** No. For every prime $`p`$ there are a second countable group $`G\in\mathcal S`$, a compact open subgroup $`W`$ of $`G`$ and a closed normal subgroup $`W_0`$ of $`W`$ such that $`W_0`$ is infinite and sticky in $`W`$ and $`W/W_0\cong\mathbb Z_p`$.

The group $`G`$ is explicit. The proof also gives new examples for two problems of Caprace and Monod ([*Future directions in locally compact groups*](https://arxiv.org/pdf/1801.05187#page=3), Problems 5.3 and 5.4).

**Theorem 2.** Let $`G`$, $`W`$ and $`W_0`$ be the groups constructed below.

1. $`G`$ has a dense normal subgroup $`S`$ with $`G/S\cong\mathbb Z_p/\mathbb Z`$, and every nontrivial normal subgroup of $`G`$ contains $`S`$.
2. $`S`$ has a group topology in which $`W_0`$ is a compact open subgroup. With this topology $`S`$ is second countable, belongs to $`\mathcal S`$ and is simple as an abstract group, and the group $`\mathrm{Inn}(S)`$ of inner automorphisms is not closed in $`\mathrm{Aut}(S)`$ for the Braconnier topology.

**Idea.** Neretin's groups consist of maps of a tree that preserve all but finitely many edges. We use a rooted tree in which every vertex has infinitely many children. The children of a vertex are indexed by a set on which a noncompact group $`A`$ acts, and $`A`$ has a quotient $`\mathbb Z_p`$. An element of $`G`$ acts on the children of a vertex $`x`$ by an element of $`A`$, up to finitely many exceptions. The image $`c(x)\in\mathbb Z_p`$ of this element is the same for almost all pairs of neighbours, and it may jump by integers at finitely many edges. The group $`W`$ consists of tree automorphisms for which $`c`$ is constant, and $`W_0`$ is given by $`c=0`$. Conjugation by $`G`$ does not change the constant $`c`$ of an element of $`W`$ close to 1. This is why $`W_0`$ is commensurated by $`G`$. It is commensurated by all of $`\mathrm{Comm}(W)`$ because it can be recognised by its elements of finite order.

**Relation to earlier work.** Pezzullo constructed a group in $`\mathcal S`$ with a proper dense normal subgroup ([preprint](https://hexagonmath.org/abs/2612.03077), 16 December 2026), which answers Problem 5.3. Section 10.2 of that paper also gives an infinite compact subgroup that is not open and is commensurated by the whole group. That does not answer Question 3, because sticky subgroups have to be commensurated by the larger group $`\mathrm{Comm}(U)`$. An earlier proof of Problem 5.4 appears in [issue 3571](https://github.com/1337isnot1337/solved-conjectures/issues/3571). The construction here is different from both and does not use them.

**Conventions.** $`\mathbb N=\{0,1,2,\dots\}`$, maps are composed from right to left, and $`[a,b]=aba^{-1}b^{-1}`$.

## 2. The local group

Let $`K=\mathbb F_p((t))`$, $`\mathcal O=\mathbb F_p[[t]]`$ and $`u=1+t`$. The map $`a\mapsto u^a`$ is a continuous homomorphism $`\mathbb Z_p\to\mathcal O^\times`$. It is injective, because $`u^{p^kb}=(1+t^{p^k})^b\in1+bt^{p^k}+t^{p^k+1}\mathcal O`$ for $`b\in\mathbb Z_p\setminus p\mathbb Z_p`$.

Let $`\Pi`$ be the group of all monomial $`3\times3`$ matrices over $`K`$ whose nonzero entries are $`t^{k_1},t^{k_2},t^{k_3}`$ with $`k_1+k_2+k_3=0`$. It is the semidirect product of the group $`\Delta\cong\mathbb Z^2`$ of its diagonal matrices and the group $`\mathfrak S_3`$ of permutation matrices. Let $`A`$ be the group of all maps

```math
v\mapsto u^a\,\pi v+b\qquad(a\in\mathbb Z_p,\ \pi\in\Pi,\ b\in K^3)
```

of $`K^3`$, with the topology of $`\mathbb Z_p\times\Pi\times K^3`$, where $`\Pi`$ is discrete. This is a t.d.l.c. group. Sending the above map to $`a`$ defines a continuous homomorphism $`\kappa:A\to\mathbb Z_p`$. (The number $`a`$ is determined by $`u^a\pi`$, because the only power of $`t`$ in $`1+t\mathcal O`$ is 1.) Let $`A_0=\ker\kappa`$. Let $`o=\mathcal O^3`$ and let $`\mathcal B`$ be the set of all *boxes* $`\pi o+b`$ with $`\pi\in\Pi`$, $`b\in K^3`$. The set $`\mathcal B`$ is countable, and $`A`$ acts on it. The stabiliser of $`o`$ is

```math
P=\{v\mapsto u^a\sigma v+b:\ a\in\mathbb Z_p,\ \sigma\in\mathfrak S_3,\ b\in\mathcal O^3\}.
```

Put $`P_0=P\cap A_0`$ and let $`\mu\in P`$ be the map $`v\mapsto uv`$, so that $`\kappa(\mu)=1`$ and $`\mu^a`$ is $`v\mapsto u^av`$.

**Lemma 3.** (a) $`P`$ is compact and open in $`A`$, $`\kappa(P)=\mathbb Z_p`$, $`A_0`$ acts transitively on $`\mathcal B`$, and the orbits of $`P`$ on $`\mathcal B`$ are finite.

(b) An element of $`A`$ that fixes all but finitely many boxes is trivial.

(c) $`A_0`$ is generated by $`P_0`$ and a finite set. It is also generated by the conjugates of $`P_0`$ in $`A_0`$.

(d) Every element of $`P_0`$ has finite order, and every element of finite order of $`A`$ lies in $`A_0`$.

*Proof.* (a) This is clear, since stabilisers of boxes are open.

(b) Let $`g(v)=u^a\pi v+b`$ be such an element. For each $`\delta\in\Delta`$ the set $`\mathcal B`$ contains infinitely many translates of $`\delta o`$, and $`g`$ fixes all but finitely many of them. So $`\pi\delta o=\delta o`$ for all $`\delta\in\Delta`$. This forces $`\pi=1`$. Then $`(u^a-1)x+b\in\delta o`$ for all $`\delta`$ and all $`x`$ outside finitely many cosets of $`\delta o`$. If $`a\ne0`$, then multiplication by $`u^a-1`$ is an invertible linear map of $`K^3`$, and the set of all $`x`$ with $`(u^a-1)x+b\in\delta o`$ is compact, a contradiction. So $`a=0`$, and $`b\in\bigcap_\delta\delta o=0`$.

(c) The group generated by $`P_0`$ and $`\Pi`$ contains the translations by all $`\delta\mathcal O^3`$, so it is $`A_0`$, and $`\Pi`$ is finitely generated. Let $`N`$ be the normal subgroup of $`A_0`$ generated by $`P_0`$. It contains all translations and $`\mathfrak S_3`$. Write elements of $`\Delta`$ as triples $`(k_1,k_2,k_3)`$. The commutators of $`(1,0,-1)`$ with the transposition of the first two coordinates are $`\pm(1,-1,0)`$. With $`\mathfrak S_3`$ this gives all of $`\Delta`$. So $`N=A_0`$.

(d) For $`g\in P_0`$ the power $`g^6`$ is a translation, and $`pK^3=0`$. The group $`\mathbb Z_p`$ is torsion-free. $`\square`$

## 3. The tree and the groups $`W`$ and $`G`$

Let $`I=\mathcal B\sqcup\mathbb N`$. The elements of $`I`$ are called *letters*. The group $`A`$ acts on $`I`$, trivially on $`\mathbb N`$. Let $`X`$ be the set of all finite words in the alphabet $`I`$, with the empty word $`\varnothing`$, and let $`T_x=xX`$ be the set of words with prefix $`x`$. Two words are *incomparable* if none of them is a prefix of the other. We regard $`X`$ as a rooted tree in which $`xi`$, $`i\in I`$, are the children of $`x`$. A set of words is *prefix-closed* if it contains all prefixes of its elements.

**The group $`G`$.** Let $`G`$ be the set of all permutations $`g`$ of $`X`$ for which there are functions $`m_g:X\to A`$ and $`n_g:X\to\mathbb Z`$ such that the following holds with $`c_g=\kappa\circ m_g:X\to\mathbb Z_p`$.

- (G1) $`g(xi)=g(x)\,(m_g(x)i)`$ for all but finitely many $`(x,i)\in X\times\mathcal B`$, and $`g(xj)=g(x)\,(j+n_g(x))`$ for all but finitely many $`(x,j)\in X\times\mathbb N`$.
- (G2) $`m_g(x)\in P`$ and $`n_g(x)=0`$ for all but finitely many $`x\in X`$.
- (G3) $`c_g(xi)=c_g(x)`$ for all but finitely many $`(x,i)\in X\times I`$, and $`c_g(x)-c_g(y)\in\mathbb Z`$ for all $`x,y\in X`$.

By (G1) and Lemma 3(b), $`g`$ determines $`m_g`$ and $`n_g`$. We call $`m_g(x)`$ the *label* of $`g`$ at $`x`$. A pair $`(x,i)\in X\times I`$ is *exceptional* for $`g`$ if the equation for it in (G1) or in (G3) fails. (For $`j+n_g(x)\lt0`$ it fails.) Let $`\lambda_{g,x}`$ be the partial map of $`I`$ that is $`m_g(x)`$ on $`\mathcal B`$ and $`j\mapsto j+n_g(x)`$ on $`\mathbb N`$, where this is defined. It is a bijection between cofinite subsets of $`I`$, and for all but finitely many $`x`$ it is a permutation of $`I`$.

**Lemma 4.** $`G`$ is a group, and

```math
m_{gh}(x)=m_g(h(x))\,m_h(x),\quad n_{gh}(x)=n_g(h(x))+n_h(x),\quad c_{gh}(x)=c_g(h(x))+c_h(x).\tag{1}
```

*Proof.* Let $`g,h\in G`$. If $`(x,i)`$ is not exceptional for $`h`$ and $`(h(x),\lambda_{h,x}(i))`$ is not exceptional for $`g`$, then $`gh(xi)=gh(x)\,(\lambda_{g,h(x)}\lambda_{h,x}(i))`$ and $`c_g(h(xi))=c_g(h(x))`$, $`c_h(xi)=c_h(x)`$. The map $`(x,i)\mapsto(h(x),\lambda_{h,x}(i))`$ is injective, so this holds for all but finitely many pairs. Hence $`gh\in G`$ with the functions in (1). For the inverse, all but finitely many pairs in $`X\times I`$ are of the form $`(g(x),\lambda_{g,x}(i))`$ with a non-exceptional pair $`(x,i)`$. For these $`g^{-1}(g(x)\lambda_{g,x}(i))=xi`$. So $`g^{-1}\in G`$ with $`m_{g^{-1}}(g(x))=m_g(x)^{-1}`$ and $`n_{g^{-1}}(g(x))=-n_g(x)`$. $`\square`$

**The group $`W`$.** Let $`W`$ be the set of all $`g\in G`$ with $`g(\varnothing)=\varnothing`$ that have no exceptional pairs, only labels in $`P`$, and $`n_g=0`$. Then $`c_g`$ is constant, and we write $`c_g\in\mathbb Z_p`$ also for its value. The elements of $`W`$ are automorphisms of the rooted tree $`X`$. Let $`W_0=\{g\in W:c_g=0\}`$. For every $`a\in\mathbb Z_p`$ and every function $`m:X\to P`$ with $`\kappa\circ m=a`$ there is exactly one $`g\in W`$ with $`m_g=m`$, given by

```math
g(i_1i_2\cdots i_r)=(m(\varnothing)i_1)(m(i_1)i_2)\cdots(m(i_1\cdots i_{r-1})i_r).
```

So $`W`$ is in bijection with the closed subspace $`\{m:\kappa\circ m\text{ constant}\}`$ of the compact space $`P^X`$. We give $`W`$ this compact topology. Since the orbits of $`P`$ on $`I`$ are finite, so are the orbits of $`W`$ on $`X`$. The topology is the topology of pointwise convergence on $`X`$, because the bijection from $`W`$ with the compact topology to $`W`$ with the topology of pointwise convergence is continuous. So $`W`$ is a second countable profinite group. The homomorphism $`g\mapsto c_g`$ from $`W`$ to $`\mathbb Z_p`$ is continuous and surjective, with kernel $`W_0`$. The group $`W_0`$ is infinite.

**Lemma 5.** For every $`g\in G`$ there is an open subgroup $`W_g`$ of $`W`$ such that $`gW_gg^{-1}\le W`$ and $`c_{gsg^{-1}}=c_s`$ for all $`s\in W_g`$. The map $`s\mapsto gsg^{-1}`$ from $`W_g`$ to $`W`$ is continuous.

*Proof.* Let $`R`$ be the finite set of all pairs $`(y,k)\in X\times I`$ that are not of the form $`(g(x),\lambda_{g,x}(i))`$ with a non-exceptional pair $`(x,i)`$. Choose a finite prefix-closed set $`D\subset X`$ that contains

- $`\varnothing`$ and $`g^{-1}(\varnothing)`$, and all $`x`$ with $`m_g(x)\notin P`$ or $`n_g(x)\ne0`$,
- $`x`$ and $`xi`$ for all exceptional pairs $`(x,i)`$, and $`g^{-1}(y)`$ and $`g^{-1}(yk)`$ for all $`(y,k)\in R`$.

Let $`W_g`$ be the set of all $`s\in W`$ that fix $`D`$ pointwise and are such that for all $`x\in D`$ the element $`m_g(x)m_s(x)m_g(x)^{-1}`$ lies in $`P`$ and fixes all $`k\in\mathcal B`$ with $`(g(x),k)\in R`$. By (1) this is an open subgroup of $`W`$.

Let $`s\in W_g`$ and $`s'=gsg^{-1}`$. For $`y\in X`$ and $`x=g^{-1}(y)`$ put

```math
m'(y)=m_g(s(x))\,m_s(x)\,m_g(x)^{-1}.
```

*$`m'(y)\in P`$.* If $`x\in D`$, then $`s(x)=x`$, and this holds by the choice of $`W_g`$. If $`x\notin D`$, then $`s(x)\notin D`$, and all three factors are in $`P`$. In both cases $`n_g(s(x))=n_g(x)`$.

*$`\kappa(m'(y))=c_s`$.* We need $`c_g(s(x))=c_g(x)`$. Let $`x_0`$ be the longest prefix of $`x`$ in $`D`$. The pairs on the path from $`x_0`$ to $`x`$ are not exceptional, because for an exceptional pair $`(x',i)`$ the word $`x'i`$ is in $`D`$. So $`c_g(x)=c_g(x_0)`$. Since $`s`$ is a tree automorphism that fixes $`D`$ pointwise, $`x_0`$ is also the longest prefix of $`s(x)`$ in $`D`$, and $`c_g(s(x))=c_g(x_0)`$.

*$`s'(yk)=s'(y)\,(m'(y)k)`$ for all $`k\in I`$.* Suppose first that $`(y,k)\notin R`$. Then $`k=\lambda_{g,x}(i)`$ for a non-exceptional pair $`(x,i)`$. The pair $`(s(x),m_s(x)i)`$ is not exceptional either. Otherwise $`s(x)`$ and $`s(xi)=s(x)(m_s(x)i)`$ would lie in $`D`$ and be fixed by $`s`$, and the pair would be equal to $`(x,i)`$. Hence

```math
s'(yk)=g(s(xi))=g\bigl(s(x)\,(m_s(x)i)\bigr)=s'(y)\,\bigl(\lambda_{g,s(x)}m_s(x)i\bigr)=s'(y)\,(m'(y)k).
```

For $`k\in\mathbb N`$ the last step uses $`n_g(s(x))=n_g(x)`$. Now let $`(y,k)\in R`$. Then $`x`$ and $`g^{-1}(yk)`$ are in $`D`$, so $`s'`$ fixes $`y`$ and $`yk`$. The element $`m'(y)=m_g(x)m_s(x)m_g(x)^{-1}`$ fixes $`k`$.

Moreover, $`s'(\varnothing)=\varnothing`$. So $`s'\in W`$ has the labels $`m'(y)`$, and $`c_{s'}=c_s`$. The map $`s\mapsto s'`$ is continuous for the topology of pointwise convergence. $`\square`$

By Lemma 5 and [Bourbaki, *General Topology*, Chapter III, §1.2](https://doi.org/10.1007/978-3-642-61701-0), $`G`$ has a unique group topology for which $`W`$ is an open subgroup with the given topology. With it $`G`$ is a t.d.l.c. group. Let

```math
S=\{g\in G:\ c_g(X)\subset\mathbb Z\},\qquad H=\{g\in G:\ c_g=0\}.
```

By (1) these are subgroups, $`H\cap W=W_0`$, and $`g\mapsto c_g(\varnothing)+\mathbb Z`$ is a homomorphism from $`G`$ onto $`\mathbb Z_p/\mathbb Z`$ with kernel $`S`$. Lemma 5 gives $`g(W_g\cap W_0)g^{-1}\le W_0`$. So $`S`$ and $`H`$ also have unique group topologies for which $`W_0`$ is a compact open subgroup. On $`H`$ this is the subspace topology of $`G`$, on $`S`$ it is finer than the subspace topology.

## 4. Some elements of $`G`$

- *Copies.* For $`h\in S`$ and $`x\in X`$ let $`h^x`$ be the permutation with $`h^x(xw)=x\,h(w)`$ for $`w\in X`$ that fixes all words outside $`T_x`$. Then $`h^x\in S`$, and $`h^x\in H`$ if $`h\in H`$. We write $`N^x=\{h^x:h\in N\}`$ for a subgroup $`N`$ of $`S`$.
- *Single labels.* For $`q\in A_0`$ and $`x\in X`$ let $`q_{[x]}\in H`$ be the permutation with $`q_{[x]}(xiw)=x(qi)w`$ for $`i\in I`$, $`w\in X`$ that fixes all other words. Its label at $`x`$ is $`q`$, and its other labels are trivial.
- *Swaps.* For incomparable words $`x,y`$ let $`\tau_{x,y}\in H`$ be the permutation that exchanges $`xw`$ and $`yw`$ for all $`w\in X`$ and fixes all other words. The only possible exceptional pairs are the two pairs that lead to $`x`$ and to $`y`$.
- *Class 1.* For $`x\in X`$ let $`z_x`$ be the permutation with $`z_x(xi_1\cdots i_r)=x(\mu i_1)\cdots(\mu i_r)`$ that fixes all words outside $`T_x`$. It has the label $`\mu`$ at all points of $`T_x`$ and the label 1 at all other points. So $`c_{z_x}`$ is 1 on $`T_x`$ and 0 elsewhere, and $`z_x\in S`$. Also $`z_\varnothing\in W\cap S`$ and $`c_{z_\varnothing}=1`$.

If $`h\in G`$ satisfies $`h(xw)=yw`$ for all $`w\in X`$, then

```math
h\,g^x\,h^{-1}=g^y,\qquad h\,q_{[x]}\,h^{-1}=q_{[y]},\qquad h\,z_x\,h^{-1}=z_y.\tag{2}
```

**Thompson's group.** Let $`\alpha,\beta:X\to X`$ be the injective maps

```math
\alpha(w)=0w,\qquad\beta(\varnothing)=\varnothing,\quad\beta(iw)=iw\ (i\in\mathcal B),\quad\beta(jw)=(j+1)w\ (j\in\mathbb N).
```

Then $`X=\alpha X\sqcup\beta X`$. For $`k\in\mathbb N`$ we have $`\beta^k\alpha(w)=kw`$. So the products of copies of $`\alpha`$ and $`\beta`$ are exactly the maps $`w\mapsto y\,\beta^n(w)`$ with $`y\in\mathbb N^*`$ and $`n\ge0`$, where $`\mathbb N^*\subset X`$ is the set of all words with letters in $`\mathbb N`$. Let $`V`$ be the set of all permutations $`g`$ of $`X`$ for which there are products $`\varphi_1,\dots,\varphi_r,\psi_1,\dots,\psi_r`$ of copies of $`\alpha,\beta`$ with

```math
X=\bigsqcup_k\varphi_kX=\bigsqcup_k\psi_kX,\qquad g\varphi_k=\psi_k\quad(1\le k\le r).
```

Since $`X=\alpha X\sqcup\beta X`$ with injective $`\alpha`$ and $`\beta`$, the group $`V`$ is Thompson's group $`V`$. It is infinite, finitely generated and simple ([Cannon, Floyd and Parry](https://doi.org/10.5169/seals-87877)). Let $`g\in V`$ map $`y\beta^n(w)`$ to $`y'\beta^{n'}(w)`$ for all $`w`$. Then $`g(y)=y'`$, $`g(yiw)=y'iw`$ for $`i\in\mathcal B`$ and $`g(yjw)=y'(j-n+n')w`$ for $`j\ge n`$. So $`g\in H`$, and all labels of $`g`$ are trivial. We use two elements of $`V`$:

```math
\rho:\ \alpha(w)\leftrightarrow\beta(w),\qquad f:\ \alpha(w)\mapsto\alpha\beta(w),\ \ \beta\alpha(w)\mapsto\alpha\alpha(w),\ \ \beta\beta(w)\mapsto\beta(w).
```

So $`\rho=\rho^{-1}`$, $`\rho(0)=\varnothing`$, $`\rho(0iw)=iw`$ for $`i\in\mathcal B`$ and $`\rho(0jw)=(j+1)w`$ for $`j\in\mathbb N`$. And $`f(0)=0`$, $`f(0iw)=0iw`$ for $`i\in\mathcal B`$, $`f(0jw)=0(j+1)w`$ for $`j\in\mathbb N`$.

Letters in $`\mathbb N`$ are fixed by $`A`$. Hence for $`q\in A_0`$ and $`w\in X`$

```math
\rho\,q_{[0]}\,\rho=q_{[\varnothing]},\qquad z_\varnothing=z_0\cdot\rho z_0\rho,\qquad z_0=f z_0f^{-1}\cdot z_{00}.\tag{3}
```

Indeed, let $`\bar\mu(i_1\cdots i_r)=(\mu i_1)\cdots(\mu i_r)`$. Then $`\bar\mu\beta=\beta\bar\mu`$. So $`\rho z_0\rho`$ is $`\bar\mu`$ on $`\beta X`$ and the identity on $`\alpha X`$, and $`fz_0f^{-1}`$ maps $`\alpha\beta(w)`$ to $`\alpha\beta(\bar\mu(w))`$ and is the identity outside $`\alpha\beta X=T_0\setminus T_{00}`$.

## 5. Compact generation

Let $`H_1`$ be the group of all $`g\in H`$ all of whose labels are trivial. It contains $`V`$ and all swaps.

**Lemma 6.** $`H_1`$ is generated by $`V`$ and the swaps $`\tau_{xi,xj}`$ with $`x\in X`$, $`i\in\mathcal B`$, $`j\in\mathbb N`$.

*Proof.* Let $`g\in H_1`$. Then $`g(xi)=g(x)i`$ for all non-exceptional $`(x,i)`$ with $`i\in\mathcal B`$ and $`g(xj)=g(x)(j+n_g(x))`$ for all non-exceptional $`(x,j)`$ with $`j\in\mathbb N`$.

*A move.* Let $`x\in X`$ and $`i\in\mathcal B`$. For all large $`j\in\mathbb N`$ the pair $`(x,j)`$ is not exceptional, and $`T_{xj}`$ contains no $`x'`$ with $`n_g(x')\ne0`$ and no $`x'`$ in an exceptional pair $`(x',i')`$. Then $`g(xjw)=g(x)(j+n)w`$ for all $`w\in X`$, where $`n=n_g(x)`$. Put $`q=g(x)i`$, $`y=g(x)(j+n)`$ and

```math
g'=\tau_{q,y}\,g\,\tau_{xi,xj}.
```

Then $`g'(x)=g(x)`$, and

```math
g'(xiw)=\tau_{q,y}(yw)=g'(x)\,iw,\qquad g'(xjw)=\tau_{q,y}(g(xiw))\qquad(w\in X).
```

So $`g'`$ has no exceptional pair in $`T_{xi}`$, the pair $`(x,i)`$ is not exceptional for $`g'`$, and $`n_{g'}=0`$ on $`T_{xi}`$. We claim that the other pairs behave as before: a pair $`(a,k)`$ with $`a\notin T_{xi}\cup T_{xj}`$ and $`(a,k)\ne(x,i),(x,j)`$ is exceptional for $`g'`$ only if it is exceptional for $`g`$, a pair $`(xjw,k)`$ is exceptional for $`g'`$ only if $`(xiw,k)`$ is exceptional for $`g`$, and $`n_{g'}(a)=n_g(a)`$, $`n_{g'}(xjw)=n_g(xiw)`$. To see this, let $`(b,k)`$ be a non-exceptional pair for $`g`$ with $`g(bk)=g(b)k'`$. Then $`\tau_{q,y}(g(b)k')=\tau_{q,y}(g(b))k'`$ unless $`g(b)k'\in\{q,y\}`$. In this case $`g(b)=g(x)`$ and $`b=x`$, and $`k'=i`$ or $`k'=j+n`$, so $`k=i`$ or $`k=j`$. These pairs $`(b,k)`$ were excluded.

*Step 1.* Suppose that some pair $`(x,i)`$ with $`i\in\mathcal B`$ is exceptional for $`g`$. By the claim, $`g'`$ has fewer exceptional pairs with second entry in $`\mathcal B`$. (The pair $`(x,j)`$ can be exceptional for $`g'`$, but $`j\in\mathbb N`$.) We repeat this and may assume that no pair in $`X\times\mathcal B`$ is exceptional for $`g`$.

*Step 2.* Let $`Z`$ be the finite set of all $`x\in X`$ that occur in an exceptional pair $`(x,j)`$ or have $`n_g(x)\ne0`$. Suppose that $`Z\not\subset\mathbb N^*`$. Then some element of $`Z`$ is of the form $`xiw_0`$ with $`x\in\mathbb N^*`$ and $`i\in\mathcal B`$. We make the move with these $`x`$ and $`i`$. Here $`(x,i)`$ is not exceptional, so $`g(xi)=q`$ and $`g'(xj)=y=g'(x)(j+n)`$. So $`(x,j)`$ is not exceptional for $`g'`$. By the claim no pair in $`X\times\mathcal B`$ is exceptional for $`g'`$, and the set $`Z`$ for $`g'`$ is contained in the set that we get from the one for $`g`$ by replacing each element $`xiw`$ by $`xjw`$. The total number of letters from $`\mathcal B`$ in the elements of $`Z`$ decreases. We repeat this and may assume that $`Z\subset\mathbb N^*`$.

*Step 3.* Now we show that $`g\in V`$. Choose a finite prefix-closed set $`D\subset\mathbb N^*`$ that contains $`\varnothing`$, $`Z`$ and the words $`xj`$ for all exceptional pairs $`(x,j)`$, such that for each $`x\in D`$ the set $`\{j\in\mathbb N:xj\in D\}`$ is of the form $`\{0,\dots,k_x-1\}`$ with $`k_x+n_g(x)\ge0`$. Then $`X`$ is the disjoint union of the sets $`x\beta^{k_x}(X)`$ with $`x\in D`$, and

```math
g\bigl(x\,\beta^{k_x}(w)\bigr)=g(x)\,\beta^{k_x+n_g(x)}(w)\qquad(x\in D,\ w\in X).
```

It remains to show that $`g(x)\in\mathbb N^*`$ for $`x\in D`$. Otherwise $`g(x)=y_1iy_2`$ with $`i\in\mathcal B`$. Let $`a=g^{-1}(y_1)`$. Since $`(a,i)`$ is not exceptional, $`g(ai)=y_1i`$. As $`Z\subset\mathbb N^*`$, there is no element of $`Z`$ in $`T_{ai}`$, so $`g(aiw)=y_1iw`$ for all $`w\in X`$. Hence $`x=aiy_2\notin\mathbb N^*`$, a contradiction. $`\square`$

**Lemma 7.** (a) $`H`$ is generated by $`W_0`$, $`V`$, $`\tau_{0,o}`$ and $`\{q_{[\varnothing]}:q\in A_0\}`$.

(b) $`S`$ is generated by $`H`$ and $`z_0`$, and $`G`$ is generated by $`S`$ and $`W`$.

(c) The locally compact groups $`H`$, $`S`$ (both with $`W_0`$ open) and $`G`$ are compactly generated and second countable.

(d) For all $`x,y\in X\setminus\{\varnothing\}`$ there is $`h\in H_1`$ with $`h(xw)=yw`$ for all $`w\in X`$.

*Proof.* (a) Let $`H'`$ be the group generated by these elements. It contains $`\tau_{0,i}`$ for all $`i\in I\setminus\{0\}`$. For $`i\in\mathbb N`$ this element is in $`V`$, and for $`i\in\mathcal B`$ choose $`q\in A_0`$ with $`qo=i`$. Then $`\tau_{0,i}=q_{[\varnothing]}\tau_{0,o}q_{[\varnothing]}^{-1}`$.

*For each $`x\ne\varnothing`$ there is $`h\in H'\cap H_1`$ with $`h(xw)=0w`$ for all $`w`$.* We use induction on the length of $`x`$. If $`x=i`$ is a letter, take $`h=1`$ or $`h=\tau_{0,i}`$. If $`x=ikx'`$ with letters $`i,k`$, then this element $`h`$ for the letter $`i`$ satisfies $`h(xw)=0kx'w`$, and $`\rho h(xw)=kx'w`$ or $`(k+1)x'w`$. This prefix is shorter than $`x`$. This also proves (d).

*$`H_1\le H'`$.* By Lemma 6 we need $`\tau_{xi,xj}\in H'`$ for $`i\in\mathcal B`$, $`j\in\mathbb N`$. For $`x=\varnothing`$ we have $`\tau_{i,j}=\tau_{0,i}\tau_{0,j}\tau_{0,i}`$ if $`j\ne0`$. For $`x\ne\varnothing`$ choose $`h`$ as above. Then $`\rho h\,\tau_{xi,xj}\,(\rho h)^{-1}=\rho\tau_{0i,0j}\rho=\tau_{i,j+1}`$.

*$`q_{[x]}\in H'`$ for $`q\in A_0`$ and $`x\in X`$.* This follows from (2), (3) and the statement on $`h`$.

*$`H\le H'`$.* Let $`h\in H`$ and let $`x`$ be a word with $`m_h(x)\notin P_0`$. Put $`q=m_h(x)^{-1}`$. By (1) the label of $`hq_{[x]}`$ at $`v`$ is $`m_h(q_{[x]}(v))`$ for $`v\ne x`$, and at $`x`$ it is 1. So $`hq_{[x]}`$ has fewer labels outside $`P_0`$ than $`h`$. Hence we may assume that all labels of $`h`$ are in $`P_0`$. There is an element $`s\in W_0`$ with $`m_s(v)=m_h(s(v))^{-1}`$ for all $`v\in X`$. We define these labels by induction on the length of $`v`$, because $`s(v)`$ depends only on the labels at proper prefixes of $`v`$. By (1) all labels of $`hs`$ are trivial. So $`hs\in H_1`$.

(b) By (2) and (d) all $`z_x`$ with $`x\ne\varnothing`$ are in the group generated by $`H`$ and $`z_0`$, and so is $`z_\varnothing`$ by (3). Let $`g\in G`$. Suppose that $`(x,i)`$ is a pair with $`k:=c_g(xi)-c_g(x)\ne0`$. By (G3) there are only finitely many such pairs, and $`k\in\mathbb Z`$. Let $`g'=gz_{xi}^{-k}`$. By (1)

```math
c_{g'}(v)=c_g(z_{xi}^{-k}(v))-k\ \ (v\in T_{xi}),\qquad c_{g'}(v)=c_g(v)\ \ (v\notin T_{xi}).
```

Since $`z_{xi}^{-k}`$ fixes $`xi`$ and acts on $`T_{xi}`$ as a tree automorphism, $`g'`$ has one such pair less than $`g`$. So we may assume that $`c_g`$ is constant. If $`g\in S`$, then $`c_g=k\in\mathbb Z`$ and $`gz_\varnothing^{-k}\in H`$. In general there is $`s\in W`$ with $`c_s=c_g`$, and $`gs^{-1}\in H`$.

(c) By Lemma 3(c), $`A_0`$ is generated by $`P_0`$ and a finite set, and $`q_{[\varnothing]}\in W_0`$ for $`q\in P_0`$. So the three groups are generated by $`W_0`$ or $`W`$ and finitely many elements. A compactly generated locally compact group with a second countable open subgroup is second countable. $`\square`$

## 6. Simplicity

**Lemma 8.** Let $`N`$ be a nontrivial normal subgroup of $`H`$, of $`S`$ or of $`G`$. Then there is $`x\in X\setminus\{\varnothing\}`$ with $`[a,b]\in N`$ for all $`a,b\in H^x`$.

*Proof.* Let $`g\in N`$ and $`v\in X`$ with $`g(v)\ne v`$. For all large $`j\in\mathbb N`$ no element of $`T_{vj}`$ occurs in an exceptional pair, the pair $`(v,j)`$ is not exceptional, and all $`w\in T_{vj}`$ have $`n_g(w)=0`$ and $`m_g(w)\in P`$. Then $`g(T_{vj})=T_{g(v)j'}`$ with $`j'=j+n_g(v)`$. We choose $`j`$ such that $`j`$ and $`j'`$ do not occur as letters in $`v`$ or $`g(v)`$. Then $`x=vj`$ and $`g(v)j'`$ are incomparable. So $`g(T_x)\cap T_x=\emptyset`$. Let $`a,b\in H^x`$. The element $`a'=ga^{-1}g^{-1}`$ is the identity outside $`g(T_x)`$. So it commutes with $`a`$ and $`b`$. We have $`aa'=(aga^{-1})g^{-1}\in N`$, and therefore $`[a,b]=[aa',b]\in N`$. $`\square`$

**Proposition 9.** $`H`$ is simple as an abstract group.

*Proof.* Let $`N\ne1`$ be a normal subgroup of $`H`$, and let $`x`$ be as in Lemma 8. The group $`V`$ is perfect, so $`V^x\le N`$. By Lemma 7(d) and (2), $`V^0\le N`$. The group $`V^0`$ consists of the maps $`\alpha(w)\mapsto\alpha(h(w))`$, $`\beta(w)\mapsto\beta(w)`$ with $`h\in V`$. So $`1\ne V^0\le V\cap N`$, and $`V\le N`$ because $`V`$ is simple.

*$`W_0\le N`$.* Let $`s\in W_0`$. Let $`\hat s`$ be the permutation with $`\hat s(0jw)=0j\,s(w)`$ for all $`j\in\mathbb N`$, $`w\in X`$ that fixes all other words. It is an element of $`W_0`$. By the formulas for $`f`$ we have $`f\hat sf^{-1}(0(j+1)w)=0(j+1)s(w)`$ for $`j\in\mathbb N`$, and $`f\hat sf^{-1}`$ fixes all other words. So

```math
s^{00}=\hat s\cdot(f\hat sf^{-1})^{-1}=[\hat s,f]\in N,
```

because $`f\in V\le N`$. By Lemma 7(d) and (2), $`s^0\in N`$. Hence $`N`$ contains $`W_0^0`$ and $`\rho W_0^0\rho`$. The element $`\rho s^0\rho`$ is the identity on $`T_0`$ and maps $`\beta(w)`$ to $`\beta(s(w))`$. If $`r`$ is any element of $`W_0`$ that is the identity on $`T_0`$, then $`r=\rho s^0\rho`$ for the element $`s\in W_0`$ with $`\beta s=r\beta`$. Its labels are $`m_s(w)=m_r(\beta(w))`$. Finally, every element of $`W_0`$ fixes the letter 0, so it is the product of an element of $`W_0^0`$ and an element of $`W_0`$ that is the identity on $`T_0`$. So $`W_0\le N`$.

*The other generators.* $`\tau_{0,o}=\tau_{1,o}\tau_{0,1}\tau_{1,o}`$ is conjugate to $`\tau_{0,1}\in V`$. For $`q\in P_0`$ we have $`q_{[\varnothing]}\in W_0\le N`$. The map $`q\mapsto q_{[\varnothing]}`$ is a homomorphism on $`A_0`$, and $`A_0`$ is generated by the conjugates of $`P_0`$. So $`q_{[\varnothing]}\in N`$ for all $`q\in A_0`$. By Lemma 7(a), $`N=H`$. $`\square`$

**Proposition 10.** Every nontrivial normal subgroup of $`G`$ contains $`S`$, and $`S`$ is simple as an abstract group.

*Proof.* Let $`N\ne1`$ be a normal subgroup of $`G`$ or of $`S`$. By Proposition 9, $`H`$ is perfect. By Lemma 8 some $`H^x`$ is contained in $`N`$. So $`N\cap H\ne1`$, and $`H\le N`$ by Proposition 9. By Lemma 7(d) and (2) there is $`h\in H`$ with $`z_{00}=hz_0h^{-1}`$. So (3) says

```math
z_0=(f z_0f^{-1})(hz_0h^{-1})\qquad(f,h\in H\le N).
```

Modulo $`N`$ this is $`z_0=z_0^2`$. Hence $`z_0\in N`$, and $`S\le N`$ by Lemma 7(b). $`\square`$

## 7. Proof of the theorems

*$`G\in\mathcal S`$ and Theorem 2(1).* The group $`G`$ is non-discrete and compactly generated. The subgroup $`S\cap W`$ contains $`W_0`$ and all powers of $`z_\varnothing`$. Its image in $`W/W_0\cong\mathbb Z_p`$ contains $`\mathbb Z`$, so $`S\cap W`$ is dense in $`W`$. Since $`G=SW`$, the group $`S`$ is dense in $`G`$. By Proposition 10 a nontrivial closed normal subgroup of $`G`$ contains $`S`$ and is equal to $`G`$. So $`G`$ is topologically simple. In Section 3 we saw that $`S`$ is normal and $`G/S\cong\mathbb Z_p/\mathbb Z`$.

*Theorem 2(2).* With $`W_0`$ open, $`S`$ is non-discrete, compactly generated, second countable and abstractly simple, so $`S\in\mathcal S`$. Let $`s_m=z_\varnothing^{p^m}\in S\cap W`$. The labels of $`s_m`$ are all equal to $`\mu^{p^m}`$. So $`s_m\to1`$ in $`W`$. We claim that $`gs_mg^{-1}s_m^{-1}\to1`$ and $`gs_m^{-1}g^{-1}s_m\to1`$ in $`S`$, uniformly for $`g`$ in compact subsets of $`S`$. Every compact subset is covered by finitely many cosets $`gW_0`$. For fixed $`g\in S`$ and large $`m`$ we have $`s_m\in W_g`$. By Lemma 5, $`gs_mg^{-1}\in W`$ converges to 1 in $`W`$ and has the same value of $`c`$ as $`s_m`$. So $`gs_mg^{-1}s_m^{-1}`$ lies in $`W_0`$ and converges to 1 there. The same holds for $`s_m^{-1}`$. For $`r\in W_0`$ we have

```math
gr\,s_m\,(gr)^{-1}s_m^{-1}=g\,(rs_mr^{-1}s_m^{-1})\,g^{-1}\cdot g s_mg^{-1}s_m^{-1}.
```

The elements $`rs_mr^{-1}s_m^{-1}`$ lie in $`W_0`$ and converge to 1 uniformly in $`r`$, because the action of the compact group $`W`$ on $`W_0`$ by conjugation is continuous. This proves the claim. So the inner automorphisms $`\mathrm{Ad}(s_m)`$ converge to the identity in $`\mathrm{Aut}(S)`$ in the Braconnier topology, which is the topology of uniform convergence on compact sets for automorphisms and their inverses.

Suppose that $`\mathrm{Inn}(S)`$ is closed in $`\mathrm{Aut}(S)`$. Since $`S`$ is second countable, $`\mathrm{Aut}(S)`$ is a Polish group ([Caprace and Monod, *Decomposing locally compact groups into simple pieces*](https://arxiv.org/pdf/0811.4101#page=18), Appendix I). So $`\mathrm{Inn}(S)`$ is a Polish group, and the continuous bijective homomorphism $`\mathrm{Ad}:S\to\mathrm{Inn}(S)`$ is a homeomorphism by the open mapping theorem. But $`\mathrm{Ad}(s_m)\to1`$, while $`s_m\notin W_0`$ for all $`m`$ because $`c_{s_m}=p^m\ne0`$. This is a contradiction.

*Theorem 1.* $`G`$ is second countable and contains $`W`$ as an open subgroup. So it is a compactly generated topologically simple envelope of $`W`$. By [Theorem 4.8 of Barnea, Ershov and Weigel](https://arxiv.org/pdf/0810.2060#page=15) no nontrivial element of $`W`$ has an open centraliser in $`W`$. The subgroup $`W_0`$ is closed, normal and infinite, and it is not open since $`W/W_0\cong\mathbb Z_p`$. For an open subgroup $`U`$ of $`W`$ let $`\mathrm T(U)`$ be the closed subgroup generated by all elements of finite order in $`U`$.

**Lemma 11.** $`\mathrm T(U)`$ is an open subgroup of $`W_0`$ for every open subgroup $`U`$ of $`W`$.

*Proof.* The quotient $`W/W_0\cong\mathbb Z_p`$ is torsion-free. So $`\mathrm T(U)\le W_0`$. There are a finite prefix-closed set $`D\subset X`$ and an open subgroup $`P'`$ of $`P_0`$, which fixes all letters that occur in elements of $`D`$, such that $`U`$ contains

```math
U_1=\{s\in W_0:\ m_s(x)\in P'\text{ for all }x\in D\}.
```

The elements of $`U_1`$ fix $`D`$ pointwise. So $`U_1`$ is an open subgroup of $`W_0`$ by (1). It contains $`q_{[x]}`$ for $`x\in D`$, $`q\in P'`$ and for $`x\notin D`$, $`q\in P_0`$. All these elements have finite order by Lemma 3(d). We show that they generate a dense subgroup of $`U_1`$. Then $`U_1\le\mathrm T(U)`$, and the lemma follows.

Let $`s\in U_1`$ and let $`F\subset X`$ be finite and prefix-closed. Let $`x_1,\dots,x_r`$ be the elements of $`F`$, ordered by length. Put $`s_0=s`$. Suppose that $`s_{k-1}\in U_1`$ has trivial labels at $`x_1,\dots,x_{k-1}`$. Then $`s_{k-1}`$ fixes $`x_1,\dots,x_k`$. Let $`q`$ be its label at $`x_k`$ and $`s_k=q_{[x_k]}^{-1}s_{k-1}`$. By (1), $`s_k`$ has trivial labels at $`x_1,\dots,x_k`$. In the end $`s_r`$ fixes $`F`$ pointwise. So $`s`$ agrees on $`F`$ with a product of elements $`q_{[x]}\in U_1`$. $`\square`$

*$`W_0`$ is sticky.* Let $`g\in\mathrm{Comm}(W)`$ be represented by an isomorphism $`\varphi:U\to U'`$ between open subgroups of $`W`$. In $`\mathrm{Comm}(W)`$ we have $`gsg^{-1}=\varphi(s)`$ for $`s\in U`$. Since $`\varphi`$ is an isomorphism of topological groups, $`\varphi(\mathrm T(U))=\mathrm T(U')`$. By Lemma 11, $`\mathrm T(U)`$ and $`\mathrm T(U')`$ have finite index in $`W_0`$. So

```math
\mathrm T(U')=g\,\mathrm T(U)\,g^{-1}\le W_0\cap gW_0g^{-1}
```

has finite index in $`W_0`$ and in $`gW_0g^{-1}`$. This proves Theorem 1. $`\blacksquare`$

## 8. Remarks

(1) The argument for the sticky subgroup shows more. If $`U`$ is a profinite group such that $`\mathrm T(U')`$ has finite index in $`\mathrm T(U)`$ for all open subgroups $`U'`$ of $`U`$, then $`\mathrm T(U)`$ is sticky.

(2) Sections 3 to 6 use only the following data: a second countable t.d.l.c. group $`A`$ that acts on an infinite countable set $`\mathcal B`$ with open stabilisers, a point $`o`$ with stabiliser $`P`$ and a continuous homomorphism $`\kappa:A\to\mathbb Z_p`$ with parts (a), (b) and (c) of Lemma 3 and $`P\cap\ker\kappa\ne1`$. Part (d) of Lemma 3 is used only for Theorem 1.

(3) The letters in $`\mathbb N`$ make the map $`f`$ possible. It moves $`T_0`$ to $`T_0\setminus T_{00}`$ and is used twice in Section 6.
