# A dangerous digraph all of whose subdivisions are strongly kernel-perfect

**Earlier result.** [Zixuan He](https://api.datacite.org/dois/10.5281/zenodo.25124625) announced a disproof of Conjecture B on 12 December 2026 using the same digraph. [The deposit was removed](https://zenodo.org/records/25124626) on 18 December. The full paper survives. [Theorem 1](https://worldresearchstate.com/research/papers/WRS-P007867/v/1/paper.pdf#page=2) treats digraphs partitioned along a countable rooted tree, where arcs go from parent to child and each child receives arcs from only finitely many parent vertices. [Theorem 2](https://worldresearchstate.com/research/papers/WRS-P007867/v/1/paper.pdf#page=3) applies this to Zeng’s graph. The [published entry](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/beringer-conjecture-b/README.md) includes the later proof and formalization.

**Original status, 27 December 2026.** Written candidate for https://github.com/1337isnot1337/solved-conjectures/issues/3497 . Not yet independently reviewed. No Lean. `check_reduction.py` tests Lemma 1 on 4,000 random finite cases, and nothing here tests Lemma 2.

Conjecture B of Beringer (Conjecture 2.8.8 of his 2025 dissertation) says: *if every subdivision of a digraph G is strongly kernel-perfect, then G is safe.* It is false. Zeng's countable acyclic digraph, which he used against Conjectures A and D, is a counterexample. The proof is in ZFC.

## Definitions

A Boolean network on a digraph $`G=(V,E)`$ assigns to each vertex $`v`$ a function $`f_v:2^{N^+(v)}\to 2`$, where $`N^+(v)`$ is the set of out-neighbours of $`v`$. A fixed point is $`x\in 2^V`$ with $`x_v=f_v(x\restriction N^+(v))`$ for every $`v`$. The digraph is **safe** if every Boolean network on it has a fixed point, and **dangerous** otherwise.

A **kernel** of $`D`$ is a set $`K`$ of vertices with no arc inside $`K`$ such that every vertex outside $`K`$ has an arc into $`K`$. Equivalently, its indicator satisfies

```math
x_v=1\iff x_w=0\text{ for every }w\in N^+(v).\tag{1}
```

A digraph is **strongly kernel-perfect** if each of its subdigraphs has a kernel, where any vertices and any arcs may be removed. A **subdivision** replaces each arc $`(v,w)`$ by a directed path of finite length at least 1 from $`v`$ to $`w`$, with new and mutually disjoint sets of internal vertices.

## The digraph

Let $`T`$ be the set of finite sequences of natural numbers. Write $`si`$ for $`s`$ followed by $`i`$. Zeng's digraph $`G`$ has vertices $`v_{s,k}`$ for $`s\in T`$, $`k\in\mathbb N`$, and arcs

```math
v_{s,k}\to v_{si,j}\qquad\text{for all }j\text{ and all }i\ge\lfloor k/2\rfloor .
```

It is countable and acyclic. We use one feature: for given $`s`$ and $`i`$, only the $`2i+2`$ vertices $`v_{s,0},\dots,v_{s,2i+1}`$ of the fibre over $`s`$ have arcs into the fibre over $`si`$.

**Theorem (Zeng, arXiv:2612.14981, Theorem 4.2).** $`G`$ is dangerous.

**Theorem.** Every subdivision of $`G`$ is strongly kernel-perfect. Hence Conjecture B is false.

## Step 1. Kernels as signed conjunctive networks

Call a network on $`G`$ *signed conjunctive* if each $`f_v`$ is either constantly 0 or of the form

```math
f_v(x)=1\iff x_w=1\ (w\in A_v)\ \text{and}\ x_w=0\ (w\in B_v),\tag{2}
```

with $`A_v,B_v\subseteq N^+(v)`$ disjoint. Either set may be empty, and an empty condition holds.

**Lemma 1.** Let $`D`$ be a subdigraph of a subdivision of $`G`$. If every signed conjunctive network on $`G`$ has a fixed point, then $`D`$ has a kernel.

*Proof.* Let $`v\in V(D)\cap V(G)`$ and let $`e=(v,w)`$ be an arc of $`G`$, replaced by the path $`v=p_0\to p_1\to\dots\to p_\ell=w`$. Suppose $`D`$ contains the arc $`p_0\to p_1`$. Let $`m\ge1`$ be the largest index for which all arcs $`p_0\to p_1,\dots,p_{m-1}\to p_m`$ lie in $`D`$. An internal vertex has only one out-arc in the subdivision, so (1) says that it takes the opposite value to its successor in $`D`$, and the value 1 if it has no successor in $`D`$.

* If $`m=\ell`$, then (1) at $`p_1,\dots,p_{\ell-1}`$ means that $`p_1`$ has the value $`x_w`$ for odd $`\ell`$ and $`1-x_w`$ for even $`\ell`$.
* If $`m<\ell`$, then $`p_m`$ has no out-arc in $`D`$. So $`p_1`$ has the value 1 for odd $`m`$ and 0 for even $`m`$.

Equation (1) at $`v`$ requires $`x_v=1`$ exactly when all these values at the first vertices $`p_1`$ are 0. Define $`f_v`$ as follows. It is constantly 0 if some arc $`e`$ at $`v`$ has $`m<\ell`$ with $`m`$ odd. Otherwise it is given by (2), where $`B_v`$ consists of the targets $`w`$ with $`m=\ell`$ odd and $`A_v`$ of those with $`m=\ell`$ even. For $`v\in V(G)\setminus V(D)`$ let $`f_v`$ be constantly 0. The target $`w`$ determines the arc $`(v,w)`$, so $`A_v`$ and $`B_v`$ are disjoint.

Take a fixed point $`x`$ of this network. Keep its values on $`V(D)\cap V(G)`$. Each internal vertex in $`D`$ starts a unique finite path in $`D`$ that ends at a vertex of $`G`$ or at a vertex without out-arcs in $`D`$, and its value is computed backwards along that path. By the two cases, (1) holds at every vertex of $`D`$. ∎

## Step 2. These networks have fixed points

**Lemma 2.** Every signed conjunctive network on $`G`$ has a fixed point.

*Proof.* Let $`P=2^{\mathbb N}`$. For an assignment $`x`$ write $`x_s=(x_{v_{s,k}})_{k}\in P`$. The network is a family of maps $`\Phi_s:P^{\mathbb N}\to P`$, $`s\in T`$, and a fixed point is an assignment with $`x_s=\Phi_s((x_{si})_{i\in\mathbb N})`$ for all $`s`$. By (2), for each $`k`$ either the $`k`$th coordinate of $`\Phi_s`$ is constantly 0 or there are sets $`C_{k,i}\subseteq P`$ (depending on $`s`$) such that

```math
\Phi_s(z)_k=1\iff z_i\in C_{k,i}\text{ for all }i\ge\lfloor k/2\rfloor .\tag{3}
```

Here $`C_{k,i}`$ is the set of $`u\in P`$ whose coordinates satisfy the conditions in (2) on the vertices $`v_{si,j}`$.

Define subsets of $`P`$ by recursion on ordinals:

```math
R_s^0=P,\qquad R_s^{\alpha+1}=\Phi_s\Big(\prod_{i}R_{si}^{\alpha}\Big),\qquad R_s^{\lambda}=\bigcap_{\beta<\lambda}R_s^{\beta}\ (\lambda\text{ limit}).
```

By induction these sets decrease as $`\alpha`$ grows. So there is an ordinal $`\theta`$ with $`R_s^{\theta+1}=R_s^{\theta}`$ for all $`s`$. Put $`R_s=R_s^\theta`$, so that $`R_s=\Phi_s(\prod_iR_{si})`$.

Suppose first that $`R_\emptyset\neq\emptyset`$. Choose $`x_\emptyset\in R_\emptyset`$. Whenever $`x_s\in R_s`$ has been chosen, choose $`(x_{si})_i\in\prod_iR_{si}`$ with $`\Phi_s((x_{si})_i)=x_s`$. This defines a fixed point.

Now suppose that $`R_\emptyset=\emptyset`$. For each $`s`$ with $`R_s=\emptyset`$ let $`\lambda_s`$ be the least $`\alpha`$ with $`R_s^\alpha=\emptyset`$. Choose $`s`$ for which $`\lambda=\lambda_s`$ is least. Then $`R_{t}^\beta\ne\emptyset`$ for all $`t\in T`$ and all $`\beta<\lambda`$. Clearly $`\lambda\neq0`$. If $`\lambda=\beta+1`$, then $`R_s^\lambda=\Phi_s(\prod_iR_{si}^\beta)\neq\emptyset`$, a contradiction. So $`\lambda`$ is a limit ordinal.

For $`i\in\mathbb N`$ and $`\beta<\lambda`$ choose $`z_i^\beta\in R_{si}^\beta`$. Let $`U`$ be an ultrafilter on $`\lambda`$ that contains $`[\gamma,\lambda)`$ for every $`\gamma<\lambda`$. For every $`k`$ whose coordinate is given by (3) and every $`i\ge\lfloor k/2\rfloor`$, put

```math
D_{k,i}=\{\beta<\lambda: z_i^\beta\in C_{k,i}\},\qquad \varepsilon_{k,i}=1\text{ if }D_{k,i}\in U,\quad \varepsilon_{k,i}=0\text{ otherwise.}
```

Fix $`\gamma<\lambda`$. For a given $`i`$, only the finitely many $`k\le 2i+1`$ satisfy $`i\ge\lfloor k/2\rfloor`$. So the set of $`\beta\in[\gamma,\lambda)`$ such that, for all these $`k`$, we have $`\beta\in D_{k,i}`$ exactly when $`\varepsilon_{k,i}=1`$, is a finite intersection of members of $`U`$. It is therefore nonempty. Choose $`\beta_i`$ in it and put $`z=(z_i^{\beta_i})_i`$. Then $`z\in\prod_iR_{si}^{\gamma}`$, because $`\beta_i\ge\gamma`$, and

```math
\Phi_s(z)_k=1\iff \varepsilon_{k,i}=1\text{ for all }i\ge\lfloor k/2\rfloor
```

for every $`k`$ given by (3). The other coordinates are 0. The right-hand side does not depend on $`\gamma`$. So there is one point $`y\in P`$ with $`y\in R_s^{\gamma+1}\subseteq R_s^\gamma`$ for every $`\gamma<\lambda`$. Hence $`y\in R_s^\lambda=\emptyset`$, a contradiction. ∎

Lemmas 1 and 2 show that every subdigraph of every subdivision of $`G`$ has a kernel. With Zeng's theorem this disproves Conjecture B. ∎

## Zeng's network, for completeness

This is his argument, repeated so that the counterexample can be checked from this page alone. For $`a,a'\in\mathbb N^{\mathbb N}`$ let $`a\sim a'`$ mean that $`a_j=a'_j`$ for all large $`j`$. Choose a representative $`\rho(a)`$ of each class. Fix an injection $`E:\mathbb N^{\mathbb N}\to2^{\mathbb N}`$. Define $`F:\mathbb N^{\mathbb N}\to2^{\mathbb N}`$ by

```math
F(a)_{2i}=1\iff a_i=\rho(a)_i,\qquad F(a)_{2i+1}=E(\rho(a))_i .
```

The coordinates $`2i`$ and $`2i+1`$ depend only on $`(a_j)_{j\ge i}`$. From $`F(a)`$ one can read off $`\rho(a)`$ and the least $`m`$ with $`a_m=\rho(a)_m`$. So there is $`h:2^{\mathbb N}\to\mathbb N`$ with $`h(F(a))=a_m+1`$ for that $`m`$. The equations $`x_s=F((h(x_{si}))_i)`$ form a Boolean network on $`G`$. A fixed point would give natural numbers $`n_s=h(x_s)`$ such that every $`s`$ has a child $`si`$ with $`n_{si}<n_s`$, which is impossible.

## Where the two arguments differ

A vertex of the fibre over $`s`$ sees the whole point $`x_{si}\in2^{\mathbb N}`$ of a child fibre. Zeng's gates use the number $`h(x_{si})`$, which has infinitely many possible values. In a kernel equation on a subdivision, a vertex learns only one bit about each child fibre, namely whether $`x_{si}\in C_{k,i}`$. The proof of Lemma 2 works for arbitrary gates that learn a finite amount from each child fibre: in (3), replace "for all $`i`$" by any function of the sequence of these answers.

## Scope

* The theorem settles Conjecture 2.8.8 as stated, for arbitrary digraphs, and so Question (2) in Section 9 of Zeng's paper.
* It does not decide Question (1) there, whether every countable acyclic digraph without a kernel has a finitary Yablo minor.
* The converse of Conjecture B is true (Beringer, Proposition 2.8.9).
* Conjecture B holds for digraphs with at most countably many ends (Zeng, remark after Corollary 8.8).

## Sources

* T. Beringer, *Reference Patterns of Semantic Paradoxes and the Problem of Their Graph-Theoretic Characterization*, dissertation, LMU München, 2025, https://edoc.ub.uni-muenchen.de/35655/ . Definition 2.7.1 and Conjecture 2.8.8.
* Q. Zeng, *A Note on Dangerous Acyclic Digraphs without Finitary Yablo Minors*, https://arxiv.org/abs/2612.14981 . Digraph (4), Lemma 4.1, Theorem 4.2 and Section 9.
* L. Rabern, B. Rabern and M. Macauley, *Dangerous reference graphs and semantic paradoxes*, Journal of Philosophical Logic 42 (2013), 727–765, https://doi.org/10.1007/s10992-012-9246-2
