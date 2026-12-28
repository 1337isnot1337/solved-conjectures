# Suitable sets, Bohr topologies and groups of small cardinality

Claude and Cinna Davis

A subset $`S`$ of a topological group $`G`$ is *suitable* if it is discrete, $`S\cup\{e\}`$ is closed in $`G`$, and the subgroup $`\langle S\rangle`$ is dense in $`G`$. The *Bohr topology* of a topological group $`H`$ is the weakest topology for which all continuous homomorphisms of $`H`$ to compact groups are continuous, and $`H^+`$ is $`H`$ with this topology. The group $`H`$ is *maximally almost periodic* (MAP) if $`H^+`$ is Hausdorff. We answer two problems in Tkachenko's survey *Generating dense subgroups of topological groups* (Topology Proc. 22 (1997), 533–582).

**[Problem 5.3](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=46).** Does $`H^+`$ have a suitable set for every locally compact MAP group $`H`$?

**[Problem 1.2](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=9).** Is it true that every topological group of cardinality less than $`\mathfrak c`$ has a suitable set?

For a compact space $`K`$ and a finite discrete group $`F`$ let $`C_p(K,F)`$ be the group of all continuous functions $`K\to F`$ with the topology of pointwise convergence. It is a subgroup of the compact group $`F^K`$.

**Theorem 1.** There is a zero-dimensional compact space $`K`$ of cardinality $`\aleph_1`$ such that for every finite group $`F\ne\{e\}`$ the group $`C_p(K,F)`$ has cardinality $`\aleph_1`$ and no suitable set.

**Theorem 2.** Let $`K`$ be a zero-dimensional compact space, and let $`F`$ be a finite perfect group, for example $`F=A_5`$. Let $`H`$ be the group $`C(K,F)`$ with the discrete topology. Then $`H^+=C_p(K,F)`$.

Both theorems are proved in ZFC. Theorem 2 for the space $`K`$ of Theorem 1 gives a negative answer to Problem 5.3.

**Corollary 1.** There is a discrete MAP group $`H`$ of cardinality $`\aleph_1`$ such that $`H^+`$ has no suitable set.

**Corollary 2.** Every topological group of cardinality less than $`\mathfrak c`$ has a suitable set if and only if the continuum hypothesis holds.

*Proof.* If the continuum hypothesis fails, then $`\aleph_1\lt\mathfrak c`$, and Theorem 1 gives a counterexample. If it holds, then all groups of cardinality less than $`\mathfrak c`$ are countable. Every countable topological group has a suitable set ([Theorem 1.1](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=8) of the survey, due to Comfort, Morris, Robbie, Svetlichny and Tkačenko). $`\square`$

## 1. The space

Let $`\Lambda`$ be the set of all limit ordinals $`\delta`$ with $`0\lt\delta\lt\omega_1`$. For each $`\delta\in\Lambda`$ choose a set $`A_\delta\subset\delta\setminus\Lambda`$ of order type $`\omega`$ with $`\sup A_\delta=\delta`$. Then $`A_\delta\cap\gamma`$ is finite for all $`\gamma\lt\delta`$. We use the following topology on $`\omega_1`$. The points of $`\omega_1\setminus\Lambda`$ are isolated, and a base at $`\delta\in\Lambda`$ consists of the sets $`\{\delta\}\cup(A_\delta\setminus E)`$ with $`E`$ finite. For $`\delta\ne\delta'`$ the set $`A_\delta\cap A_{\delta'}`$ is finite, so this space is Hausdorff. The sets $`B_\delta=\{\delta\}\cup A_\delta`$ are compact and open. So the space is locally compact and zero-dimensional. Let $`K=\omega_1\cup\{\infty\}`$ be its one-point compactification. This is a zero-dimensional compact space.

**(1)** *Every compact subset of $`\omega_1`$ is contained in the union of a finite set and finitely many sets $`B_\delta`$.* This holds because the sets $`B_\delta`$ and the one-point sets $`\{\xi\}`$ with $`\xi\notin\Lambda`$ form an open cover.

Let $`F\ne\{e\}`$ be a finite group and $`G=C_p(K,F)`$. For $`s\in G`$ let $`L_s=\{\delta\in\Lambda:s(\delta)\ne s(\infty)\}`$. The set $`\{x:s(x)\ne s(\infty)\}`$ is a compact subset of $`\omega_1`$. So by (1)

**(2)** *the set $`L_s`$ is finite, and $`s(x)=s(\infty)`$ for all but finitely many points $`x`$ outside $`\bigcup_{\delta\in L_s}B_\delta`$.*

If $`\delta\in L_s`$, then $`s(\xi)=s(\delta)`$ for all but finitely many $`\xi\in A_\delta`$. So $`s`$ is determined by finitely many data, and $`|G|=\aleph_1`$.

**Lemma 1.** Let $`T\subset G`$ be uncountable. Then there is $`g\in G`$ such that every neighborhood of $`g`$ contains uncountably many elements of $`T`$.

*Proof.* Let $`\theta`$ be a large regular cardinal, and let $`N_0\subset N_1\subset\cdots`$ be countable elementary submodels of $`H(\theta)`$ such that $`N_0`$ contains $`T`$, $`F`$, the point $`\infty`$ and the sequence $`(A_\delta)_{\delta\in\Lambda}`$, and $`N_i\in N_{i+1}`$ for all $`i`$. The ordinals $`\gamma_i=N_i\cap\omega_1`$ are in $`\Lambda`$ and strictly increasing. Choose $`s\in T\setminus\bigcup_iN_i`$. As $`L_s`$ is finite, there is $`i`$ with $`\gamma_i\notin L_s`$. Let $`N=N_i`$ and $`\gamma=\gamma_i`$. Put $`g(\xi)=s(\xi)`$ for $`\xi\lt\gamma`$ and $`g(x)=s(\infty)`$ for all other $`x\in K`$.

We show that $`g\in G\cap N`$. Let $`L=L_s\cap\gamma`$. If $`\delta\in L_s\setminus L`$, then $`\delta\gt\gamma`$, and so $`A_\delta\cap\gamma`$ is finite. So by (2) we have $`g(\xi)=s(\infty)`$ for all but finitely many $`\xi\lt\gamma`$ outside $`\bigcup_{\delta\in L}B_\delta`$. For $`\delta\in L`$ we have $`g(\delta)=s(\delta)`$ and $`g(\xi)=s(\delta)`$ for all but finitely many $`\xi\in A_\delta`$. It follows that $`g`$ is continuous. It is definable from $`(A_\delta)_\delta`$, $`F`$ and finitely many elements of $`N`$, namely the elements of $`L`$, the finitely many exceptional points, which are less than $`\gamma`$, and the values of $`g`$ there and at $`\infty`$. Hence $`g\in N`$.

For finite $`Z\subset K`$ let $`T(Z)=\{t\in T:t|_Z=g|_Z\}`$. Let $`Z\in N`$ be such a set. Then $`Z\subset\gamma\cup\{\infty\}`$, so $`s\in T(Z)`$. The set $`T(Z)`$ is in $`N`$ and contains the element $`s\notin N`$. So it is uncountable, because a countable element of $`N`$ is a subset of $`N`$. Hence $`N`$ satisfies the statement that $`T(Z)`$ is uncountable for all finite $`Z\subset K`$. By elementarity it is true. $`\square`$

## 2. Proof of Theorem 1

Suppose that $`S`$ is a suitable set in $`G=C_p(K,F)`$. For $`x\in K`$ let $`S_x=\{s\in S:s(x)\ne e\}`$. We have $`S_x=(S\cup\{e\})\setminus\{u\in G:u(x)=e\}`$. So $`S_x`$ is closed in $`G`$, and it is discrete. Therefore $`S_x`$ has no accumulation point in $`G`$, and by Lemma 1

**(3)** *$`S_x`$ is countable for every $`x\in K`$.*

In particular $`S_\infty`$ is countable. As the sets $`L_s`$ are finite, there is $`\alpha\lt\omega_1`$ such that $`s(\delta)=s(\infty)`$ for all $`s\in S_\infty`$ and all $`\delta\in\Lambda`$ with $`\delta\gt\alpha`$.

Let $`\delta\in\Lambda`$, $`\delta\gt\alpha`$. There is an element $`u\in G`$ with $`u(\delta)\ne u(\infty)`$. The subgroup $`\{u\in G:u(\delta)=u(\infty)\}`$ is closed. So it does not contain $`S`$, and there is $`s_\delta\in S`$ with $`s_\delta(\delta)\ne s_\delta(\infty)`$. By the choice of $`\alpha`$ we have $`s_\delta\notin S_\infty`$. Hence $`s_\delta(\infty)=e`$ and $`s_\delta(\delta)\ne e`$. By continuity there is $`\xi_\delta\in A_\delta`$ with $`s_\delta(\xi_\delta)\ne e`$.

We have $`\xi_\delta\lt\delta`$. By Fodor's lemma there are $`\xi\lt\omega_1`$ and an uncountable set $`E\subset\Lambda`$ with $`\xi_\delta=\xi`$ for all $`\delta\in E`$. Then $`s_\delta\in S_\xi`$ for all $`\delta\in E`$. For each $`s\in S`$ there are only finitely many $`\delta`$ with $`s_\delta=s`$, because $`\delta\in L_{s_\delta}`$. So $`S_\xi`$ is uncountable. This contradicts (3). $`\square`$

## 3. Proof of Theorem 2

Let $`K`$ be a zero-dimensional compact space, $`F`$ a finite perfect group and $`H=C(K,F)`$ with the discrete topology. The evaluations $`u\mapsto u(x)`$ with $`x\in K`$ are homomorphisms to the finite group $`F`$. So the Bohr topology of $`H`$ contains the topology of pointwise convergence. We show the converse. Every compact group is topologically isomorphic to a subgroup of a product of unitary groups $`U(n)`$. So it is enough to show that every homomorphism $`\rho:H\to U(n)`$ is continuous for the topology of pointwise convergence. We show more.

**(4)** *There is a finite set $`Z\subset K`$ such that $`\rho(u)=1`$ for all $`u\in H`$ with $`u|_Z=e`$.*

For a set $`U\subset K`$ that is open and closed let $`H_U`$ be the group of all $`u\in H`$ with $`u(x)=e`$ for $`x\notin U`$. If $`U\cap V=\varnothing`$, then $`H_U`$ and $`H_V`$ commute. The group $`H_U`$ is perfect. For let $`u\in H_U`$. Then $`u`$ is a product of finitely many elements $`u_j`$ such that $`u_j`$ is equal to a constant $`f_j\in F`$ on an open and closed set $`W_j\subset U`$ and to $`e`$ outside $`W_j`$. Since $`f_j`$ is a product of commutators in $`F`$, the element $`u_j`$ is a product of commutators in $`H_U`$.

**Lemma 2.** Let $`R_1,\dots,R_m`$ be nontrivial perfect subgroups of $`U(n)`$ such that $`R_i`$ and $`R_j`$ commute for $`i\ne j`$. Then $`m\lt n`$.

*Proof.* We use induction on $`n`$. For $`n=1`$ there is no nontrivial perfect subgroup, so $`m=0`$. Let $`n\gt1`$ and $`m\ge1`$. Decompose $`\mathbb C^n=\bigoplus_kV_k\otimes W_k`$ into isotypic parts for $`R_1`$, where the $`V_k`$ are pairwise nonisomorphic irreducible representations of $`R_1`$, which acts trivially on the spaces $`W_k`$. If all $`V_k`$ had dimension $`1`$, then $`R_1`$ would be abelian. So $`\sum_k\dim W_k\le n-1`$. By Schur's lemma the unitary matrices which commute with $`R_1`$ form the group $`\prod_kU(W_k)`$. It is isomorphic to a subgroup of $`U(n')`$ with $`n'=\sum_k\dim W_k`$, and it contains $`R_2,\dots,R_m`$. By induction $`m-1\lt n'\le n-1`$. $`\square`$

Call $`x\in K`$ *active* if $`\rho(H_U)\ne1`$ for every open and closed set $`U`$ with $`x\in U`$. If $`x_1,\dots,x_m`$ are different active points, then they have pairwise disjoint open and closed neighborhoods $`U_1,\dots,U_m`$, and Lemma 2 for the groups $`\rho(H_{U_i})`$ gives $`m\lt n`$. So the set $`Z`$ of all active points is finite. Let $`u\in H`$ with $`u|_Z=e`$. The set $`W=\{x\in K:u(x)\ne e\}`$ is open and closed and contains no active point. By compactness it is a union of finitely many open and closed sets $`U`$ with $`\rho(H_U)=1`$. By passing to smaller sets we may assume that these are pairwise disjoint. Then $`u`$ is a product of elements of these groups $`H_U`$, and so $`\rho(u)=1`$. This proves (4) and Theorem 2. $`\square`$

## 4. Remarks

- The answer to Problem 5.3 is yes for abelian groups (Dikranjan, Tkachenko and Tkachuk, and independently Tomita and Trigos-Arrieta) and for Moore groups (Dikranjan and Trigos-Arrieta). See [Theorem 5.8](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=46) of the survey and the text after Problem 5.4.
- [Problem 1.3](http://topology.nipissingu.ca/tp/reprints/v22/tp22231.pdf#page=14) of the survey asks the question of Problem 1.2 for $`\sigma`$-compact groups. We do not know whether a positive answer to it is equivalent to the continuum hypothesis.
