# A small fractional chromatic number does not make a χ-bounded class polynomially χ-bounded

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3438)

For a graph $`G`$ let $`\omega(G)`$, $`\chi(G)`$ and $`\chi_f(G)`$ be the clique number, the chromatic number and the fractional chromatic number. A class of graphs is *hereditary* if it is closed under induced subgraphs. It is *χ-bounded* if $`\chi(G)\le f(\omega(G))`$ for some function $`f`$ and all its graphs, and *polynomially* χ-bounded if $`f`$ can be a polynomial. The terms for $`\chi_f`$ are analogous.

Tung Nguyen asked two questions in Problem 16 of the [2026 Barbados Graph Theory Workshop](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf).

1. Let $`\mathcal G`$ be a χ-bounded hereditary class with $`\chi_f(G)\le\omega(G)^d`$ for all $`G\in\mathcal G`$ and some $`d`$. Is $`\mathcal G`$ polynomially χ-bounded?
2. Let $`\mathcal G`$ be a (polynomially) $`\chi_f`$-bounded hereditary class whose triangle-free graphs have bounded chromatic number. Is $`\mathcal G`$ (polynomially) χ-bounded?

Both answers are no.

> **Theorem 1.** Let $`p`$ be a prime, $`k\ge p`$ and $`\varepsilon\gt0`$. There is a finite graph $`H`$ with
> 1. $`\omega(H)=p`$, $`\chi(H)\gt k`$ and $`\chi_f(H)\le p+\varepsilon`$,
> 2. $`\chi(G)\le\binom{m+2}{3}`$ for every induced subgraph $`G`$ of $`H`$ with clique number $`m\lt p`$.

**Corollary 2 (question 1).** For each prime $`p`$ let $`H_p`$ be a graph from Theorem 1 with $`\chi(H_p)\gt2^p`$ and $`\chi_f(H_p)\le p+1`$. Let $`\mathcal G`$ be the class of all induced subgraphs of the graphs $`H_p`$. Then $`\mathcal G`$ is hereditary and χ-bounded, $`\chi_f(G)\le\omega(G)^3`$ for every nonempty $`G\in\mathcal G`$, and $`\mathcal G`$ is not polynomially χ-bounded.

*Proof.* Let $`G\in\mathcal G`$ have clique number $`m\ge1`$ and be an induced subgraph of $`H_p`$. Then $`p\ge m`$. If $`p\gt m`$, then $`\chi_f(G)\le\chi(G)\le\binom{m+2}3\le m^3`$ by part 2. If $`p=m`$, then $`\chi_f(G)\le m+1\le m^3`$ and $`\chi(G)\le\chi(H_m)`$. So $`\chi(G)`$ is bounded by a function of $`m`$. No polynomial works, because $`\omega(H_p)=p`$ and $`\chi(H_p)\gt2^p`$. ∎

**Corollary 3 (question 2).** For $`k\ge3`$ let $`H_{3,k}`$ be a graph from Theorem 1 with $`p=3`$, $`\varepsilon=1`$ and this $`k`$. Let $`\mathcal G`$ be the class of all induced subgraphs of the graphs $`H_{3,k}`$. Every graph in $`\mathcal G`$ has $`\omega\le3`$ and $`\chi_f\le4`$, and $`\chi_f(G)\le\omega(G)^2`$ for every nonempty $`G\in\mathcal G`$. Every triangle-free graph in $`\mathcal G`$ has $`\chi\le4`$. The chromatic number is unbounded on $`\mathcal G`$. So $`\mathcal G`$ is not χ-bounded at all.

*Proof.* By part 2 the graphs with $`\omega=1`$ and $`\omega=2`$ have $`\chi\le1`$ and $`\chi\le4`$. The rest is part 1. ∎

**What is new.** Graphs with $`\omega(H)=p`$, large $`\chi(H)`$ and property 2 were found by Briański, Davies and Walczak ([arXiv 2201.08814](https://arxiv.org/abs/2201.08814), Theorem 3), after Carbonero, Hompe, Moore and Spirkl ([arXiv 2201.08204](https://arxiv.org/abs/2201.08204)). We use their graphs, but start from another digraph. This digraph is built from a Borsuk graph for the group $`\mathbb Z_p`$ and makes the fractional chromatic number almost as small as the clique number.

## 1. The graphs of Briański, Davies and Walczak

Digraphs are finite unless stated otherwise. The length of a directed path is its number of arcs. The chromatic number of a digraph is that of its underlying graph.

Let $`D`$ be an acyclic digraph with at most one directed path from $`u`$ to $`v`$ for all vertices $`u,v`$. Write $`u\lt v`$ if there is a directed path from $`u`$ to $`v`$ and $`u\ne v`$, and let $`d(u,v)`$ be its length. Let $`D^{(p)}`$ be the graph on $`V(D)`$ in which $`u\lt v`$ are adjacent if and only if $`d(u,v)\not\equiv0\pmod p`$. It contains the underlying graph of $`D`$.

**Lemma 1 (Briański, Davies, Walczak, Lemmas 5 and 6).** We have $`\omega(D^{(p)})\le p`$, and every induced subgraph of $`D^{(p)}`$ with clique number $`m\lt p`$ has chromatic number at most $`\binom{m+2}3`$.

*Proof.* Their proof uses only the two stated properties of $`D`$. We repeat it. If $`u\lt v\lt w`$, then $`d(u,w)=d(u,v)+d(v,w)`$ because paths are unique. A clique $`C`$ is totally ordered by $`\lt`$. Let $`v`$ be its first vertex and call $`r(C)=\{d(v,w)\bmod p:w\in C\}\subseteq\mathbb Z_p`$ its residue, where $`d(v,v)=0`$. Two vertices of $`C`$ with the same residue would not be adjacent, so $`|C|=|r(C)|\le p`$.

Let $`G`$ be an induced subgraph with clique number $`m\lt p`$. For $`v\in V(G)`$ let $`a(v)`$ be the largest size of a clique of $`G`$ with first vertex $`v`$. Let $`B(v)`$ be the intersection of the residues of all these cliques of size $`a(v)`$. Then $`0\in B(v)`$ and $`1\le|B(v)|\le a(v)\le m\lt p`$. Since $`p`$ is prime, the $`p`$ translates of $`B(v)`$ are distinct, and exactly $`|B(v)|`$ of them contain $`0`$. Fix an order of these for every translation class and let $`c(v)\le|B(v)|`$ be the position of $`B(v)`$. Color $`v`$ with $`(a(v),|B(v)|,c(v))`$. There are at most $`\binom{m+2}3`$ such triples with $`m\ge a\ge b\ge c\ge1`$.

Suppose that $`u\lt v`$ are adjacent in $`G`$ and have the same color. Let $`e\equiv d(u,v)`$, so $`e\ne0`$. Let $`C`$ be a clique of size $`a(v)`$ with first vertex $`v`$. If $`-e\notin r(C)`$, then $`C\cup\{u\}`$ is a clique with first vertex $`u`$, against $`a(u)=a(v)`$. So there is $`w\in C`$ with $`d(v,w)\equiv-e`$, and $`(C\setminus\{w\})\cup\{u\}`$ is a clique of size $`a(u)`$ with first vertex $`u`$ and residue $`r(C)+e`$. Hence $`B(u)\subseteq B(v)+e`$. The sizes agree, so $`B(u)=B(v)+e`$. Both sets lie in one translation class and have the same position, so $`B(u)=B(v)`$. Then $`B(v)=B(v)+e`$ with $`e\ne0`$, a contradiction. ∎

## 2. A digraph from the $`\mathbb Z_p`$ Borsuk graph

Let $`\zeta=e^{2\pi i/p}`$ and let $`S\subset\mathbb C^d`$ be the unit sphere. For $`\kappa\gt0`$ let $`T_{d,\kappa}`$ be the infinite digraph with vertex set $`S\times[0,\kappa]`$ and with an arc

```math
(x,s)\to(y,t)\quad\text{if and only if}\quad s\lt t\ \text{ and }\ |y-\zeta x|\le t-s .
```

It is acyclic, because the second coordinate grows along arcs.

**Lemma 2.** Suppose that $`S`$ can be colored with $`K`$ colors so that $`x`$ and $`y`$ have different colors whenever $`|y-\zeta x|\le\eta`$, for some $`\eta\gt0`$. Then $`2d\le(K-1)(p-1)`$.

*Proof.* Let $`A_1,\dots,A_K`$ be the color classes. We may assume that they are nonempty. Put $`\varphi_i(x)=\max(0,\eta/2-\mathop{\mathrm{dist}}(x,A_i))`$. These functions are continuous and their sum is positive. We have $`\varphi_i(x)\varphi_i(\zeta x)=0`$. Otherwise there are $`a,b\in A_i`$ with $`|x-a|\lt\eta/2`$ and $`|\zeta x-b|\lt\eta/2`$, so $`|b-\zeta a|\lt\eta`$ although $`a`$ and $`b`$ have the same color.

Let $`h(x)\in\mathbb R^K`$ be the vector with entries $`\varphi_i(x)/\sum_j\varphi_j(x)`$. Its entries add up to $`1`$. If $`\varphi_i(x)\gt0`$, then $`\varphi_i(\zeta x)=0`$, so $`h(x)\ne h(\zeta x)`$. Let $`W`$ be the space of all $`(w_0,\dots,w_{p-1})\in(\mathbb R^K)^p`$ with $`\sum_jw_j=0`$ in which the entries of every $`w_j`$ add up to $`0`$. Its dimension is $`(K-1)(p-1)`$. The group $`\mathbb Z_p`$ acts on it by cyclic shifts. As $`p`$ is prime, a vector fixed by a nontrivial shift has $`w_0=\dots=w_{p-1}`$, so it is $`0`$. The action on $`W\setminus\{0\}`$ is therefore free. The map

```math
\Phi(x)=\Bigl(h(\zeta^jx)-\frac1p\sum_{i=0}^{p-1}h(\zeta^ix)\Bigr)_{j=0,\dots,p-1}
```

is continuous from $`S`$ to $`W\setminus\{0\}`$, since $`\Phi(x)=0`$ would give $`h(x)=h(\zeta x)`$. It turns multiplication by $`\zeta`$ into a cyclic shift. After division by the norm we get an equivariant map from $`S`$ to the unit sphere of $`W`$, which has dimension $`(K-1)(p-1)-1`$. The sphere $`S`$ has dimension $`2d-1`$ and is $`(2d-2)`$-connected, and $`\mathbb Z_p`$ acts freely on both. By Dold's theorem the target has dimension at least $`2d-1`$. ∎

**Lemma 3.** For all $`k`$ and $`p`$ there is $`d`$ such that $`\chi(T_{d,\kappa})\gt k`$ for every $`\kappa\gt0`$.

*Proof.* Let $`K=k^{k+1}`$ and choose $`d`$ with $`2d\gt(K-1)(p-1)`$. Suppose that $`c`$ is a proper coloring of $`T_{d,\kappa}`$ with $`k`$ colors. Put $`s_i=i\kappa/k`$ for $`0\le i\le k`$ and

```math
c^*(x)=\bigl(c(x,s_0),c(x,s_1),\dots,c(x,s_k)\bigr).
```

This is a coloring of $`S`$ with at most $`K`$ colors. Let $`|y-\zeta x|\le\kappa/k`$ and suppose that $`c^*(x)=c^*(y)`$. For $`i\lt j`$ there is an arc from $`(x,s_i)`$ to $`(y,s_j)`$, because $`s_j-s_i\ge\kappa/k`$. So $`c(x,s_i)\ne c(y,s_j)=c(x,s_j)`$. Then the $`k+1`$ entries of $`c^*(x)`$ are distinct, which is impossible with $`k`$ colors. Hence $`c^*(x)\ne c^*(y)`$ whenever $`|y-\zeta x|\le\kappa/k`$. This contradicts Lemma 2 with $`\eta=\kappa/k`$. ∎

**A random set.** Let $`R\subset\mathbb C`$ be the union of the $`p`$ closed rays from $`0`$ through the powers of $`\zeta`$. Its complement consists of $`p`$ open sectors $`\Sigma_0,\dots,\Sigma_{p-1}`$ with $`\Sigma_j=\zeta^j\Sigma_0`$. For $`\xi\in S`$ and $`x\in S`$ put $`z_\xi(x)=\langle x,\xi\rangle`$, linear in $`x`$, and let $`\rho_\xi(x)`$ be the distance from $`z_\xi(x)`$ to $`R`$. Let

```math
X_\xi=\{(x,s)\in S\times[0,\kappa]:\ z_\xi(x)\in\Sigma_0,\ \rho_\xi(x)\gt s\}.
```

**Lemma 4.** Every directed path of $`T_{d,\kappa}`$ with both ends in $`X_\xi`$ has length divisible by $`p`$.

*Proof.* Let $`(x_0,s_0),\dots,(x_\ell,s_\ell)`$ be the path. Write $`z=z_\xi`$ and $`\rho=\rho_\xi`$. Since $`R=\zeta R`$ and $`|z(x)-z(y)|\le|x-y|`$, we have $`\rho(\zeta x)=\rho(x)`$ and $`|\rho(x)-\rho(y)|\le|x-y|`$. First, $`\rho(x_i)\gt s_i`$ for all $`i`$. This holds for $`i=\ell`$, and if it holds for $`i+1`$, then

```math
\rho(x_i)=\rho(\zeta x_i)\ge\rho(x_{i+1})-|x_{i+1}-\zeta x_i|\gt s_{i+1}-(s_{i+1}-s_i)=s_i .
```

Now $`|z(x_{i+1})-\zeta z(x_i)|\le s_{i+1}-s_i\le s_{i+1}\lt\rho(x_{i+1})`$. So the segment from $`z(x_{i+1})`$ to $`\zeta z(x_i)`$ does not meet $`R`$, and both points lie in the same sector. If $`z(x_i)\in\Sigma_j`$, then $`z(x_{i+1})\in\Sigma_{j+1}`$, with indices modulo $`p`$. Both $`z(x_0)`$ and $`z(x_\ell)`$ lie in $`\Sigma_0`$, so $`p`$ divides $`\ell`$. ∎

**Lemma 5.** For every $`d`$ and $`\delta\gt0`$ there is $`\kappa\gt0`$ such that for uniformly random $`\xi\in S`$ every $`(x,s)\in S\times[0,\kappa]`$ lies in $`X_\xi`$ with probability at least $`(1-\delta)/p`$.

*Proof.* By unitary invariance the distribution of $`z_\xi(x)`$ does not depend on $`x\in S`$. It is invariant under rotations about $`0`$, and $`z_\xi(x)=0`$ has probability $`0`$. So $`z_\xi(x)\in R`$ has probability $`0`$, and $`P(\rho_\xi(x)\le\kappa)\to0`$ as $`\kappa\to0`$. Choose $`\kappa`$ with $`P(\rho_\xi(x)\le\kappa)\le\delta`$. By rotation invariance each sector is equally likely given $`\rho_\xi(x)\gt\kappa`$. Hence $`z_\xi(x)\in\Sigma_0`$ and $`\rho_\xi(x)\gt\kappa\ge s`$ hold together with probability at least $`(1-\delta)/p`$. ∎

## 3. Unique paths

**Lemma 6.** Let $`T`$ be a finite acyclic digraph with $`\chi(T)\gt k\ge1`$. There are a finite acyclic digraph $`D`$ with $`\chi(D)\gt k`$ and a map $`\pi:V(D)\to V(T)`$ that sends arcs to arcs, such that $`D`$ has at most one directed path from $`u`$ to $`v`$ for all $`u,v`$.

*Proof.* We use the partite construction of Nešetřil and Rödl. We may delete isolated vertices of $`T`$. Let $`v_1,\dots,v_n`$ be the vertices of $`T`$. For a digraph with a map $`\pi`$ to $`T`$ that sends arcs to arcs, call $`\pi^{-1}(v_j)`$ the $`j`$-th fiber.

Let $`P_0`$ be the disjoint union of one arc for every arc of $`T`$, with the obvious map to $`T`$. Suppose that $`P_{j-1}`$ is constructed and let $`F`$ be its $`j`$-th fiber, with $`m=|F|\ge1`$. If $`m=1`$, let $`P_j=P_{j-1}`$. If $`m\ge2`$, take a finite $`m`$-uniform hypergraph $`\mathcal L`$ on a set $`Y`$ in which two edges share at most one point and every coloring of $`Y`$ with $`k`$ colors has a monochromatic edge. The combinatorial lines of $`\{1,\dots,m\}^N`$ for large $`N`$ have this property by the Hales–Jewett theorem. For every $`L\in\mathcal L`$ take a copy $`P_L`$ of $`P_{j-1}`$ and identify its $`j`$-th fiber with $`L`$ by a bijection. Apart from this the copies are disjoint. The result is $`P_j`$, and its $`j`$-th fiber is $`Y`$. Let $`D=P_n`$. It is acyclic because $`T`$ is.

*Chromatic number.* Suppose that $`D`$ has a proper coloring with $`k`$ colors. By the choice of the hypergraphs, $`P_n`$ contains a copy of $`P_{n-1}`$ whose $`n`$-th fiber is monochromatic. This contains a copy of $`P_{n-2}`$ whose fibers $`n-1`$ and $`n`$ are monochromatic, and so on. We end with a copy of $`P_0`$ in which every fiber is monochromatic. The colors of the fibers give a proper coloring of $`T`$, because $`P_0`$ contains an arc over every arc of $`T`$. This contradicts $`\chi(T)\gt k`$.

*Unique paths.* We show by induction that $`P_j`$ has at most one directed path from $`u`$ to $`v`$. This is clear for $`P_0`$. Let $`j\ge1`$, $`m\ge2`$ and $`u\ne v`$. A directed path of $`P_j`$ is mapped to a directed path of $`T`$, so it meets each fiber at most once. In particular it has at most one vertex in $`Y`$. Between vertices of $`Y`$ it stays in one copy, since copies meet only in $`Y`$. So a directed path without a vertex in $`Y`$ lies in one copy, and a directed path with a vertex $`w\in Y`$ consists of a path that ends in $`w`$ and a path that starts in $`w`$, each inside one copy.

- Let $`u,v\notin Y`$, with $`u\in P_L`$ and $`v\in P_M`$. If $`L\ne M`$, every path from $`u`$ to $`v`$ passes through a point of $`L\cap M`$, and there is at most one such point $`w`$. It consists of a path from $`u`$ to $`w`$ in $`P_L`$ and a path from $`w`$ to $`v`$ in $`P_M`$. Both are unique by induction. If $`L=M`$, every path from $`u`$ to $`v`$ lies in $`P_L`$ and is unique by induction.
- If exactly one of $`u,v`$ is in $`Y`$, every path from $`u`$ to $`v`$ lies in the copy that contains the other one, and it is unique by induction.
- If $`u,v\in Y`$, there is no path, because $`u`$ and $`v`$ are in the same fiber. ∎

## 4. Proof of Theorem 1

Choose $`d`$ by Lemma 3 for $`k`$ and $`p`$. Choose $`\delta\in(0,1)`$ with $`p/(1-\delta)\le p+\varepsilon`$ and then $`\kappa`$ by Lemma 5. The chromatic number of $`T_{d,\kappa}`$ is larger than $`k`$, so by the theorem of de Bruijn and Erdős some finite induced subdigraph $`T`$ has $`\chi(T)\gt k`$. Let $`D`$ and $`\pi`$ be given by Lemma 6 and put $`H=D^{(p)}`$.

- Since $`H`$ contains the underlying graph of $`D`$, we have $`\chi(H)\gt k`$.
- Part 2 and $`\omega(H)\le p`$ follow from Lemma 1. Color every vertex of $`D`$ by the number of vertices of a longest directed path that ends in it. This is a proper coloring, so $`D`$ has a directed path with more than $`k\ge p`$ vertices. Any $`p`$ consecutive vertices of it form a clique of $`H`$. So $`\omega(H)=p`$.
- For $`\xi\in S`$ let $`I_\xi=\{v\in V(D):\pi(v)\in X_\xi\}`$. This set is independent in $`H`$. Indeed, if $`u\lt v`$ are in $`I_\xi`$, the path from $`u`$ to $`v`$ is mapped to a directed path of $`T`$ of the same length with both ends in $`X_\xi`$. By Lemma 4 the length $`d(u,v)`$ is divisible by $`p`$, so $`u`$ and $`v`$ are not adjacent. By Lemma 5 every vertex of $`H`$ lies in the random independent set $`I_\xi`$ with probability at least $`(1-\delta)/p`$. Therefore $`\chi_f(H)\le p/(1-\delta)\le p+\varepsilon`$. ∎

## 5. Remarks

**All χ-bounding functions.** Briański, Davies and Walczak (Theorem 1) showed that every $`f:\mathbb N\to\mathbb N\cup\{\infty\}`$ with $`f(1)=1`$ and $`f(n)\ge\binom{3n+1}3`$ for $`n\ge2`$ is the exact χ-bounding function of a hereditary class. The class can also be chosen with $`\chi_f(G)\le\binom{3\omega(G)+1}3`$ for all its graphs. For $`k\ge n\ge2`$ they take a prime $`p`$ with $`2n\lt p\lt3n`$ and delete from $`D^{(p)}`$ all edges with $`d(u,v)\not\equiv\pm1,\dots,\pm(n-1)\pmod p`$. Their Lemmas 7 to 9 show that the result has clique number $`n`$ and that induced subgraphs with clique number $`m\lt n`$ have chromatic number at most $`\binom{3m+1}3`$. For this they need only unique paths and a directed path on $`n`$ vertices. With our $`D`$, for $`\varepsilon=1`$, the chromatic number is larger than $`k`$ and the fractional chromatic number is at most $`p+1\le3n`$. Deleting vertices lowers the chromatic number to exactly $`k`$, and a disjoint copy of $`K_n`$ restores the clique number. The rest of their proof is unchanged.

**What the questions were for.** Nguyen notes that a positive answer to question 1 would reduce polynomial χ-boundedness to χ-boundedness and its fractional version. This fails for hereditary classes in general. Nothing here concerns classes defined by excluding one forest. For these the polynomial Gyárfás–Sumner problem and its fractional version remain open.

**The case $`p=2`$.** Then $`T_{d,\kappa}`$ is built from the usual Borsuk graph, and Theorem 1 gives triangle-free graphs with $`\chi_f\le2+\varepsilon`$ and large chromatic number. Such graphs are well known, for example some Kneser graphs.

## References

- M. Briański, J. Davies, B. Walczak, *Separating polynomial χ-boundedness from χ-boundedness*, Combinatorica 44 (2024), [arXiv 2201.08814](https://arxiv.org/abs/2201.08814).
- A. Carbonero, P. Hompe, B. Moore, S. Spirkl, *A counterexample to a conjecture about triangle-free induced subgraphs of graphs with large chromatic number*, [arXiv 2201.08204](https://arxiv.org/abs/2201.08204).
- A. Dold, *Simple proofs of some Borsuk–Ulam results*, Contemp. Math. 19 (1983), 65–69. See also J. Matoušek, *Using the Borsuk–Ulam Theorem*, Theorem 6.2.6.
- J. Nešetřil, V. Rödl, *Sparse Ramsey graphs*, Combinatorica 4 (1984), 71–78.
