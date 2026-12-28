# Proof that random graphs are rigid in every dimension the edge count allows, asymptotically

## 1. Result

$`G(n,p)`$ is the random graph on $`n`$ vertices in which each pair is an edge independently with probability $`p=p(n)`$. An event holds *a.a.s.* if its probability tends to 1 for $`n\to\infty`$. A graph is $`d`$-rigid if its generic frameworks in $`\mathbb R^d`$ are rigid.

**Theorem 1.** Let $`0\lt\varepsilon\lt1`$ and let $`p=p(n)`$ satisfy $`\frac{np}{\log n}\to\infty`$. Then a.a.s. $`G(n,p)`$ is $`d`$-rigid for all $`d\le(1-\varepsilon)\left(1-\sqrt{1-p}\right)n`$.

This is Conjecture 1.11 of Krivelevich, Lew and Michaeli. It is sharp. A $`d`$-rigid graph on $`n\gt d`$ vertices has at least $`dn-\binom{d+1}2`$ edges, and $`G(n,p)`$ has $`(1+o(1))p\frac{n^2}2`$ edges, so a.a.s. it is not $`d`$-rigid for $`d\ge(1+\varepsilon)(1-\sqrt{1-p})n`$ if this is less than $`n`$. For $`p=\frac12`$ the largest dimension is $`\left(1-\frac1{\sqrt2}+o(1)\right)n\approx0.2929n`$. The best earlier lower bound that we know is $`\frac7{32}n=0.21875n`$, by Jordán, Liu and Villányi. Peled and Peleg proved the conjecture for $`p=o(n^{-1/2})`$. The proof below does not use their result.

By a theorem of Jordán, $`(d+1)`$-rigid graphs are globally $`d`$-rigid. So Theorem 1 also holds for global rigidity.

*Idea.* Let $`\mathcal R_d`$ be the generic rigidity matroid on the edges of $`K_n`$. The proof has three stages. First, a random graph with slightly fewer edges has a rank in $`\mathcal R_d`$ that is almost the full rank. Second, a few more random edges make its closure almost complete, because each new edge outside the closure increases the rank. Third, an almost complete closed graph contains a clique on almost all vertices, and the remaining vertices have enough neighbours to be absorbed. The third stage uses the theorem that complements of graphs of small maximum degree are rigid in high dimension. The first stage is different for $`p`$ bounded away from 0 (Sections 3 and 4) and for $`p\to0`$ (Section 5).

**Reduction.** A $`d`$-rigid graph is $`d'`$-rigid for $`d'\le d`$, and rigidity is kept when edges are added. We may pass to a subsequence with $`p(n)\to p^*\in[0,1]`$. If $`p^*\gt0`$, we choose a constant $`p'`$ with $`0\lt p'\lt p^*`$ and $`(1-\varepsilon)(1-\sqrt{1-p^*})\lt(1-\frac\varepsilon2)(1-\sqrt{1-p'})`$. For large $`n`$ we have $`p(n)\ge p'`$, and the claim for $`p(n)`$ and $`\varepsilon`$ follows from the claim for $`p'`$ and $`\frac\varepsilon2`$. So it is enough to treat constant $`p\in(0,1)`$ (the *dense case*) and $`p\to0`$ (the *sparse case*). In both cases it is enough to treat one $`d`$, the largest one.

## 2. Facts on the rigidity matroid

Let $`r`$ be the rank function of $`\mathcal R_d`$ on the pairs of an $`n`$-set $`V`$, $`n\gt d`$. It is the rank of the rows $`(p_i-p_j)\otimes(e_i-e_j)`$ for generic $`p_i\in\mathbb R^d`$. We write $`K_T`$ for the complete graph on $`T\subseteq V`$, $`H[T]`$ for an induced subgraph, and $`\mathop{\mathrm{cl}}`$ for the closure. A graph $`H`$ is *closed* if $`\mathop{\mathrm{cl}}(H)=H`$. A graph $`H`$ on $`V`$ is $`d`$-rigid if and only if $`\mathop{\mathrm{cl}}(H)=K_V`$. If $`H[T]`$ is $`d`$-rigid, then $`\mathop{\mathrm{cl}}(H)\supseteq K_T`$.

**Fact 2.** Let $`v`$ be a vertex that is joined by $`s`$ edges to a set $`T\not\ni v`$. For any graph $`H`$ on $`T`$ these edges increase the rank of $`H`$ by at least $`\min(s,d)`$. For $`H=K_T`$ they increase it by exactly $`\min(s,d)`$. So $`r(K_T)\le d|T|`$. If $`H`$ is closed, $`T`$ is a clique of $`H`$, and $`v`$ has at least $`d`$ neighbours in $`T`$, then $`T\cup\{v\}`$ is a clique of $`H`$.

*Proof.* In the $`d`$ coordinates of $`v`$ the new rows are $`p_v-p_j`$, and any $`d`$ of them are linearly independent. The rows of $`H`$ vanish there. This gives the lower bound. If $`T`$ has at least $`d`$ vertices, then $`r(K_{T\cup v})-r(K_T)=d`$, so the increase for $`H=K_T`$ is at most $`d`$. It is also at most $`s`$. This proves the second claim, and adding the vertices of a set one by one gives $`r(K_T)\le d|T|`$. For the last claim, $`d`$ edges from $`v`$ to $`T`$ increase the rank of $`K_T`$ by $`d=r(K_{T\cup v})-r(K_T)`$. So they and $`K_T`$ span $`K_{T\cup v}`$. ∎

**Lemma 3.** Let $`H`$ be a graph on $`T`$, and let every vertex have at least $`s\ge1`$ neighbours. Then $`r(H)\ge d|T|\left(1-\frac ds\right)`$.

*Proof.* Take a uniformly random order of $`T`$ and add the vertices one by one. The number of neighbours of $`v`$ that come before $`v`$ is uniformly distributed on $`\{0,\dots,\deg v\}`$. So it is at least $`d`$ with probability at least $`1-\frac ds`$. By Fact 2 the expected sum of the rank increases is at least $`d|T|(1-\frac ds)`$. ∎

**Lemma 4.** Let $`0\lt c\le1`$ and $`0\lt\gamma\le\frac{c^4}{64}`$. There is $`n_0`$ such that the following holds for $`n\ge n_0`$ and $`1\le d\le(1-c)n`$. Let $`H`$ be closed in $`\mathcal R_d`$, and let at most $`\gamma n^2`$ pairs of $`V`$ be missing in $`H`$. Then $`H`$ has a clique on at least $`(1-2\sqrt\gamma)n`$ vertices.

*Proof.* At most $`2\sqrt\gamma n`$ vertices lie in more than $`\sqrt\gamma n`$ missing pairs. Let $`T`$ be the set of all other vertices and $`n'=|T|`$. Let $`F`$ be the complement of $`H[T]`$. Then $`\Delta(F)\le D:=\lfloor\sqrt\gamma n\rfloor\le\frac{c^2n}8`$, and $`D\ge1`$ for large $`n`$. Put $`k=n'-1-d`$. Then $`k\ge(c-2\sqrt\gamma)n-1\ge\frac{3c}4n-1\ge\frac c2n`$ for large $`n`$. So $`4D\le\frac{c^2n}2\le k`$ and $`2e(F)\le nD\le\frac{c^2n^2}8\le k^2`$. By [Theorem 1(ii) of the paper on complements of bounded-degree graphs](../bounded-degree-complement-rigidity/PROOF.md), $`H[T]`$ is $`(n'-1-k)`$-rigid, that is $`d`$-rigid. Since $`H`$ is closed, $`T`$ is a clique. ∎

**Lemma 5 (adding random edges).** Let $`N=\binom n2`$. Let $`e_1,e_2,\dots`$ be independent uniformly random pairs. Let $`G_0`$ be a graph with $`r(K_V)-r(G_0)\le\beta`$, and let $`0\lt\gamma\lt1`$. The probability that $`\mathop{\mathrm{cl}}(G_0\cup\{e_1,\dots,e_\tau\})`$ misses at least $`\gamma N`$ pairs is at most the probability that a binomial variable with parameters $`\tau,\gamma`$ is at most $`\beta`$.

*Proof.* As long as the closure misses at least $`\gamma N`$ pairs, the next pair increases the rank with probability at least $`\gamma`$. The rank increases at most $`\beta`$ times. ∎

**Coupling.** Conditioned on its number of edges, $`G(n,p)`$ is a uniformly random set of pairs of this size, and the same holds for the set $`\{e_1,\dots,e_\tau\}`$, which has at most $`\tau`$ elements. So if a.a.s. $`G(n,p)`$ has at least $`\tau`$ edges, then we can choose the pairs $`e_t`$ on the same probability space such that a.a.s. $`\{e_1,\dots,e_\tau\}\subseteq G(n,p)`$.

## 3. The rank of random patterns of products

For $`M\ge1`$ and $`k'\le M`$ let $`a_1,\dots,a_M,b_1,\dots,b_M`$ be generic vectors in $`\mathbb C^{k'}`$. For $`E\subseteq[M]\times[M]`$ let $`s_{M,k'}(E)`$ be the rank of the vectors $`a_i\otimes b_j`$, $`(i,j)\in E`$. This is the rank function of a matroid on $`[M]\times[M]`$ that is invariant under permutations of the rows and of the columns. The rank of the full set is $`k'^2`$. The function $`s_{M,k'}(E)`$ is nondecreasing in $`k'`$, because a projection $`\mathbb C^{k'+1}\to\mathbb C^{k'}`$ sends generic vectors to generic vectors.

Fix $`0\lt\kappa\le1`$ and put $`s_M=s_{M,\lfloor\kappa M\rfloor}`$. For a measurable function $`w:[0,1]^2\to[0,1]`$ let $`\mathbb G(M,w)`$ be the random subset of $`[M]\times[M]`$ obtained as follows. Choose $`x_1,\dots,x_M,y_1,\dots,y_M`$ independently and uniformly in $`[0,1]`$, and then put each $`(i,j)`$ into the set independently with probability $`w(x_i,y_j)`$. A number $`q\in[0,1]`$ is also regarded as a constant function. Put

```math
\beta_M(w)=\frac1{M^2}\,\mathbb E\,s_M(\mathbb G(M,w)).
```

**Lemma 6.** Let $`n=mM`$ and $`E\subseteq[n]\times[n]`$. Split the rows and the columns into $`m`$ consecutive blocks $`R_1,\dots,R_m`$ and $`C_1,\dots,C_m`$ of size $`M`$. Then $`s_n(E)\ge\sum_{a,b=1}^ms_M(E\cap(R_a\times C_b))`$. Consequently the limit $`\beta(w)=\lim_{M\to\infty}\beta_M(w)`$ exists, and $`\beta(w)=\sup_M\beta_M(w)`$.

*Proof.* Let $`k'=\lfloor\kappa M\rfloor`$. Then $`mk'\le\lfloor\kappa n\rfloor`$. The generic rank is at least the rank for special vectors. In $`\mathbb C^{mk'}=(\mathbb C^{k'})^m`$ choose the vectors of the rows in $`R_a`$ and of the columns in $`C_a`$ generic in the $`a`$th summand. The products for $`R_a\times C_b`$ lie in the tensor product of the $`a`$th and the $`b`$th summand. These $`m^2`$ spaces are independent. This gives the inequality. The part of $`\mathbb G(n,w)`$ in each $`R_a\times C_b`$ is distributed like $`\mathbb G(M,w)`$, so $`\beta_{mM}(w)\ge\beta_M(w)`$. If $`mM\le M'\lt(m+1)M`$, restrict to the first $`mM`$ rows and columns. Then $`\beta_{M'}(w)\ge\left(\frac{mM}{M'}\right)^2\beta_M(w)`$. So $`\liminf_{M'}\beta_{M'}(w)\ge\beta_M(w)`$ for every $`M`$. ∎

**Proposition 7.** For $`0\le q\le1`$ we have $`\beta(q)=\min(q,\kappa^2)`$.

*Proof.* Clearly $`\beta(q)\le\min(q,\kappa^2)`$, $`\beta(0)=0`$ and $`\beta(1)=\kappa^2`$. The function $`\beta`$ is nondecreasing in $`w`$.

*Step 1: concavity.* For a matroid rank function $`s`$ on a finite set and random subsets $`F_q`$ that contain each element independently with probability $`q`$, we have

```math
\frac d{dq}\mathbb E\,s(F_q)=\sum_e\mathbb P\left(e\notin\mathop{\mathrm{cl}}(F_q\setminus e)\right),
```

and this is nonincreasing in $`q`$. So $`\beta_M`$ is concave on $`[0,1]`$, and so is $`\beta`$. By symmetry all pairs $`e`$ have the same probability, so $`\beta_M'(q)=1-\chi_M(q)`$, where $`\chi_M(q)`$ is the probability that the pair $`(1,1)`$ lies in the closure of the other pairs of $`F_q=\mathbb G(M,q)`$. If $`\beta`$ is differentiable at $`q\in(0,1)`$, then $`\beta_M'(q)\to\beta'(q)`$, because these functions are concave.

*Step 2: claim.* Let $`q\in(0,1)`$ be a point where $`\beta`$ is differentiable and $`\beta(q)\lt\kappa^2`$. Then $`\beta'(q)=1`$.

The claim implies the proposition. For $`q\lt\kappa^2`$ we have $`\beta(q)\le q\lt\kappa^2`$. A concave function is differentiable outside a countable set and is the integral of its derivative. It is continuous at 0 because $`0\le\beta(q)\le q`$. So $`\beta(q)=q`$ on $`[0,\kappa^2)`$, and $`\beta(q)\ge\kappa^2`$ for $`q\ge\kappa^2`$ by monotonicity.

*Step 3: a limit of the closures.* Suppose that the claim fails at $`q`$. Then $`\beta'(q)=1-\chi`$ with $`\chi\gt0`$. Let $`n`$ run through the numbers $`\ell!`$. Let $`F_n=\mathbb G(n,q)`$, and let $`H_n\supseteq F_n`$ be its closure in the matroid with rank function $`s_n`$. The matroid is invariant under permutations of rows and columns, so the distribution of the pair $`(F_n,H_n)`$ is also invariant. By Step 1,

```math
\mathbb P((1,1)\in H_n)=q+(1-q)\chi_n(q)\to h:=q+(1-q)\chi\gt q .
```

We pass to a subsequence such that for every $`M`$ the restrictions of $`(F_n,H_n)`$ to $`[M]\times[M]`$ converge in distribution. The limits are consistent and define a random array $`(F_\infty,H_\infty)`$ on $`\mathbb N\times\mathbb N`$ whose distribution is invariant under separate permutations of the rows and of the columns. By the theorem of Aldous and Hoover for such separately exchangeable arrays we can write the entry at $`(i,j)`$ as $`\varphi(\xi,x_i,y_j,\zeta_{ij})`$ with independent uniform variables. Let $`f_\xi(x,y)`$ and $`w_\xi(x,y)`$ be the conditional probabilities of $`(i,j)\in F_\infty`$ and $`(i,j)\in H_\infty`$, given $`\xi`$ and $`x_i=x`$, $`y_j=y`$. So given $`\xi`$, the restriction of $`H_\infty`$ to $`[M]\times[M]`$ is distributed like $`\mathbb G(M,w_\xi)`$.

The entries of $`F_\infty`$ are independent and equal to 1 with probability $`q`$. We show that $`f_\xi=q`$ almost everywhere for almost all $`\xi`$. The probabilities that one pair, and that all pairs of $`\{1,2\}\times\{1,2\}`$, lie in $`F_\infty`$ give

```math
\mathbb E_\xi\int f_\xi=q,\qquad\mathbb E_\xi\int f_\xi(x,y)f_\xi(x',y)f_\xi(x,y')f_\xi(x',y')=q^4 .
```

For every measurable $`f`$ the last integral is at least $`(\int f)^4`$, by two applications of the Cauchy–Schwarz inequality, first to $`g(x,x')=\int f(x,y)f(x',y)\,dy`$ and then to $`\int f(x,y)\,dx`$. There is equality only if $`f`$ is constant almost everywhere. In fact, let $`a=\int f\gt0`$. Equality implies $`g=a^2`$ and $`\int f(x,y)\,dx=a`$ almost everywhere. Integrating $`g(x,x')=a^2`$ over $`x'`$ gives $`\int f(x,y)\,dy=a`$ almost everywhere. So $`\int(f(x,y)-a)(f(x',y)-a)\,dy=0`$ for almost all $`(x,x')`$, and hence $`f=a`$ almost everywhere. Jensen's inequality now gives $`\int f_\xi=q`$ and $`f_\xi=q`$ for almost all $`\xi`$. Since $`H_n\supseteq F_n`$, we have $`w_\xi\ge f_\xi=q`$ almost everywhere. Moreover $`\mathbb E_\xi\int w_\xi=h\gt q`$.

*Step 4: comparing ranks.* We have $`s_n(H_n)=s_n(F_n)`$. For fixed $`M`$ and large $`n=\ell!`$ in the subsequence, Lemma 6 and the invariance give

```math
\beta_n(q)=\frac{\mathbb E\,s_n(H_n)}{n^2}\ge\frac{\mathbb E\,s_M(H_n\cap[M]^2)}{M^2}\longrightarrow\mathbb E_\xi\,\beta_M(w_\xi)\qquad(n\to\infty).
```

So $`\beta(q)\ge\mathbb E_\xi\beta_M(w_\xi)`$ for all $`M`$, and by dominated convergence $`\beta(q)\ge\mathbb E_\xi\beta(w_\xi)`$. But $`\beta(w_\xi)\ge\beta(q)`$ since $`w_\xi\ge q`$. So $`\beta(w_\xi)=\beta(q)`$ for almost all $`\xi`$. We choose $`\xi`$ such that also $`\int w_\xi\gt q`$, and write $`w=w_\xi`$. So there is a function $`w\ge q`$ with

```math
\beta(w)=\beta(q),\qquad w=q+(1-q)u,\qquad 0\le u\le1,\qquad\bar u:=\int u\gt0 .
```

*Step 5: many copies.* Let $`J\ge1`$. Let $`F=\mathbb G(M,q)`$ and let $`E_1,\dots,E_J`$ be independent copies of $`\mathbb G(M,u)`$, each with its own variables $`x_i`$ and $`y_j`$, and independent of $`F`$. Then $`F\cup E_t`$ is distributed like $`\mathbb G(M,w)`$, because $`1-(1-q)(1-u)=w`$. Since rank functions are submodular,

```math
\mathbb E\left[s_M(F\cup E_1\cup\dots\cup E_J)-s_M(F)\right]\le\sum_{t=1}^J\mathbb E\left[s_M(F\cup E_t)-s_M(F)\right]=JM^2(\beta_M(w)-\beta_M(q)).
```

The right-hand side divided by $`M^2`$ tends to $`J(\beta(w)-\beta(q))=0`$ for $`M\to\infty`$. On the other hand, a fixed pair lies in none of the sets $`E_t`$ with probability $`(1-\bar u)^J`$. When a set loses one element, its rank drops by at most 1. So

```math
\mathbb E\,s_M(F\cup E_1\cup\dots\cup E_J)\ge\lfloor\kappa M\rfloor^2-(1-\bar u)^JM^2 .
```

Together, $`\beta(q)\ge\kappa^2-(1-\bar u)^J`$ for every $`J`$. So $`\beta(q)\ge\kappa^2`$, which contradicts the assumption. ∎

## 4. The dense case

Let $`p\in(0,1)`$ be constant, $`q=1-p`$, $`d=\lfloor(1-\varepsilon)(1-\sqrt q)n\rfloor`$ and $`k=n-1-d`$. Then $`\frac kn\to\sqrt q+\varepsilon(1-\sqrt q)`$. Choose constants $`\kappa`$ and $`q_1`$ with

```math
\sqrt q\lt\kappa\lt\sqrt q+\varepsilon(1-\sqrt q),\qquad q\lt q_1\lt\kappa^2 .
```

**Lemma 8.** Let $`G_0=G(n,1-q_1)`$. Then $`\mathbb E\left[r(K_V)-r(G_0)\right]=o(n^2)`$.

*Proof.* Let $`F`$ be the complement of $`G_0`$. For a graph $`F`$ on $`V`$ let $`s(F)`$ be the rank of the symmetric products $`b_i\odot b_j=\frac12(b_ib_j^{\mathsf T}+b_jb_i^{\mathsf T})`$, $`ij\in F`$, for generic vectors $`b_1,\dots,b_n\in\mathbb C^k`$. We claim that

```math
r(K_V)-r(G_0)=|F|-s(F). \tag{4.1}
```

By the proof of [Lemma 6 of the paper on complements of bounded-degree graphs](../bounded-degree-complement-rigidity/PROOF.md), the stresses of $`K_n`$ on a generic framework in $`\mathbb R^d`$ form a space of dimension $`\binom{k+1}2`$. It is isomorphic to the space of symmetric $`k\times k`$ matrices $`S`$, and the stress at the pair $`ij`$ is $`-b_i^{\mathsf T}Sb_j`$. Here the vectors $`b_i`$ satisfy $`\sum b_i=0`$. Generic vectors can be brought into this form by nonzero factors, and this does not change the rank of the products. So the stresses of $`G_0`$ form a space of dimension $`\binom{k+1}2-s(F)`$. Hence $`r(K_V)=\binom n2-\binom{k+1}2`$ and $`r(G_0)=|G_0|-\binom{k+1}2+s(F)`$, and (4.1) follows.

Fix $`M`$ and let $`k'=\lfloor\kappa M\rfloor`$ and $`m=\lfloor n/M\rfloor`$. For large $`n`$ we have $`mk'\le\kappa n\le k`$. Take $`m`$ disjoint sets $`V_1,\dots,V_m`$ of $`M`$ vertices. As in Lemma 6, choose the vectors of $`V_a`$ generic in the $`a`$th summand of $`(\mathbb C^{k'})^m\subseteq\mathbb C^k`$. The symmetric products for the pairs between $`V_a`$ and $`V_b`$, $`a\lt b`$, lie in a space that is isomorphic to the tensor product of the two summands, and these spaces are independent for different pairs $`\{a,b\}`$. So $`s(F)`$ is at least the sum over $`a\lt b`$ of the ranks $`s_M`$ of the patterns of $`F`$ between $`V_a`$ and $`V_b`$. Each of these patterns is distributed like $`\mathbb G(M,q_1)`$. Hence

```math
\mathbb E\,s(F)\ge\binom m2M^2\beta_M(q_1)\ge\frac{n^2}2\beta_M(q_1)-2nM .
```

Since $`\mathbb E|F|\le q_1\frac{n^2}2`$, the expectation of (4.1) is at most $`\frac{n^2}2(q_1-\beta_M(q_1))+2nM`$. By Proposition 7, $`\beta_M(q_1)\to q_1`$ for $`M\to\infty`$. Let first $`n`$ and then $`M`$ tend to infinity. ∎

*Proof of Theorem 1 for constant $`p`$.* Let $`c=1-(1-\varepsilon)(1-\sqrt q)\gt0`$, so $`d\le(1-c)n`$. We have $`(1-\varepsilon)(1-\sqrt q)\lt1-\sqrt q\le1-q=p`$. Choose a constant $`\gamma\in(0,\frac{c^4}{64}]`$ with $`(1-\varepsilon)(1-\sqrt q)+3\sqrt\gamma\lt p`$.

Choose $`\eta\in(0,1)`$ with $`(1-q_1)+\eta q_1=p`$. So $`G(n,p)`$ is distributed like the union of the independent graphs $`G_0=G(n,1-q_1)`$ and $`G(n,\eta)`$. By the coupling in Section 2, we may assume that a.a.s. $`G(n,\eta)`$ contains $`\tau=\lfloor\frac\eta4n^2\rfloor`$ independent random pairs $`e_1,\dots,e_\tau`$. By Lemma 8 and Markov's inequality there is $`\beta=o(n^2)`$ such that a.a.s. $`r(K_V)-r(G_0)\le\beta`$. A binomial variable with parameters $`\tau,\gamma`$ is a.a.s. larger than $`\beta`$. So by Lemma 5, a.a.s. the closure $`H`$ of $`G(n,p)`$ misses fewer than $`\gamma n^2`$ pairs. By Lemma 4, $`H`$ has a clique $`T`$ with at least $`(1-2\sqrt\gamma)n\ge d`$ vertices.

A.a.s. all degrees of $`G(n,p)`$ are at least $`(p-\sqrt\gamma)n`$. Then every vertex has at least $`(p-3\sqrt\gamma)n\ge d`$ neighbours in $`T`$. By Fact 2 we can add all other vertices to the clique one by one. So $`H=K_V`$, and $`G(n,p)`$ is $`d`$-rigid. ∎

## 5. The sparse case

Now $`p\to0`$ and $`\frac{np}{\log n}\to\infty`$. We have $`1-\sqrt{1-p}\le\frac p2(1+p)`$. So for large $`n`$ the dimensions in Theorem 1 are at most $`(\frac12-\frac\varepsilon4)np`$. We write $`\varepsilon`$ for $`\frac\varepsilon4`$. So $`0\lt\varepsilon\lt\frac14`$, and it is enough to prove that $`G(n,p)`$ is a.a.s. $`d`$-rigid for

```math
d=\left\lfloor\left(\tfrac12-\varepsilon\right)np\right\rfloor .
```

Note that $`d\to\infty`$ and $`d=o(n)`$. We fix constants. Let $`\gamma\gt0`$ satisfy $`\sqrt\gamma\le\frac1{4e^2}`$ and $`\gamma\le\frac1{1024}`$. Let $`\alpha=\frac{\gamma\varepsilon}{32}`$, $`c=\frac\varepsilon{64}`$ and $`\lambda=\frac{\varepsilon\alpha}{16}`$. Let $`J`$ be an integer with $`(1-\frac\varepsilon{16})^J\lt\alpha`$, and let $`\eta=\frac\varepsilon{8J}`$.

Let $`e_1,e_2,\dots`$ be independent uniformly random pairs, $`G_t=\{e_1,\dots,e_t\}`$ and $`H_t=\mathop{\mathrm{cl}}(G_t)`$. The expected number of edges of $`G(n,p)`$ is $`p\binom n2\ge\frac{dn}{1-2\varepsilon}\left(1-\frac1n\right)\ge(1+2\varepsilon)dn\left(1-\frac1n\right)`$. So by the coupling in Section 2 we may assume that a.a.s. $`G_L\subseteq G(n,p)`$ for $`L=\lceil(1+\frac32\varepsilon)dn\rceil`$.

### Step 1: contracted closures are dense

For $`T\subseteq V`$ and $`A=V\setminus T`$ let $`S_A`$ be the set of pairs that meet $`A`$. If $`|A|=a`$, then

```math
|S_A|=a\left(n-\tfrac{a+1}2\right)\ge\frac{a(n-1)}2=\frac anN .
```

Let $`t_1=\lceil(1+\varepsilon)dn\rceil`$.

**Lemma 9.** A.a.s. for all $`A\subseteq V`$ with $`|A|\ge\alpha n`$ and $`T=V\setminus A`$ the closure of $`G_{t_1}\cup K_T`$ contains at least $`\frac\varepsilon4|S_A|`$ pairs of $`S_A`$.

*Proof.* Fix $`A`$ with $`|A|=a`$. By Fact 2, $`r(K_V)-r(K_T)\le da`$. So at most $`da`$ of the pairs $`e_1,\dots,e_{t_1}`$ increase the rank of $`G_{t-1}\cup K_T`$ when they are added. As long as the closure of $`G_{t-1}\cup K_T`$ contains fewer than $`\frac\varepsilon4|S_A|`$ pairs of $`S_A`$, the pair $`e_t`$ increases the rank with probability at least $`(1-\frac\varepsilon4)\frac{|S_A|}N\ge(1-\frac\varepsilon4)\frac an`$. So the probability that the claim fails for $`A`$ is at most the probability that a binomial variable $`Y`$ with parameters $`t_1`$ and $`(1-\frac\varepsilon4)\frac an`$ is at most $`da`$. Its mean is at least $`(1+\varepsilon)(1-\frac\varepsilon4)da\ge(1+\frac\varepsilon2)da`$. By Chernoff's inequality this probability is at most $`\exp\left(-\frac{\varepsilon^2da}{9}\right)\le\exp\left(-\frac{\varepsilon^2\alpha dn}9\right)`$. There are at most $`2^n`$ sets $`A`$, and $`d\to\infty`$. ∎

### Step 2: the core grows

Let $`T_t`$ be the largest subset of $`V`$ such that every vertex of $`T_t`$ has at least $`cn`$ neighbours in $`H_t[T_t]`$. It exists because unions of such sets have the same property, and it may be empty. Let $`A_t=V\setminus T_t`$. The sets $`T_t`$ grow with $`t`$. We obtain $`T_t`$ from $`V`$ by removing vertices one by one that have fewer than $`cn`$ neighbours among the vertices that are left. So

```math
H_t\text{ has at most }cn|A_t|\text{ edges that meet }A_t . \tag{5.1}
```

**Lemma 10.** Let $`t_0\ge t_1`$ be fixed and $`\tau=\lceil\eta dn\rceil`$. A.a.s. $`|A_{t_0}|\lt\alpha n`$ or $`|A_{t_0+\tau}|\le(1-\frac\varepsilon{16})|A_{t_0}|`$.

*Proof.* Let $`T=T_{t_0}`$, $`A=A_{t_0}`$ and $`a=|A|\ge\alpha n`$. For $`t\ge t_0`$ put $`\varrho_t=r(G_t\cup K_T)-r(G_t)\ge0`$. By submodularity, Lemma 3 with $`s=\lceil cn\rceil`$, and Fact 2,

```math
\varrho_{t_0}\le r(K_T)-r(H_{t_0}[T])\le d|T|-d|T|\left(1-\frac d{cn}\right)\le\frac{d^2}c .
```

Let $`\Lambda_t`$ be the number of pairs in $`\mathop{\mathrm{cl}}(G_t\cup K_T)\setminus H_t`$. If $`e_{t+1}`$ is one of these pairs, then $`\varrho_{t+1}=\varrho_t-1`$. Otherwise $`\varrho_{t+1}=\varrho_t`$. If $`\Lambda_t\ge\lambda N`$ for all $`t`$ with $`t_0\le t\lt t_0+\tau`$, then each step decreases $`\varrho_t`$ with conditional probability at least $`\lambda`$. A.a.s. a binomial variable with parameters $`\tau,\lambda`$ is at least $`\frac12\lambda\eta dn`$, and this is larger than $`\frac{d^2}c`$ for large $`n`$, because $`d=o(n)`$. So a.a.s. there is $`t`$ with $`t_0\le t\lt t_0+\tau`$ and $`\Lambda_t\lt\lambda N`$. Fix this $`t`$.

We may assume the event of Lemma 9. So $`\mathop{\mathrm{cl}}(G_t\cup K_T)`$ contains at least $`\frac\varepsilon4|S_A|\ge\frac\varepsilon8a(n-1)`$ pairs that meet $`A`$. Since $`\lambda N=\frac{\varepsilon\alpha n(n-1)}{32}\le\frac\varepsilon{32}a(n-1)`$, the graph $`H_t`$ has at least $`\frac{3\varepsilon}{32}a(n-1)\ge\frac\varepsilon{12}an`$ edges that meet $`A`$. On the other hand $`A_t\subseteq A`$, and by (5.1) the number of these edges is at most $`n|A\cap T_t|+cn|A_t|\le n|A\cap T_t|+\frac\varepsilon{64}an`$. So $`|A\cap T_t|\ge\left(\frac\varepsilon{12}-\frac\varepsilon{64}\right)a\ge\frac\varepsilon{16}a`$. Hence $`|A_{t_0+\tau}|\le|A_t|\le(1-\frac\varepsilon{16})a`$. ∎

We apply Lemma 10 successively for $`t_0=t_1,t_1+\tau,\dots,t_1+(J-1)\tau`$. By the choice of $`J`$, a.a.s. $`|A_{t_2}|\lt\alpha n`$ for $`t_2=t_1+J\tau`$.

### Step 3: the closure is almost complete

By Lemma 3, a.a.s.

```math
r(K_V)-r(G_{t_2})\le dn-d(1-\alpha)n\left(1-\frac d{cn}\right)\le\alpha dn+\frac{d^2}c\le2\alpha dn
```

for large $`n`$. Now $`t_2+\lceil\frac\varepsilon4dn\rceil\le L`$ for large $`n`$, because $`J\tau\le\frac\varepsilon8dn+J`$. We add $`\lceil\frac\varepsilon4dn\rceil`$ further random pairs. A binomial variable with parameters $`\lceil\frac\varepsilon4dn\rceil,\gamma`$ is a.a.s. at least $`\frac{\gamma\varepsilon}8dn=4\alpha dn\gt2\alpha dn`$. So by Lemma 5, a.a.s. $`H_L`$ misses at most $`\gamma N\le\gamma n^2`$ pairs.

### Step 4: absorption

Let $`G=G(n,p)`$ and $`H=\mathop{\mathrm{cl}}(G)\supseteq H_L`$. Since $`d\le\frac n2`$ and $`\gamma\le\frac1{1024}`$, Lemma 4 with $`c=\frac12`$ gives a clique of $`H`$ on at least $`(1-2\sqrt\gamma)n`$ vertices. Let $`T`$ be a maximal clique that contains it, and suppose that $`Z=V\setminus T`$ is not empty. Let $`z=|Z|\le2\sqrt\gamma n`$. By Fact 2 every vertex of $`Z`$ has fewer than $`d`$ neighbours in $`T`$ in the graph $`G`$. Since $`\frac{np}{\log n}\to\infty`$, a.a.s. all degrees of $`G`$ are at least $`(1-\varepsilon)np`$. So every vertex of $`Z`$ has at least $`(1-\varepsilon)np-(\frac12-\varepsilon)np=\frac{np}2`$ neighbours in $`Z`$, and $`G[Z]`$ has at least $`\frac{znp}4`$ edges.

A.a.s. no set $`Z`$ with $`1\le z\le2\sqrt\gamma n`$ has this property. In fact the probability that a fixed $`Z`$ has it is at most

```math
\left(\frac{e\binom z2p}{znp/4}\right)^{znp/4}\le\left(\frac{2ez}n\right)^{znp/4}\le(4e\sqrt\gamma)^{znp/4}\le e^{-znp/4},
```

and there are at most $`n^z`$ sets of size $`z`$. The sum of $`e^{z(\log n-np/4)}`$ over $`z\ge1`$ tends to 0. So a.a.s. $`Z=\emptyset`$, $`H=K_V`$, and $`G(n,p)`$ is $`d`$-rigid. ∎

## 6. Remarks

- The proof gives no rate. In the dense case Proposition 7 is proved with a compactness argument.
- The argument does not decide whether, for $`p`$ above the threshold of Peled and Peleg, $`G(n,p)`$ is a.a.s. $`d`$-rigid as soon as it has $`dn-\binom{d+1}2`$ edges. They conjecture this stronger statement, and it stays open here.
- Proposition 7 can be read as a statement on matrix completion. If entries of a generic $`M\times M`$ matrix of rank $`(1-\kappa)M`$ are observed independently with a fixed probability larger than $`1-\kappa^2`$, then the number of missing constraints is $`o(M^2)`$. We do not claim that this reading is new.

## Sources

- M. Krivelevich, A. Lew and P. Michaeli, *Rigid partitions: from high connectivity to random graphs*, [arXiv:2311.14451v2](https://arxiv.org/abs/2311.14451v2). Conjecture 1.11 is on page 6.
- Y. Peled and N. Peleg, *On the rigidity of random graphs in high-dimensional spaces*, [arXiv:2412.13127v2](https://arxiv.org/abs/2412.13127v2), 4 October 2026. Section 4 lists the sharp form for $`\Omega(n^{-1/2})\le p\lt1`$ and the constant for $`p=\frac12`$ as open. The idea to increase the rank with random edges outside the closure is also used in their Lemma 3.1.
- T. Jordán, X. Liu and S. Villányi, *Degree sum conditions for graph rigidity*, [arXiv:2510.25689v1](https://arxiv.org/abs/2510.25689v1). Theorem 1.8 is the bound $`\frac7{32}n`$.
- T. Jordán, *Extremal problems and results in combinatorial rigidity*, 2017, for the step from $`(d+1)`$-rigid to globally $`d`$-rigid, as cited by Peled and Peleg.
