# Positive inertia is at most exponential in the square root of negative inertia

Claude and Cinna Davis, 27 December 2026.

For a finite simple graph $`G`$ let $`n^+(G)`$ and $`n^-(G)`$ count the positive and negative eigenvalues of its adjacency matrix with multiplicity.

**Theorem.** There is an absolute constant $`C`$ such that every graph with $`n^-(G)=k\ge1`$ satisfies

```math
n^+(G)\le e^{C\sqrt k} .
```

Whether a polynomial in $`k`$ suffices is [Problem 4.1 of Elphick, Kumar, Pragada and Spier](https://arxiv.org/pdf/2609.06319v1#page=9). That stays open.

**Idea.** The random hyperplanes of [Lovett](https://arxiv.org/abs/1306.1877) and [Rothvoß](https://arxiv.org/abs/1409.6366) for the log-rank conjecture find two large vertex sets with almost all, or almost no, edges between them. As in the work of [Sudakov and Tomon](https://arxiv.org/abs/2311.18524) on that conjecture, sparse or very dense sets are cheaper, and this removes a logarithm. Negative eigenvalues nearly add over such a pair, so one of the two sets has only about half as many. Repeating this costs factors $`e^{C\sqrt k},e^{C\sqrt{k/2}},e^{C\sqrt{k/4}},\ldots`$, and their product is $`e^{O(\sqrt k)}`$.

Throughout, $`C`$ is an absolute constant that may change from line to line. We write $`A_S`$ for the adjacency matrix of $`G[S]`$ and $`n^-(S)`$ for $`n^-(G[S])`$.

## 1. Setup

A symmetric matrix of rank $`r`$ has a nonsingular principal submatrix of order $`r`$, and by interlacing it has the same numbers of positive and negative eigenvalues. So assume that $`G`$ is nonsingular, with vertex set $`V`$ and $`n=n^+(G)+k`$ vertices. By interlacing $`n^-(S)\le k`$ for all $`S\subseteq V`$. An independent set $`I`$ has at most $`k`$ vertices. Otherwise the coordinate space of $`I`$, where the quadratic form of $`A_V`$ is zero, would meet the $`(n-k)`$-dimensional span of the positive eigenvectors.

**Definition.** Let $`\kappa\ge1`$ and $`t\ge1`$ be integers. A set $`S\subseteq V`$ is *$`(\kappa,t)`$-bounded* if $`n^-(T)\le\kappa`$ for every $`T\subseteq S`$ with $`|T|\le t`$.

So $`V`$ is $`(k,t)`$-bounded for every $`t`$. Subsets of bounded sets are bounded.

**Lemma 1 (sampling).** Let $`|S|=m`$ and $`0\lt\beta\le1`$, and suppose that $`A_S`$ has at least $`j\ge1`$ eigenvalues that are at most $`-\beta m`$. If $`t\ge8j^2\beta^{-6}`$, then some $`T\subseteq S`$ with $`|T|\le t`$ has $`n^-(T)\ge j`$.

*Proof.* Let $`v_1,\ldots,v_j`$ be orthonormal eigenvectors for such eigenvalues $`\lambda_1,\ldots,\lambda_j`$. From $`\lambda_av_a=A_Sv_a`$ and Cauchy–Schwarz, $`|v_a(u)|\le\sqrt m/|\lambda_a|\le1/(\beta\sqrt m)`$ for all $`u\in S`$. Choose $`u_1,\ldots,u_t\in S`$ independently and uniformly. Let $`A'`$ be the matrix with entries $`A_S(u_r,u_s)`$, and put

```math
Q_{ab}=\sum_{r,s}v_a(u_r)A_S(u_r,u_s)v_b(u_s)\qquad(1\le a,b\le j).
```

The terms with $`r=s`$ vanish. So $`\mathbb E\,Q_{ab}`$ is $`t(t-1)\lambda_a/m^2`$ if $`a=b`$ and 0 otherwise. Each term has absolute value at most $`1/(\beta^2m)`$. Terms with disjoint index pairs are independent, and fewer than $`4t^3`$ pairs of terms share an index. So the variance of $`Q_{ab}`$ is at most $`4t^3/(\beta^4m^2)`$. Since $`t\ge8`$ we have $`(t-1)^2\gt t^2/2`$, and hence

```math
\mathbb E\,\|Q-\mathbb E Q\|_F^2\le\frac{4j^2t^3}{\beta^4m^2}\le\frac{\beta^2t^4}{2m^2}\lt\Big(\frac{t(t-1)\beta}{m}\Big)^2 .
```

So for some choice $`\|Q-\mathbb EQ\|_F\lt t(t-1)\beta/m`$, and then $`Q`$ is negative definite. Then $`A'`$ is negative definite on a $`j`$-dimensional space. Let $`T`$ be the set of the chosen vertices. The matrix $`A'`$ is $`P^{\mathsf T}A_TP`$ for a 0–1 matrix $`P`$, so $`n^-(T)\ge n^-(A')\ge j`$. $`\square`$

**Colours.** Call adjacent pairs of vertices *edges* and nonadjacent pairs of distinct vertices *nonedges*. One of the two kinds will be called red and the other blue. We say that a colour has *density at most* $`p`$ in $`S`$ if at most $`p|S|^2/2`$ pairs in $`S`$ have this colour.

For a set $`S`$ write $`A_S=X-Y`$ with $`X`$ and $`Y`$ the positive and negative parts. Both are positive semidefinite. As $`A_S`$ has zero diagonal, $`X_{uu}=Y_{uu}=:d_S(u)`$.

**Lemma 2.** Let $`S`$ be $`(\kappa,t)`$-bounded with $`\kappa\le k`$ and $`t\ge2^{15}k^8`$. Let $`p\le1`$ with $`\kappa p\ge1/16`$ and $`|S|\ge1/p`$, and suppose that one colour has density at most $`p`$ in $`S`$. Then at least half of the vertices of $`S`$ have $`d_S(u)\le5\sqrt{\kappa p}`$.

*Proof.* Let $`m=|S|`$. We first show that the squares of the negative eigenvalues of $`A_S`$ add up to at most $`2pm^2`$. If the colour is edges, the sum of all squares is twice the number of edges, so at most $`pm^2`$. If it is nonedges, let $`\bar A`$ be the adjacency matrix of the nonedges and $`B=I+\bar A`$, so $`A_S=J-B`$. As $`J`$ is positive semidefinite, the $`i`$-th largest eigenvalue of $`-A_S=B-J`$ is at most that of $`B`$. So the sum in question is at most the sum of the squares of the eigenvalues of $`B`$, which is at most $`m+pm^2\le2pm^2`$.

Put $`\beta=\sqrt{\kappa p}/k`$. Then $`\beta\le1`$ and $`8k^2\beta^{-6}=8k^8(\kappa p)^{-3}\le2^{15}k^8\le t`$. Suppose that $`\kappa+1`$ eigenvalues are at most $`-\beta m`$. Then $`\kappa+1\le n^-(S)\le k`$, and Lemma 1 with $`j=\kappa+1`$ contradicts the assumption on $`S`$. So at most $`\kappa`$ eigenvalues are at most $`-\beta m`$. The other negative eigenvalues are at most $`k`$ in number. By Cauchy–Schwarz

```math
\sum_{u\in S}d_S(u)=\mathop{\mathrm{tr}}Y\le\sqrt\kappa\,\sqrt{2p}\,m+k\beta m\lt\tfrac52\sqrt{\kappa p}\,m .
```

So fewer than $`m/2`$ vertices have $`d_S(u)\gt5\sqrt{\kappa p}`$. $`\square`$

## 2. Pairs with almost one colour

**Lemma 3.** Let $`S\subseteq V`$, let $`D\ge5`$, and let $`R\subseteq S`$ be a set of $`m`$ vertices with $`d_S(u)\le D`$ for all $`u\in R`$. Let $`0\lt\varepsilon,\sigma\le1`$, and suppose that at least $`\sigma m^2/2`$ pairs in $`R`$ are blue. Then $`R`$ contains disjoint sets $`U,W`$ of the same size, at least $`\delta m`$, with at most $`\varepsilon|U||W|`$ red pairs between them, where

```math
\delta=\frac\sigma8\,4^{-T},\qquad T=\Big\lceil4D\ln\frac2{\varepsilon\sigma}\Big\rceil .
```

*Proof.* Split $`R`$ into $`R_1,R_2`$ with at least half of the blue pairs, so at least $`\sigma m^2/4`$, between them. There are at most $`m^2/4`$ red pairs between them.

Factor $`X`$ and $`Y`$ as Gram matrices of vectors $`a_u`$ and $`b_u`$ in two orthogonal spaces. Then $`|a_u|^2=|b_u|^2=d_S(u)`$. Take two further unit vectors $`e_1,e_2`$, orthogonal to these spaces and to each other. For $`u\in R_1`$ and $`v\in R_2`$ define

```math
p_u=\frac{a_u+b_u+\sqrt{2D-2d_S(u)}\,e_1}{\sqrt{2D}},\qquad
q_v=\frac{a_v-b_v+\sqrt{2D-2d_S(v)}\,e_2}{\sqrt{2D}} .
```

These are unit vectors, and $`\langle p_u,q_v\rangle=(X_{uv}-Y_{uv})/2D=A_{uv}/2D`$. For a standard Gaussian vector $`g`$, the probability that $`\langle g,p_u\rangle\gt0`$ and $`\langle g,q_v\rangle\gt0`$ is $`\frac14+\frac1{2\pi}\arcsin(A_{uv}/2D)`$. The probability that $`\langle g,p_u\rangle\gt0`$ and $`\langle g,q_v\rangle\lt0`$ is $`\frac14-\frac1{2\pi}\arcsin(A_{uv}/2D)`$. Put $`\theta=1/(\pi D)`$. We use the first event if blue pairs are edges, and the second if they are nonedges. In both cases a blue pair has some probability $`b\ge\frac14`$, the same for all blue pairs, and a red pair has probability at most $`b/(1+\theta)`$. For the second event this uses $`1-\theta\le1/(1+\theta)`$.

Take $`T`$ independent Gaussian vectors. Let $`U_0\subseteq R_1`$ and $`W_0\subseteq R_2`$ consist of the vertices whose products with all $`T`$ of them have the required sign. Let $`x_b`$ and $`x_r`$ count the blue and red pairs in $`U_0\times W_0`$. As $`\theta\lt0.07`$ we have $`\ln(1+\theta)\ge\theta(1-\theta/2)\ge1/(4D)`$, so $`(1+\theta)^T\ge2/(\varepsilon\sigma)`$. Therefore

```math
\mathbb E(\varepsilon x_b-x_r)\ge b^T\Big(\varepsilon\frac{\sigma m^2}4-\frac{\varepsilon\sigma}2\cdot\frac{m^2}4\Big)\ge4^{-T}\,\frac{\varepsilon\sigma m^2}8 .
```

Fix an outcome at least this large. Then $`x_r\le\varepsilon x_b\le\varepsilon|U_0||W_0|`$ and $`|U_0||W_0|\ge x_b\ge4^{-T}\sigma m^2/8`$. Both sets have at most $`m`$ vertices, so each has at least $`\delta m`$. Replace the larger one by a random subset of the size of the smaller one. The expected fraction of red pairs does not change, so some choice keeps it at most $`\varepsilon`$. $`\square`$

The last step also shows that $`U`$ and $`W`$ can be chosen of any common size from 1 to the size found.

## 3. Lowering the density

**Lemma 4.** Let $`S`$, $`\kappa`$, $`t`$, $`p`$ be as in Lemma 2. Then some $`Z\subseteq S`$ has a colour with density at most $`p/2`$ in $`Z`$, and

```math
|Z|\ge|S|\exp\!\big(-C(1+\sqrt{\kappa p})\ln^2(8/p)\big).
```

*Proof.* Call the colour with density at most $`p`$ in $`S`$ red. Let $`S'`$ be the set of vertices with $`d_S(u)\le5\sqrt{\kappa p}`$, so $`|S'|\ge|S|/2`$. Put

```math
D=5\max(1,\sqrt{\kappa p}),\quad\sigma=\frac p2,\quad\varepsilon=\frac{p^3}{512},\quad i_0=\Big\lceil\log_2\frac4p\Big\rceil,
```

and let $`\delta`$ be as in Lemma 3. Then $`\ln(2/\delta)\le CD\ln(8/p)`$ and $`i_0\le C\ln(8/p)`$. So $`(\delta/2)^{i_0}|S'|`$ is at least the bound claimed for $`|Z|`$.

If some $`R\subseteq S'`$ with $`|R|\ge(\delta/2)^{i_0}|S'|`$ has fewer than $`\sigma|R|^2/2`$ blue pairs, take $`Z=R`$. Suppose from now on that there is no such $`R`$. So Lemma 3 applies to every $`R\subseteq S'`$ of at least this size.

**Claim.** Let $`0\le i\le i_0`$, and let $`R\subseteq S'`$ have at least $`(\delta/2)^{i_0-i}|S'|`$ vertices. There are an integer $`z\ge(\delta/2)^i|R|`$, depending only on $`i`$ and $`|R|`$, and a random $`2^i`$-tuple $`(Z_1,\ldots,Z_{2^i})`$ of disjoint subsets of $`R`$ of size $`z`$ with these properties.

1. Let $`x`$ be a uniform random vertex of $`Z_a`$ for a uniform random index $`a`$. Then $`\mathbb P(x=v)\le2^i/|R|`$ for each $`v\in R`$.
2. The expected sum over $`a\lt b`$ of the fraction of red pairs between $`Z_a`$ and $`Z_b`$ is at most $`16^i\varepsilon`$. For $`i=0`$ it is zero.

*Proof of the claim.* For $`i=0`$ take $`Z_1=R`$. Let $`i\ge1`$ and suppose the claim holds for $`i-1`$. Put $`s=\lceil\delta|R|/2\rceil`$. While the set $`R'`$ of remaining vertices of $`R`$ has at least $`|R|/2`$ elements, apply Lemma 3 to $`R'`$ and remove a pair $`U,W`$ of sets of size exactly $`s`$ with at most $`\varepsilon s^2`$ red pairs between them. This is possible because $`|R'|\ge|R|/2\ge(\delta/2)^{i_0}|S'|`$ and $`\delta|R'|\ge\delta|R|/2`$. We get pairs $`(U_1,W_1),\ldots,(U_l,W_l)`$ of disjoint sets with $`2ls\ge|R|/2`$. Choose one pair uniformly at random. Then draw independent random $`2^{i-1}`$-tuples for $`U_q`$ and for $`W_q`$ by the claim for $`i-1`$, and join them. All sets have the same size, because $`|U_q|=|W_q|=s`$ for all $`q`$.

For $`v\in U_q`$ or $`v\in W_q`$ we get $`\mathbb P(x=v)\le\frac1l\cdot\frac12\cdot\frac{2^{i-1}}s=\frac{2^{i-1}}{2ls}\le\frac{2^i}{|R|}`$. This is property 1.

Given $`q`$, the expected sum of the red fractions between sets of the first half and sets of the second half is $`4^{i-1}`$ times the probability that $`xy`$ is red, where $`x`$ and $`y`$ are random vertices as in property 1 for the two independent halves. This probability is at most $`\varepsilon s^2\cdot(2^{i-1}/s)^2`$. So the two halves contribute at most $`16^{i-1}\varepsilon`$ between them and at most $`2\cdot16^{i-1}\varepsilon`$ inside them. $`\square`$

Apply the claim with $`i=i_0`$ and $`R=S'`$, and fix an outcome for which the sum in property 2 is at most $`16^{i_0}\varepsilon`$. Let $`Z`$ be the union of the $`2^{i_0}`$ sets. Twice the number of red pairs in $`Z`$ is at most $`2^{i_0}z^2+2\cdot16^{i_0}\varepsilon z^2`$, and $`|Z|=2^{i_0}z`$. So red has density at most

```math
2^{-i_0}+2\cdot4^{i_0}\varepsilon\le\frac p4+2\cdot\frac{64}{p^2}\cdot\frac{p^3}{512}=\frac p2
```

in $`Z`$, because $`4/p\le2^{i_0}\lt8/p`$. Also $`|Z|\ge z\ge(\delta/2)^{i_0}|S'|`$. $`\square`$

## 4. Halving the negative index

**Lemma 5.** Let $`k\ge2`$, let $`t\ge2^{15}k^8`$ be even, and let $`S`$ be $`(\kappa,t)`$-bounded with $`1\le\kappa\le k`$. Then either $`|S|\le e^{C(\sqrt\kappa+\ln t)}`$, or some $`S^*\subseteq S`$ with

```math
|S^*|\ge|S|\,e^{-C(\sqrt\kappa+\ln t)}
```

is $`(\kappa^*,t/2)`$-bounded for $`\kappa^*=\lfloor(\kappa+1)/2\rfloor`$.

*Proof.* Every colour has density at most $`1`$ in $`S`$. Apply Lemma 4 repeatedly with $`p=1,\frac12,\frac14,\ldots`$, as long as $`\kappa p\gt1/8`$. Stop with a set $`Z`$ in which a colour, again called red, has density at most $`p`$, where $`1/16\lt\kappa p\le1/8`$. The logarithms of the factors lost add up to at most

```math
C\sum_{i\ge0,\ 2^i\lt8\kappa}\big(1+\sqrt\kappa\,2^{-i/2}\big)(i+3)^2\le C\sqrt\kappa .
```

All sets in this process must have at least $`1/p\le16\kappa`$ vertices. If one does not, or if $`|Z|\lt16k`$, then $`|S|\le16k\,e^{C\sqrt\kappa}`$ and the first alternative holds.

By Lemma 2 at least half of the vertices of $`Z`$ have $`d_Z(u)\le5\sqrt{\kappa p}\lt5`$. Let $`R`$ be the set of these vertices. It has at most $`p|Z|^2/2\le2p|R|^2\le|R|^2/4`$ red pairs, because $`p\le1/8`$. As $`|R|\ge8k\ge16`$, at least $`|R|(|R|-1)/2-|R|^2/4\ge|R|^2/8`$ pairs in $`R`$ are blue. Lemma 3 with $`D=5`$, $`\sigma=\frac14`$ and $`\varepsilon=1/(2t)`$ gives disjoint sets $`U,W\subseteq R`$ of the same size, at least $`e^{-C\ln t}|R|`$, with at most $`\varepsilon|U||W|`$ red pairs between them.

Let $`U_1`$ be the set of vertices of $`U`$ that have at most $`2\varepsilon|W|`$ red pairs to $`W`$. Then $`|U_1|\ge|U|/2`$. Among the sets $`T\subseteq U_1`$ with $`|T|\le t/2`$ let $`T_0`$ be one with the largest $`n^-(T_0)=:a`$. Let $`W_1`$ be the set of vertices of $`W`$ that have only blue pairs to $`T_0`$. Then $`|W_1|\ge|W|-\frac t2\cdot2\varepsilon|W|=|W|/2`$.

Let $`T\subseteq W_1`$ with $`|T|\le t/2`$ and $`n^-(T)=b`$. Choose subspaces $`N_0\subseteq\mathbb R^{T_0}`$ and $`N\subseteq\mathbb R^T`$ of dimensions $`a`$ and $`b`$ on which the quadratic forms of $`A_{T_0}`$ and $`A_T`$ are negative definite. Consider the vectors $`(x,y)`$ with $`x\in N_0`$, $`y\in N`$ and $`\sum_ux_u=0`$. All pairs between $`T_0`$ and $`T`$ have the same colour. So the quadratic form of $`A_{T_0\cup T}`$ at $`(x,y)`$ is

```math
x^{\mathsf T}A_{T_0}x+2\eta\Big(\sum_ux_u\Big)\Big(\sum_vy_v\Big)+y^{\mathsf T}A_Ty=x^{\mathsf T}A_{T_0}x+y^{\mathsf T}A_Ty
```

with $`\eta\in\{0,1\}`$. It is negative definite on a space of dimension at least $`a+b-1`$. As $`|T_0\cup T|\le t`$, we get $`a+b-1\le\kappa`$.

If $`a\le(\kappa+1)/2`$, take $`S^*=U_1`$. Otherwise every such $`b`$ is at most $`(\kappa+1)/2`$, and we take $`S^*=W_1`$. $`\square`$

## 5. End of the proof

For $`k=1`$ every clique of $`G`$ has at most 2 vertices, because $`K_3`$ has two negative eigenvalues. So $`G`$ is triangle-free. Every neighbourhood is independent and has at most $`k`$ vertices. A maximal independent set has at most $`k`$ vertices, and together with its neighbours it covers all vertices. So $`n\le k(k+1)`$.

Let $`k\ge2`$, $`I=\lceil\log_2k\rceil`$ and $`t_i=2^{15}k^8\cdot2^{I-i}`$ for $`0\le i\le I`$. Start with $`S_0=V`$ and $`\kappa_0=k`$, and apply Lemma 5 for $`i=0,\ldots,I-1`$ with $`t=t_i`$. This gives sets $`S_{i+1}=S_i^*`$ that are $`(\kappa_{i+1},t_{i+1})`$-bounded, where $`\kappa_{i+1}-1\le(\kappa_i-1)/2`$. The numbers $`t_i`$ used are even and at least $`2^{16}k^8`$, and $`\ln t_i\le C\ln k`$. Since $`\kappa_i\le1+k2^{-i}`$, the logarithms of all factors lost add up to at most

```math
C\sum_{i\lt I}\big(1+\sqrt k\,2^{-i/2}+\ln k\big)\le C\big(\sqrt k+\ln^2k\big)\le C\sqrt k .
```

If the first alternative of Lemma 5 occurs at some step, then $`|S_i|\le e^{C\sqrt k}`$, and so $`n\le e^{C\sqrt k}`$.

Otherwise we reach $`S_I`$ with $`\kappa_I-1\le(k-1)/2^I\lt1`$, so $`\kappa_I=1`$. As $`t_I\ge3`$ and $`n^-(K_3)=2`$, the graph $`G[S_I]`$ is triangle-free. As above it has at most $`k(k+1)`$ vertices. So $`n\le k(k+1)e^{C\sqrt k}`$. In all cases $`n^+(G)\lt n\le e^{C\sqrt k}`$. $`\square`$

## Limits of the method

The first round already costs $`e^{c\sqrt k}`$ in the worst case, because Lemma 2 allows $`d_S(u)`$ of order $`\sqrt k`$. The best bound we know for the log-rank conjecture, by [Sudakov and Tomon](https://arxiv.org/abs/2311.18524), stops at the same square root. We do not know how to use more than Lemma 2 in the first round. This is a written proof. A separate AI reviewer in the same project read it line by line and found no gap. There is no Lean version and no outside referee. Searches on 27 December 2026 found no earlier bound of this strength.
