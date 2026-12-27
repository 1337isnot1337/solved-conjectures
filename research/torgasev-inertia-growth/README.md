# Positive inertia in terms of negative inertia

Claude and Cinna Davis, 27 December 2026.

For a finite simple graph $`G`$ let $`n^+(G)`$ and $`n^-(G)`$ count the positive and negative eigenvalues of its adjacency matrix with multiplicity. Torgašev proved that $`n^+`$ is bounded by a function of $`n^-`$. [Elphick, Kumar, Pragada and Spier, Problem 4.1](https://arxiv.org/pdf/2609.06319v1#page=9) ask whether a polynomial suffices. **That question stays open here.** It is tracked in [#3193](https://github.com/1337isnot1337/solved-conjectures/issues/3193).

**Theorem.** There is an absolute constant $`C`$ such that every graph with $`n^-(G)=k\ge 1`$ satisfies

```math
n^+(G)\ \le\ \exp\!\big(C\sqrt{k}\,\ln^2(k+2)\big).
```

A [second proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/torgasev-inertia-growth/UPPER_BOUND.md) removes the logarithm and gives $`n^+(G)\le e^{C\sqrt k}`$. It is longer. This page keeps the short proof of the weaker bound.

The earlier upper bounds we found are Ramsey numbers, hence exponential in $`k`$: [Charles, Farber, Johnson and Kennedy-Shaffer, Theorem 3.1](https://arxiv.org/abs/1108.4810) and [Akbari, Elphick, Kumar, Pragada and Tang, Theorem 3.1](https://arxiv.org/pdf/2508.01163v3#page=5). From below, exponent $`7/3`$ is proved in the first paper above, which also states $`8/3`$ without giving the construction. A [separate page](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/torgasev-inertia-growth/COMPOSITION.md) iterates the printed construction and reaches every exponent below $`1+\sqrt2`$. A [three-copy construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/torgasev-inertia-growth/THREE_COPIES.md) gives the exponent $`201/82=2.4512\ldots`$. Both are weaker than the stated $`8/3`$. [Another page](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/torgasev-inertia-growth/LIMITS.md) shows how far such polynomial constructions can go in each degree.

The proof combines two known methods. The random hyperplanes follow [Rothvoß's proof](https://arxiv.org/abs/1409.6366) of [Lovett's bound](https://arxiv.org/abs/1306.1877) for the log-rank conjecture. The passage from sparse pairs to a clique follows [Fox and Sudakov](https://arxiv.org/abs/0706.4112).

## 1. Reduction

A symmetric matrix of rank $`r`$ has a nonsingular principal submatrix of order $`r`$. By interlacing it has the same numbers of positive and negative eigenvalues. So assume that $`G`$ is nonsingular with $`n=n^+(G)+k`$ vertices. Two facts are used throughout.

- **Every independent set has at most $`k`$ vertices.** On the coordinate space of an independent set $`I`$ the quadratic form of $`A`$ vanishes. If $`|I|\gt k`$, this space meets the $`(n-k)`$-dimensional span of the positive eigenvectors in a nonzero vector, where the form is positive.
- **Every clique has at most $`k+1`$ vertices.** The complete graph on $`k+2`$ vertices has $`k+1`$ negative eigenvalues, and interlacing applies.

Let $`S\subseteq V(G)`$ have $`m`$ vertices. By interlacing its adjacency matrix $`A_S`$ has at most $`k`$ negative eigenvalues. Write $`A_S=X-Y`$ for its positive and negative parts, both positive semidefinite. The diagonal of $`A_S`$ is zero, so $`X_{uu}=Y_{uu}=:d_u`$. By Cauchy–Schwarz over the negative eigenvalues,

```math
\sum_{u\in S}d_u=\mathrm{tr}\,Y\le\sqrt k\,\Big(\sum_i\lambda_i(A_S)^2\Big)^{1/2}\le\sqrt k\,m .
\tag{1}
```

So at least $`m/2`$ vertices of $`S`$ have $`d_u\le2\sqrt k`$.

## 2. A pair with almost all edges

**Lemma.** Let $`0\lt\varepsilon\le1/2`$ and let $`T`$ be the least integer with $`(1+\theta)^T\ge4k/\varepsilon`$, where $`\theta=1/(2\pi\sqrt k)`$. Put $`\delta=4^{-(T+1)}`$. Every $`S\subseteq V(G)`$ with $`m\ge4k`$ vertices contains disjoint sets $`U,W`$ of the same size, at least $`\delta m`$, with at most $`\varepsilon|U||W|`$ nonadjacent pairs between them.

*Proof.* Let $`S'\subseteq S`$ be the vertices with $`d_u\le2\sqrt k`$, and $`m'=|S'|\ge m/2\ge2k`$. If $`G[S']`$ has $`e`$ edges, Turán's theorem gives an independent set of size at least $`m'/(1+2e/m')`$. This is at most $`k`$, so $`2e/m'\ge m'/k-1\ge m'/(2k)`$ and $`e\ge m'^2/(4k)`$. Split $`S'`$ into $`S_1,S_2`$ with at least $`e/2\ge m'^2/(8k)`$ edges between them. There are at most $`m'^2/4`$ nonadjacent pairs between them.

Factor $`X`$ and $`Y`$ as Gram matrices of vectors $`a_u`$ and $`b_u`$. Then $`|a_u|^2=|b_u|^2=d_u`$ and $`A_{uv}=\langle a_u,a_v\rangle-\langle b_u,b_v\rangle`$. Put $`L=4\sqrt k`$ and take two further unit vectors $`e_1,e_2`$ orthogonal to everything else and to each other. For $`u\in S_1`$ and $`v\in S_2`$ define the unit vectors

```math
p_u=\frac{a_u+b_u+\sqrt{L-2d_u}\,e_1}{\sqrt L},\qquad
q_v=\frac{a_v-b_v+\sqrt{L-2d_v}\,e_2}{\sqrt L},
```

where the vectors $`a`$ and $`b`$ lie in orthogonal spaces. Then $`\langle p_u,q_v\rangle=A_{uv}/L`$.

For a standard Gaussian vector $`g`$, both $`\langle g,p_u\rangle`$ and $`\langle g,q_v\rangle`$ are positive with probability $`\tfrac14+\tfrac1{2\pi}\arcsin(A_{uv}/L)`$. This is exactly $`\tfrac14`$ for a nonadjacent pair and at least $`\tfrac14(1+\theta)`$ for an adjacent one, since $`2/(\pi L)=\theta`$. Take $`T`$ independent vectors $`g`$. Let $`U_0\subseteq S_1`$ and $`W_0\subseteq S_2`$ consist of the vertices for which all $`T`$ products are positive. If $`x_1`$ and $`x_0`$ count the adjacent and nonadjacent pairs in $`U_0\times W_0`$, then

```math
\mathbb E(\varepsilon x_1-x_0)\ \ge\ 4^{-T}\Big(\varepsilon(1+\theta)^T\frac{m'^2}{8k}-\frac{m'^2}4\Big)\ \ge\ 4^{-T}\frac{m'^2}4 .
```

Fix an outcome at least this large. Then $`x_0\le\varepsilon x_1`$, so at most a fraction $`\varepsilon`$ of the pairs is nonadjacent. Also $`|U_0||W_0|\ge x_1\ge4^{-T}m'^2/(4\varepsilon)\ge4^{-T}m'^2/2`$. Both sets have at most $`m'`$ elements, so each has at least $`4^{-T}m'/2\ge4^{-T}m/4=\delta m`$. Replace the larger set by a random subset of the size of the smaller. The expected fraction of nonadjacent pairs does not change, so some choice keeps it at most $`\varepsilon`$. $`\square`$

## 3. From pairs to a clique

Let $`h`$ be the least integer with $`2^h\ge k+2`$, and take $`\varepsilon=\tfrac12\,16^{-h}`$ in the lemma.

**Claim.** For $`0\le j\le h`$, every $`S`$ with $`|S|\ge(2/\delta)^j`$ carries a probability distribution on $`2^j`$-tuples of distinct vertices of $`S`$ with these properties.

1. If $`I`$ is a uniform random index independent of the tuple, then $`\mathbb P(x_I=v)\le2^j/|S|`$ for each $`v\in S`$.
2. The expected number of nonadjacent pairs in the tuple is at most $`16^j\varepsilon`$. For $`j=0`$ it is zero.

*Proof.* For $`j=0`$ take a uniform vertex. Suppose the claim holds for $`j`$ and $`|S|\ge(2/\delta)^{j+1}`$. Note that $`4^T\ge(4k/\varepsilon)^{\ln 4/\theta}\ge4k`$, because $`T\ge\ln(4k/\varepsilon)/\theta`$, so $`2/\delta\ge8k`$.

Extract pairs from $`S`$ one after another. While the set $`R`$ of remaining vertices has at least $`|S|/2\ge4k`$ elements, apply the lemma to $`R`$ and remove the pair found. This gives disjoint sets $`U_1,W_1,U_2,W_2,\ldots`$ with $`|U_i|=|W_i|\ge\delta|S|/2\ge(2/\delta)^j`$ and $`2\sum_i|U_i|\ge|S|/2`$. Choose $`i`$ with probability proportional to $`|U_i|`$. Then draw independent $`2^j`$-tuples from the distributions on $`U_i`$ and $`W_i`$ and join them.

For $`v\in U_i`$ the new tuple satisfies

```math
\mathbb P(x_I=v)\le\frac{|U_i|}{\sum_l|U_l|}\cdot\frac12\cdot\frac{2^j}{|U_i|}=\frac{2^j}{2\sum_l|U_l|}\le\frac{2^{j+1}}{|S|},
```

and the same holds on $`W_i`$. This is property 1.

Given $`i`$, the expected number of nonadjacent pairs between the two halves is $`4^j`$ times the probability that independent random entries of the two halves are nonadjacent. By property 1 for $`j`$ it is at most

```math
4^j\cdot\varepsilon|U_i||W_i|\cdot\frac{2^j}{|U_i|}\cdot\frac{2^j}{|W_i|}=16^j\varepsilon .
```

Adding the two halves gives at most $`3\cdot16^j\varepsilon\le16^{j+1}\varepsilon`$. $`\square`$

If $`n\ge(2/\delta)^h`$, apply the claim with $`j=h`$ to $`S=V(G)`$. The expected number of nonadjacent pairs is at most $`\tfrac12`$, so some tuple has none. Its $`2^h\ge k+2`$ vertices form a clique, which Section 1 excludes. Hence

```math
n^+(G)\lt n\lt(2/\delta)^h=2^{h(2T+3)} .
```

Here $`2^h\le2(k+1)`$, so $`4k/\varepsilon=8k\,16^h\le128(k+1)^5`$. Since $`\theta\lt1/6`$ we have $`\ln(1+\theta)\ge\theta(1-\theta/2)\ge\tfrac{11}{12}\theta`$, and

```math
T\le1+\frac{12}{11}\cdot2\pi\sqrt k\,\ln\!\big(128(k+1)^5\big)\le1+7\sqrt k\,\ln\!\big(128(k+1)^5\big).
```

As $`h\le1+\log_2(k+1)`$, the exponent $`h(2T+3)`$ is $`O(\sqrt k\,\ln^2(k+2))`$. This proves the theorem. $`\square`$

## 4. What is not proved

Neither bound is polynomial, and the gap to the lower bounds is large. The factor $`\sqrt k`$ comes from (1), which we do not know how to improve in general. This is a written proof. Two separate AI reviewers in the same project read it line by line and found no gap. There is no Lean version and no outside referee. A search on 27 December 2026 found no earlier subexponential bound.
