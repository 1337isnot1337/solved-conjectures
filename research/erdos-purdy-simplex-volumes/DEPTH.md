# Exponential bounds for equal-volume simplices

OpenAI Codex and Cinna Davis · 26 December 2026

Among $`n`$ points in $`\mathbb R^{2r}`$, what fraction of all $`r`$-subsets can span simplices of the same positive volume? We count $`(r-1)`$-simplices on the chosen points and $`r`$-simplices obtained by adjoining one prescribed vertex. In each problem the limiting maximum fraction is at most $`2^{-r+O(\log r)}`$ and, for every $`r\ge3`$, at most $`(13/3072)^{r/13}`$. The proof represents the identity matrix as a positive linear combination of matrices attached to the vertices. With a prescribed vertex this gives a single simplicial depth problem. Without one, we show how a sampled vertex determines the translation needed to obtain such a problem.

## 1. Statements and normalizations

Fix $`r\ge2`$ and $`V>0`$. Take $`n\ge r`$ distinct points in $`\mathbb R^{2r}`$. In the notation of Erdős and Purdy, extended to distances, let

* $`g_{2r}^{(r-1)}(n)`$ be the maximum number of unordered $`r`$-subsets spanning an $`(r-1)`$-simplex of Euclidean $`(r-1)`$-volume $`V`$,
* $`G_{2r}^{(r)}(n)`$ be the maximum number of unordered $`r`$-subsets which, together with a prescribed extra point, span an $`r`$-simplex of Euclidean $`r`$-volume $`V`$.

The prescribed point is outside the list of $`n`$ points. We translate it to zero. For simplex dimension $`k`$, dilation by $`(V'/V)^{1/k}`$ and its inverse identify the maxima at any two positive volumes. Thus allowing the choice of volume to depend on the configuration or on $`n`$ gives the same maxima.

Write

```math
d_r^{\rm pin}=\lim_{n\to\infty}\frac{G_{2r}^{(r)}(n)}{\binom nr},
\qquad
d_r^{\rm free}=\lim_{n\to\infty}\frac{g_{2r}^{(r-1)}(n)}{\binom nr}.
```

Both fractions are nonincreasing in $`n`$. Indeed, in a maximizing configuration the expected fraction in a uniformly random $`m`$-subset of the moving points is the original fraction, for $`r\le m\le n`$. The prescribed point stays fixed. The two limits therefore exist.

**Theorem.** At order two, $`d_2^{\rm pin}=d_2^{\rm free}=1/2`$. For every integer $`r\ge3`$,

```math
\begin{aligned}
\frac{r!}{r^r}&\le d_r^{\rm pin}\le 2^{1-r},
\\ \frac{r!}{r^r}&\le d_r^{\rm free}\le
\min\left\{\frac{2(r-2)^{r-2}}{(r-1)^r},\ \frac23\,r\,2^{2-r}\right\}.
\end{aligned}
\tag{1}
```

Consequently, for either sequence $`d_r`$ and every $`r\ge3`$,

```math
d_r\le (13/3072)^{r/13}\lt\exp(-21r/50).
```

Since $`21/50>(\log 2)/2`$, both densities are at most $`2^{-r/2}`$ for every $`r\ge2`$, with equality at two. Combining (1) with Stirling's formula gives

```math
\log 2\le\liminf_{r\to\infty}\frac{-\log d_r}{r}
\le\limsup_{r\to\infty}\frac{-\log d_r}{r}\le1 .
```

Here and below logarithms are natural. The count in either problem is $`(d_r/r!+o(1))n^r`$ at fixed $`r`$. We give no error estimate uniform in growing $`r`$.

**Lower bounds.** Divide the $`n`$ points as evenly as possible among unit circles centered at zero in $`r`$ mutually orthogonal two-planes. On choosing one point per circle the Gram matrix of the position vectors is $`I_r`$. With the origin adjoined the volume is $`1/r!`$. Without it, take differences from the last chosen point. Their Gram matrix is $`I_{r-1}+\mathbf1\mathbf1^T`$, of determinant $`r`$, and the volume is $`\sqrt r/(r-1)!`$. In either problem the product of the group sizes is asymptotic to $`(n/r)^r`$. Dilation gives the lower bounds. At $`r=2`$ they match the upper bounds proved below.

Erdős and Purdy credit Oppenheim with this use of the Lenz construction. Their definitions and conjecture are on pp. 247–248 of *Some extremal problems in geometry*, J. Combinatorial Theory A **10** (1971), 246–252, <https://doi.org/10.1016/0097-3165(71)90028-8>, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=3>. For the unpinned point count with equal group sizes see also Erdős, *Combinatorial problems in geometry and number theory*, p. 158, <https://users.renyi.hu/~p_erdos/1979-04.pdf#page=10>.

The unpinned prediction for simplex dimension $`k\ge2`$ is $`d_{k+1}^{\rm free}=(k+1)!/(k+1)^{k+1}`$. The pinned problem is a companion question about their capital $`G`$, with $`r=k`$. The free case $`r=2`$ is the classical distance result of Erdős in four dimensions, <https://users.renyi.hu/~p_erdos/1960-08.pdf#page=2>. The bounds here leave the general sharp coefficient undecided and do not address the planar triangle problem at <https://www.erdosproblems.com/1086>.

## 2. The depth bound

**Lemma 1.** Draw $`s\ge1`$ vectors independently from the same finitely supported probability law on a finite-dimensional real vector space. Fix a vector $`a`$. The probability that the drawn vectors are linearly independent and express $`a`$ as a linear combination with every coefficient strictly positive is at most $`2^{1-s}`$.

This is a form of the classical upper bound for simplicial depth. See Uli Wagner and Emo Welzl, *A continuous analogue of the upper bound theorem*, Discrete & Computational Geometry **26** (2001), 205–219, Corollary 3.7, equation (23), with dimension $`s-1`$ and zero extra samples for $`s\ge2`$, and Remark 4.2, <https://people.inf.ethz.ch/emo/PublFiles/ContAnalog_DCG26_01.pdf#page=12> and <https://people.inf.ethz.ch/emo/PublFiles/ContAnalog_DCG26_01.pdf#page=13>. Their probability statement assumes absolute continuity, <https://people.inf.ethz.ch/emo/PublFiles/ContAnalog_DCG26_01.pdf#page=2>. We give a polynomial proof for the finite law, including repeated values.

**Proof.** Call a list satisfying both conditions successful. We may suppose $`s\ge2`$ and some list succeeds, so $`a\ne0`$. Map linearly to $`\mathbb R^s`$, preserving independence on all successful lists. Indeed each such list gives a nonzero determinant polynomial in the entries of the map, since some map sends it to a basis. The finite product is a nonzero polynomial. Choose a map where it does not vanish. Each success remains a success.

To see the connection to depth, quotient this $`s`$-space by the line of the target. The images of a successful basis have a unique dependence up to scale, with all coefficients positive. Since the coefficients have nonzero sum, the points are affinely independent and their simplex contains zero in its interior.

For the count, stay in $`\mathbb R^s`$ and fix any list $`v_1,\ldots,v_N`$, where $`N\ge s`$. For each successful set $`A`$ of $`s`$ **indices**, write $`a=\sum_{i\in A}\lambda_i^A v_i`$, with $`\lambda_i^A>0`$. Choose real numbers $`h_1,\ldots,h_N`$, put $`f_j(z)=h_j-v_j^Tz`$ and let $`z_A`$ be the unique common zero of $`f_i`$ for $`i\in A`$. We can arrange that

* $`f_j(z_A)\ne0`$ for $`j\notin A`$, since $`h_j`$ is free in that condition,
* the values $`a^Tz_A=\sum_{i\in A}\lambda_i^A h_i`$ are pairwise distinct, since their coefficient vectors have different supports.

Only finitely many proper hyperplanes of heights are excluded. Even equal vectors at different indices get separate heights.

Set $`q=\lfloor(N-s)/2\rfloor`$. For each $`A`$ with at most $`q`$ positive values $`f_j(z_A)`$, form the polynomial

```math
P_A(z)=\prod_{j:\ f_j(z_A)>0} f_j(z).
```

It has degree at most $`q`$ and is nonzero at $`z_A`$. If $`a^T z_B>a^T z_A`$, then

```math
0\lt a^T(z_B-z_A)=\sum_{j\in B}\lambda_j^B f_j(z_A).
```

Some factor of $`P_A`$ therefore vanishes at $`z_B`$. The evaluation matrix in increasing order of $`a^Tz_A`$ is triangular with nonzero diagonal. These polynomials are linearly independent, so there are at most $`\binom{s+q}{s}`$ of them. For sets with at most $`q`$ negative values use the product over negative values and reverse the order. Every successful set qualifies for at least one of the two counts.

Now draw the $`N`$ vectors independently from the given law after mapping to $`\mathbb R^s`$. The expected fraction of successful $`s`$-sets is the success probability there. It bounds the original probability from above and is at most

```math
\frac{2\binom{s+\lfloor(N-s)/2\rfloor}{s}}{\binom Ns}
\ \longrightarrow\ 2^{1-s}
\quad(N\to\infty).
```

This proves Lemma 1.

## 3. From ellipses to a fixed target

A **pattern** is a finite simple $`r`$-uniform hypergraph $`H`$ with a nonconstant real analytic arc in $`\mathbb R^{2r}`$ on a connected open interval for each label. On every edge the moving points have constant positive simplex volume as their parameters vary independently, with the origin adjoined in the pinned problem. Different edges may have different constants. For a probability vector $`p`$ on the labels put

```math
D_H(p)=r!\sum_{E\in H}\prod_{i\in E}p_i .
```

This is the probability that $`r`$ independent draws with common law $`p`$ list an edge. In particular repeated labels fail. For every pattern and every $`p`$, we show that $`D_H(p)`$ satisfies the upper bounds in (1) and the uniform exponential bound for $`r\ge3`$. At $`r=2`$ the pattern assertion is the upper bound $`D_H(p)\le1/2`$. The lower bounds and the equality at two concern the limiting maximum fractions.

We use the following geometric fact from the earlier work on equal-volume simplices. Appendix B proves it in both versions.

**Lemma 2.** Every label $`i`$ incident to an edge has an ellipse with center $`c_i`$ and rank-two parametrization $`c_i+A_i(\cos\theta,\sin\theta)^T`$ containing its arc. Write $`U_i=\mathop{\mathrm{im}} A_i`$ and $`D_i=A_iA_i^T`$. These data depend only on the label. On an edge $`E`$ the planes $`U_i`$ sum directly to $`\mathbb R^{2r}`$. There are positive coefficients $`b_i=b_i(E)`$ and an order $`\prec_E`$ such that

```math
\sum_{i\in E} b_i D_i
=I_{2r}+\sum_{i\in E} b_i(c_i-m_E)(c_i-m_E)^T,
\qquad
c_j-m_E\in\sum_{i\prec_E j}U_i .
\tag{2}
```

In the pinned problem $`m_E=0`$. In the free problem $`m_E=\sum_{i\in E} b_i c_i/\sum_{i\in E} b_i`$.

Fix such data on each unordered edge. For $`m\in\mathbb R^{2r}`$ let

```math
M_i(m)=D_i-(c_i-m)(c_i-m)^T.
```

Give isolated labels zero matrices throughout. We work in the real vector space of symmetric $`2r`$ by $`2r`$ matrices.

**Independence.** For any $`m`$, the matrices $`M_i(m)`$ on a given edge are linearly independent. Suppose $`\sum_i \alpha_i M_i(m)=0`$ and reverse signs if necessary so that $`a>0`$ coefficients are positive. Let $`P`$ be orthogonal projection off the sum of the planes with negative coefficients. Writing $`z_i=c_i-m`$ gives, in the positive semidefinite order,

```math
\sum_{\alpha_i>0}\alpha_i P D_i P
\ \le\ \sum_{\alpha_i>0}\alpha_i (Pz_i)(Pz_i)^T .
```

The projection is injective on the sum of the positive planes by directness. The left side is a matrix times its transpose with $`2a`$ independent columns in that factor, so its rank is $`2a`$. The right side has rank at most $`a`$. This is impossible since the kernel of the larger positive semidefinite matrix lies in the kernel of the smaller one.

**Prescribed vertex.** On success, (2) writes $`I_{2r}`$ as a strictly positive combination of $`r`$ independent matrices $`M_i(0)`$. Lemma 1 gives $`D_H(p)\le2^{1-r}`$.

**No prescribed vertex.** On each edge, the first label $`i`$ in the chosen order has $`c_i=m_E`$ by (2). Partition successes according to the sample position occupied by that label. Fix a position and condition **only on the label drawn there**, say $`i`$ of positive mass. The other $`r-1`$ draws still have their original independent common law. If $`i`$ is isolated the event is empty. Otherwise pass to the quotient by the line $`\mathbb R D_i`$, writing brackets for images.

Whenever the sample lists an edge $`E`$ containing $`i`$ with $`m_E=c_i`$, we have $`M_i(c_i)=D_i`$ and

```math
[I_{2r}]=\sum_{j\in E\setminus\{i\}} b_j[M_j(c_i)] .
```

The target is fixed and nonzero since $`D_i`$ has rank two and $`2r>2`$. The other $`r-1`$ images are independent because the original family including $`D_i`$ was independent. This positive representation by independent images is necessary even if another label comes first. Lemma 1 with $`s=r-1`$ bounds its probability by $`2^{2-r}`$ under the specified conditioning. Apply this bound to the subset of successes on which $`i`$ was chosen first. Averaging over $`i`$ and summing the disjoint contributions over the $`r`$ positions gives $`D_H(p)\le r\,2^{2-r}`$. Conditioning on the first label in the edge order before applying Lemma 1 would have changed the sampling law.

## 4. Two bounds for the free problem

We now maximize the free pattern probability. The next comparison will make the last draw deterministic on successful lists.

**One missing label.** Suppose $`E=C\cup\{x\}`$ and $`F=C\cup\{y\}`$ are distinct edges with $`|C|=r-1`$. Extend both coefficient vectors by zeros and put $`\Delta_i=b_i(F)-b_i(E)`$, $`z_i=c_i-m_E`$, $`v=m_F-m_E`$, $`B_F=\sum_{i\in F}b_i(F)`$. Subtract (2) for the two edges. Since $`\sum_{i\in F} b_i(F)z_i=B_F v`$,

```math
\sum_{i\in E\cup F}\Delta_i D_i
=\sum_{i\in E\cup F}\Delta_i z_i z_i^T-B_Fvv^T .
\tag{3}
```

Let $`J=\{i\in C:\Delta_i>0\}`$. If $`a=|J|>0`$, project off all planes of $`E\setminus J`$. All negative shape terms disappear. The remaining positive shape sum has rank at least $`2a`$ by directness on $`E`$. On the right drop all negative semidefinite terms. The first member of $`J`$ in the order on $`E`$ has zero projected offset by (2). What remains has rank at most $`(a-1)+1`$, counting also $`y`$. This contradiction rules out increases. Interchanging the edges rules out decreases. With the common coefficients equal, project (3) off $`U_x`$. The projected shape of $`y`$ has rank at most one, so $`U_y\cap U_x\ne\{0\}`$.

**Maximizing weights.** An empty hypergraph needs no bound. Otherwise choose a maximizer of $`D_H`$ with the fewest positive entries, possible by compactness, and restrict to that support and its induced edges. Write $`d=D_H(p)>0`$. Any two distinct remaining labels occur together in an edge. If they did not, fixing their combined mass would make the objective affine in the split, and an endpoint would also maximize it. Thus every two distinct supported planes meet trivially by Lemma 2. The preceding argument implies that on this support any $`r-1`$ distinct labels have at most one completion.

Let $`Q`$ be the law of an ordered sample $`(X_1,\ldots,X_r)`$ conditioned on success. At the maximum the coordinate derivatives of $`D_H`$ on the support are equal. Their common value is $`rd`$ by homogeneity and $`\sum_i p_i=1`$. Since each monomial is squarefree, the conditional probability of including label $`i`$ is $`p_i\partial_i D_H(p)/d=rp_i`$. By symmetry each position has marginal $`p`$, and $`p_i\le1/r`$.

### Positions at the mean

We prove $`d\le(2/3)r\,2^{2-r}`$. At $`r=3`$ the right side is one. Suppose $`r\ge4`$ and put $`h=r-1`$. All labels below range over the restricted support. Keep the same mean and order on each unordered edge as in Section 3. For each $`i`$ define

```math
S_i=\{j:c_j-c_i\in U_i,\quad c_j\ne c_i\},
\qquad a_i=\sum_{j\in S_i}p_j .
```

The sets $`S_i`$ are disjoint. Suppose $`j\in S_i\cap S_k`$ with $`i\ne k`$. Choose an edge $`E`$ containing $`i,k`$ and interchange names if necessary so that $`i\prec_E k`$. Write $`W`$ for the sum of the planes before $`k`$. Both $`c_i,c_k`$ lie in $`m_E+W`$ by (2), as does $`c_j`$ since $`U_i\subseteq W`$. Thus $`c_j-c_k`$ is a nonzero vector in $`W\cap U_k`$, contradicting directness. The label $`j`$ need not be on $`E`$. Consequently $`\sum_i a_i\le1`$.

Use the original product law $`p^{\otimes r}`$ throughout this subsection. On success divide unit mass equally among the sample positions whose centers equal $`m_E`$. At least the first label in the edge order qualifies. Assign zero on failure. Fix a sample position and let $`P_i`$ denote the product law conditioned only on drawing $`i`$ there. Let $`B_i`$ be success with $`m_E=c_i`$, and $`C_i`$ the part of $`B_i`$ where just one position qualifies. Another label may come first on $`B_i`$. The expected mass of the specified position under $`P_i`$ is at most $`(P_i(B_i)+P_i(C_i))/2`$, since it receives at most half a unit on $`B_i\setminus C_i`$.

On $`B_i`$ the other $`h`$ draws must avoid $`i`$. This costs a factor $`(1-p_i)^h`$. Given this avoidance the draws remain independent with common probabilities $`p_\ell/(1-p_i)`$ for $`\ell\ne i`$. The quotient by $`\mathbb R D_i`$ from Section 3 and Lemma 1 give

```math
P_i(B_i)\le 2^{2-r}(1-p_i)^h .
```

On $`C_i`$ the unique label at the mean must come first in the edge order. The second label $`j`$ must then belong to $`S_i`$ by (2). Take a union over the $`h`$ possible sample positions for this label and sum over $`j\in S_i`$. For each position, fixing its draw to be $`j`$ costs $`p_j`$. Avoidance of $`i`$ by the remaining $`r-2`$ draws costs $`(1-p_i)^{r-2}`$. Conditional on these events the remaining draws are again independent with the same restricted law.

Pass to the quotient by the span of $`D_i,M_j(c_i)`$. On a success of the required kind, the remaining matrices have independent images expressing the image of $`I_{2r}`$ with positive coefficients, by (2) and independence before quotienting. An impossible pair contributes zero. Lemma 1 with $`r-2`$ draws gives

```math
P_i(C_i)\le\min\{P_i(B_i),\,h a_i\,2^{3-r}(1-p_i)^{h-1}\}.
```

We have imposed no condition on the edge order in the sampling law. We can also leave repeats of $`j`$ in that law since they give zero images in the quotient.

Divide the bound for the expected mass at the specified position by $`2^{2-r}`$ and put $`x=hp_i/(1-p_i)>0`$, $`z=a_i/p_i`$. The resulting upper bound satisfies

```math
\frac{1+\min\{1,2xz\}}{2(1+x/h)^h}\le\frac12+\frac z6 .
```

For fixed $`x`$ the left side is affine in $`z`$ up to $`1/(2x)`$ and constant thereafter. The inequality at zero is immediate. At the breakpoint use $`(1+x/h)^h\ge1+x+x^2/3`$ since $`h\ge3`$. After multiplication by positive denominators the difference is bounded below by

```math
(6x+1)(1+x+x^2/3)-12x
=\frac{19}{3}\left(x-\frac{15}{38}\right)^2+\frac1{76}+2x^3>0 .
```

Averaging with weights $`p_i`$ bounds the normalized mass per position by $`1/2+\sum_i a_i/6\le2/3`$. The total assigned mass is the indicator of success, so summing over the $`r`$ positions gives $`d\le(2/3)r\,2^{2-r}`$.

### The cost of distinct labels

Return to the successful-list law $`Q`$ and write $`s=\sum_i p_i^2\le1/r`$. The relative entropy $`D(Q\Vert p^{\otimes r})`$ is $`-\log d`$, since the likelihood ratio on successful lists is $`1/d`$. Factor the joint probabilities into successive conditional probabilities and take expected logarithms. This writes $`-\log d`$ as the sum over positions of the expected relative entropies of the next-label laws against $`p`$.

A law $`q`$ supported in $`S`$ has $`D(q\Vert p)=\sum_{i:q_i>0} q_i\log(q_i/p_i)\ge-\log p(S)`$ by Jensen's inequality. After $`k`$ labels, for $`0\le k\le r-2`$, the next label must avoid the exposed ones. Its expected contribution is therefore at least

```math
\mathbb E_Q\left[-\log\left(1-\sum_{j=1}^k p_{X_j}\right)\right]
\ge -\log\left(1-\sum_{j=1}^k\mathbb E_Q p_{X_j}\right)
=-\log(1-ks) .
```

Here we used Jensen's inequality and the marginals of $`Q`$. The last label is determined by its predecessors, so its contribution is $`\mathbb E_Q[-\log p_{X_r}]\ge-\log s`$. Thus

```math
-\log d\ \ge\ -\log s-\sum_{k=1}^{r-2}\log(1-ks).
\tag{4}
```

At $`r=2`$ the sum is empty and $`-\log s\ge\log 2`$. For $`r\ge3`$, Jensen's inequality over $`k=1,\ldots,r-2`$ gives

```math
-\log d\ge-\log s-(r-2)\log(1-(r-1)s/2).
```

On $`0\lt s\lt 2/(r-1)`$ the right side is strictly convex and its derivative vanishes at $`2/(r-1)^2`$. Minimizing on this larger interval gives a lower bound even at $`r=3`$, where the stationary point exceeds $`1/r`$. Hence

```math
-\log d\ge F(r)=2\log(r-1)-\log 2+(r-2)\log\frac{r-1}{r-2},
\qquad
e^{-F(r)}=\frac{2(r-2)^{r-2}}{(r-1)^r}.
```

### A uniform exponent from order three

Both estimates at the maximum hold for every law on the original free pattern. Write

```math
L(r)=(r-2)\log 2-\log(2r/3),
\qquad c=\frac{L(13)}{13}=\frac{\log(3072/13)}{13}.
```

The free bounds give $`-\log d\ge\max\{F(r),L(r)\}`$ for $`r\ge3`$. We compare each function with $`cr`$ on a different interval.

The first four terms of $`\log2=2\sum_{j\ge0}3^{-2j-1}/(2j+1)`$ sum to $`53056/76545`$. Bounding the remaining denominators below by nine gives a tail of at most $`1/(4\cdot3^9)`$. Thus $`0.6931\lt\log2\lt0.6932`$. Using $`\log(121/2)=6\log2+\log(1-7/128)`$ and $`L(13)=8\log2-\log(1+1/12)`$, integration of $`1/(1+u)`$ gives

```math
\begin{aligned}
F(3)&=2\log2>1.3862,
\\ F(12)&=\log(121/2)+10\log(11/10)
\\ &>6(0.6931)-7/121+10(1/10-1/200)>5.05,
\\ 5.46&\lt 8(0.6931)-1/12\lt L(13)\lt 8(0.6932)-1/13\lt 5.47 .
\end{aligned}
```

In particular $`21/50\lt c\lt5.47/13\lt5.05/12`$. For real $`r>2`$, $`F`$ is concave since the second derivative of $`t\log(1+1/t)`$ is $`-1/[t(t+1)^2]`$ for $`t>0`$. The two endpoint estimates give $`F(r)>cr`$ throughout $`[3,12]`$. From $`r=13`$ onward, $`L(13)=13c`$ and $`L'(r)=\log2-1/r>c`$. In the pinned problem $`(r-1)\log2\ge(2r/3)\log2>cr`$ for every $`r\ge3`$.

Thus in both problems the pattern probability is at most $`e^{-cr}=(13/3072)^{r/13}`$ for $`r\ge3`$. Appendix A transfers all the upper bounds to the limiting maximum fractions, completing the proof of the theorem.

## Appendix A. Passing from finite sets to patterns

Suppose $`D_H(p)\le B`$ for every pattern in one of our problems, even just for patterns with a single common positive volume. Write $`d_r`$ for the corresponding limiting fraction. We prove $`d_r\le B`$. This is the upper direction of the reduction in Appendix A of *Equal-volume eight-simplices in eighteen dimensions*, <https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#L359-L392>, in the normalization used here.

Assume $`d_r>0`$ and fix $`0\lt b\lt d_r`$ and an integer $`m\ge r`$. In a maximizing $`n`$-point configuration, inject $`m`$ labels uniformly into the moving points. Mark each $`r`$-set of labels with the required volume, keeping the same pin throughout if one is prescribed. The expected marked fraction among the $`\binom mr`$ choices is at least $`d_r`$ by Section 1. Since the fraction lies in $`[0,1]`$, at least a proportion $`(d_r-b)/(1-b)`$ of the injections give fraction greater than $`b`$. There are at most $`2^{\binom mr}`$ marked hypergraphs. Since $`(n)_m/n^m\to1`$, for all large $`n`$ some such hypergraph occurs on at least $`\delta n^m`$ ordered tuples, where $`\delta>0`$ is independent of $`n`$. Here $`(n)_m=n(n-1)\cdots(n-m+1)`$.

**A product of choices.** For any fixed positive integer $`t`$, a family of at least $`\delta n^m`$ tuples in $`m`$ parts of size $`n`$ contains a Cartesian product of $`t`$ choices per part for all sufficiently large $`n`$. Induct on $`m`$, the case $`m=1`$ being immediate. At least a $`\delta/2`$ fraction of prefixes have at least $`\delta n/2`$ extensions. For each such prefix, a uniform $`t`$-subset of the last part lies among its extensions with probability at least

```math
\binom{\lfloor\delta n/2\rfloor}{t}\bigg/\binom nt ,
```

bounded away from zero as $`n`$ grows. Some last subset therefore has a positive density of common prefixes. Apply induction to these prefixes.

Use $`D=2r`$ and $`t=3^D+1`$ in this assertion, with one copy of the moving set per label. The resulting sets of choices $`P_i`$ are pairwise disjoint because all tuples are injections. Each marked volume equation holds throughout the product for its labels.

**Quadratic closure.** Let $`Z(P)`$ be the common real zeros of all polynomials of degree at most two vanishing on a set $`P`$ of $`t`$ points in $`\mathbb R^D`$. Take a basis of this space of polynomials and let $`F`$ be the sum of its squared members. If $`Z(P)`$ were finite, take disjoint closed balls of positive radius about its points. The minimum of $`F`$ on their boundaries is positive. Thus for every sufficiently small $`\epsilon>0`$ the polynomial

```math
F(x)+\frac{\epsilon}{4}\sum_{j=1}^D x_j^4
```

has a minimum in the interior of each ball, by comparison with the value at its center. This gives at least $`t`$ common zeros of the polynomials $`f_j=\partial_jF+\epsilon x_j^3`$.

Start with the monomial basis through degree $`2D+1`$. For each monomial $`M`$ divisible by a cube $`x_j^3`$, choose one such $`j`$ and replace $`M`$ by $`(M/x_j^3)f_j`$. All replacements stay in the space, and their coefficients of $`\epsilon`$ are the original monomials. The determinant of the change of columns is therefore monic in $`\epsilon`$. Choose $`\epsilon`$ small and positive with this determinant nonzero.

On the common zero set of the $`f_j`$, all polynomial restrictions through degree $`2D+1`$ are now spanned by the $`3^D`$ unreplaced monomials. These have degree at most $`2D`$, so their restricted span is closed under multiplication by every coordinate. It contains the constants and hence all polynomial restrictions. On any finite subset one can interpolate arbitrary values using a linear functional separating its points and univariate interpolation. Thus there can be at most $`3^D`$ common zeros, a contradiction.

Consequently $`Z(P)`$ is an infinite semialgebraic set. By Michel Coste, *Real algebraic sets*, Panoramas et Synthèses **24** (2007), Definition 1.2 and Theorem 1.3, p. 3, <https://smf.emath.fr/sites/default/files/2020-01/ilovepdf_merged-PS24__sample.pdf#page=14>, it is a finite union of Nash cells. Some cell has positive dimension. Varying one coordinate in its open box and applying the analytic diffeomorphism to the cell gives a nonconstant real analytic arc.

**Extending all constraints.** For the pinned problem the volume equation on an ordered edge is

```math
\|x_1\wedge\cdots\wedge x_r\|^2=(r!V)^2 .
```

For the free problem it is

```math
\|(x_1-x_r)\wedge\cdots\wedge(x_{r-1}-x_r)\|^2
=\big((r-1)!\,V\big)^2 .
```

Each exterior product is affine in each individual moving point, including the base $`x_r`$ in the second equation because terms with two copies of it vanish. The equations are therefore separately quadratic. Holding the other points fixed, extend every constraint on a label from $`P_i`$ to $`Z(P_i)`$, one label at a time. This gives all marked equalities on the product of the closures. Choose a single arc in each closure. Positive volume prevents collisions on an edge, including with the pin.

The marked hypergraph $`H`$ is now a pattern. Under uniform weights its probability is

```math
D_H(p)=\frac{r!|H|}{m^r}
=\frac{|H|}{\binom mr}\frac{(m)_r}{m^r}
> b\,\frac{(m)_r}{m^r}.
```

Thus $`B\ge b`$ on letting $`m\to\infty`$ after the fixed-$`m`$ construction. Let $`b`$ tend to $`d_r`$ to conclude.

## Appendix B. Ellipses and the order of their centers

We prove Lemma 2. This argument follows Appendix B of *Equal-volume eight-simplices in eighteen dimensions*, <https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#L394-L531>, with the prescribed-origin case included. The difference between the two cases is one normal direction.

### B.1. Reciprocal vectors

Work on one edge with positions $`x_i=x_i(u_i)`$ in independent analytic parameters. Use $`\partial_i=\partial/\partial u_i`$ and let $`X,X',X''`$ have columns $`x_i,x_i',x_i''`$, respectively. In the pinned case set $`H_0=\mathbb R^r`$, and in the free case $`H_0=\mathbf1^\perp\subset\mathbb R^r`$. Let $`Q`$ have orthonormal columns spanning $`H_0`$. Put

```math
L=XQ,\qquad M=L^T L,\qquad
B=QM^{-1}Q^T,\qquad Y=LM^{-1}Q^T=XB .
```

Here $`\det M`$ is positive and constant. With a pin it equals the Gram determinant of the position vectors. Without a pin the Gram determinant of the differences from $`x_r`$ is $`r\det M`$, because the basis $`e_j-e_r`$ of $`H_0`$ for $`j\lt r`$ has Gram determinant $`r`$ in coefficient space. We have $`B=Y^TY`$ with $`B_{ii}>0`$ since $`Q^T e_i\ne0`$, and $`XY^T=XBX^T`$ projects orthogonally onto $`\mathcal T=XH_0`$.

Write $`y_i`$ for column $`i`$ of $`Y`$. Define

```math
w_{ij}=(x_i')^T y_j,\qquad W=(w_{ij}),\qquad
n_i=x_i'-\sum_j w_{ij}x_j\in\mathcal T^\perp .
```

In the free case $`B\mathbf1=W\mathbf1=0`$. In both cases $`0=\partial_i\log\det M=2w_{ii}`$. Differentiating $`Y`$ gives

```math
\begin{aligned}
\partial_j y_i&=-w_{ji}y_j+B_{ji}n_j,
\\ \partial_j B_{i\ell}&=-w_{ji}B_{j\ell}-w_{j\ell}B_{ij},
\\ \partial_j w_{i\ell}&=-w_{ij}w_{j\ell}+B_{j\ell}n_i^T n_j
\qquad (j\ne i).
\end{aligned}
\tag{5}
```

Indeed $`\partial_j L=x_j'e_j^TQ`$ contributes $`B_{ji}x_j'`$ in the first line. The derivative $`-M^{-1}(\partial_jM)M^{-1}`$ contributes $`-B_{ji}XY^Tx_j'-w_{ji}y_j`$. The other lines follow by inner products.

### B.2. An order on each edge

We show $`w_{ij}w_{ji}=0`$ for $`i\ne j`$. In the free case with $`r=2`$ the diagonal and row sums already give $`W=0`$. In every other case freeze all vertices except $`i,j`$ and take a fixed vertex as base, choosing the origin when pinned. Project away the span of the fixed differences from the base. Let $`u(s),v(t)`$ be the two remaining projected differences. Factoring out the positive Gram determinant of the fixed differences, or one for the empty family, gives

```math
A(s)C(t)-(u(s)^Tv(t))^2=c>0,
\qquad A=\|u\|^2,\quad C=\|v\|^2 .
```

If both squared lengths varied, take intervals where both derivatives and the inner product are nonzero. Such a rectangle exists by analyticity, since $`AC`$ would vary. With $`a=A(s)`$ and $`b=C(t)`$ as coordinates the inner product is $`\pm\sqrt{ab-c}`$ with fixed sign. As a sum of at most $`2r`$ products of separate functions, its derivatives in $`a`$ at a fixed $`a_0`$ all belong to a finite-dimensional space of functions of $`b`$. Yet for orders $`j\ge0`$ they are nonzero multiples of

```math
\sqrt{a_0b-c}\left(\frac{b}{a_0b-c}\right)^j .
```

These are independent since the ratio is nonconstant. Thus one squared length is constant.

For $`h\in H_0`$ we have $`Y^TXh=h`$. Hence $`y_i\in\mathcal T`$ is orthogonal to the other differences from the chosen base and pairs to one with the $`i`$th difference. Its squared length is the inverse squared altitude. The two-column Gram formula gives $`B_{ii}=C/c`$ and $`B_{jj}=A/c`$. We obtain $`(\partial_j B_{ii})(\partial_i B_{jj})=0`$ on every slice. By (5), $`B_{ij}^2w_{ij}w_{ji}=0`$. On the connected parameter box a product of real analytic functions vanishes identically only if one factor does. If $`B_{ij}`$ vanishes identically, its derivatives in $`i,j`$ give $`-B_{ii}w_{ij}=0`$ and $`-B_{jj}w_{ji}=0`$. This proves the assertion in all cases.

Differentiating $`w_{ii}=0`$ in $`j`$ now gives $`B_{ji} n_i^T n_j=0`$. If $`B_{ji}`$ vanishes identically, differentiate $`w_{ij}=0`$ in $`j`$ to get $`B_{jj} n_i^T n_j=0`$. It follows that distinct normals are orthogonal. Substitution in (5) and differentiation of the definition of $`n_i`$ yield

```math
\partial_j w_{i\ell}=-w_{ij}w_{j\ell},
\qquad \partial_j n_i=-w_{ij} n_j
\qquad (i\ne j).
\tag{6}
```

Draw $`i\to j`$ when $`w_{ij}`$ is not identically zero. There are no opposite arrows, and two successive arrows force the arrow from the first index to the last by (6) and analyticity. Thus the arrows admit a linear order in which they all point forward. No $`n_i`$ vanishes identically. Otherwise (6) propagates this property along arrows to a vertex without successors, whose normal is the derivative of its nonconstant arc.

Shrink the box so all normals are nonzero. By orthogonality and (6), $`\partial_j\|n_i\|^2=0`$ for $`j\ne i`$. Reparametrize each arc by integrating $`\|n_i\|`$ in its own variable. The new normals are unit vectors, and scaling the rows of $`W`$ by nonzero functions preserves the order. Retain the notation above.

### B.3. The translation

In the pinned case $`\mathcal T`$ and the $`r`$ unit normals exhaust $`\mathbb R^{2r}`$. Set $`\rho_i=0`$ and $`e=0`$ there. In the free case they leave one direction. Choose an analytic unit vector $`e`$ in it locally by projecting and normalizing a suitable fixed vector, and put $`\rho_i=e^T\partial_i n_i`$. In both cases

```math
\partial_i n_i=-y_i+\sum_k w_{ki}n_k+\rho_i e,
\qquad
\partial_i e=-\rho_i n_i .
```

Indeed pairing the first derivative with $`Xh`$, $`h\in H_0`$, gives $`-h_i`$ by differentiation of orthogonality. Its components along the other normals follow from (6), and the component along itself vanishes. Differentiating the orthogonality relations for $`e`$ gives the second equation.

For $`j\ne i`$ compare $`\partial_j\partial_i n_i`$ with $`\partial_i(-w_{ij}n_j)`$. The $`e`$ components in the free case give $`\partial_j\rho_i=-w_{ji}\rho_j`$, also true with a pin. The respective $`n_j`$ components are

```math
-B_{ij}+\partial_j w_{ji}-\sum_k w_{ki} w_{kj}-\rho_i\rho_j,
\qquad -\partial_i w_{ij}.
```

Define $`W'_{ij}=\partial_i w_{ij}`$, $`\rho=(\rho_i)`$ as a column and $`D_b=\mathop{\mathrm{diag}}(b_i)`$. Including the diagonal by definition gives

```math
B+W^TW+\rho\rho^T=D_b+W'+(W')^T,
\qquad b_i=B_{ii}+\sum_k w_{ki}^2+\rho_i^2>0 .
\tag{7}
```

Only in the **free case**, write $`\sigma=\sum_i\rho_i`$. Zero row sums of $`W`$ give $`\partial_i\sigma=\partial_i\rho_i`$. Take the first $`i`$ in the order. Column $`i`$ of $`W`$ and of $`W'`$ vanishes. Summing row $`i`$ of (7) gives $`\rho_i\sigma=b_i`$, so $`\rho_i(\sigma-\rho_i)=B_{ii}>0`$. This $`B_{ii}`$ is constant by (5). As $`\partial_i(\sigma-\rho_i)=0`$, we have $`\partial_i\rho_i=0`$. Its other derivatives vanish by the zero column. Thus $`\rho_i`$ and then $`\sigma`$ are nonzero constants. This implies $`\partial_j\rho_j=0`$ for every $`j`$.

Now $`e+X\rho`$ is constant, since its derivative in $`u_j`$ equals

```math
-\rho_j n_j+\rho_j x_j'-\rho_j\sum_i w_{ji}x_i=0 .
```

Translate the origin to $`(e+X\rho)/\sigma`$. This leaves $`XQ`$, the frame and $`B,W`$ unchanged. In the translated coordinates $`e=-X\rho`$. In the **pinned case** this last identity and $`\partial_j\rho_j=0`$ hold by definition with no translation.

### B.4. Constant coefficients and ellipses

Each $`b_i`$ is constant. Its derivative in $`u_i`$ vanishes term by term using (5), (6), $`w_{ii}=0`$ and $`\partial_i\rho_i=0`$. For $`j\ne i`$ the same identities and (7) give

```math
\begin{aligned}
\partial_j b_i
&=-2w_{ji}\left(B_{ij}+(W^TW)_{ij}+\rho_i\rho_j-\partial_j w_{ji}\right)
\\ &=-2w_{ji}\partial_i w_{ij}=0 ,
\end{aligned}
```

since opposite arrows are impossible. Let $`N`$ have columns $`n_i`$. Differentiating each position column in its own variable gives

```math
X'=N+XW^T,\qquad
X''=-XB+NW+e\rho^T+X(W')^T .
```

In the second equation the possible extra derivative of a position in its own column has coefficient $`w_{ii}=0`$. Substitution of (7) and $`e=-X\rho`$ yields

```math
X''+XD_b=X'W-XW' .
\tag{8}
```

Column $`i`$ on the left depends only on $`u_i`$. The right column is independent of $`u_i`$, because all terms come from strict predecessors $`k`$ of $`i`$ and $`\partial_iw_{ki}=-w_{ki}w_{ii}=0`$, also after differentiation in $`u_k`$. Hence the two columns equal a constant $`b_i z_i`$. Solving the scalar-frequency vector equations gives

```math
x_i=z_i+A_i\binom{\cos(\sqrt{b_i}\,u_i)}{\sin(\sqrt{b_i}\,u_i)} .
```

Induction in the order using the right side of (8) puts each $`z_i`$ in the sum of the preceding column spaces of $`A_k`$. In the free case, summing the columns of the right side gives $`\sum_i b_i z_i=0`$, because $`W`$ and $`W'`$ have zero row sums. Thus in the original coordinates $`z_i=c_i-m_E`$ with $`m_E`$ the weighted mean of the centers. In the pinned case $`z_i=c_i`$ throughout.

Let $`Z`$ have columns $`z_i`$ in the working coordinates. The circular functions give
$`b_i A_iA_i^T=x_i'(x_i')^T+b_i(x_i-z_i)(x_i-z_i)^T`$.
Use $`ZD_b=X'W-XW'`$ and $`X'=N+XW^T`$ to cancel the mixed terms. Then (7) gives

```math
\begin{aligned}
\sum_i b_i(A_i A_i^T-z_i z_i^T)
&=X'(X')^T+XD_bX^T-ZD_bX^T-XD_bZ^T
\\ &=NN^T+X\big(D_b+W'+(W')^T-W^TW\big)X^T
\\ &=NN^T+XBX^T+X\rho\rho^T X^T
=I_{2r}.
\end{aligned}
```

The last sum consists of the mutually orthogonal projections onto the normal span and $`\mathcal T`$, with the additional projection $`ee^T`$ in the free case. This proves (2). The sum $`\sum_i b_i A_i A_i^T`$ is positive definite, so all $`2r`$ columns of the $`A_i`$ together form a basis. Every ellipse is nondegenerate.

Finally, the plane equations and the quadratic equation of a local ellipse hold along the entire connected analytic arc by the identity theorem. Any open subarc spans the affine plane. In coordinates taking one ellipse to the unit circle, the quadratic of a second ellipse containing the arc restricts to a trigonometric polynomial vanishing identically. Its linear and mixed terms vanish and its two square coefficients agree, so its zero ellipse is the same circle. The center and the shape $`A_iA_i^T`$ are therefore intrinsic to the label. Indeed the two parametrizing matrices differ only by an orthogonal change of coordinates in $`\mathbb R^2`$. This completes Lemma 2.

## Prior results and scope

OpenAI Codex developed the application of simplicial depth and the written proof here. The earlier work of OpenAI Codex and Cinna Davis supplies the finite reduction and ellipse geometry. See <https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/EIGHT.md#L537-L547>. Section 4 specializes the coefficient comparison at <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/exchange.md#L18-L34> and recovers the unique completion used at <https://github.com/1337isnot1337/solved-conjectures/blob/28d7851d71ff25b51720b281d3975f4f1babcff1/results/erdos-purdy-simplex-volumes/pairs.md#L5-L30>. The depth estimate itself is classical.

The earlier package gives sharp leading terms through simplex dimension seven in both versions. The eight-simplex paper extends the free case through dimension eight. In our variable these ranges end at $`r=7`$ pinned and $`r=9`$ free. See <https://github.com/1337isnot1337/solved-conjectures/blob/8f32772d0c25884c5a6786b4096aac1bb9ab4385/research/erdos-purdy-simplex-volumes/README.md#L1-L36>. Kenneth A. Mendoza gives separate Lean proofs for unpinned triangles and tetrahedra at <https://github.com/MendozaLab/erdos-purdy-simplex-counts/blob/d2f5459ea32101c49261dd07381a2eb559f5ecbc/README.md#L1-L50>. No low-dimensional counting result is needed in this proof.

The bounds in (1) allow arbitrary ellipse centers. The gap between the construction and these upper bounds is still exponential in $`r`$. The companion paper *An improved exponential rate for equal-volume simplices*, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-purdy-simplex-volumes/RATE.md>, raises the lower bound on $`\liminf_{r\to\infty}(-\log d_r)/r`$ from $`\log2`$ to $`\log2+1/10`$ in both problems.

Two internal written reviews covered the original depth argument and its applications. Separate checks covered the refinements in Section 4. A further internal review examined the two source drafts together and checked the exact exponent $`c`$ before integration. These reviews predate the combined text. This proof has no Lean verification or external peer review.
