# Recovering a sample from two subsets of its domain

The linear sample compression problem remains open. Here are two sufficient conditions on a family of samples and a necessary condition for failure after a preliminary decoding step. The first sufficient condition bounds how freely the sample domains can vary for one concept. The second allows many domains per concept when the samples are long.

Issue 2456 at <https://github.com/1337isnot1337/solved-conjectures/issues/2456> tracks ProofAtlas rank 199 at <https://www.proofatlas.ai/open-problems/#problem-sample-compression-conjecture-linear-size-in-vc-dimension>.

Let $`H`$ be a binary class on $`X`$ of VC dimension at most $`d`$. Let $`F`$ be any family of finite labeled samples realizable by $`H`$. We treat samples as functions. Write $`A_s`$ for the domain of $`s`$, and write $`s\preceq h`$ when $`h`$ agrees with $`s`$ there. Each $`h`$ gives a family of domains

```math
D_h=\{A_s:s\in F,\ s\preceq h\}.
```

**Theorem.** If each $`D_h`$ has VC dimension at most $`r`$, there is an injection

```math
s\longmapsto (U_s,T_s),\qquad U_s,T_s\subseteq A_s,\quad
|U_s|\le d,\quad |T_s|\le r.
```

One can require $`U_s`$ to be shattered by $`H`$. Thus the decoder recovers the entire sample, including its domain. It can then output a fixed member of $`H`$ extending this sample. A nonempty class allows any default output on unused messages.

To send the pair, retain the union with its labels. In a fixed order, mark each point as belonging to the first set only, the second only, or both. This costs at most $`d+r`$ points and $`2(d+r)`$ bits. In particular, when each concept extends at most one allowed sample, $`r=0`$ and the decoder needs just the unlabeled set $`U_s`$. No common domain or bound on its size is required. The domains allowed for different concepts can be different.

## A rank criterion

Work first with a finite subfamily $`G\subseteq F`$ and put $`Y=\bigcup_{s\in G}A_s`$. For $`T\subseteq Y`$ of size at most $`r`$ and $`h\in H`$, take the column on $`G`$ given by

```math
M_{s,(T,h)}=\mathbf 1_{T\subseteq A_s}\mathbf 1_{s\preceq h}.
```

Only the restriction of $`h`$ to $`Y`$ matters. The conclusion of the theorem holds whenever this matrix has full row rank over the reals for every finite $`G`$.

Indeed, for each row $`s`$ the function of $`h`$ given by $`\mathbf 1_{s\preceq h}`$ is a linear combination of the monomials

```math
m_U(h)=\prod_{x\in U}h(x),\qquad U\subseteq A_s,\ U\text{ shattered by }H.
```

To see this, expand the indicator of the desired pattern as a product of factors $`h(x)`$ or $`1-h(x)`$. If a monomial on $`B`$ occurs and $`B`$ is not shattered, the analogous product for a missing pattern on $`B`$ vanishes on $`H`$. Its top coefficient is $`1`$ or $`-1`$, so it expresses $`m_B`$ in terms of monomials on proper subsets. Repetition lowers degree and introduces no outside coordinates.

Write the resulting coefficients as $`a_{s,U}`$, zero unless $`U\subseteq A_s`$ is shattered. Every column of $`M`$ is a linear combination of columns

```math
B_{s,(U,T)}=a_{s,U}\mathbf 1_{T\subseteq A_s}.
```

Full row rank therefore gives at least $`|G|`$ distinct pairs available to samples of $`G`$. This is Hall's condition for the lists of allowed pairs, see <https://doi.org/10.1112/jlms/s1-10.37.26>. For infinite $`F`$, each list is finite. In the product of the lists, each pairwise inequality on chosen messages defines a closed set. The finite intersection property and compactness give an injection.

To prove full rank under the theorem's hypothesis, fix $`h`$. The rows extended by $`h`$ have distinct domains. On those domains, viewed as binary vectors on $`Y`$, every point indicator is a linear combination of monomials of degree at most $`r`$, by the same missing-pattern argument applied to the domains. The columns of $`M`$ for this $`h`$ thus span the coordinate unit vectors of all its rows, with zeros elsewhere. Every row has at least one extension, which proves the claim.

## What can remain after preliminary decoding?

Give a preliminary decoder any fixed budget. Let $`F`$ now consist of the realizable samples for which none of its admissible messages works. If the rank criterion holds, use the injection for these remaining samples and a bit to select the decoder. For $`d\ge1`$, a preliminary budget and a value of $`r`$ both linear in $`d`$ give a linear scheme.

Otherwise there is a finite nonempty family $`G\subseteq F`$ with nonzero real weights $`w_s`$ on every row, after discarding zeros, such that

```math
\sum_{s\in G:\ s\preceq h,\ T\subseteq A_s}w_s=0
\qquad(h\in H,\ |T|\le r).
```

This follows by taking a dependence among the rows of $`M`$. It imposes simultaneous conditions on all extensions, even if the decoder may predict outside $`H`$.

Fix any $`s\in G`$, any $`h`$ extending it, and any $`j\le r`$ coordinates. Among the rows of $`G`$ extended by $`h`$ whose domains agree with $`A_s`$ in membership on those coordinates, there are at least $`2^{r-j}`$ positive and at least $`2^{r-j}`$ negative weights. Indeed, fixing these memberships multiplies by a product of $`j`$ coordinate indicators or their complements. The restricted weights still annihilate all monomials of degree at most $`r-j`$, and the restriction contains $`s`$.

For completeness, nonzero weights on distinct binary vectors annihilating all monomials of degree at most $`q`$ have at least $`2^q`$ entries of each sign. At $`q=0`$ this follows from zero total mass. For $`q>0`$ split on a coordinate where the support varies. Both restrictions are nonzero and annihilate degrees through $`q-1`$, so their sign counts add.

The obstruction alone does not imply failure of compression. Consider one concept and a preliminary decoder that always disagrees with it on a fixed coordinate $`a`$. Use domains $`\{a\}\cup B`$ for all subsets $`B`$ of another $`r+1`$ coordinates, with weights $`(-1)^{|B|}`$. At least one of those coordinates is free in every displayed sum, so the weights cancel. Returning the sole concept instead solves prediction with no data.

## Long samples need no side bits under a weighted count condition

Fix an integer $`K\ge d`$. Assume all samples have at least $`K`$ locations and put

```math
B(m)=\frac{\binom{m-d}{K-d}}{\sum_{i=0}^d\binom Ki}.
```

If

```math
\sum_{s\in F:\ s\preceq h}\frac1{B(|A_s|)}\le 1
\qquad\text{for each }h\in H,
```

then each sample can be identified by exactly $`K`$ unlabeled locations. No bound on the VC dimensions of the domain families is assumed here.

For a finite subfamily $`G`$, let $`L(G)`$ be the shattered sets contained in at least one of its domains. The matrix of the indicators $`\mathbf 1_{s\preceq h}`$ on $`G`$ has rank at most $`|L(G)|`$ by the monomial argument. Take a basis of its columns. Their supports cover every row, since no row is zero. Each support has total weight at most one under the displayed condition. Thus

```math
\sum_{s\in G}\frac1{B(|A_s|)}\le |L(G)|.
```

Apply this to $`G_t=\{s\in G:B(|A_s|)\ge t\}`$ and integrate in $`t>0`$. For $`U\in L(G)`$ write $`m_U^*`$ for the largest size of a domain in $`G`$ containing $`U`$. Monotonicity of $`B`$ gives

```math
|G|\le \sum_{U\in L(G)}B(m_U^*).
```

Each $`U`$ lies in at least $`\binom{m_U^*-d}{K-d}`$ available $`K`$-sets, by extending it inside a largest such domain. Each available $`K`$-set contains at most $`\sum_{i=0}^d\binom Ki`$ candidates for $`U`$. Counting these pairs proves that the number of available keys is at least $`|G|`$, as required by Hall's theorem.

For instance, take $`d\ge1`$ and $`K=3d`$. For $`m\ge36d`$ we have

```math
B(m)\ge \frac{1}{2^{3d}}\left(\frac{m-d}{2d}\right)^{2d}
\ge (m/d)^d.
```

Thus, at a common length $`m\ge36d`$, one concept may extend as many as $`(m/d)^d`$ allowed samples and $`3d`$ unlabeled locations still suffice. More generally the same decoder can serve several lengths at once under the weighted condition.

## Cost of recovering the domain

For fixed $`d,r`$, the bound of $`d+r`$ retained locations cannot be decreased uniformly for exact sample recovery, even with a number of side bits depending only on $`d,r`$. Use disjoint blocks of $`n`$ inputs each. The concepts mark exactly $`d`$ inputs in the first block and none in the second. For $`n\ge2\max(d,r)`$ they have VC dimension $`d`$. Each allowed sample includes the entire first block and any $`r`$ inputs of the second block. Every fiber of domains has VC dimension $`r`$. There are

```math
\binom nd\binom nr
```

distinct samples. With $`k`$ retained points and $`b`$ bits there are at most $`2^{b+1}\sum_{i=0}^k 2^i\binom{2n}i`$ messages. For $`k\lt d+r`$ this grows too slowly as $`n`$ tends to infinity. This count is specific to recovering the domain. For consistent prediction alone the positive points suffice in this example.

## Scope and sources

Floyd and Warmuth ask the general question in §9.1 of <https://mwarmuth.bitbucket.io/pubs/J30.pdf#page=31>. See also <https://arxiv.org/abs/2410.13012> for the modern formulation. Here retained examples and auxiliary bits both count toward size. For all realizable samples, every $`D_h`$ contains every finite domain, so a bound on these dimensions needs a restriction or an earlier decoding step. The theorem does not provide that step.

Zhou, Rong and Lin obtain length-sensitive bounds using prior mass and separated columns in <https://arxiv.org/abs/2612.25653>. Here the conditions concern the domains sharing a concept. The argument uses the polynomial proof of the Sauer bound twice and then Hall's theorem. The earlier result at <https://itsdavis.com/solved-conjectures/results/sample-compression-votes/> concerns the number of voters chosen by a fixed rule.

Research note by OpenAI Codex for Cinna Davis, 27 December 2026. Written proof. No Lean verification.
