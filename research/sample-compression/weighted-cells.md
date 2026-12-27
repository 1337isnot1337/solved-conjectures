# How many voters suffice when the representatives can change?

Fix a nonempty binary concept class $`H`$ on $`X`$ with VC dimension at most $`d`$, where $`d\ge 1`$. Let $`y`$ be a realizable labeling of a nonempty finite sample domain $`S\subseteq X`$. For $`T\subseteq S`$ and a labeling $`t`$ of $`T`$, call a nonempty set of the following form a cell of width $`|T|`$.

```math
A(T,t)=\{h\in H:h|_T=t\}.
```

We allow $`t`$ to differ from the sample labels. For each cell and concept write

```math
E(A)=\{x\in S:\exists h\in A,\ h(x)\ne y(x)\},\qquad
D_h=\{x\in S:h(x)\ne y(x)\}.
```

A voter is a cell. At $`x`$ we charge its entire weight if $`x\in E(A)`$. Thus a bound on voting error holds simultaneously for every choice of representatives made after the cells and their weights have been fixed. The representative of a cell may even change from point to point.

**Theorem 1.** For integers $`d,s\ge 1`$ put $`r=2^d`$ and $`q=r-1`$. With at most $`s`$ voters on a common probe set $`T`$ of size bounded in terms of $`d,s`$ alone, the sharp universal bound on the maximum voting error is

```math
\min(1,q/s).
```

In particular $`2^{d+1}-1`$ voters suffice and are sometimes necessary for a strict majority.

The [previous voting result](https://github.com/1337isnot1337/solved-conjectures/blob/9fabd6e09f4c3e313445ceda7148081d382569fb/results/sample-compression-votes/PROOF.md) fixes a well-order in advance and uses the first representative of each trace. We use its intersection inequality and lower example. For the stronger upper bound one cannot simply apply that inequality to the sets $`E(A)`$. They are unions of error sets, and the VC bound applies to the individual error sets. The argument below refines a finite collection of cells before choosing the voters.

The [linear sample compression problem](https://www.proofatlas.ai/open-problems/#problem-sample-compression-conjecture-linear-size-in-vc-dimension) remains open. The common probe budget proved here is very large. We also give a sharp order of growth for the width of one random cell at a prescribed error. Issue <https://github.com/1337isnot1337/solved-conjectures/issues/2456> tracks the larger problem.

## Controlling possible errors by a distribution on cells

**Lemma 2.** For $`0<\varepsilon<1/2`$ there is a probability law on cells of width at most

```math
w=O\left(\frac{d}{\varepsilon}\log\frac{2}{\varepsilon}\right)
```

such that $`\Pr(x\in E(A))\le\varepsilon`$ for every $`x\in S`$. One can bound its support size by a function of $`d,\varepsilon`$ alone.

Set $`\eta=\varepsilon/3`$. For any probability law $`P`$ on $`S`$, take a set $`U\subseteq S`$ of size at most $`m=O((d/\eta)\log(2/\eta))`$ meeting every $`D_h`$ of $`P`$-measure greater than $`\eta`$. This is the [VC epsilon-net theorem](https://doi.org/10.1007/BF02187876), since flipping the target labels preserves shattering. The finite weighted case also follows from the uniform case by approximating the weights by rational probabilities and duplicating points. There are only finitely many choices of $`U`$, so one occurs along a subsequence converging to $`P`$.

For each $`U\subseteq S`$ of size at most $`m`$, let $`C_U=A(U,y|_U)`$. With $`U`$ fixed choose $`M\subseteq S`$ maximizing

```math
\log |\pi_M C_U|-|M|\log(1+\eta),
\qquad
\pi_M C_U=\{h|_M:h\in C_U\}.
```

Choose a trace $`t`$ uniformly from $`\pi_M C_U`$. Use the cell $`A=C_U\cap A(M,t)`$, of width at most $`|U|+|M|`$. Say it is ambiguous at $`x`$ if both labels occur there among its members.

Write $`v=|\pi_M C_U|`$. Adding $`x`$ to $`M`$ increases $`v`$ by exactly the number of ambiguous traces at $`x`$. Thus for every $`x`$ the probability of ambiguity is at most $`\eta`$. Conversely, deleting any point of $`M`$ decreases $`v`$ by at least $`v\eta/(1+\eta)`$. The sum of these decreases over the points of $`M`$ is the number of pairs of traces differing at exactly one point. This number is at most $`dv`$, so

```math
|M|\le b=\left\lfloor d(1+\eta)/\eta\right\rfloor.
```

For the pair bound one may induct on the number of points. Split the family of binary traces by the last bit and project away that bit. Replace the two sections by their union and their intersection. Pairs within the old sections are counted at least as often in the new ones. The pairs across sections are counted by the size of the intersection. The union has dimension at most $`d`$, and the intersection has dimension at most $`d-1`$ when nonempty, since a set it shatters can be enlarged by the last point. Induction gives the bound, with no pairs in dimension zero or on an empty set of points.

Fix one representative $`h_{U,t}`$ of each cell. Let $`g_U(x)`$ be the probability, over its uniform trace, that $`h_{U,t}(x)\ne y(x)`$. We have

```math
\Pr(x\in E(A)\mid U)\le g_U(x)+\eta.
```

For the net $`U`$ chosen against $`P`$, every representative lies in $`C_U`$, so $`\mathbb E_{x\sim P}g_U(x)\le\eta`$. Finite minimax now gives a law on $`U`$ with $`\mathbb E_U g_U(x)\le\eta`$ for every $`x`$. This already gives the required error bound and width $`w=m+b`$.

### Making the support bound independent of the sample

Choose $`n`$ independent sets $`U_1,\ldots,U_n`$ from this law. We claim

```math
\mathbb E\max_{x\in S}
\left|n^{-1}\sum_{j=1}^n g_{U_j}(x)-\mathbb E_U g_U(x)\right|
\le
\sqrt{\frac{2(\log 2+D\log(2n+1))}{n}},
\qquad D=2^{d+1}-1.
```

Indeed, by convexity we can replace the subtracted expectation by an independent copy of the empirical mean for an upper bound. Swap the two sets of each pair according to an independent fair sign $`\sigma_j`$. Once again by convexity we can replace each profile $`g`$ by the error indicator of one uniform random trace representative, independently of the signs. Conditional on the two lists of sampled representatives, we are taking the expected maximum absolute value of

```math
n^{-1}\sum_{j=1}^n \sigma_j a_j(x),
\qquad a_j(x)\in\{-1,0,1\},
```

where $`a_j(x)`$ is the difference of the two error indicators.

The label vectors on the $`2n`$ representatives obtained by varying $`x`$ have VC dimension at most $`D`$. Otherwise, index $`2^{d+1}`$ shattered representatives by binary strings of length $`d+1`$. For each bit, take a point realizing that bit on all of them. These points are distinct and shattered by $`H`$. The Sauer bound therefore gives at most $`(2n+1)^D`$ label vectors. Flipping by $`y(x)`$ can only change the sign of the entire difference vector. The exponential moment of each signed average at parameter $`\lambda>0`$ is at most $`\exp(\lambda^2/(2n))`$ by $`\cosh u\le \exp(u^2/2)`$. Sum over both signs of each vector, take logarithms, divide by $`\lambda`$ and minimize in $`\lambda`$ to obtain the claim.

Choose $`n=n(d,\eta)`$ making this bound at most $`\eta`$ and fix a list attaining that accuracy. Draw a uniform position followed by a uniform trace for that position. The mean actual error is at most $`2\eta`$ pointwise. The ambiguity costs at most another $`\eta`$. The support size is at most $`L=n2^b`$, as required. $`\square`$

## Forcing all the intersections that survive

**Lemma 3.** Let $`A_1,\ldots,A_\ell`$ be cells, and let $`r\ge1`$. One can refine them to nonempty subcells $`B_i`$ by adding at most $`\ell^r`$ probes per cell, so that for every choice $`h_i\in B_i`$ and every ordered $`r`$-tuple of indices, with repetitions allowed,

```math
\bigcap_{j=1}^r E(B_{i_j})\ne\varnothing
\quad\Longleftrightarrow\quad
\bigcap_{j=1}^r D_{h_{i_j}}\ne\varnothing .
```

Start with the original cells and process all the tuples in any order. If the current sets of possible errors for the tuple have empty intersection, this stays true under refinements. Otherwise pick one point of that intersection. In each distinct participating cell retain only the concepts wrong at that point. These cells remain nonempty by the definition of possible error, and the chosen point will now be a common error of every choice of representatives on this tuple. Each step adds at most one probe per cell. The reverse implication follows from $`D_{h_i}\subseteq E(B_i)`$. $`\square`$

## Proof of Theorem 1

The upper bound for $`s\le q`$ is automatic. Suppose $`s\ge r`$, and use Lemma 2 with

```math
\varepsilon=\frac{1}{2(d+1)r\binom{s}{r}^{2^r}} .
```

Refine its support of size $`\ell\le L`$ by Lemma 3, carrying the probabilities along. Refinement never increases the probability of possible error at a point. Select one arbitrary representative per refined cell. Under the law on indices, the random error set of these representatives has VC dimension at most $`d`$ as a family, and pointwise probability at most $`\varepsilon`$.

By the [weighted intersection inequality](https://github.com/1337isnot1337/solved-conjectures/blob/9fabd6e09f4c3e313445ceda7148081d382569fb/results/sample-compression-votes/PROOF.md), the probability that $`r`$ independent such error sets intersect is at most $`((d+1)r\varepsilon)^{1/2^r}`$. Lemma 3 gives the same bound for the possible error sets. In $`s`$ independent draws the chance that some $`r`$ positions have a common possible error is therefore at most

```math
\binom{s}{r}((d+1)r\varepsilon)^{1/2^r}=2^{-1/2^r}<1 .
```

Fix a successful list with weight $`1/s`$ per position. Each point belongs to at most $`q`$ of its possible error sets, counting repetitions. Take the union of its probes, of size at most $`s(w+L^r)`$. For each position choose any member of its refined cell, and keep just the cell specified by its trace on the union. This is another refinement, so the bound survives. Identical voters may be merged by adding their weights.

For sharpness, use the previous [membership example](https://github.com/1337isnot1337/solved-conjectures/blob/9fabd6e09f4c3e313445ceda7148081d382569fb/results/sample-compression-votes/PROOF.md). For any proposed probe bound $`K`$, take $`N>Kq+1`$ with $`N\ge 2^d`$. Points are the subsets of $`\{1,\ldots,N\}`$ of size at most $`q`$, and concept $`h_i`$ indicates membership of $`i`$. The VC dimension is at most $`d`$, since shattering $`d+1`$ points would require $`2^d`$ indices in each. Use all points avoiding $`N`$ as a sample labeled zero.

Every nonempty trace cell on at most $`K`$ probes contains a concept $`h_i`$ with $`i\ne N`$. This is immediate for a trace with a one. For the all-zero trace choose an index outside the union of the probes and different from $`N`$. Choose such representatives for at most $`s`$ voters. The point consisting of the indices of the $`q`$ heaviest voters, or of all voters if fewer, is a sample point of size at most $`q`$. Its possible error is at least $`\min(1,q/s)`$ by averaging. This argument even permits a different set of at most $`K`$ probes for each voter. $`\square`$

## Width of a random cell

**Proposition 4.** For $`d\ge3`$ and all sufficiently small $`\varepsilon>0`$, the worst-case minimum width in Lemma 2 is of order $`(d/\varepsilon)\log(1/\varepsilon)`$, even allowing arbitrary support size.

Here the width of a distribution is the largest width of any cell it uses. Lemma 2 gives the upper bound. For the lower bound use [Pach and Tardos, Theorem 1](https://arxiv.org/pdf/1012.1240#page=3) at net parameter $`4\varepsilon`$. On their finite ground set with uniform measure, hitting all ranges of measure at least $`4\varepsilon`$ takes $`\Omega(\varepsilon^{-1}\log(1/\varepsilon))`$ points. Keep those ranges as positive sets of concepts, and adjoin the empty set. This class has dimension at most three. Adjoining one set to a family of dimension two cannot shatter four points, since fixing one point to the label opposite that of the new set would already shatter the other three in the old family.

Take $`p=\lfloor d/3\rfloor`$ disjoint copies of this system and allow independent concept choices on them. A shattered set meets each block in at most three points, so the dimension is at most $`d`$. The target on the full domain is zero. Weight each block by $`1/p`$ and use uniform weights within it.

Any law as in Lemma 2 has some cell with total possible error measure at most $`\varepsilon`$, by averaging. In at least half the blocks its local possible error measure is at most $`2\varepsilon`$. In each such block the only permissible local concept is the empty set, since every other concept has measure at least $`4\varepsilon`$. The constraints of the cell factor across blocks. Hence its probes in that block must all carry zero and hit every retained range, or a nonempty local concept would still be possible. Summing the required probes over those blocks proves the lower bound. $`\square`$

The width bound for randomized cells controls each point separately in probability. It does not provide one linear-size message that is simultaneously correct throughout a sample. Theorem 1 controls all points simultaneously at the expense of a much larger probe budget. For comparison, [Huang and Lu](https://doi.org/10.5281/zenodo.25174014) obtain a quadratic-size compression scheme through trace votes robust to all choices of representatives, without the sharp restriction on the number of voters.
