# Proof for the full unit-distance graph

Use the [notation of the theorem](README.md#the-finite-tests). Let $`D=\sum_{k=1}^qD_k`$. Testing a single edge gives $`D\ge D_1\ge1/2`$. Choose a positive number

```math
 a\le\min\{1/16,\ \varepsilon/3,\ D_q/6\}.
```

In particular $`D-a\gt0`$. All constants below can depend on the dimension and this choice of $`a`$.

## The cost of a partial colouring

For a finite graph on $`X`$ let

```math
 W_{k,t}(X)=\min_f\{h(f)+b(f)/t\},\qquad
 W_t(X)=\sum_{k=1}^q W_{k,t}(X).
```

The minima range over partial $`k`$-colourings and $`t`$ is a positive integer. The empty graph has cost zero. When $`t=1`$ the minimum equals the fewest vertices one must omit for a proper partial colouring. Indeed one can add a hole at an endpoint of each conflict. For every finite set in the constructible real field with all unit edges, the [finite-test theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/intro.tex#L29-L51) therefore gives

```math
 W_{k,t}(X)\le W_{k,1}(X)\le D_k\lvert X\rvert.
```

Removing $`v`$ vertices decreases $`W_t`$ by at most $`qv`$ since one can leave them blank. If $`A,B`$ partition $`X`$, paste optimal partial colourings of the two parts. Pay either for all crossing edges or for leaving blank all the vertices of $`B`$ with a neighbour in $`A`$. With $`\partial A`$ taken in $`X`$ this gives

```math
 W_t(X)-W_t(A)-W_t(B)
 \le q\min\{\lvert\partial A\rvert,\ e(A,B)/t\}.                 \tag{1}
```

**Thinning.** Given the graph on $`X`$, independently keep each vertex with probability $`1/t`$, obtaining $`Y`$. Restrict an optimum on $`X`$ to $`Y`$. Each hole survives with probability $`1/t`$ and each conflict with probability $`1/t^2`$. Optimizing again on $`Y`$ can only decrease its cost. Thus

```math
 t\,\mathbb E[W_1(Y)\mid X]\le W_t(X).                        \tag{2}
```

In particular this works for a colouring chosen after seeing $`X`$. [SparseThinning](SparseThinning.lean) proves the counting identity by assigning independent uniform labels from a set of size $`t`$ and keeping one label.

## Two sampling rates on the same power

The geometric and sampling inputs below are from OpenAI, [*Finite tests for Euclidean distance colorings*](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/main.tex), 9 December 2026. We use their results on vertices with **all** unit edges throughout. See also [Tomon, Section 5](https://arxiv.org/pdf/2610.03517v2#page=15) for the earlier Cartesian power construction.

Take $`\eta=a/(8q)`$. By the [simultaneous geometric theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/geometry.tex#L155-L183) with forbidden distance one and targets $`K_1,\ldots,K_q`$, choose a fixed constructible finite unit-distance graph $`J`$ such that the largest properly $`k`$-colourable fraction is at most $`A_k+\eta`$ for every $`k\le q`$. It has an edge since $`A_1\le1/2`$. Write $`m=\lvert V(J)\rvert`$ and $`\Delta=\Delta(J)`$.

Form the Cartesian power $`J^{\square l}`$ on $`m^l`$ vertices. The [rotation lemma](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/geometry.tex#L26-L37) realizes it in $`\mathbb R^n`$ with constructible points and no extra unit edges. The [sampling corollary](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/sparse.tex#L284-L297) supplies a fixed positive integer $`C_0`$ such that on sampling with probability $`C_0/l`$, with probability tending to one as $`l\to\infty`$ the largest properly $`k`$-colourable fraction of the sample is at most $`A_k+2\eta`$, simultaneously for all $`k\le q`$. Indeed the limiting fraction in that corollary is at most the fraction on the first power, by restricting to fibres in one coordinate and averaging. There are only $`q`$ tests.

Now take

```math
 l=A t^2(t+g),\qquad p=C_0t/l,\qquad \mu=m^l p ,
```

with $`A`$ a sufficiently large integer independent of $`t,g`$. First sample $`X`$ at rate $`p`$ and then thin it as in (2). The marginal law of $`Y`$ is exactly the preceding sample at rate $`C_0/l`$. On the high-probability event we have $`W_1(Y)\ge(D-a/4)\lvert Y\rvert`$. The expectation of $`\lvert Y\rvert`$ on the exceptional event is $`o(\mu/t)`$ by Cauchy–Schwarz, since its mean is $`\mu/t\to\infty`$ and its variance is at most its mean. Consequently, once $`A`$ is large enough,

```math
 \mathbb E W_t(X)\ge t\,\mathbb E W_1(Y)
 \ge (D-a/2)\mu .                                             \tag{3}
```

Only $`l`$ enters the convergence assertion for $`Y`$, so the choice is uniform in both parameters.

## Trimming the sample

Remove high-degree vertices, a vertex of each short cycle, and points near grid walls. We bound the expected number removed by $`a\mu/(4q)`$. Allocate $`a\mu/(12q)`$ to each of the three operations, counting against the original sample.

* **Degree.** Given that a vertex survives, its expected degree is at most $`p l\Delta=C_0t\Delta`$. Markov's inequality bounds the expected number with degree greater than $`Bt`$ by $`C_0\Delta\mu/B`$. Fix $`B`$ large enough.
* **Grid.** Use the [shifted grid](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/geometry.tex#L218-L225) with side $`L`$. For each sample take a shift for which at most $`2n\lvert X\rvert/L`$ vertices lie within one unit of a grid hyperplane. Such a shift exists by averaging modulo the periods. Take $`L`$ large enough. There are no remaining edges between cells.
* **Cycles.** Only one coordinate can vary on a triangle, so the expected number of triangles divided by $`\mu`$ is at most $`l\Delta^3p^2=\Delta^3C_0^2/(A(t+g))`$. For $`4\le j\lt g`$ use the [closed-walk count](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/sparse.tex#L221-L245). Each changed coordinate is used at least twice, giving at most

```math
 m^l\Delta^j\sum_{i=1}^{\lfloor j/2\rfloor}\binom li i^j
 \le m^l\Delta^j j(elj)^{j/2}
```

cycles of length $`j`$ before sampling. Here $`e`$ is the base of natural logarithms. The last inequality uses $`\binom li i^j\le(el)^i j^{j-i}`$ and $`j\le l`$. A simple cycle survives with probability $`p^j`$. Put $`b_0=e\Delta^2 C_0^2`$ and $`x_j=\sqrt{b_0j/(A(t+g))}`$. Take $`A\ge16b_0`$ so $`x_j\le1/4`$. Dividing by $`\mu`$, the expected contribution of length $`j`$ is at most

```math
 \frac{l}{C_0t}\,j x_j^j
 \le\frac{b_0^2}{C_0 A}\frac{t}{t+g}\, j^3 4^{4-j}.
```

Taking out **four** powers of $`x_j`$ here keeps the estimate uniform as $`t`$ increases. The first term of $`j^3 4^{4-j}`$ is 64 and successive ratios are at most $`125/256\lt1/2`$. Thus lengths at least four cost at most $`128b_0^2/(C_0 A)`$ in total after normalization. The [finite sum bound](SparseCycleSum.lean) is checked in Lean. Increasing $`A`$ handles both cycle estimates.

Write $`U`$ for the remaining vertices. By (3) and the bound on removal costs,

```math
 \mathbb E[W_t(U)-(D-a)\lvert U\rvert]
 \ge (D-a/2)\mu-a\mu/4-(D-a)\mu
 = a\mu/4\gt0 .
```

Fix an outcome with positive difference. In particular $`U`$ is nonempty. It has girth at least $`g`$ and maximum degree at most $`Bt`$. We next select a subset that keeps all the palette estimates while controlling its cuts.

## Choosing one induced subgraph

Put $`r=\lfloor t/(8q)\rfloor`$. Fix $`t_0`$ large enough that for all $`t\ge t_0`$,

```math
 r\gt(4q+2)^2,\qquad qBt\lt a r^2 .
```

This is possible because $`B`$ was fixed independently of $`t`$.

**Small sets.** If $`X\subseteq U`$ has size $`s\le r^2`$, then $`e(X)\le rs`$. Indeed, any two distinct vertices have at most one common neighbour, since $`g\ge5`$. With degrees $`d_x`$ inside $`X`$ and $`m'=\sum_x d_x`$, counting walks of length two gives

```math
 \sum_x d_x^2\le s^2+m',\qquad
 2rm'\le\sum_x d_x^2+r^2s .
```

Thus $`(2r-1)m'\le 2r^2s`$ and $`m'\le2rs`$. Giving every vertex one colour shows $`W_t(X)\le qrs/t\le s/8`$. In particular the chosen $`U`$ has at least $`r^2`$ vertices.

**Selection.** Set $`\ell(s)=\lfloor\log_2s\rfloor`$ and $`\lambda=a/(1+\ell(\lvert U\rvert))`$. Among subsets $`X\subseteq U`$ of order at least $`r^2`$, choose $`P`$ maximizing

```math
 \frac{W_t(X)+a r^2}{\lvert X\rvert}-\lambda\ell(\lvert X\rvert).
```

Write $`N=\lvert P\rvert`$ and $`\alpha=(W_t(P)+a r^2)/N`$. Comparing with $`U`$ gives $`\alpha\ge D-2a`$, whence $`W_t(P)\ge(D-3a)N`$. Every individual summand is at most $`D_k N`$. Subtract the upper bounds for the other summands to get

```math
 W_{k,t}(P)\ge(D_k-3a)N .
```

This proves part 1 since $`D_k\ge D_q`$. The normalization is important here. A small total error controls each palette separately because all errors have the same sign.

**Cuts.** Take $`S\subset P`$ of size $`1\le s\le N/2`$ and put $`Z=P\setminus S`$. The [selection lemma](SparseSelection.lean) gives

```math
 W_t(P)-W_t(S)-W_t(Z)\ \ge
 \begin{cases}
 s/4 & s\lt r^2,\\[2pt]
 ar^2+\lambda s & s\ge r^2 .
 \end{cases}                                                   \tag{4}
```

To see this, every $`X\subseteq P`$ with $`\lvert X\rvert\ge r^2`$ satisfies

```math
 W_t(X)+ar^2\le
 (\alpha-\lambda(\ell(N)-\ell(\lvert X\rvert)))\lvert X\rvert.
```

When both sides qualify, add the two bounds and use $`\ell(s)\le\ell(N)-1`$. When only $`Z`$ qualifies, use $`W_t(S)\le s/8`$ and $`\alpha\ge3/8`$. When neither qualifies, subtract $`N/8`$ from $`W_t(P)\ge5N/16`$ and use $`N\ge2s`$.

Combining (1) and (4) gives the two boundary estimates in part 3 because $`\log_2\lvert U\rvert\le l\log_2 m`$. Indeed $`\lambda\ge a/((1+A\log_2m)M)`$, so one can take $`c=a/(q(1+A\log_2 m))`$. In particular $`P`$ induces a connected graph. Taking $`s=1`$ gives $`\delta(G)\ge t/(4q)`$.

## Minimum cuts and the drawing

Write $`d=\delta(G)`$. Suppose $`2\le s\le N/2`$ and $`\lvert\partial S\rvert\le d`$. By $`qd\le qBt\lt ar^2`$, (1) and (4) force $`s\lt r^2`$ and $`s\le4qd`$. For any $`j\le s`$ choose $`j`$ vertices of $`S`$. Their neighbourhoods lie in $`S\cup\partial S`$ and meet pairwise in at most one point, hence

```math
 jd-\binom j2\le s+\lvert\partial S\rvert\le s+d .
```

If $`s\ge4q+2`$ take $`j=4q+2`$. The left side exceeds $`(4q+1)d`$ since $`d\ge2r\gt(4q+2)^2`$. If $`s\lt4q+2`$ take $`j=2`$ and obtain $`d\le s+1`$, also impossible. This is the [neighbourhood count](SparseNeighbourhood.lean) used in [the cut proof](SparseWitness.lean).

For any vertex cut of size at most $`d`$, take a smallest remaining component. Its boundary is contained in the cut, so the component is a singleton. The cut must therefore consist of all the neighbours of a minimum-degree vertex. Such a cut exists because the graph has at least three vertices and is triangle-free, so a minimum-degree vertex has a non-neighbour. The same reasoning for an edge cut of size at most $`d`$ works because each outside neighbour accounts for at least one cut edge. This proves part 2.

Finally, connectivity places $`P`$ in a single grid cell. Translate one of its vertices to the origin. The size bound follows from $`N\le m^l`$. The edge vectors are rotations of base vectors by one of $`l`$ powers of a fixed rational rotation. The [height and separation lemma](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Finite-tests-for-Euclidean-distance-colorings-December-9-2026/build/sections/geometry.tex#L105-L125) gives part 4 because $`l=AM`$ and the base set is fixed. Enlarge $`C`$ and decrease $`c`$ as needed.

The mixed deletion and tree applications follow as in [the theorem statement](README.md#consequences-in-three-and-four-dimensions).
