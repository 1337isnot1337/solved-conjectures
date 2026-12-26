# Erdős Matching Conjecture: a sharp matroid-basis subproblem

**Partial result on the Erdős Matching Conjecture.** The matroid union theorem reduces the ordinary matroid-basis problem and its equal-rank rainbow minimum to a list of threshold families. The [endpoint comparison](ENDPOINTS.md) gives the exact bound for all ranks and matching sizes in this class. The [cover theorem](COVERS.md) extends the bound to unions under an additive condition. Rasmus Hjulskov’s [Lean theorem](https://github.com/rasmushjulskov/erdos-matching-conjecture/blob/ea93ec7369cd69b7a527b2a4f7c30b320c037902/proof/Statements.lean#L11-L18) gives the extremal value for ordinary uniform families in the full parameter range.

## Exact rainbow optimization on basis families

Let $`p\ge2`$, let $`M_1,\dots,M_p`$ be matroids of ranks $`r_1,\dots,r_p`$ on an $`n`$-element set $`V`$, with $`n\ge\sum_i r_i-1`$. Let $`\mathcal B_i`$ be their basis families. If there are no pairwise disjoint representatives $`B_i\in\mathcal B_i`$, then there is a set $`U\subseteq V`$ and integers $`t_i\in[0,r_i]`$ such that

```math
|U|=\sum_i t_i-1,\qquad
\mathcal B_i\subseteq\{B\in\binom V{r_i}:|B\cap U|\ge t_i\}\quad\text{for all }i.
```

Conversely the displayed containing families themselves are basis families, and cannot have a rainbow matching, for every feasible tuple $`t_i`$ with $`m=\sum_i t_i-1\ge0`$ and $`t_i\le m`$ for all $`i`$.

Indeed [Edmonds' matroid union theorem](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf) gives a subset $`X\subseteq V`$ with

```math
|V\setminus X|+\sum_i\mathop{\mathrm{rank}}_{M_i}(X)<\sum_i r_i.
```

Otherwise the union matroid has rank $`\sum_i r_i`$, achieved by independent subfamilies of the maximum possible total size. They are disjoint bases (overlap would make the union smaller than the sum). Set $`t_i=r_i-\mathop{\mathrm{rank}}_{M_i}(X)`$. Every basis must use at least $`t_i`$ elements outside $`X`$. Its existence also shows $`t_i\le |V\setminus X|`$. Enlarge $`V\setminus X`$ to $`U`$ of size $`m`$; the inequality permits this and $`m\le n`$. For the converse, take the direct sum of a uniform matroid on $`V\setminus U`$ of rank $`r_i-t_i`$ and the free matroid on $`U`$, then truncate at rank $`r_i`$. The ranks are feasible because $`n-m\ge\sum_i(r_i-t_i)`$ and $`m\ge t_i`$. The bases are precisely the stated sets. They cannot have disjoint representatives because those would use $`\sum_i t_i=m+1`$ distinct elements of $`U`$.

Therefore the feasible containing-families above give the exact optimum of **any coordinatewise nondecreasing objective** of the basis counts, not just the minimum in the uniform rainbow problem: maximize over the finitely many feasible tuples, with coordinate

```math
B_i(t_1,\ldots,t_p)=\sum_{j=t_i}^{r_i}\binom mj\binom{n-m}{r_i-j}.
```

The word exact here concerns the optimum, not a claim that every smaller vector of counts is realized by matroids.

## Uniform ordinary and rainbow consequences

For a common rank $`r\ge1`$ and $`n\ge pr-1`$, define

```math
F_t(n)=\sum_{j=t}^r\binom{pt-1}{j}\binom{n-pt+1}{r-j},\qquad 1\le t\le r.
```

The maximum number of bases of an $`r`$-rank matroid with no matching of size $`p`$ is exactly $`\max_t F_t(n)`$. So is the largest possible **minimum** number of bases among $`p`$ rank-$`r`$ matroids without a rainbow matching. For the upper bound in the rainbow case, take the largest $`t_i=t\ge1`$ in the certificate and use $`m=\sum t_i-1\le pt-1`$; enlarging the common core to size $`pt-1`$ only enlarges that factor's containing family. For equality take all factors equal to a maximizing threshold matroid. The ordinary case is the equal-factor special case, and the threshold families have the desired matching obstruction by the same count. In the ordinary case equality forces the basis set to be one of the maximizing threshold families, since the containment certificate then has no room for a strict subset.

The Erdős endpoints are $`F_1(n)=\binom nr-\binom{n-p+1}r`$ and $`F_r(n)=\binom{pr-1}r`$. The [endpoint theorem](ENDPOINTS.md) shows that the larger of these two counts is the optimum.

## Two sizes suffice for the endpoint comparison

Fix $`p,r\ge2`$ and $`1<t<r`$. Set $`m=pt-1`$, $`N=n-m`$, and $`d=r-t+1`$. For $`n\ge pr-1`$, $`N\ge p(r-t)\ge d`$. In the binomial basis $`\binom Nj`$, express the difference using the same core of size $`m`$ for both candidates:

```math
F_1(n)-F_t(n)=
\sum_{j=0}^r
\left(\binom mj-\binom{m-p+1}{j}-{\boldsymbol 1}_{j\ge t}\binom mj\right)\binom N{r-j}.
```

This counts the ordinary star by designating a $`(p-1)`$-subset of the same core. Coefficients with $`j<t`$ are nonnegative and multiply degrees $`r-j\ge d`$; coefficients with $`j\ge t`$ are nonpositive and multiply degrees $`r-j<d`$.

Consequently $`(F_1(n)-F_t(n))/\binom Nd`$ is nondecreasing in integer $`n`$. For $`a\ge d`$, $`\binom Na/\binom Nd`$ is nondecreasing in $`N`$: it is zero up to $`N=a-1`$ if $`a>d`$, then the elementary product has increasing nonnegative factors. For $`a<d`$ its ratio is the reciprocal of a product of positive increasing factors and is nonincreasing. Multiplying by the corresponding coefficient signs gives the claim term by term. Thus the star cannot lose to an intermediate family after it first meets or beats it.

Let $`n_0`$ be the first integer at least $`pr-1`$ where $`F_1(n_0)\ge F_r(n_0)`$; it exists since the star grows unboundedly with $`n`$ for $`r\ge2`$. To show a given $`F_t(n)`$ never exceeds both endpoints anywhere on $`n\ge pr-1`$, it suffices (and is necessary) to check

```math
F_t(n_0-1)\le F_r(n_0-1),\qquad F_t(n_0)\le F_1(n_0),
```

omitting the first check if $`n_0=pr-1`$. For smaller $`n`$, $`F_t`$ is nondecreasing in $`n`$ by inclusion and the clique size is constant. For larger $`n`$, use the normalized single-crossing inequality. The [endpoint proof](ENDPOINTS.md) uses the single-crossing inequality above without having to locate the precise crossover.

## Exact star range for the matroid case

For every $`p,r\ge2`$ and $`n\ge pr+p-2`$, the threshold counts satisfy $`F_1(n)\ge F_2(n)\ge\cdots\ge F_r(n)`$. Thus the Erdős star bound is exact in this range for the ordinary and rainbow matroid-basis models. No large-rank or large-matching asymptotic is used.

Compare thresholds $`t`$ and $`t+1`$ for $`1\le t<r`$ on nested cores, using old core size $`m=pt-1`$, a new block of $`p`$ vertices, and the remaining $`N=n-p(t+1)+1`$ vertices. Put $`s=r-t\ge1`$. The old family loses exactly the $`r`$-sets with $`t`$ old-core vertices and none from the new block; their number is $`\binom mt\binom Ns>0`$. An entering set has $`t-b`$ from the old core for some $`b\ge1`$ and $`j\ge b+1`$ from the new block. Its remaining size is $`s-(j-b)`$. Write $`v=j-b\ge1`$. The ratio of this type’s count to the loss is

```math
\binom pj\, \frac{\binom m{t-b}}{\binom mt}\, \frac{\binom N{s-v}}{\binom Ns} \le\binom pj\,(p-1)^{-j}.
```

For the first ratio, each of its $`b`$ descending-over-ascending factors is at most $`t/(m-t+1)=1/(p-1)`$. For the second, each of its $`v`$ factors is at most $`s/(N-s+1)\le1/(p-1)`$ since $`n\ge pr+p-2`$. Invalid counts contribute zero. For each $`j`$ there are at most $`j-1`$ choices of $`b`$. Therefore the total gain divided by the loss is at most

```math
\sum_{j=2}^{p}(j-1)\binom pj x^j =1+(1+x)^{p-1}\big((p-1)x-1\big)=1,\qquad x=\frac1{p-1}.
```

This proves the monotone list. [Shorter ground sets](ENDPOINTS.md) require a different argument. For ground sets with $`n=pr+p-2`$, complementation of the core also gives $`F_t(n)+F_{r-t+1}(n)=\binom nr`$; the monotonicity proof does not rely on that symmetry.

## Attribution and limits

The threshold families are standard Frankl families. See [Frankl–Tokushige’s account](https://www.renyi.hu/~pfrankl/F_T_Invitation.pdf) and [A Generalization of Erdős’ Matching Conjecture](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i2p21). The packing input is Edmonds' classical theorem. Recent primary work includes [Chi–Sun–Wang, large matchings for fixed rank](https://arxiv.org/abs/2610.16203), [matching number two for sufficiently large uniformity](https://arxiv.org/abs/2612.18564) and [specified small matching-number-two uniformities](https://arxiv.org/abs/2612.17085). The [nonuniform Erdős–Kleitman result](https://arxiv.org/abs/2612.09792) is a separate problem. The initial search did not find the matroid optimization and two-size comparison theorem elsewhere. For the later ordinary solution see [the external comparison](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-matching-matroid-bases/README.md). [Ling](https://arxiv.org/abs/2612.27190) also treats general rainbow families for sufficiently large rank plus number of families.

Audit: no coloring or intersection-of-two-matroids packing result is substituted for matroid union. Strict deficiency is integral, giving the minus one in the core. The binomial denominator is positive on the entire claimed range, including $`n=pr-1`$ for intermediate $`t`$. Ranks $`r=1`$ have no intermediate candidates or crossover issue.
