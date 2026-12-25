# Covering the remaining colorings in the random construction for Property B

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

Let $`m(n,N)`$ be the minimum number of edges of an $n$-uniform hypergraph on $N$ vertices without a proper two-coloring. Put $`m(n)=\min_N m(n,N)`$. All logarithms are natural.

**Theorem.** Suppose $`N=2v`$ and $`N/n^2\to t`$ for a fixed $`0\lt t\lt\infty`$. Write

```math
 M=\binom Nn,\qquad B=\tfrac12\binom Nv,\qquad
 p=\frac{2\binom vn}{M}.
```

Then

```math
 p\,m(n,N)\le \log(Bp)-\log(n\log n)+O_t(1).                      \tag{1}
```

In particular,

```math
 \frac{m(n)}{2^n}\le
 \frac{e\log 2}{4}(n^2-n)-e\log n-\frac e2\log\log n+O(1).         \tag{2}
```

This leaves the leading term of the Erdős upper bound unchanged. [Duraj, Kozik and Shabanov](https://arxiv.org/abs/2102.12968) give the relative threshold for uniformly random edges in this range. The construction here starts with uniform edges and then chooses further edges according to which colorings remain. The question of [Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) about order $`n2^n`$ remains open.

## First sample

Identify a coloring with its complement. An edge **hits** a class if the edge is monochromatic. We need to hit every class. For a class with color sizes $`v+j,v-j`$, $`0\le j\le v`$, a uniform edge hits it with probability

```math
 p_j=\frac{\binom{v+j}n+\binom{v-j}n}{M}.
```

In particular $`p_0=p=\Theta_t(2^{-n})`$, by the product formula for sampling without replacement. In estimates below, constants can depend on $t$. We use $c,C$ for positive constants whose values may change.

For $`J=\lceil C_0\sqrt{\log n}\rceil`$ with $C_0$ fixed, we have

```math
 p_j/p\ge 1+c j^2/n^2 \quad(0\le j\le v),\qquad
 p_j/p\le 1+C j^2/n^2 \quad(0\le j\le J).                         \tag{3}
```

Indeed, for $`f(u)=\binom un`$ with zero values for $`0\le u\lt n`$, the centered second difference is $`\binom{u-1}{n-2}`$. The difference $`f(v+j)+f(v-j)-2f(v)`$ is the sum of these second differences at $`v+d`$ with weights $`j-|d|`$ for $`|d|\lt j`$. Keeping $`d\ge0`$ gives at least $`j(j+1)\binom{v-1}{n-2}/2`$. For the upper bound use $`j^2\binom{v+J}{n-2}`$. Both binomial factors are of order $`f(v)/n^2`$ since $`Jn/v=o(1)`$.

Put $`\Lambda=n\log n`$. Choose independently, with replacement,

```math
 m_0=\left\lceil p^{-1}\log(Bp/\Lambda)\right\rceil
```

uniform edges. A class $`\alpha`$ of offset $`j=j(\alpha)`$ survives with probability $`w(\alpha)=(1-p_j)^{m_0}`$. We have $`m_0p\sim N\log 2`$ and $`m_0p^2=o(1)`$. The balanced layer has expected survivor count $`B(1-p)^{m_0}\sim\Lambda/p`$. Every layer has at most $`2B`$ classes, so by (3) its expected survivor count is at most $`2(\Lambda/p)e^{-cj^2}`$. Choose $C_0$ large enough that the total beyond $J$ is $`O(1/p)`$. Add one edge per such surviving class, ignoring any other classes these edges hit.

Let $`\mathcal A`$ consist of the classes with $`j\le J`$. For every $n$-set $S$, permutation symmetry gives

```math
 W=\sum_{\alpha\in\mathcal A}w(\alpha)=\Theta(\Lambda/p),\qquad
 \mu=\sum_{\alpha\in\mathcal A:\ S\text{ hits }\alpha}w(\alpha)
     =\sum_{\alpha\in\mathcal A}p_{j(\alpha)}w(\alpha)=\Theta(\Lambda).
                                                                    \tag{4}
```

For comparison, taking $`\Lambda=1`$ in the first sample and adding one edge for each survivor gives $`p\,m(n,N)\le\log(Bp)+O(1)`$. To afford the earlier stopping point in (1), we will cover groups of surviving classes with one edge per group.

## Distances and joint survival

Write $`h(\alpha,\gamma)`$ for the minimum Hamming distance between representatives, so $`h\le N/2`$. This is a metric because complementation is an isometry. Fix a sufficiently small constant $`\delta>0`$. All classes considered from here on belong to $`\mathcal A`$.

If $`h\ge\delta N`$, any joint color cell has size at most $`(N-h)/2+J`$. Thus a uniform edge hits both classes with probability at most $`Cp e^{-cn}`$ by taking the ratio of binomial coefficients with that for a balanced side.

For $`1\le h\lt\delta N`$, orient representatives to differ at $h$ places. A side of $`\gamma`$ contains at least $`h/2`$ changed vertices. The probability of sampling inside that side is at least $`cp`$. Given this event the chance to sample both a changed and an unchanged vertex is at least

```math
 1-\exp(-nh/(2N))-(3h/N)^n\ge c\min(nh/N,1).
```

Such an edge hits $`\gamma`$ and misses $`\alpha`$. Hence the probability of joint survival in the first sample is at most

```math
 w(\alpha)\exp(-c_1\min(nh,N)).                                    \tag{5}
```

This also holds at $`h=0`$. Here $`c_1>0`$ can be chosen independently of small $`\delta`$. Take $`\delta`$ so small that

```math
 \sum_{0\le h\lt\delta N}\binom Nh e^{-c_1\min(nh,N)}
      =1+O(e^{-cn}).                                                \tag{6}
```

For $`1\le h\le N/n`$, use $`N^h e^{-c_1nh}`$. Beyond that range use $`\binom Nh\le(eN/h)^h`$ and $`\delta\log(e/\delta)\lt c_1/2`$. We also require $`3\delta\log(e/(3\delta))\lt(\log 2)/2`$.

Suppose $`O(\Lambda)`$ classes are split into blocks of size one or two with all distances between blocks at least $`\delta N`$. The probability that the first sample misses all classes equals the product of the block survival probabilities up to a factor $`1+O(e^{-cn})`$. Indeed, for one draw, both the joint miss probability and the product of block miss probabilities differ from one minus the sum of block hit probabilities by at most

```math
 O\big(\Lambda^2(p e^{-cn}+p^2)\big).
```

This follows from the two-term inclusion-exclusion bounds and the estimate for distant classes. The probabilities are close to one, so raising their ratio to $`m_0`$ gives the claim.

## Counting groups through a surviving class

We will thin the survivors in $`I=\lceil\log\Lambda\rceil`$ rounds. Put

```math
 w_i=e^{-i}w,\qquad \mu_i=e^{-i}\mu,\qquad
 \ell_i=\left\lfloor\frac{a\Lambda}{1+i}\right\rfloor,\quad
 0\le i\lt I,
```

where $`0\lt a\le1`$ is a small fixed constant chosen below. At the start of round $i$ suppose that, conditional on the first sample, each class still present after that sample has retention probability exactly $`e^{-i}`$. For any $`s\le2\ell_0`$ distinct such classes suppose their joint retention probability is

```math
 e^{-is}\big(1+O(e^{-c_2 n})\big)                                  \tag{7}
```

uniformly in the first sample and in $i$, for a fixed $`c_2>0`$. At $`i=0`$ these conditions hold. The next section constructs a thinning with these properties.

A witness consists of an $n$-set $S$ and an unordered group of $`\ell_i`$ currently surviving classes that $S$ hits. Require distances within the group to be at least $`3\delta N`$. Write $`D_\beta`$ for the number of witnesses containing $`\beta`$, and $`D_{\beta\gamma}`$ for the number containing both classes. Set

```math
 l=\ell_i-1,\qquad d_\beta=M p_{j(\beta)}\frac{\mu_i^l}{l!}.
```

Conditional on $`\beta`$ still being present, we claim

```math
 \begin{aligned}
  \mathbb E(D_\beta-d_\beta)^2 &\le e^{-cn}d_\beta^2,
  \\ \sum_{\gamma\ne\beta}\mathbb E D_{\beta\gamma}^2
       &\le e^{-bn}d_\beta^2.
 \end{aligned}                                                     \tag{8}
```

The constant $`b>0`$ can be chosen independently of $`c_2`$. All conditional probabilities here divide by exactly $`w_i(\beta)`$.

**First moment.** Fix $S$ hitting $`\beta`$. Order the remaining $l$ places. On tuples meeting the distance requirement, the conditional probability of survival equals the product of the $`w_i`$ of the remaining classes up to a factor $`1+O(e^{-cn})`$, by the block estimate and (7). The unrestricted product weights on classes hit by $S$ sum to $`\mu_i^l`$. After normalization, one draw puts mass $`e^{-\Omega(N)}`$ on any ball of radius $`3\delta N`$. Indeed, each atom has mass at most $`e^{-i}\Lambda/(Bp\mu_i)=O(1/(Bp))`$, and the ball contains at most $`2\sum_{h\le3\delta N}\binom Nh`$ classes. The choice of $`\delta`$ gives the bound. A union bound over all places, including the fixed class, excludes a negligible fraction of the product weights. Sum over the $`M p_{j(\beta)}`$ choices of $S$ and divide by $`l!`$ to obtain $`\mathbb E D_\beta=d_\beta(1+O(e^{-cn}))`$.

**Two witnesses.** Fix their sets $S,T$ hitting $`\beta`$ and write $`r=|S\cap T|`$. Order each group outside $`\beta`$. Join two places across the groups when their classes are at distance less than $`\delta N`$, including equality of classes. These pairs form a matching by the triangle inequality. Treat each pair as a block, counting a repeated class once, and take every remaining class and $`\beta`$ as single blocks.

By the block estimate and (7), after conditioning on $`\beta`$ we may bound the joint probability by a product with relative error $`O(e^{-cn})`$. Unpaired places cost $`w_i`$. For a matched pair $`\alpha,\gamma`$ at distance $h$, (5) gives the upper bound $`w_i(\alpha)e^{-c_1\min(nh,N)}`$. For distinct classes we have dropped a further factor $`e^{-i}`$.

Summing the matched bound over $`\alpha`$ hit by $S$ and $`\gamma`$ hit by $T$ costs at most

```math
 C\mu_i 2^{r-n}.                                                    \tag{9}
```

To see this, draw $`\alpha`$ with weights $`w_i/\mu_i`$ on the classes hit by $S$. Orient it so that $S$ is red. Conditional on the red side's size the coloring outside $S$ is uniform with the remaining counts. Fix a set of $h$ coordinates to flip. For the resulting coloring to be monochromatic on $T$, the original coloring on $`T\setminus S`$ must equal one of two prescribed patterns. By exposure without replacement their total probability is at most

```math
 2\left(\frac{v+J}{N-2n}\right)^{n-r}\le C2^{r-n}.
```

Now sum over the flip sets using (6). This proves (9).

Dropping all other restrictions when summing the product bounds, each unpaired place costs $`\mu_i`$. After division by $`\mu_i^{2l}`$, the sum over matching sizes is bounded, apart from the common relative error, by

```math
 \sum_{j=0}^l\binom lj^2 j!
     \left(\frac{C2^{r-n}}{\mu_i}\right)^j
 \le \left(1+\frac{Cl2^{r-n}}{\mu_i}\right)^l.                     \tag{10}
```

Average over independent uniform $S,T$ among the edges hitting $`\beta`$. For $`r\lt n/2`$ the terms with $`j\ge1`$ sum to $`O(e^{-cn})`$, since $`\mu_i`$ is bounded away from zero. For the rest, conditioning on $S$ and the side containing $T$ gives

```math
 \Pr(r\ge n/2)\le 2^n\left(\frac{n}{v-J}\right)^{\lceil n/2\rceil}
 \le \exp\big(-\tfrac12 n\log n+O(n)\big).
```

Since $`l/\mu_i\le C'e^i`$ for all $`a\le1`$, the logarithm of the right side of (10) is at most $`l(C''+i)`$. Choose $a$ so small that this is at most $`\Lambda/4`$ in every round.

Thus nonempty matchings contribute at most $`e^{-\Omega(n)}`$ on average. For those terms we need only that the relative factor in (7) be at most two, so the exponential rate here is independent of $`c_2`$. Restoring the factor $`(M p_{j(\beta)})^2\mu_i^{2l}/(l!)^2=d_\beta^2`$ gives $`\mathbb E D_\beta^2\le (1+O(e^{-cn}))d_\beta^2`$. Together with the first moment this proves the first line of (8). Each pair of witnesses counted in the second line has at least one repeated class outside $`\beta`$, hence a nonempty matching. It is counted at most $l$ times. This proves the second line.

## Choosing the additional edges

Use $b$ from (8) and let $`\tau=e^{-bn/3}`$. The following rule is defined for every collection of current survivors. Give each witness weight $`1/d`$ with $`d=\max_{\beta\in\mathcal A} d_\beta`$. The degree of a class or a pair is the sum of weights of witnesses containing it.

1. Reduce weights until every class has degree at most one. Then reduce them further until every pair of distinct classes has degree at most $`\tau`$. For each excess, remove just that much weight from incident witnesses. This terminates since degrees only decrease.
2. Bring every class up to degree exactly one by adding a singleton witness of weight equal to its deficiency. Use any edge hitting that class. This does not change pair degrees.
3. Independently for every witness of final weight $z$, choose its edge with probability $`1-e^{-z}`$. Remove the listed classes of every chosen witness. Ignore any other hits.

A class present at the start survives the round with probability exactly $`e^{-1}`$. For any $s$ distinct present classes the total weight of witnesses meeting them lies between $`s-\binom s2\tau`$ and $s$, by the pair cap. Conditional on the entire past the probability of retaining all of them lies between $`e^{-s}`$ and $`\exp(-s+\binom s2\tau)`$. Multiplication over the rounds proves (7), since $`I\ell_0^2\tau=O(e^{-bn/4})`$. This verifies the hypothesis for (8). The choice of the pair cap uses only the exponent from nonempty matchings.

We bound the cost of the singleton witnesses. Conditional on $`\beta`$ being present at the start of the round, (3) gives $`1-d_\beta/d=O(J^2/n^2)`$. By (8) and Cauchy–Schwarz, the expected positive part of $`D_\beta/d-1`$ is exponentially small, and the expected positive part of $`1-D_\beta/d`$ is $`O(J^2/n^2)+O(e^{-cn})`$. For pairs we use

```math
 \sum_{\gamma\ne\beta}\mathbb E\left[(D_{\beta\gamma}/d-\tau)_+\right]
 \le \tau^{-1}\sum_{\gamma\ne\beta}\mathbb E(D_{\beta\gamma}/d)^2
 \le \tau^{-1}e^{-bn}.
```

Here $`y_+=\max(y,0)`$. The total weight removed in step 1 is at most the sum of the initial class and pair excesses. Each unit removed increases the sum of deficiencies by at most $`\ell_i`$. Summing over classes with their survival probabilities $`w_i`$, the expected total weight of singleton witnesses is therefore $`O(W e^{-i}J^2/n^2)`$.

All other witnesses have $`\ell_i`$ members, so their total weight is at most the number of current classes divided by $`\ell_i`$. The probability of choosing each witness is at most its weight. After the last round add one edge for each remaining class. The expected number of extra edges for $`\mathcal A`$ is at most

```math
 W\sum_{i=0}^{I-1}e^{-i}
 \left(\frac{1}{\ell_i}+O\left(\frac{J^2}{n^2}\right)\right)
 +W e^{-I}=O(1/p),
```

by (4), $`1/\ell_i=O((1+i)/\Lambda)`$ and $`\Lambda J^2/n^2=o(1)`$. Every class is hit by construction. Some outcome costs at most the expectation, and repeated edges can be deleted. Including the first sample and the cost outside $`\mathcal A`$ proves (1).

## Unrestricted bound

Take $`N=2\lceil n^2/4\rceil`$. Expanding the logarithm of the sampling probability gives

```math
 \begin{aligned}
 -\log(2^{n-1}p)
 &=\sum_{j=0}^{n-1}\left(\log(1-j/N)-\log(1-2j/N)\right)
 \\ &=\frac{n(n-1)}{2N}+
   \frac{n(n-1)(2n-1)}{4N^2}+O(n^4/N^3)
 =1+\frac1n+O(n^{-2}).
 \end{aligned}
```

Stirling's formula gives $`\log(Bp)=(N-n)\log 2-\log n+O(1)`$. Substituting in (1) and using $`m(n)\le m(n,N)`$ gives (2).

## Scope and sources

The construction is probabilistic and proves existence. In the normalized count, the gain over adding one edge per survivor is $`\log(n\log n)`$ up to a bounded error for $`p\,m(n,N)`$. It gives no matching lower bound. The [source search for the original problem](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8076653943) and further searches on subleading upper bounds, covering designs and random hypergraph thresholds found no earlier proof of this estimate. The search was bounded. [Kozik’s refinement of Gebauer’s construction](https://arxiv.org/abs/2102.11674) address explicit families.

OpenAI Codex developed this argument for Cinna Davis. This is a written research result without Lean verification.

The [finite checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_alteration.py) enumerates 2,496 coloring classes to check the second differences and the weighted incidence identity in (4). It checks the matching coefficients in (10) through eight places and all 63 nonempty subsets in a six-class example of the trimming rule. The asymptotic moment estimates are proved above.
