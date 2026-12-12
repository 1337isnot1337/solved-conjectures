# The prime matching length and its limiting distribution

[Erdős and Pomerance, §6, page 159](https://math.dartmouth.edu/~carlp/PDF/matching.pdf#page=13) ask for the average matching length when the requested divisors are the primes through $`n`$. In particular they ask about boundedness after division by $`n`$. Here that ratio tends to two. We also find the first correction term.

Let $`M=\prod_{p\le n}p`$ and sample $`m`$ uniformly over a period of length $`M`$. Write $`F=f_{\mathcal P}(n,m)`$ for the least integer $`h`$ admitting distinct representatives in $`(m,m+h]`$, one multiple of each prime $`p\le n`$. Write $`b=(n\log n)^{2/3}`$.

## Theorem

For fixed $`t\ge0`$,

```math
\Pr\!\left(F\le 2n-\lfloor tb\rfloor\right)\longrightarrow
\exp(-t^3/24).
```

Moreover,

```math
g_{\mathcal P}(n)=\frac{1}{M}\sum_{m=1}^M f_{\mathcal P}(n,m)
=2n-\big(24^{1/3}\Gamma(4/3)+o(1)\big)b.
```

The random choices in the proof express the uniform average exactly. The positions available to a prime are a single residue class, which can be quite different from independent positions.

## 1. Forced positions

Take $`h=2n-s`$, where $`0\le s\le n/2`$ is integral. Work with offsets $`1,\ldots,h`$. The available offsets for prime $`p`$ are those congruent to $`-m`$ modulo $`p`$. These classes are independent and uniform by the Chinese remainder theorem. Every prime has an available offset. When it has only one we call that offset forced.

The probability that $`p`$ forces offset $`j`$ is

```math
a_{pj}=\frac{1}{p}\,\mathbf 1_{\{h-p\lt j\le p\}}.
```

Indeed, the previous and next elements of this residue class must both be outside the interval. Let $`\lambda_j=\sum_{p\le n} a_{pj}`$. The only possible forced positions are $`j=n-i`$ for $`0\le i\lt s`$, and

```math
\lambda_{n-i}=\sum_{n-\min(i,s-1-i)\le p\le n}\frac1p.
```

For $`s=\lfloor tb\rfloor`$ and fixed $`t>0`$ this is, uniformly in $`i`$,

```math
\lambda_{n-i}=\frac{\min(i,s-1-i)+o(s)}{n\log n}.
```

Here and below we use the classical prime number theorem in intervals of length $`x^{2/3}`$, a case of Ingham's result as stated in [Iwaniec and Jutila, equation (1) and the discussion on p. 167](https://doi.org/10.1007/BF02385465). To see the uniformity, tile backwards from $`n`$ by intervals of length $`x^{2/3}`$ at their current right endpoints $`x`$. All endpoints used for a length at most $`n/2`$ are comparable to $`n`$, so the relative errors for whole intervals tend uniformly to zero. One leftover interval costs $`O(n^{2/3}/\log n)=o(b/\log n)`$ by enclosing it in a whole one. In the formula above all primes have $`p\sim n`$. In particular,

```math
\sum_j\lambda_j^2=\frac{s^3/12+o(s^3)}{n^2(\log n)^2}
\longrightarrow t^3/12,\qquad
\max_j\lambda_j=o(1).
```

The factor $`1/12`$ is the integral of $`\min(u,1-u)^2`$ from zero to one.

## 2. Collisions of forced choices

Let $`Z`$ count unordered pairs of distinct primes forcing the same offset. A collision prevents a matching. We first show

```math
\Pr(Z=0)\longrightarrow \exp(-t^3/24).
```

For $`t=0`$ no choices are forced. For $`t>0`$, independence gives

```math
\mu=\mathbb E Z
=\tfrac12\sum_j\left(\lambda_j^2-\sum_p a_{pj}^2\right)
\longrightarrow t^3/24.
```

The diagonal sum is $`O(s/n)`$ since at each possible offset at most $`n`$ primes contribute and each contributing prime exceeds $`n/2`$.

For completeness consider the $`k`$th factorial moment for fixed $`k`$. Its terms are ordered lists of $`k`$ distinct unordered pairs. Regard these as edges on the prime labels. A connected component on $`v\ge2`$ labels requires that all its primes force the same offset. Summing its probabilities over assignments of distinct labels costs at most $`\sum_j\lambda_j^v`$, bounded when $`v=2`$ and tending to zero when $`v\ge3`$. Components on disjoint labels are independent and there are finitely many patterns. Hence only disjoint edges contribute to the limit.

Their sum is $`\mu^k+o(1)`$. Indeed, in the product expansion of $`\mu^k`$ the total weight of pairs incident to any fixed prime $`p`$ is at most $`\sum_j a_{pj}\lambda_j\le\max_j\lambda_j`$. After fixing one edge, the weight of another meeting it is at most twice that bound. Thus all terms with repeated labels have total weight $`o(1)`$. For disjoint edges the probabilities multiply. This proves convergence of all factorial moments to the Poisson values. Equivalently, applying the two Bonferroni bounds for no events and then letting the truncation grow gives the asserted probability.

## 3. All other obstructions are negligible in the limit

For each prime with at least two choices, independently select a uniformly random unordered pair from its available offsets and draw an edge between them, labeled by the prime. Retain the singletons as marks on vertices. The decision for each prime, including whether it gives an edge or a mark, is independent of the decisions for the other primes.

Let $`Q_{xy}`$ for $`x\ne y`$ be the sum over primes of the probabilities of drawing the edge $`\{x,y\}`$. Put $`Q_{xx}=0`$. We have absolute bounds, uniform for $`3n/2\le h\le2n`$,

```math
\max_{x,y}Q_{xy}\le C/n,\qquad
\rho=\max_x\sum_y Q_{xy}\ll 1/\log n.
```

A contributing prime divides $`|x-y|`$. Its class has probability $`1/p`$ and contains $`k\ge2`$ offsets with $`k\ge h/(2p)`$. Its edge probability is at most $`p^{-1}/\binom{k}{2}\ll p/n^2`$. The sum of distinct prime divisors of a positive integer is at most that integer, giving the first estimate. At a given vertex the probability of incidence from $`p`$ is at most $`(1/p)(2/k)\ll 1/n`$ when the class gives an edge, and zero otherwise. Summing over primes gives the second estimate.

For any proposed collection of edges and marks with **distinct prime labels**, the probability factors. After summing over labels we may relax distinctness in that sum of products to get an upper bound by multiplying the corresponding entries of $`Q`$ and $`\lambda`$. This argument also counts parallel edges.

The probability of a cycle, including a pair of parallel edges, is at most

```math
\sum_{k\ge2}\mathrm{tr}(Q^k)\le
\sum_{k\ge2} n^{-1}C h\,\rho^{k-1}=o(1).
```

For the inequality bound the closing edge by $`C/n`$ and sum along the path. The probability of a positive-length simple path between two marked vertices is at most

```math
\sum_{k\ge1}\lambda^{\mathsf T}Q^k\lambda
\le \|\lambda\|_2^2\sum_{k\ge1}\rho^k=o(1),
```

since $`Q`$ is symmetric with operator norm at most its maximum row sum. This uses $`s=\lfloor tb\rfloor`$ with fixed $`t`$.

When neither event happens and $`Z=0`$, each component is a tree with at most one mark. Root each tree at that mark if present, otherwise anywhere. Assign each edge its child vertex and each mark its root. This gives distinct representatives. Since a collision is always fatal and failure of the original matching implies failure for any selected pairs, this proves the limiting probability in the theorem.

## 4. Controlling both tails for the mean

At $`h=2n`$ there are no marks. A component with one cycle can also be assigned distinct representatives by orienting the cycle cyclically and the attached trees outwards, assigning each edge to its head. This includes a double edge. Thus failure requires some connected component on $`v\ge2`$ vertices with at least $`v+1`$ edges. It contains a spanning tree and two extra edges.

For each $`v`$ the probability of such a witness is bounded by

```math
\frac{v^{v-1}v^4}{v!}\, h \rho^{v-1}(C/n)^2.
```

To see this, on the labels $`1,\ldots,v`$ root a tree at 1 and specify a parent for each other vertex, giving at most $`v^{v-1}`$ trees. Specify the endpoints of both extra edges in at most $`v^4`$ ways. For distinct actual vertices sum the prime-label probabilities as above. Bound the two extra edge factors by $`C/n`$, relax injectivity of the vertex placements, and sum from the leaves of the tree inwards. The root has $`h`$ placements. Every realized witness was counted at least $`v!`$ times by the different numberings of its vertices. This proves the bound. Using $`v!\ge(v/e)^v`$ and $`\rho=o(1)`$, summation gives $`\Pr(F>2n)=O(1/n)`$.

There is an elementary deterministic bound $`F=O(n^{3/2})`$. Put $`k=\lceil2\sqrt n\rceil`$ and use an interval of length $`kn`$. Give each prime larger than $`k`$ its first $`k`$ offsets as choices. Two of these lists cannot share two offsets since a nonzero difference in the first list has the form $`ap`$ with $`1\le a\lt k`$, which the other prime cannot divide. For any $`u`$ such lists their union of size $`v`$ satisfies $`\binom{v}{2}\ge u\binom{k}{2}`$, forcing $`v\ge u`$ as $`u\le n`$. Hall's theorem applies. Assign the remaining primes greedily since each has at least $`n`$ choices. Consequently

```math
\mathbb E (F-2n)_+=O(\sqrt n)=o(b).
```

For the other tail let $`b\le s\le n/2`$. There are $`\gg s/\log n`$ primes in $`(n-s/8,n]`$ by the same tiling argument. Every such prime forces any given integer offset in

```math
J=[n-3s/4,n-s/4]\cap\mathbb Z
```

with probability $`1/p`$. The number of these primes forcing an offset in $`J`$ is a sum of independent indicators with mean at least $`c s^2/(n\log n)`$. By the Chernoff bound the probability of fewer than half this amount is at most $`\exp(-c' s^2/(n\log n))`$. Conditional on the labels hitting $`J`$, their offsets are independent and uniform there. For $`k`$ hits the probability of all being distinct is at most $`\exp(-k(k-1)/(2|J|))`$, by multiplying the successive avoidance probabilities. Thus, for absolute positive constants,

```math
\Pr(F\le 2n-s)\le
\exp\!\left(-c_1\frac{s^2}{n\log n}\right)
+\exp\!\left(-c_2\frac{s^3}{n^2(\log n)^2}\right)
\le 2\exp(-c_3(s/b)^3).
```

For $`s>n/2`$ use monotonicity at $`\lfloor n/2\rfloor`$. These terms contribute $`O(n\exp(-c_4 n/(\log n)^2))`$ to the tail sum. The displayed integrable bound and the distributional limit therefore yield

```math
\lim_{n\to\infty}\frac{\mathbb E(2n-F)_+}{b}
=\int_0^\infty e^{-t^3/24}\,dt=24^{1/3}\Gamma(4/3).
```

Combining the two tails proves the second assertion.
