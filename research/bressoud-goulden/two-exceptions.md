# Two exceptional vertices in a singleton tournament

**Partial theorem for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263).**
Suppose every present letter occurs once. If deleting at most two vertices from the tournament leaves a transitive tournament, the tournamented major-index polynomial is symmetric and unimodal. Both vertices can have arbitrary wins and losses, including their mutual edge.

More generally the deletion condition can hold separately in each strongly connected component. The number of components and their sizes are unrestricted. The question for arbitrary tournaments and multiplicities remains open here.

This computer-assisted written proof uses the [integer certificate](check_two_exceptions.cpp). The theorem has no Lean verification here.

## Scope and prior work

[Bressoud and Goulden, §3, pp. 215–216](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=14) sum the major indices of the two-letter projections. On singletons each projection contributes one exactly when its later letter beats its earlier letter. Reversing orders therefore gives the same polynomial $`F_T`$ by counting **forward arcs**. [Yassine Smara's counterexample](https://doi.org/10.5281/zenodo.24799614) concerns the inversion part of the joint conjecture.

- Cinna Davis's [one-vertex theorem](apex.md) proves the all-orders statement for one exception and supplies the central difference reduction used below. The [eventual theorem](eventual.md) treats general tournaments and profiles for sufficiently large total size without specifying the threshold.
- The [two-exception note](https://github.com/Caleshu/math-conjectures/blob/72d7d59d546bd1a7238e563f8fdd4f74b6ffd17c/ResearchNotes/BressoudGoulden/TwoSingletonExceptions.md) in Caleshu's repository, credited there to Astra 6.3 and MathResearchLab, treats two vertices each beating at most two ordinary vertices. It covers ordinary sizes through 24 and from 50 onward. We use its conditioning on the three gaps but need no bound on the number of incident edge reversals.
- The same repository's [angular argument](https://github.com/Caleshu/math-conjectures/blob/72d7d59d546bd1a7238e563f8fdd4f74b6ffd17c/ResearchNotes/SwarmCheckpoints/2026-12-13/BressoudGoulden/AngularSingletons.md) gives the nonnegative frequency interval, variance identity and paired deletion formula used here. That note gives eventual unimodality for all singleton tournaments from $`n\ge10^{900}`$. The [finite scores note](https://github.com/Caleshu/math-conjectures/blob/72d7d59d546bd1a7238e563f8fdd4f74b6ffd17c/ResearchNotes/SwarmCheckpoints/2026-12-13/BressoudGoulden/FiniteScores.md) covers all multiplicity profiles through total size twelve. Our certificate checks the required small singleton cases independently.

A bounded search on 26 December 2026 covered the two repository branches, [the issue discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1263), [PR 1835](https://github.com/1337isnot1337/solved-conjectures/pull/1835), Caleshu's notes and subsequent GitHub issue and PR searches including Omega, Principia, formal-conjectures and Open Math Agents. Web searches included tournamented major index, forward-arc distributions, unimodality and deletion to a transitive tournament. Together with the [earlier source review](apex-sources.md), these checks located no unrestricted proof or all-orders theorem for two arbitrary exceptions. The search establishes no priority claim.

For example, take at least six ordinary vertices ordered by strength, each beating all weaker ones. Let both exceptions beat the strongest three and lose to the weakest three. All other incidences are free. The tournament is strongly connected. For each exception, pairing the strongest three with the weakest three gives three directed triangles sharing only that exception. Avoiding the exception would require at least three deletions. Thus both exceptions are forced, and each has at least three ordinary wins and three ordinary losses.

The key finite step below is to group consecutive ordinary ranks by counts of their incidence types. A single ordinary deletion changes only one count in one group. Optimizing over the assignments of types to ranks gives rigorous bounds even when different terms use incompatible assignments.

## Reduction to central differences

Put $`n=|T|`$, $`D=\binom n2`$ and write $`F_j=[q^j]F_T`$, extending the sequence by zero. Reversal gives $`F_j=F_{D-j}`$. If $`d_v`$ is the outdegree of $`v`$, grouping by first vertex gives

```math
 F_T(q)=\sum_v q^{d_v}F_{T-v}(q).
```

We induct on $`n`$. The conclusion is immediate for $`n\le1`$. Deletion preserves the hypothesis, and the child symmetry center is $`(D-n+1)/2`$. At $`1\le j\le D/2`$ each shifted child has nonnegative difference between indices $`j-1,j`$ when $`2j-1\le D-n+1`$. Only the following values of $`d`$ need checking.

```math
 d=D-2j+1,\qquad 1\le d\lt n-1,\qquad d\equiv D+1\pmod 2 .
```

Let $`\phi_T(t)=e^{-itD/2}F_T(e^{it})/n!`$. This real centered characteristic function satisfies

```math
 \frac{F_j-F_{j-1}}{n!}
   =\frac1\pi\int_0^\pi K_d(t)\phi_T(t)\,dt,
 \qquad K_d(t)=\cos((d-1)t/2)-\cos((d+1)t/2)
             =2\sin(t/2)\sin(dt/2).
 \tag{1}
```

Indeed, subtract the two coefficient inversion formulas and take real parts. Averaging first- and last-vertex deletion also gives

```math
 \phi_T(t)=\frac1n\sum_v\cos((2d_v-n+1)t/2)\,\phi_{T-v}(t).
 \tag{2}
```

## Two bounds for the characteristic function

First, as in the angular argument cited above,

```math
 \phi_T(t)\ge0\quad(0\le t\le2\pi/n).
 \tag{3}
```

For completeness, the sum over permutations $`\tau`$ of

```math
 \prod_{i\to j}
 \frac{x_{\tau(i)}-q x_{\tau(j)}}{x_{\tau(i)}-x_{\tau(j)}}
```

equals $`F_T(q)`$ for distinct $`x_i`$. Multiplying the sum by a fixed Vandermonde gives an alternating polynomial of the same degree as the Vandermonde. The quotient is constant in the variables. Setting $`x_i=R^i`$ and letting $`R\to\infty`$ gives a factor $`q`$ for each forward arc and one for each backward arc. Now use $`x_h=e^{2\pi \mathrm{i} h/n}`$. At $`q=e^{it}`$, each factor multiplied by $`e^{-it/2}`$ becomes $`\sin(u-t/2)/\sin u`$ with $`u=\pi(\tau(i)-\tau(j))/n`$. It is nonnegative on the stated interval.

Second, let $`P_j`$ denote the characteristic function for a transitive tournament of size $`j`$. Equation (2) gives $`P_0=1`$ and

```math
 P_j=P_{j-1}\frac1j\sum_{i=0}^{j-1}\cos((2i-j+1)t/2)
    =P_{j-1}\frac{\sin(jt/2)}{j\sin(t/2)} .
```

For $`e\in\{1,2\}`$ distinguished vertices leaving a transitive remainder, we have

```math
 |\phi_T(t)|\le
 \binom ne^{-1}\!
 \sum_{a_0+\dots+a_e=n-e}\ \prod_{h=0}^e |P_{a_h}(t)| ,
 \qquad a_h\ge0.
 \tag{4}
```

Indeed, in a uniform random order, the distinguished positions are a uniform subset. Equivalently, the $`e+1`$ gap sizes are a uniform weak composition. Condition also on the order of the distinguished vertices and the sets of ordinary vertices in each gap. Only the internal orders remain random. These are independent transitive scores up to a fixed shift. Taking absolute values and averaging proves (4).

## The analytic range

Assume $`n\ge200`$. We can always choose exactly two exceptions by adding ordinary vertices to a smaller deletion set. Write $`s=n-2`$. For $`0\le t\le2\pi/j`$ and $`j\ge1`$,

```math
 |P_j(t)|\le \exp\left(-\frac{(j^3-j)t^2}{72}\right).
```

In fact $`(\log(\sin x/x))'\le-x/3`$ for $`0\lt x\lt\pi`$. The difference $`(1-x^2/3)\sin x-x\cos x`$ vanishes at zero and has derivative $`x(\sin x-x\cos x)/3\ge0`$. Integrating from $`t/2`$ to $`ht/2`$ and summing for $`1\le h\le j`$ gives exponent $`-j(j-1)(2j+5)t^2/144`$, sufficient by continuity at the endpoints.

Consider a summand of (4) with $`e=2`$, and let $`m`$ be the largest gap size. If $`t\le2\pi/m`$, the sum of the cubes of the sizes is at least $`s^3/9`$, so the product is bounded by $`\exp(-n^3t^2/700)`$ since $`(s^3/9-s)/72\ge n^3/700`$.

Otherwise $`2\pi/m\lt t\le\pi`$ and $`m\ge s/3\ge66`$. By concavity on $`[0,\pi/6]`$, $`\sin(t/2)\ge\sin(\pi/m)\ge3/m`$. Using the cosine-average bound one on each factor as well gives

```math
 |P_m(t)|\le\prod_{h=1}^m\min(1,m/(3h))
 \le\exp\left(-m\int_0^1\max(0,\log(3x))\,dx\right)
 \le e^{-2m/5}.
```

The right-endpoint sum overestimates the integral, which is $`\log 3-2/3\gt2/5`$. Thus (4) yields

```math
 |\phi_T(t)|\le e^{-n^3t^2/700}+e^{-2(n-2)/15}
 \qquad(0\le t\le\pi).
 \tag{5}
```

The score variance is

```math
 \sigma^2=\frac{D+\sum_v (2d_v-n+1)^2}{12}
 \le\frac{n(n-1)(2n+5)}{72}\le\frac{n^3}{32}.
```

Indeed the arc indicators have variance $`1/4`$, covariance zero on disjoint arcs and covariance $`\pm1/12`$ on arcs sharing a vertex, positive for matching directions there. Summing gives the identity. The sum $`\sum_v\binom{d_v}2`$ counts transitive triples and is maximized by a transitive tournament. As $`\sum d_v=D`$, this maximizes the displayed variance too.

Divide the integrand in (1) by two. On $`[0,2\pi/n]`$ it is nonnegative by (3). Through $`t=5n^{-3/2}`$ we have $`\phi_T(t)\ge1-\sigma^2t^2/2\ge1/2`$, and $`\sin(t/2)\sin(dt/2)\ge dt^2/\pi^2`$. The contribution to the integral is therefore at least $`125d/(6\pi^2 n^{9/2})\gt2d/n^{9/2}`$.

For the remaining interval $`[2\pi/n,\pi]`$ use $`|\sin(t/2)\sin(dt/2)|\le dt^2/4`$ and (5). For $`a=n^3/700`$, $`u=6/n`$, integration by parts and $`1\le t/u`$ in the tail give

```math
 \int_u^\infty t^2e^{-at^2}\,dt
 \le\left(\frac{u}{2a}+\frac{1}{4ua^2}\right)e^{-au^2}
 \le \frac{2250}{n^4}e^{-n/20}.
```

The absolute contribution divided by $`d/n^{9/2}`$ is at most

```math
 \frac{2250}{4}\sqrt n\,e^{-n/20}
 +3 n^{9/2} e^{-2(n-2)/15}\lt1 .
```

Both terms decrease from $`n=200`$. At that endpoint the sum is less than 0.85 using $`\sqrt{200}\lt15`$, $`2(200-2)/15\gt26`$ and $`\exp(1)\gt27/10`$. This proves the required strict sign for every central difference in the analytic range.

## Finite certificate

Use a C++17 compiler supporting signed 128-bit integers and overflow traps.

```sh
build=$(mktemp -d)
g++ -std=c++17 -O3 -ftrapv research/bressoud-goulden/check_two_exceptions.cpp -o "$build/check"
"$build/check"
```

The certificate checks all orders from 2 to 199. In a separate author check, direct enumeration of permutations gave the same coefficients as the recurrence for all 1365 words of orders 2 through 7.

### Exact coefficients through order 13

Choose two exceptions $`x\to y`$, and number the ordinary ranks from zero so that larger beats smaller. At each rank, the low and high bits of a symbol in $`\{0,1,2,3\}`$ record whether it beats $`x`$ and $`y`$ respectively. Thus rank $`h`$ has outdegree $`h`$ plus the sum of its bits. If $`u,v`$ count the two kinds of set bits, the exceptional outdegrees are $`s-u+1,s-v`$. Deleting an ordinary vertex erases its symbol. Deleting an exception leaves a binary word. These rules evaluate the first-vertex polynomial recurrence, starting from transitive polynomials. The checker tests all first-half differences for all $`\sum_{s=0}^{11}4^s=5\,592\,405`$ words.

### Exact quadrature

For $`4L\gt D+n-1`$ let $`t_k=(2k+1)\pi/(2L)`$ for $`0\le k\lt L`$. In (1) the normalized integral equals the average over these points. Indeed the product is a cosine polynomial with integer frequencies by the parity of $`d`$. Its largest frequency is at most $`(D+d+1)/2\lt2L`$. Every nonconstant mode averages to zero by the finite geometric sum.

The checker encloses $`\phi_T(t_k)`$ by intervals, intersecting with (3), (4) and $`[-1,1]`$. For each required $`d`$ it sums the lower endpoints of the products with the kernel in (1). A positive sum suffices even if different angles achieve their lower endpoints on different tournaments.

### Orders 14 through 20

Partition the ordinary ranks into consecutive blocks, with sizes in the table. A signature records the four symbol counts in each block. In a one-exception child use only the low bit for the remaining exception. The checker visits all signatures through the indicated sizes, in order of increasing block sizes within each coordinate. It finishes the one-exception pass before the two-exception pass.

For each distinguished deletion, the child's signature and the cosine in (2) are fixed by these counts. For an ordinary rank $`h`$ the cosine depends on the symbol $`b`$ assigned there. The child signature is obtained by decrementing that symbol's count in its block. The remaining ranks preserve their order and the remaining blocks are still consecutive.

For each block and each possible pair $`(h,b)`$, multiply the cosine by the child interval to obtain lower and upper costs. The block contribution to the sum in (2) is enclosed by minimizing total lower cost and maximizing total upper cost over assignments with the prescribed counts. Blocks of size at most seven use direct enumeration. For a larger block, let $`c(h,b)`$ be the lower cost and $`m_b`$ the count of symbol $`b`$. For any baseline symbol $`a`$ with $`m_a\gt0`$, every assignment has cost at least

```math
 \sum_h c(h,a)
 +\sum_{b\ne a,\ m_b\gt0}
   \min_{|S|=m_b}\sum_{h\in S}(c(h,b)-c(h,a)).
```

Here $`S`$ ranges over positions within the block. Allowing the minimizing sets to overlap relaxes the assignment constraint, and each minimum is the sum of the $`m_b`$ smallest differences. Take the best lower bound over baseline symbols and do the same with negated upper costs. Add all block and distinguished contributions, divide by the order and intersect with the stated bounds. This proves the interval enclosure inductively, starting from the empty transitive tournament.

The table gives counts at the target order and the smallest integer lower sum over all signatures and central differences. Its scale is $`Q^2`$ with $`Q=2^{27}`$.

| Order | Block sizes | $`L`$ | Signatures | Minimum |
|---:|:---|---:|---:|---:|
| 14 | 4, 4, 4 | 43 | 42875 | 64171537257541 |
| 15 | 4, 5, 4 | 43 | 68600 | 109229508944401 |
| 16 | 7, 7 | 43 | 14400 | 6601175793711 |
| 17 | 10, 5 | 44 | 16016 | 12333601894711 |
| 18 | 13, 3 | 44 | 11200 | 28368738863610 |
| 19 | 17 | 63 | 1140 | 5778704127417 |
| 20 | 18 | 63 | 1330 | 12276732288717 |

### Orders 21 through 199

Here the checker retains one interval per order and number $`e`$ of exceptions, starting at order one with value one. With zero exceptions use $`P_n`$. For $`e\in\{1,2\}`$ and $`e\le n`$, a distinguished vertex can have any outdegree from zero to $`n-1`$, leaving $`e-1`$ exceptions. Ordinary rank $`h`$ has outdegree between $`h`$ and $`h+e`$ inclusive, leaving $`e`$ exceptions. In (2), enclose each cosine by the minimum and maximum over those possibilities, then multiply by the appropriate child interval. This relaxation suffices with $`L=5000`$ and $`Q=2^{46}`$. All 9666 lower sums are positive. Dividing the smallest integer lower sum by $`Q`$ and rounding down gives 673273095.

### Arithmetic

All interval endpoints are integers scaled by $`Q`$. Multiplication takes the four endpoint products at scale $`Q^2`$ and division rounds outward. The absolute-value sums in (4) use one convolution for a single exception and a second for two, each rounded upward. Stored exact coefficient arrays through order twelve use signed 32-bit integers since $`12!\lt2^{31}`$. The last exact step and the grouped calculations use signed 64-bit arithmetic, with signed 128-bit arithmetic for the trigonometric table and the larger orders.

All cosines reduce by symmetry to $`\cos(h\pi/(4L))`$ for $`0\le h\le2L`$. The code uses

```math
 3141592653589793238\lt 10^{18}\pi \lt3141592653589793239,
```

which follows, for example, by bracketing the two arctangents in Machin's formula $`\pi=16\arctan(1/5)-4\arctan(1/239)`$ with their alternating sums of 14 and 15 terms. On $`[0,\pi/2]`$ the Taylor polynomials of degrees 22 and 24 bracket the cosine. The checker encloses those polynomials on scale $`10^{18}`$ before converting to scale $`Q`$.

The table verifies that cosine endpoints have magnitude at most $`2Q`$. Characteristic function endpoints have magnitude at most $`Q`$ after clipping. In the grouped calculation each block of size $`b`$ has intermediate costs bounded by $`6bQ^2`$, allowing $`2Q^2`$ per baseline entry and $`4Q^2`$ per change. The second convolution uses at most $`190Q^2`$, and each kernel sum uses at most $`4LQ^2\le252Q^2\lt2^{62}`$. For the larger orders the corresponding bounds are at most $`20000Q^2\lt2^{107}`$. In the table calculation with $`R=10^{18}`$, the argument is at most $`1.58R`$ on that scale, and every absolute Taylor term is at most $`2R`$ by its successive ratios. The term products are bounded by $`6R^2\lt2^{123}`$.

## Components

Finally use the [component argument](triangle.md#combining-components-and-checks). Tournament components are linearly ordered. Interleaving their orders multiplies the product of the internal polynomials by a Gaussian multinomial, the inversion enumerator on component labels. This is a product of symmetric unimodal Gaussian binomials by Sylvester's theorem, also proved in [Zeilberger’s account of O’Hara’s argument](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/ohara.pdf). Products preserve symmetric unimodality with nonnegative coefficients, as is seen by decomposing each sequence into sums of constant intervals about its center. This gives the component version.
