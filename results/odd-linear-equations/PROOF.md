# Every odd linear equation is uncommon on the integers

## Statement

Let $`a=(a_1,\ldots,a_k)`$ have nonzero integer entries of both signs, with $`k\ge3`$ odd. Write $`L_a(x)=\sum_i a_i x_i`$. For $`f:[n]\to[0,1]`$ put

```math
 t_{a,n}(f)=
 \frac{\sum_{x\in[n]^k:\,L_a(x)=0}\prod_{i=1}^k f(x_i)}
 {\#\{x\in[n]^k:L_a(x)=0\}} .
```

The tuples are ordered and entries may coincide. The denominator is positive for all sufficiently large $`n`$.

**Theorem 1.** There is a rational step function $`H:[0,1]\to[-1,1]`$ of integral zero and a rational $`\kappa>0`$ such that, with $`H_n(j)=H(j/n)`$,

```math
 t_{a,n}\big((1+tH_n)/2\big)+t_{a,n}\big((1-tH_n)/2\big)
 =2^{1-k}\big(1-\kappa t^{k-1}\big)+O_a(n^{-1})
 \qquad (|t|\le1).
```

In particular every fixed $`0\lt |t|\le1`$ gives a strict saving for every sufficiently large $`n`$. This proves [Dong, Mani, Pham and Tidor, Conjecture 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=13) under their [Section 2 assumptions and Definition 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=4). The three-variable case was known. The proof treats the family with one more $`+1`$ than $`-1`$ in the same way as all the others.

**Theorem 2.** Fix any nonempty finite list $`\mathcal A`$ of such vectors, possibly of different odd lengths $`k_a`$, and any $`r\ge2`$. There is a $`\delta>0`$ such that for every sufficiently large $`n`$ one can partition $`[n]`$ into $`r`$ classes $`A_c`$ of sizes differing by at most one with

```math
 \sum_{c=1}^r t_{a,n}(\mathbf 1_{A_c})
 \le (1-\delta)r^{1-k_a}
 \qquad\text{for every }a\in\mathcal A .
```

In the weighted version, one can obtain a fixed positive saving with the color probabilities as close as desired to uniform, allowing $`\delta`$ to depend on this tolerance. For a single equation and two colors the balanced construction achieves the right side of Theorem 1 with error $`O_a(n^{-1/2})`$ as an upper bound.

The key is to force an effect in degree $`k-1`$. Integrating out coordinates leaves piecewise polynomials. A small signed step function kills the polynomial pieces. A reflection handles the knots that survive every choice of centers. The centers are chosen so the only other knots lie on a particular face of the solution cube. Moving just outside that face leaves a small corner of one definite sign.

## The slice and its marginals

On $`[0,1]^k\cap\{L_a=0\}`$ use Euclidean surface measure divided by $`\|a\|_2`$, denoted by $`\mu_a`$. Solving for any $`x_m`$ gives Lebesgue measure in the remaining coordinates times $`1/|a_m|`$, restricted by $`0\le x_m\le1`$. This follows from the constant graph Jacobian. The mass $`V_a=\int 1\,d\mu_a`$ is positive. Indeed, choose the positive-coefficient variables all equal to the sum of the absolute negative coefficients, and the negative-coefficient variables all equal to the sum of the positives, then scale into the open cube. Define $`T_a(f)=V_a^{-1}\int \prod_i f(x_i)\,d\mu_a`$.

Mark a nonempty even set $`I\subseteq[k]`$, let $`J=[k]\setminus I`$, and put $`q=|J|`$, $`d=q-1`$. Thus $`q`$ is positive and odd, and $`d`$ is even. Define $`P_d(v)=\max(v,0)^d`$ for $`d>0`$ and $`P_0(v)=\mathbf1_{\{v>0\}}`$. The marginal of $`\mu_a`$ in the marked coordinates has density

```math
 \frac{1}{d!\prod_{j\in J}a_j}
 \sum_{e\in\{0,1\}^J}(-1)^{\sum_{j\in J}e_j}
 P_d\left(-\sum_{i\in I}a_i x_i-\sum_{j\in J}a_j e_j\right).
 \tag{1}
```

For $`q=1`$ this is the interval indicator divided by the absolute coefficient, for either orientation. Each further integration over $`[0,1]`$ replaces $`P_m(v)`$ by
$`(P_{m+1}(v)-P_{m+1}(v-a_j))/((m+1)a_j)`$. This proves (1). All equalities of densities can ignore endpoints, since a nonempty marked set gives a nonconstant linear part.

## Choose the centers

After permuting the variables assume the face $`x_k=1`$ meets the slice with every other coordinate in $`(0,1)`$. To see this, perturb the interior solution within its hyperplane so that its coordinates are distinct, and divide by the largest coordinate. None of the equalities $`x_i=x_j`$ contains the hyperplane, since $`k\ge3`$ and all coefficients are nonzero.

Put $`b_s=a_s/a_k`$ for $`1\le s\le k-1`$, $`B=\sum_s|b_s|`$, and let $`F`$ be the affine hyperplane $`1+b\cdot z=0`$. For every $`I,J`$ as above, every assignment $`\sigma:I\to[k-1]`$, and every $`e\in\{0,1\}^J`$, form the affine function

```math
 D(z)=\sum_{i\in I}a_i z_{\sigma(i)}+\sum_{j\in J} a_j e_j .
 \tag{2}
```

Choose $`z\in F\cap(0,1)^{k-1}`$ with distinct rational coordinates, avoiding $`D(z)=0`$ for every $`D`$ whose restriction to $`F`$ is nonzero as a function. This is possible because we exclude only finitely many proper affine sections. The equalities of two coordinates are also proper sections since $`F`$ does not pass through zero. Rational points are dense on this rational hyperplane.

Fix rational numbers $`\eta,\rho>0`$, with $`\eta\lt (2/k)\min_s|b_s|`$, and translate the centers to

```math
 z'_1=z_1-\rho(B-\eta)/b_1,\qquad z'_s=z_s\ (s\ne1).
```

Take $`\rho`$ sufficiently small. The intervals $`[z'_s-\rho,z'_s+\rho]`$ are disjoint and inside $`(0,1)`$. Also, whenever $`D(z)\ne0`$, replacing each occurrence of $`z_{\sigma(i)}`$ in (2) independently by a point in its translated interval keeps the sign of $`D(z)`$. This uses finiteness and the bound $`O_a(\rho)`$ on the change, even for repeated assignments.

## Choose the signs and kill the lower degrees

Write $`C=\binom{k-1}{(k-1)/2}`$. Divide $`[-1,1]`$ into $`k`$ equal intervals, numbered $`j=0,\ldots,k-1`$, and give $`h`$ the value
$`(-1)^j\binom{k-1}{j}/C`$ on the interior of interval $`j`$. Set it to zero elsewhere, including at the endpoints. Then $`h`$ is even, bounded in absolute value by 1, and equal to $`1/C`$ on both outer intervals. Moreover

```math
 \int_{-1}^1 u^m h(u)\,du=0\qquad(0\le m\le k-2).
 \tag{3}
```

Indeed the integral of $`u^m`$ on interval $`j`$ is a polynomial of degree at most $`m`$ in $`j`$, annihilated by the finite difference of order $`k-1`$.

Let $`\epsilon_1=-1`$, $`\epsilon_s=1`$ otherwise, and set

```math
 H(x)=\sum_{s=1}^{k-1}\epsilon_s h((x-z'_s)/\rho).
```

Disjointness and (3) give the asserted bound and zero mean. For each set $`I`$ consider the integral of $`\prod_{i\in I}H(x_i)`$ against $`\mu_a`$. Expand by assignments $`\sigma`$ of the bumps and use (1). In the term indexed by $`\sigma`$ put $`x_i=z'_{\sigma(i)}+\rho u_i`$, using independent $`u_i\in[-1,1]`$. There are three cases for each $`D`$.

1. **The knot misses the centers.** If $`D(z)\ne0`$, the truncated power is a polynomial of degree at most $`d\le k-3`$ on the box, possibly zero. Each monomial integrates to zero by (3).
2. **The knot equation is an identity in the centers.** If $`D`$ is identically zero in the ambient space, then every grouped coefficient sum and the constant vanish. This survives translation. The argument of $`P_d`$ is $`-\rho\sum_{i\in I}a_i u_i`$. Simultaneous reflection of the independent $`u_i`$ preserves the weight and reverses this argument. Since $`d`$ is even, $`P_d(v)+P_d(-v)=v^d`$ off zero, with right side 1 for $`d=0`$. The exceptional hyperplane is null. The averaged term integrates to zero by (3).
3. **The knot contains the face and is nontrivial.** In all remaining cases $`D`$ vanishes on $`F`$, hence $`D(z)=\lambda(1+b\cdot z)`$ as affine functions for some $`\lambda\ne0`$. Every center occurs, so $`|I|=k-1`$ and $`\sigma`$ is a bijection. Writing $`J=\{m\}`$, the nonzero constant requires $`e_m=1`$ and gives $`\lambda=a_m`$. Thus $`a_i/a_m=b_{\sigma(i)}`$ for all $`i\ne m`$.

In particular every nonempty even degree below $`k-1`$ vanishes. For an assignment in case 3 it is convenient to take its entire one-coordinate marginal at once, including the lower endpoint.

## The surviving corner

Let $`\mathcal P_a`$ be all pairs $`(m,\sigma)`$ satisfying case 3. This includes $`m=k`$ with the identity assignment. Relabel the independent variables in center order. Solving for the omitted coordinate gives

```math
 x_m=-b\cdot(z'+\rho u)=1+\rho(B-\eta-b\cdot u).
```

It is positive everywhere for small $`\rho`$, and it lies below 1 exactly when $`b\cdot u>B-\eta`$. Put $`v_s=1-\mathop{\mathrm{sgn}}(b_s)u_s`$. The accepted region up to a null set is the simplex

```math
 v_s\ge0,\qquad \sum_s |b_s|v_s\lt\eta .
```

It has volume $`\eta^{k-1}/((k-1)!\prod_s |b_s|)`$. Since every $`v_s\lt 2/k`$, all factors are on outer pieces almost everywhere. The signed product there is $`-C^{1-k}`$. The Jacobian and elimination factor contribute $`\rho^{k-1}/|a_m|`$. Consequently

```math
 T_a((1+tH)/2)+T_a((1-tH)/2)
 =2^{1-k}(1-\kappa t^{k-1}),\qquad
 \kappa=\frac{(\rho\eta)^{k-1}}{V_a C^{k-1}(k-1)!\prod_s|b_s|}
 \sum_{(m,\sigma)\in\mathcal P_a}\frac{1}{|a_m|}>0 .
 \tag{4}
```

Indeed the two expansions cancel odd degrees, the empty set contributes 1 inside the parentheses, and the preceding integration accounts for every other even subset. The mass $`V_a`$ is rational by elimination and the volume formula for rational polytopes, or by integrating (1).

## One profile for several equations

We give the argument for a finite list $`\mathcal A`$. Retain one representative for each class under permutation and nonzero scalar multiplication, since the solution densities agree within a class. Let $`K=\max_{a\in\mathcal A}k_a`$. Use a separate block of $`k_a-1`$ centers for each representative, on its face $`F_a`$ chosen as above. Use the same $`K`$-piece bump in all blocks, replacing $`k`$ by $`K`$ in (3), in $`C`$, and in the upper bound for each $`\eta_a`$. Negate one bump in each block.

Choose the centers generically on the product of the faces. More precisely, impose the same finite avoidance conditions (2) for each test equation, allowing every assignment to centers anywhere in the list. Avoid all pairwise coincidences, including between blocks. Each coordinate on a face varies since there are at least two nonzero coefficients in its normal. The same rational avoidance argument applies, and one sufficiently small common radius works for all translations and sign conditions. Write $`H_a`$ for the profile from block $`a`$.

Test an equation of length $`k`$ using **only** blocks of lengths at least $`k`$, with any scalar weights on them. Cases 1 and 2 still give zero. In case 3, an affine form vanishing on the product must be a linear combination of the defining face equations. Indeed its linear part in each block annihilates the tangent space of that face, and the constant is then forced by evaluation on the product. Each nonzero multiplier requires every center of its block, hence at least $`k-1`$ positions. There are at most $`k-1`$ marked positions. Exactly one block is used, of length $`k`$, with a bijection. The coefficient comparison in case 3 makes that block equivalent to the test equation, so it is the test equation's own block. Formula (4) thus holds with its own scalar weight in place of $`t`$ and a positive constant computed using the $`K`$-piece bump.

Now list the distinct lengths as $`l_1>\cdots>l_s`$, and set $`p(l_j)=K^{j-1}`$. For a small positive parameter $`t`$ use

```math
 G_t=\sum_{a\in\mathcal A}t^{p(k_a)} H_a .
```

For length $`k`$, every term involving a shorter block has a power of $`t`$ at least $`Kp(k)>(k-1)p(k)`$. The other terms were just computed. Hence the two-color sum at $`(1\pm G_t)/2`$, divided by $`2^{1-k}`$, equals

```math
 1-\kappa_a t^{(k-1)p(k)}+O_{\mathcal A}(t^{Kp(k)}).
 \tag{5}
```

For a single sufficiently small fixed $`t>0`$ this is strictly below 1 for the entire finite list. Disjointness gives $`|G_t|\le t`$ and the integral of $`G_t`$ is zero. In $`r`$ colors take the first two probabilities $`(1\pm G_t)/r`$ and every other probability $`1/r`$. All have integral $`1/r`$. The monochromatic density divided by $`r^{1-k}`$ has the same expansion (5) with the change from 1 multiplied by $`2/r`$, by homogeneity. This gives the weighted assertion on the slice.

## From the slice to balanced colorings

Let $`g=\gcd_i |a_i|`$. For any bounded step functions $`f_i`$ with fixed finite partitions,

```math
 \sum_{x\in[n]^k:\,L_a(x)=0}\prod_i f_i(x_i/n)
 =g\,n^{k-1}\int\prod_i f_i(x_i)\,d\mu_a+O(n^{k-2}).
 \tag{6}
```

Indeed, eliminate $`x_m`$. The other integer coordinates must have $`\sum_{i\ne m}a_i x_i\equiv0\bmod |a_m|`$, a sublattice of index $`|a_m|/g`$ by the size of the image of the residue map. For each product of intervals the projected region is polyhedral. Tiling by fundamental cells gives its dilated volume divided by the index up to $`O(n^{k-2})`$, since cells touching any fixed boundary hyperplane in a box of side $`O(n)`$ lie in a strip of bounded width. The same bound holds for contributions from endpoints. The factor $`1/|a_m|`$ in $`\mu_a`$ gives (6). The error is uniform over bounded heights on the fixed partitions. Dividing by the count for the constant function proves Theorem 1 and transfers (5) to the grid.

Fix the probabilities just obtained and color the integers independently. Solutions with a repeated coordinate number $`O_a(n^{k-2})`$, since each equality $`x_i=x_j`$ is independent of the original equation. Thus the expected monochromatic proportion agrees with the weighted sum up to $`O_a(n^{-1})`$. Its variance is $`O_a(n^{-1})`$. Indeed, indicator variables on disjoint sets of integers are independent, and a fixed integer belongs to $`O_a(n^{k-2})`$ ordered solutions by fixing a position and solving for another one. There are $`O_a(n^{2k-3})`$ pairs sharing at least one value, and the squared denominator has order $`n^{2k-2}`$.

Each class size has expectation $`n/r+O(1)`$ by the step partition and variance at most $`n`$. By Chebyshev's inequality and a union bound there is an outcome with all monochromatic proportions within $`O_{\mathcal A,r}(n^{-1/2})`$ of the weighted sums and all class sizes within $`O_{\mathcal A,r}(\sqrt n)`$ of $`n/r`$. Move integers from classes with excess to classes with deficit relative to prescribed balanced sizes. This takes $`O_{\mathcal A,r}(\sqrt n)`$ moves, each changing a proportion by $`O_a(n^{-1})`$. The resulting errors tend to zero. Taking half the smallest fixed relative saving works for $`\delta`$ once $`n`$ is large. This proves Theorem 2.

In Theorem 1 the parameter is fixed before sending $`n`$ to infinity to infer strict improvement. Formula (6) alone does not control the sign for perturbations tending arbitrarily rapidly to zero at a fixed grid size. We draw no conclusion here about the separate finite-grid weak local question.

[Source and proof audit](AUDIT.md) · [Exact arithmetic checks](check_odd.py) · [Overview](README.md)
