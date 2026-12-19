# Logarithmic density for one homogeneous linear equation

Fix a linear equation $`\sum_{\ell=1}^k c_\ell n_\ell=0`$ with integer coefficients in positive integers. A set is **free** if it contains no solution. The variables may repeat. Write

```math
 H_A(x)=\sum_{\substack{n\le x\\ n\in A}}1/n,\qquad
 L(x)=\max_{A\ \mathrm{free}} H_A(x).
```

**Theorem.** The following quantities are equal, and the last limit exists.

```math
 \sup_{A\ \mathrm{free}}\liminf_{x\to\infty}\frac{H_A(x)}{\log x}
 =
 \sup_{A\ \mathrm{free}}\limsup_{x\to\infty}\frac{H_A(x)}{\log x}
 =
 \lim_{x\to\infty}\frac{L(x)}{\log x}.
 \tag{1}
```

In the first supremum we can require an ordinary logarithmic density. When at least three coefficients are nonzero, the approximating sets can be specified by rational intervals for each residue class, repeated at a common geometric scale. See (7) below. The common value is computable from the coefficients.

The first equality is the [question of Klotz on p. 23](https://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3213.pdf#page=5) for one Diophantine equation. See the [source notes](prior-art.md) for the exact convention.

## 1. Strategy and easy cases

Delete zero coefficients. If the equation is identically zero the only free set is empty. If there is no positive solution all sets are free. If the coefficients sum to zero, repetitions give a solution in each nonempty set. For two remaining coefficients of opposite signs reduce to forbidding pairs $`\{pm,qm\}`$, where $`1\le p\lt q`$ are coprime. Pair every integer $n$ for which the largest exponent $v$ with $`q^v\mid n`$ is odd with the smaller number $`pn/q`$. These pairs are disjoint since this map is injective and drops the exponent by exactly one. Taking all even exponents is free and maximizes the weight at every cutoff, since a selected odd exponent can always be replaced by its smaller partner. The density is $`q/(q+1)`$ by the geometric series over exact exponents, whose tail lies in multiples of a large power of $q$.

Assume henceforth $`k\ge3`$ and all coefficients nonzero. Let $C$ be the upper limit of $`L(x)/\log x`$. It suffices to use intervals $`[1,2^m)`$ since adding or deleting one dyadic interval changes the weight by a bounded amount. We will construct, for every $`\varepsilon\gt0`$, a free set of logarithmic density at least $`C-\varepsilon`$. This proves all assertions in (1), including existence of the last limit. We may assume $`C\gt0`$ and $`0\lt\varepsilon\lt C`$.

We take a long sequence of dyadic intervals from a limit of finite optimizers. A compact group records the arithmetic information that survives on these intervals. We will keep a large compact subset that is free and repeat it at much larger scales. The danger is a solution with some variables in the latest copy and others in earlier copies. In such a solution the two largest variables have comparable sizes. We vary those two, and let the group coordinate of one small variable absorb their changes. The real coordinate of the small variable can be sent to zero. The loss from the separation between copies will be independent of the number of intervals in a copy.

## 2. The limit and its support

Use the [scale-limit lemma](scale-limit.md), including its notation. We have $`I=[1,2]`$, $`d\lambda(u)=du/(u\log 2)`$, a compact group $K$ with quotient $`\pi:K\to K_0`$, and $`F_j(u,g)`$ in $`[0,1]`$ on $`I\times K`$. Write $`G=\mathbb R\times K`$. Let $f_j$ be $F_j$ in the coordinates $`(x,g)=(2^j u,g)`$, zero off the corresponding interval. Use zero extensions at every real argument outside a function's interval. Haar measure on compact groups is normalized. Under multiplication by a nonzero integer $d$, measure on $G$ is carried to its restriction to $dG$, an open subgroup. We denote the pushed density by $`f^{[d]}`$.

For all choices of interval indices the convolution of the $`f_{j_\ell}^{[c_\ell]}`$ at the origin vanishes. We need two consequences.

**Internal solutions.** We may choose measurable sets $`S_j`$ of full $`f_j(x,g)\,dx\,dg`$ measure, contained in the topological support of that measure and inside the open dyadic interval in the real coordinate, with no solution $`\sum c_\ell t_\ell=0`$ in their union.

To see this, start with the sets where $`f_j\gt0`$. Perturb any solution $`(t_1,\dots,t_k)`$ by adding $`c_k z_i`$ to $t_i$ for $i\lt k$ and subtracting $`\sum_{i\lt k}c_i z_i`$ from $t_k$. Use independent $z_i$ with absolutely continuous laws supported on shrinking neighborhoods of zero in $G$. For any choice of the $j_i$, the probability of landing in all the positive sets is zero. Indeed the first $`k-1`$ perturbed variables have a joint density and determine the last uniquely. By integrating first over the other variables the vanishing convolution says that the product of the densities is zero for almost every such choice, taking it to be zero if the last variable cannot be solved for.

For each of the $k$ marginal perturbations, averaging a positive-set indicator over the perturbation converges in $`L^1(G)`$ to that indicator by continuity of translations. Choose a common subsequence with pointwise convergence almost everywhere for every interval and every marginal. Retain just the positive points of convergence in the support and the open interval. A solution among these retained points would give probability tending to one by the union bound, proving the assertion.

**Two large variables.** Suppose two indices have coefficients $a,b$ and interval functions $f_i,f_j$. The function

```math
             Q=f_i^{[a]}* f_j^{[b]}
```

is continuous. It must vanish at minus the sum of the remaining terms if each remaining variable belongs to the support of some $`f_s(x,g)\,dx\,dg`$. Otherwise the full convolution at zero would be positive by integration over neighborhoods of these variables. By continuity we may also use points in the closure of the union of all these supports, independently for each remaining term.

Let $`E\subset K_0`$ be the closed support of $`\rho(w)\,dw`$ from the lemma. For every $g$ with $`\pi g\in E`$ the point $`(0,g)`$ belongs to that closure. Indeed the weak limit in (2) of the lemma has support exactly $`\pi^{-1}E`$, since Haar averaging of a continuous nonnegative function over cosets is continuous and positive on the image of its positive set. Every neighborhood of $g$ therefore receives positive mass from arbitrarily early intervals, whose real coordinates tend to zero.

## 3. Choosing points with uniform estimates

Write $`P_j(u,w)`$ for the coset averages of $F_j$. Their stationary law has mean total mass $`C'\ge C`$ against $`d\lambda\,dw`$. We choose the parameters using this law before selecting the typical trajectory in the lemma. The choice requires only $K_0$ and the law of the projected process. The group $K$ and its random elements are used to implement the choices once a trajectory is selected. Put $`D=\sum |c_\ell|`$. Symbols $a,b,d$ below run through the finite list of coefficients, with either sign as it occurs in the equation.

Choose a small number $`0\lt\eta\lt1`$, and put $`\theta=\eta^2/16`$. Let $Z,Z'$ be independent random elements of $K$ with density $`\nu(\pi z)`$, where $`\nu`$ is a continuous probability density on $K_0$ supported close to zero. Denote their images by $`\zeta,\zeta'`$. We use the functions

```math
 \begin{split}
 W_{j,d}(u,w)&=\mathbb E_Z\,P_j(u,w+d\zeta),
 \\ \gamma_{a,b}(w)&=\Pr(w-a\zeta-b\zeta'\in E).
 \end{split}
```

The first expression equals $`\mathbb E_Z F_j(u,g+dZ)`$ whenever $`\pi g=w`$, since $d$ acts bijectively on $`\ker\pi`$ and preserves its Haar probability. We can take $P_j$ to be the coset integral of a Borel version of $F_j$. Such integrals are Borel by approximation, starting with continuous functions and applying the monotone class theorem. Convolution against the projected density is unchanged at every $w$ for almost every $u$ by a change of version, since $d\zeta$ has a density. When needed, discard all points over exceptional real coordinates, which have weight zero. The functions $`\gamma_{a,b}`$ are continuous because the translated probability has an integrable density, using the open image of multiplication by a nonzero integer.

Fix $`0\lt t\lt1`$. Retain points $`(2^j u,g)\in S_j`$, writing $`w=\pi g`$, with the following properties.

* For every $d$, $`W_{j,d}(u,w)\ge\eta`$ and for all $`0\lt s\le t`$,

```math
 \frac1{2s}\int_{u-s}^{u+s}
       |W_{j,d}(v,w)-W_{j,d}(u,w)|\,dv \le \theta .
 \tag{2}
```

* For every $a,b$, $`\gamma_{a,b}(w)\gt1-\theta`$.
* The point $w$ belongs to $`E+V`$, where $V$ is a sufficiently small symmetric open neighborhood of zero in $K_0$ specified below.

These properties cost arbitrarily little in the mean weighted by $F_j$. Here are details of the choices. The tests depend only on $u,w$ and the projected functions, since the restriction to $S_j$ costs no mass. As the support of $`\nu`$ shrinks, $`W_{0,d}\to P_0`$ in expected $`L^1(d\lambda\,dw)`$ by continuity of translations and dominated convergence. The expected lost mass on $`W_{0,d}\lt\eta`$ is at most $`\eta+\mathbb E\|P_0-W_{0,d}\|_1`$. Also $`\gamma_{a,b}\to\mathbf1_E`$ in $`L^1(dw)`$ by the same reasoning. The mean mass lost wherever $`\gamma_{a,b}\le1-\theta`$ is at most $`\|\gamma_{a,b}-\mathbf1_E\|_1/\theta`$, since $`\rho\le1`$ and it vanishes off $E$ almost everywhere. Leaving $`E+V`$ costs zero mean mass.

For fixed $`\nu`$, the mean cost of a failure of (2) tends to zero with $t$, by the one-dimensional differentiation theorem for the real slices and dominated convergence. In (2) it suffices to test rational radii by continuity of the integral in the radius. These are bounded measurable mass tests of $P_j$. More explicitly one can use jointly measurable representatives given by local averages on refining finite measurable partitions of $`I\times K_0`$ generating its Borel sets, taking the almost everywhere limit. Null-set choices do not affect the integrated tests by Fubini.

Choose first $`\eta`$ small, then the support of $`\nu`$ small, and then $t$ small to make the sum of these losses less than $`\varepsilon/4`$. To choose $V$, use uniform continuity to find a symmetric neighborhood $U$ of zero such that moving by any element of $U$ changes each $`\gamma_{a,b}`$ by less than $`\theta`$. Take $V$ so small that for any subset of the indices, sums of one element of $`c_\ell V`$ for each index in the subset lie in $dU$ for every $d$. This is possible since all the $dU$ are neighborhoods of zero.

By the typicality in the lemma choose a single trajectory such that for all sufficiently large $J$ the retained points on the intervals $`-J,\ldots,-1`$ have total mass at least $`J(C-\varepsilon/3)`$ with weights $`F_j\,d\lambda\,dg`$. All constants above are independent of $J$.

## 4. Separating two or more copies

Put $`\kappa=t/(32D^3)`$. The following configuration is impossible. Choose a nonempty proper subset of indices as high, with retained points $`(x_\ell,g_\ell)`$ there, and for each remaining low index take just the group coordinate $g_\ell$ of a retained point. Require

```math
 \sum_{\ell=1}^k c_\ell g_\ell=0,\qquad
 \left|\sum_{\ell\ \mathrm{high}}c_\ell x_\ell\right|
       \le \kappa\max_{\ell\ \mathrm{high}}x_\ell .
 \tag{3}
```

Suppose such a configuration exists. There must be at least two high indices, since all coefficients are nonzero integers and $`\kappa\lt1`$. Denote the largest and second largest high real coordinates by $x,y$ and their group coordinates by $g,h$. Use $a,b$ for their coefficients, $i,j$ for their interval indices and $`X=2^i,Y=2^j`$. Write

```math
 e_0=-\sum_{\ell\ \mathrm{high}}c_\ell x_\ell .
```

We have $`y\ge x/(2D)`$, since the other high terms must cancel at least $`(1-\kappa)x`$. Thus $`1\le X/Y\le4D`$.

Designate one low index with coefficient $d$ and group coordinate $l$. Move the other low group coordinates so their images lie in $E$, using changes projecting into $V$. This is possible by the last retention condition and surjectivity. The change in the weighted sum projects into $dU$. It can be canceled by replacing $l$ with $l_0$ whose projection differs by an element of $U$. Indeed lift the necessary projected change first and correct the remaining discrepancy in $`\ker\pi`$, where multiplication by $d$ is onto. We still have group sum zero and

```math
 \gamma_{a,b}(\pi l_0)\gt 1-2\theta .
 \tag{4}
```

Independently of $Z,Z'$ choose $r$ uniformly in $`[-s,s]`$, where $`s=tX/(16D^2)`$. We have $`|e_0|\le s`$. Use the following replacements for the top two points and the designated low coordinate,

```math
  (x+r,g+dZ),\qquad
  (y+(e_0-ar)/b,h+dZ'),\qquad
  l_0-aZ-bZ'.
```

The group sum is unchanged, and the new real sum of the high terms is zero. All low variables will be given real coordinate zero.

The average over these changes of

```math
 f_i(x+r,g+dZ)\,
 f_j(y+(e_0-ar)/b,h+dZ')\,
 \mathbf1_E\big(\pi(l_0-aZ-bZ')\big)
 \tag{5}
```

is positive. To see this, omitting the indicator changes the average by at most $`2\theta`$ by (4). For fixed $r$ the product then has mean given by the product of the two $W$ functions with subscript $d$ at the changed real coordinates normalized by $X,Y$, and group coordinates $`\pi g,\pi h`$. In the first factor the average absolute change from its central value at $`x/X`$ is at most $`\theta`$ by (2). In the second, the shifted averaging interval is contained in the interval about $`y/Y`$ of radius $`2|a|s/(|b|Y)\le t`$ and has half its length. Thus its average change is at most $`2\theta`$. Since both central values are at least $`\eta`$ and the functions are bounded by one, the full expectation is at least $`\eta^2-5\theta\gt0`$.

We spell out why (5) contradicts the two-variable consequence of Section 2. The real sum of the top pair after applying their coefficients is fixed, say $q$. Their weighted group sum $v$ may vary. Whenever the indicator is one, all low coordinates now project into $E$. The other high points are support points. Consequently $`Q(q,v)=0`$ for every such outcome.

The joint law of the weighted first point and $v$ is absolutely continuous with respect to $`dx\,dg\,dv`$. In fact the first real coordinate has a density, and the group coordinates of the two weighted points have independent densities since multiplication has open image. Passing to the first coordinate and the sum preserves Haar measure on $`K^2`$. For every $v$ with $`Q(q,v)=0`$, the nonnegative integrand

```math
             f_i^{[a]}(z)\, f_j^{[b]}((q,v)-z)
```

is zero for almost every $`z\in G`$ by the convolution formula. This formula defines the continuous convolution at **every** point by continuity of translations in $`L^2`$. By Fubini and absolute continuity, the product in (5) must therefore vanish almost surely whenever the indicator is one. This contradiction proves the exclusion (3).

## 5. From the compact set to integers

Choose an integer $B\ge1$ with $`D2^{-B}\lt\kappa`$. Then choose $J$ so large that Section 3 applies and

```math
 \frac{J(C-\varepsilon/2)}{J+B}\ge C-\varepsilon .
```

Take a compact subset $T$ of the retained points on the chosen $J$ intervals, losing less than $`J\varepsilon/6`$ in weight. By $`F_j\le1`$ it satisfies

```math
 T\subset (2^{-J},1)\times K,\qquad
 \int_T\frac{dx\,dg}{x\log 2}\ge J(C-\varepsilon/2).
 \tag{6}
```

For points of $T$, exact internal solutions are excluded by Section 2. The configurations of (3) are excluded by Section 4. Each forbidden condition consists of real equalities or closed inequalities and a group sum equal to zero. There are finitely many choices of high indices.

Project $K$ to a quotient $K_1$ given by finitely many characters so both exclusions still hold for the image of $T$. Indeed, in $T^k$ first impose just the real conditions, which give compact sets. On each, the group sum is never zero. Characters separate points, so finitely many detect this by an open cover. For (3) the unused real coordinates of the lows are immaterial. In the quotient the same exclusions hold on a neighborhood of the compact image, by closedness and compactness. Its projection has at least the measure in (6) because Haar probability pushes forward to Haar probability.

By part 1 of the lemma this quotient is isomorphic to
$`\mathbb Z/q_0\mathbb Z\times\mathbb T^r`$ for some $`q_0\ge1,r\ge0`$. Cover the compact image by finitely many closed boxes with rational endpoints inside the neighborhood and the open real range. In the torus one may split boxes at the origin. Keep their union. Approximate Haar probability there by the uniform grid consisting of the whole finite factor and a grid of denominator $m_i$ in circle $i$, taking large pairwise coprime denominators coprime also to $q_0$. The weighted measure of the boxes converges by Riemann integration since their boundaries have measure zero. If needed, take the compact approximation in (6) with strict inequality, which is possible by the strict allowance for the discarded mass. The grid union can then retain the bound (6).

This finite grid is cyclic of order $`Q_0=q_0\prod m_i`$ by the Chinese remainder theorem. Choose an isomorphism from the residues modulo $Q_0$ onto it. For each residue $s$ let $I_s$ be the finite union of the resulting closed rational intervals in the real coordinate. Both exclusions hold using the real variables in their respective intervals and the group sum modulo $Q_0$. Moreover

```math
 \frac{1}{Q_0}\sum_{s\bmod Q_0}\int_{I_s}\frac{dx}{x\log 2}
       \ \ge\ J(C-\varepsilon/2).
```

Put $`R=2^{J+B}`$. Select the integers $n$ such that for some integer $m\ge1$,

```math
             n/R^m\in I_{n\bmod Q_0}.
 \tag{7}
```

If all variables in a solution use the same $m$, normalizing them by $R^m$ violates the internal exclusion. Otherwise give the indices using the largest $m$ the designation high. Every low integer is less than $`R^{m-1}`$, and every high one is greater than $`2^{-J}R^m`$. The weighted low sum in absolute value is at most $`D2^{-B}`$ times the largest high integer. Divide the high integers by $R^m$ and use the actual residues for all variables. This violates (3). Thus the set (7) is free.

The weight in the $m$-th copy tends to $`Q_0^{-1}\sum_s\int_{I_s}dx/x`$ by Riemann summation in each residue class. The copies lie in disjoint real ranges and a partial copy contributes bounded weight. Summing and dividing by the logarithm of the cutoff gives the logarithmic density

```math
      \frac{1}{Q_0\log R}\sum_s\int_{I_s}\frac{dx}{x}
              \ \ge\ C-\varepsilon .
```

This proves (1).

## 6. Computability

The preceding construction gives a search for lower bounds. Enumerate $J,B,Q_0$, finite unions of closed rational intervals in $`(2^{-J},1)`$ for each residue, and positive rational $`\kappa\gt D2^{-B}`$. Check both exclusions by finite enumeration of residues, intervals, high indices and the index of the maximum, followed by feasibility of rational linear equalities and inequalities. The density of every successful construction is computable by the last display. Taking also the empty set, the resulting lower bounds approach $C$.

For the other direction we include the required prime-cutoff argument. Let $S_y$ consist of integers with prime factors at most $y$, including 1. Write $`d_y=\prod_{p\le y}(1-1/p)`$ and let $w_y$ be the supremum of reciprocal weights of free subsets of $S_y$. The total weight is $`1/d_y`$. If $`z\ge y`$, split $S_z$ into the sets $mS_y$ indexed by $`m\in S_z`$ with all prime factors greater than $y$. On each part a free set has weight at most $`w_y/m`$, since dividing by $m$ preserves freeness. Thus $`b_y=d_y w_y`$ decreases to some $b$.

For fixed $y$, summing the same bounds over all $`m\le x`$ having no prime factor at most $y$ gives $`W_y(x)=b_y\log x+O_y(1)`$ by periodicity. This bounds $L(x)$ from above. On splitting $S_x$ into the parts above, the total deficit from the individual upper bounds, minimized over free sets, has infimum $`(b_y-b_x)/d_x`$. Retain only the deficits on parts with $`m\le x`$. The portion selected there up to $x$ is at most $L(x)$, and the total available beyond $x$ there is at most

```math
 \sum_{n\in S_y}\frac1n\sum_{x/n\lt m\le x}\frac1m
 \le \sum_{n\in S_y}\frac{1+\log n}{n}=O_y(1).
```

It follows that $`W_y(x)-L(x)\le(b_y-b_x)/d_x+O_y(1)`$. By the Mertens product bound $`1/d_x=O(\log x)`$, dividing by $`\log x`$ and taking $x$ and then $y$ to infinity gives $`C=b`$.

At a finite cutoff $T$ compute the maximum weight $`w_{y,T}`$ on $`S_y\cap[1,T]`$ by exhaustive search. Charge all the remaining weight of $S_y$ to the upper bound. This yields rational upper bounds

```math
    1-d_y\left(\sum_{n\in S_y,\ n\le T}1/n-w_{y,T}\right)
```

converging to $b_y$ for fixed $y$. Enumerate these in parallel with the lower bounds, using outward-rounded intervals for the entire density quotient and taking the lower endpoint. Refine the intervals along the enumeration. The gap eventually falls below any prescribed positive tolerance. No estimate of the running time is asserted.
