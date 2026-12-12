# Removing reciprocal relations with compatible prime splits

[Problem and earlier upper limit](README.md) · [Source and verification record](tree-audit.md) · [Finite checks](check_trees.py)

Let $`f(N)`$ be the maximum size of a subset of $`[1,N]\cap\mathbb N`$ containing no relation

```math
 \frac1{n_0}=\sum_{i=1}^{r-1}\frac1{n_i},
 \qquad r\ge3,
 \qquad n_0,\ldots,n_{r-1}\ \text{pairwise distinct}.
 \tag{1}
```

The length is unrestricted. For each prime power $`p^j`$ mark the positions $`i`$ with $`p^j\mid n_i`$. If both marked and unmarked positions occur, this gives a **split**, the unordered bipartition into marked and unmarked positions. Two splits **cross** if all four intersections of their two sides are nonempty. Otherwise they are compatible.

Fix $`P\ge1`$. Call (1) compatible above $`P`$ if the splits from primes $`p>P`$ are pairwise compatible. Let $`f_P(N)`$ impose the prohibition only on these relations. It includes all two-summand prohibitions. The restriction first matters at three summands.

For example, $`1=1/2+1/3+1/6`$ has crossing splits from 2 and 3. This can happen even with arbitrarily large primes and comparable denominators. For distinct primes $`p>q>11`$ take

```math
 y_0=pq,\quad y_1=p\lfloor q/4\rfloor,\quad
 y_2=q\lfloor p/3\rfloor,\quad y_3=y_0-y_1-y_2.
```

Dividing their lcm by each $`y_i`$ gives four distinct denominators within a factor six of one another satisfying (1). The marks of $`p`$ and $`q`$ are $`\{2,3\}`$ and $`\{1,3\}`$.

**Theorem 1 (uniform removal).** For every $`P`$ and $`\varepsilon>0`$ there is $`Y`$ such that, for every $`N`$, one can delete at most $`\varepsilon N`$ integers from $`[1,N]`$ and meet every relation compatible above $`P`$ having a split from a prime greater than $`Y`$. Equivalently, every such relation surviving the deletion has only $`Y`$-smooth coordinates after division by the common gcd.

**Theorem 2 (density).** For each fixed $`P`$ the ordinary limit of $`f_P(N)/N`$ exists. It equals the infimum of the finite divisor bounds for this rule. If $`C`$ denotes the infimum for the original problem, then

```math
 \lim_{P\to\infty}\lim_{N\to\infty}\frac{f_P(N)}N
 = C = \limsup_{N\to\infty}\frac{f(N)}N .
 \tag{2}
```

**Consequence for the open question.** If the original ratio does not converge, there are constants $`\eta,c>0`$ and arbitrarily large $`N`$ such that, for **every** fixed $`P`$ once $`N`$ is sufficiently large along this sequence, every maximizing set for $`f_P(N)`$ contains at least $`cN`$ disjoint relations in $`[\eta N,N]`$, each with crossing splits from two different primes greater than $`P`$. They may be required to have a common length bounded in terms of $`\eta`$.

Here is the plan. Compatible splits give a tree with one addition at each internal vertex. Each internal edge records a gcd. Counting with all these gcds costs powers of the logarithm, even though there are only three terms at a vertex. Typical integers have a limited supply of small prime factors. We use that fact with weights chosen separately at each scale. The delicate case is a small common gcd of the original tuple. In that case the prescribed size of the denominators saves a factor in the tree sum.

## 1. The two deductions

A prime produces no split precisely when its valuations at all positions are equal. Thus a relation without a split above $`Y`$ lies in one set $`bS_Y`$, where $`S_Y`$ consists of the $`Y`$-smooth integers and $`b`$ has no prime factor at most $`Y`$. For fixed $`Y`$, relaxing the rule for $`f_P`$ to those single-set prohibitions gives an optimum with a limiting ratio. Indeed, multiplication or common division preserves every nontrivial split, and the calculation in [Section 2 of the upper-limit proof](proof.md#2-comparing-two-cutoffs) applies independently in each set. By Theorem 1 the relaxation changes the optimum by at most $`\varepsilon N`$ for all sufficiently large $`Y`$. This proves convergence. The [upper-limit theorem](proof.md) applies to both hereditary rules, so each upper limit is its corresponding divisor infimum.

The restricted infima decrease with $`P`$ and are at least $`C`$. On divisors of any one integer $`M`$, the two prohibitions agree for $`P\ge M`$. Taking the infimum over $`M`$ proves (2).

For the consequence take $`N`$ along a sequence with $`f(N)\le(C-3\eta)N`$. For each fixed $`P`$ a maximizing set has size at least $`(C-\eta)N`$ eventually. Remove its elements below $`\eta N`$, then take a maximal disjoint collection of relations. Their union has at least $`\eta N`$ elements, since deleting it leaves a set allowed for $`f`$. Each has at most $`1+1/\eta`$ positions by (1). Pigeonholing the length proves the assertion. Powers of the same prime give nested marks, so a crossing uses distinct primes.

## 2. Tree coordinates

We prove Theorem 1. Discard the integers below $`\eta N`$ for a small fixed $`\eta>0`$. Now $`3\le r\le1+1/\eta`$, and we can work at fixed $`r`$. Choose a fixed $`R\ge P`$ sufficiently large. We can discard multiples of $`p^2`$ for $`p>R`$, at cost at most $`N\sum_{p>R}p^{-2}`$. We can also bound the entire $`R`$-smooth part of each remaining integer by a constant, losing arbitrarily little density. For example, bound each of the finitely many valuations by a large constant using the same union bound.

Put $`g=\gcd_i n_i`$, and let $`b_i`$ be the $`R`$-smooth part of $`n_i/g`$. Fix these bounded $`b_i`$, put $`B=\mathop{\mathrm{lcm}}_i b_i`$ and $`c_i=B/b_i`$. The remaining primes in the reduced coordinates are squarefree and each occurs at at least two positions. Indeed a unique occurrence is impossible after clearing the denominators of (1) by their lcm and reducing modulo that prime. None occurs at every position.

An unrooted tree with the positions as leaves and all internal degrees three realizes every split from these primes by deleting an edge. To see this, orient each split by retaining its side away from leaf 0. Two retained sets must be disjoint or nested, since the two discarded sides intersect at 0. Include all singletons on the remaining leaves and the full set of those leaves. The inclusion tree, with leaf 0 attached at the top, realizes the splits. Resolve any higher degrees by binary branching. There are just finitely many resulting tree shapes for fixed $`r`$.

For a leaf $`i`$, let $`u_i`$ be the product of primes whose mark omits just $`i`$. For an internal edge $`e`$ with sides $`A,D`$ let $`x_{e,A},x_{e,D}`$ be the products with those respective marks. Empty products are one. All these factors are pairwise coprime. For any vertex or leaf $`v`$ let $`P_v`$ be the product, over internal edges, of the factor on the side **away** from $`v`$. Clearing (1) by $`gB\prod_i u_i\prod_e(x_{e,A}x_{e,D})`$ gives

```math
 Y_0=\sum_{i\ne0}Y_i,\qquad Y_i=c_i u_i P_i .
```

At an internal vertex $`v`$ each incident direction $`d`$ leads to a set $`A(v,d)`$ of leaves. Its number is

```math
 F_{v,d}=\frac1{P_v}\left|\sum_{i\in A(v,d)}\epsilon_iY_i\right|,
 \qquad \epsilon_0=-1,\quad \epsilon_i=1\ \ (i\ne0).
```

Define $`T_v`$ to be the number toward leaf 0. It is the sum of the other two numbers, since the signed total is zero. For each direction we can use its side **without** leaf 0 to evaluate the absolute sum. That side contains at least one positive term, each at least $`\eta Y_0`$ by $`Y_i/Y_0=n_0/n_i`$. Thus

```math
 \eta Y_0/P_v \le F_{v,d}\le T_v\le Y_0/P_v.
```

In particular every $`F_{v,d}`$ lies between $`\eta T_v`$ and $`T_v`$. The last inequality in the display can be strict when the direction toward leaf 0 includes other leaves.

These are integers. Indeed the denominator of $`P_i/P_v`$ uses only internal edges on the path from $`v`$ to $`i`$. Using the two complementary sides for the same absolute sum gives coprime possible denominators. At a leaf direction we have $`F_{v,d}=c_i u_i`$. On an internal edge $`e=vw`$ with $`v`$ on side $`A`$ and $`w`$ on side $`D`$ the two numbers are

```math
 F_{v,e}=h_e x_{e,A},\qquad F_{w,e}=h_e x_{e,D},\qquad
 h_e=\gcd(F_{v,e},F_{w,e}).
 \tag{3}
```

This follows from their ratio $`P_w/P_v=x_{e,A}/x_{e,D}`$. Write $`h_d=1`$ on leaf directions and $`h_d=h_e`$ otherwise. Thus

```math
 n_i=\frac{g b_i}{\prod_{j\ne i}c_j}
       \prod_{v,d:\ i\notin A(v,d)}\frac{F_{v,d}}{h_d},
 \qquad
 n_i\asymp g Q,\qquad Q=\frac{\prod_v T_v^2}{\prod_e h_e}.
 \tag{4}
```

The first product takes every other leaf factor and the factor on $`i`$'s side of each internal edge. It uses two directions per internal vertex. Constants may depend on the fixed length, interval and small parts. In particular $`Q\ge\max_v T_v^2`$ by rooting at a largest vertex and using $`h_e\le T_v`$ at each child. A prime above $`R`$ giving a split is at most $`\max_v T_v`$.

## 3. Two elementary estimates

Use $`\lambda(x)=\log(1+\log x)`$ for $`x\ge1`$. We use the classical Mertens estimate $`\sum_{p\le x}1/p=\lambda(x)+O(1)`$. Let $`\Omega(n;x)`$ count prime factors up to $`x`$ with multiplicity.

**Regularity.** Outside an arbitrarily small proportion of $`[1,N]`$, uniformly in $`N`$,

```math
 \left|\Omega(n;x)-\lambda(x)\right|\le K+O(\lambda(x)^{7/8})
 \quad (1\le x\le N).
 \tag{5}
```

Here $`K`$ depends on the allowed proportion. Indeed the mean of $`\Omega(n;x)`$ is $`\lambda(x)+O(1)`$, by counting prime multiples with floors and bounding higher powers by their convergent sum. In its second moment, distinct primes contribute at most $`(\lambda(x)+O(1))^2`$ by counting multiples of products of powers. Equal primes contribute $`O(1+\lambda(x))`$ since $`\sum_{j,k\ge1}p^{-\max(j,k)}\ll1/p`$. The mean square deviation is $`O(1+\lambda(x))`$. Apply Chebyshev at $`\lambda(x)=j^2`$ for integers $`j`$ above a sufficiently large fixed threshold, including the final truncated endpoint $`x=N`$ if needed. Errors larger than $`j^{7/4}`$ cost $`O(j^{-3/2})`$ in proportion. Interpolate by monotonicity, absorbing the initial range into $`K`$.

**Two linear forms.** Let $`f_1,f_2`$ be any nonnegative multiplicative functions bounded by the divisor function $`\tau`$. On positive arguments at most $`Cx`$, for any fixed $`C`$ and integer $`0\lt |s|\le Cx`$,

```math
 \sum_n f_1(n)f_2(|s\pm n|)
 \le x\exp\left(\sum_{p\le x}\frac{f_1(p)+f_2(p)-2}{p}
                  +o(\lambda(x))\right)
 \quad (x\to\infty).
 \tag{6}
```

We sum only where both arguments are in the specified range. The error is uniform, including in the functions. Here and below constant factors can be absorbed in the error. We include details to handle the variable weights later.

Put $`L=\lambda(x)`$, $`z=x^{1/L^2}`$. Except on $`O(xe^{-50L})`$ integers $`m\le Cx`$, the part of $`m`$ supported on primes up to $`z`$ is at most $`x^{1/5}`$ and the number of remaining prime factors is $`o(L)`$. For the first assertion, sum $`1/d`$ over larger $`z`$-smooth divisors, inserting $`(d/x^{1/5})^{1/\log z}`$. The bound is $`\exp(-L^2/5+O(L))`$ by the Euler product. For the second, put $`b=\sqrt L`$. The mean of $`b^{\Omega(m;Cx)-\Omega(m;z)}`$ is at most a constant times

```math
 \prod_{z\lt p\le Cx}(1-b/p)^{-1}
 \le \exp(O(\sqrt L\log L)).
```

Indeed, sum over all divisors supported above $`z`$, including the entire large part. Markov's inequality with threshold $`200L/\log L`$ on the count suffices. The exceptional terms in (6) contribute $`O(xe^{-10L})`$ by Cauchy–Schwarz, since $`\sum_{m\le Cx}\tau(m)^4\ll x(1+\log x)^{15}`$. For this last bound, $`\tau^4`$ is bounded by the ordered 16-factor divisor function, checked on prime powers using $`(k+1)^4\le\binom{k+15}{15}`$ by induction. Sum over the first 15 factors. The large parts on the remaining terms cost only $`\exp(o(L))`$.

Fix the two small parts $`d_1,d_2\le x^{1/5}`$. The divisibilities put $`n`$ in one class modulo $`[d_1,d_2]`$, the lcm, if $`\gcd(d_1,d_2)\mid s`$. Otherwise there are no terms. At primes $`p\le z`$ not dividing $`2sd_1d_2`$ we must avoid two classes. The count is at most

```math
 \frac{Cx}{[d_1,d_2]}\exp(-2L+o(L)) + x^{o(1)} .
```

Indeed, truncate inclusion-exclusion at the next even integer above $`50L`$. The main sum differs from the full product by at most $`\sum_{j>50L}(2L+O(1))^j/j!\ll e^{-10L}`$, and the total floor error is at most $`(2z)^{O(L)}`$. The primes dividing any nonzero integer of size $`x^{O(1)}`$ have reciprocal sum $`O(\log L)`$, by splitting at $`(\log x)^2`$. This also explains why excluding the indicated primes changes the exponent by $`o(L)`$.

Sum with weights $`f_1(d_1)f_2(d_2)`$. The floor errors total $`x^{2/5+o(1)}`$. For the main sum extend the small parts to all powers of primes up to $`z`$. At $`p\nmid s`$ the local factor is at most $`1+(f_1(p)+f_2(p))/p+O(p^{-2})`$. At $`p\mid s`$ the bound $`1+O(1/p)`$ follows by summing $`(j+1)(k+1)p^{-\max(j,k)}`$ for $`j+k>0`$. This proves (6).

## 4. Scales and prime weights

Call a tuple regular when all its entries satisfy (5). We will prove that for all sufficiently large dyadic $`M`$, uniformly in $`N`$, the number of regular tuples of the fixed type in

```math
 M\le\log\max_v T_v\lt 2M
 \tag{7}
```

is at most $`NM^{-1/500}`$. This gives Theorem 1. Indeed the dyadic tail is summable, so we can hit each remaining large relation by one deletion. The earlier exceptional proportions can all be made arbitrarily small.

Group each $`1+\log T_v`$ and $`\min(1+\log g,M)`$ into dyadic intervals $`[H,2H)`$. This costs $`M^{o(1)}`$ groups in total. If the bound fails, take a sequence of groups of size at least $`NM^{-1/500-o(1)}`$ with $`M\to\infty`$. Pass to a subsequence on which $`\log H/\log M`$ has a limit for each label, writing these limits as $`a_v`$ and $`a_g`$. They lie in $`[0,1]`$ and $`\max_v a_v=1`$. In particular $`e^M\le N`$ eventually by (4).

Use a scale variable $`0\lt s\lt1`$. A vertex is active if $`s\lt a_v`$. Assign each leaf a bounded nonnegative step function $`w_i(s)`$, to be specified in Section 6. Put

```math
 W=\sum_i w_i,\qquad q_g=e^{-W},\qquad
 q_{v,d}=\exp\left(-\sum_{i\notin A(v,d)}w_i\right).
 \tag{8}
```

For any such $`q`$, let $`\rho_q`$ be completely multiplicative with $`\rho_q(p)=q(\lambda(p)/\log M)`$ for $`0\lt\lambda(p)\lt\log M`$, and value one at other primes. Endpoint choices have no effect on exponents. Use subscripts $`g`$ and $`v,d`$ on $`\rho`$ to match (8). For regular tuples,

```math
 1\le M^{\int_0^1 W(s)\,ds+o(1)}
       \rho_g(g)\prod_{v,d}\rho_{v,d}(F_{v,d}/h_d).
 \tag{9}
```

Indeed, for each interval of the step functions the number of prime factors of each $`n_i`$ in that interval is its length times $`\log M`$, up to $`o(\log M)`$, by subtraction in (5). One may take prime intervals half-open and use one-sided limits in (5). Apply (4), whose fixed constants alter the logarithm by $`O(1)`$.

We record how the estimates will be used. If $`\lambda(X)/\log M\to a\in[0,1]`$, the Euler product gives

```math
 \sum_{d\le X}\frac{\rho_q(d)}d
 \le M^{\int_0^a q(s)\,ds+o(1)} .
 \tag{10}
```

On a dyadic interval at $`X`$ the corresponding bound is $`M^{\int_0^a(q-1)\,ds+o(1)}`$ by (6) with the other function one. At $`a=0`$ trivial divisor bounds on average suffice. Consequently a restriction of $`\log d`$ to any interval of length $`O(M^{b+o(1)})`$, $`0\le b\le a`$, in (10) gives the upper bound

```math
 M^{\int_0^b q(s)\,ds+o(1)} .
 \tag{11}
```

For $`\log d\le M^b`$ use (10), and above it use the dyadic estimate on $`O(1+M^{b+o(1)})`$ intervals, since $`q\le1`$. If throughout the interval $`\lambda(d)/\log M=a+o(1)`$, the saving over (10) is the full exponent $`a-b`$. These bounds are uniform on the indicated ranges, either by (6) or by taking a further converging subsequence of any offending dyadic scales.

For fixed tree data the sum of $`\rho_g(g)`$ over allowed multipliers is at most

```math
 \frac NQ M^{-\int_0^{a_g}(1-q_g(s))\,ds+o(1)} .
 \tag{12}
```

Use $`g\asymp N/Q`$ and the one-function estimate. If $`\log(CN/Q)>M^2`$, where $`C`$ is a fixed upper-bound constant, all relevant primes are at most $`e^M`$ and $`a_g=1`$. In this case bound $`\rho_g(g)`$ by $`\prod_{p\mid g}\big(1-(1-\rho_g(p))\big)`$ and use the same even inclusion-exclusion truncation as in (6) for its mean up to $`CN/Q`$. The floor error is at most $`\exp(O(M\log M))`$ before dividing by the interval size, and the main Euler product has the exponent in (12). This avoids an error depending on an unbounded ratio of logarithms. If $`a_g\lt1`$ we also retain

```math
 \log Q=\log N+O(M^{a_g+o(1)}).
 \tag{13}
```

## 5. Summing the tree

After (9) and (12) we need to sum

```math
 \frac{\prod_e h_e}{\prod_v T_v^2}
 \prod_{v,d}\rho_{v,d}(F_{v,d}/h_d)
 \tag{14}
```

over the triples of positive integers at the vertices, the largest being the sum of the other two, with the stated comparability, scale and localization conditions. We may allow any common divisor $`h_e`$ of the two numbers at an edge. The original tuple is determined by the data and $`g`$ via (4), so relaxing conditions can only increase the count. In particular we keep the exact additions within vertices but can drop all coprimality conditions.

At scale $`s`$ let $`t`$ be the number of active vertices and $`E`$ the number of edges between them. Define

```math
 D(s)=t+E-\sum_{v\ \mathrm{active}}\sum_d(1-q_{v,d}(s)).
 \tag{15}
```

For the sum of (14) we prove an upper bound $`M^{\int_0^1(D-L)\,ds+o(1)}`$ where $`L`$ is a saving for (13). It is zero when $`s\lt a_g`$. Ignore the finitely many endpoints.

If there are at least two internal vertices, leave an adjacent pair until last. Take a largest-scale vertex and the second largest if adjacent, otherwise the largest and any neighbor. Fix a linear order breaking ties. Repeatedly remove a vertex of internal degree one outside that pair, directing it toward its remaining neighbor. With a single vertex no peeling is needed. For $`s>a_g`$ the saving is as follows.

* If the first active vertex in this removal order is peeled and its remaining neighbor is active, use $`L(s)=q_{v,d}(s)`$, with $`d`$ the direction to that neighbor.
* In every other case use $`L(s)=1`$. This includes the case where all active vertices belong to the final pair.

### Removing one vertex

Suppose $`v`$ is to be removed and $`w`$ is its remaining neighbor. At $`v`$ fix the number $`F=F_{v,vw}`$, comparable to $`T_v`$. The other two numbers take the forms $`n,|F\pm n|`$ in a bounded interval of size $`O(F)`$. A direction to a leaf has weight $`\rho_{v,d}(n)`$. A direction to an already removed vertex $`u`$ will have weight bounded, apart from powers of $`M`$ already accounted for, by the multiplicative function

```math
 \sum_{\substack{h\mid n\\p\mid h\ \Rightarrow\ p\le Z_u}}
       \rho_{v,d}(n/h),
 \qquad Z_u=\exp(2H_u).
 \tag{16}
```

Here $`H_u`$ is the dyadic lower endpoint for $`1+\log T_u`$. This function is bounded by $`\tau(n)`$ and at a prime its value is $`\rho_{v,d}(p)+\mathbf1_{p\le Z_u}`$.

By (6), summation in those two directions gives at most $`F`$ times a power of $`M`$ with exponent

```math
 \sum_{d\ne vw}\int_0^{a_v}(q_{v,d}-1)\,ds
 +\sum_{u\ \mathrm{removed\ neighbor}}\min(a_u,a_v)+o(1).
 \tag{17}
```

For $`a_v=0`$ the same bound follows from Cauchy–Schwarz and the elementary divisor moment bound. Each minimum contributes one edge to (15) exactly while both ends are active.

Write $`F=h d'`$ for the common divisor $`h`$ on the edge to $`w`$. Hold fixed all remaining data including $`F_{w,wv}`$. For each $`h\mid F_{w,wv}`$ the preceding factor $`F`$, together with $`h/T_v^2`$, leaves at most a constant times

```math
 \sum_{d'\le Z_v}\frac{\rho_{v,vw}(d')}{d'}.
```

Without localization (10) gives exponent $`\int_0^{a_v}q_{v,vw}\,ds`$. This is the vertex term $`a_v`$ in (15) less the cost of its last direction. Summing over $`h`$ with the opposite quotient weight gives (16) at $`w`$, since $`h\le F\le Z_v`$. This proves the induction for the unrestricted sum.

For the sharper estimate let $`b`$ be the maximum of $`a_g`$ and the exponents of the vertices already removed. In (13) the removed factors can have changed the logarithm of the remaining product by at most $`O(M^{b+o(1)})`$. This follows directly from $`h\le T_u`$ at the removed end of each deleted edge. When $`b\ge a_v`$ no extra estimate is needed. When $`b\lt a_v`$, the contribution at this step is

```math
 2\log T_v-\log h=\log h+2\log d'+O(1).
```

Thus for fixed remaining data and $`h`$, $`\log d'`$ is confined to an interval of length $`O(M^{b+o(1)})`$. The possible bounded variation of $`T_v/F`$ causes only a bounded enlargement. This interval may be imposed **before** the two-form bound, so (11) applies. More explicitly, one first enlarges to every value of the facing number for which the interval condition can hold, and then drops the condition on the other two numbers. It saves at least $`\int_b^{a_v}q_{v,vw}\,ds`$. If $`a_w\lt a_v`$, then $`h\le T_w`$ forces $`\lambda(d')/\log M=a_v+o(1)`$ throughout the allowed range. We save the full $`a_v-b`$ in that case. We may now enlarge the tolerance to exponent $`\max(b,a_v)`$ for the next step. The new saving concerns precisely those scales above $`a_g`$ where $`v`$ is the first active vertex removed, and covers at least the stated $`L`$ there.

### The final pair

Write the two facing numbers as $`hd,hj`$. Apply (17) to the other two directions at each end, keeping the facing numbers fixed. There remains, up to constant factors,

```math
 \sum_{h,d,j}\frac{\rho_1(d)\rho_2(j)}{hdj}.
```

Here $`\rho_1,\rho_2`$ correspond to the facing directions, and $`hd,hj`$ are in the size ranges of the two vertices up to constant factors. The unrestricted bound uses (10) twice and a harmonic sum for $`h`$, with exponent the smaller of the two vertex exponents. This is exactly the rest of (15).

Let $`a`$ be the larger of the last two exponents, and $`b`$ the tolerance exponent on reaching this pair. When $`b\lt a`$,

```math
 3\log h+2\log d+2\log j=\log N+O(M^{b+o(1)}).
```

At least one of $`h,d,j`$ has $`\lambda`$-value $`(a+o(1))\log M`$, since the larger facing number has that property. Split by a largest variable, fix the other two, and use the full saving $`a-b`$ from (11) on this one, allowing $`q=1`$ for $`h`$. Its unrestricted upper scale has exponent $`a`$ whenever it can be largest. With just one internal vertex, fix any one direction, apply (6) to the other two, and use (10) on the fixed direction. The same full saving follows from (13) because $`Q=T_v^2`$. This proves the bound for (14).

## 6. A negative total exponent at every scale

Adding (9), (12) and the tree sum, it is enough to have, away from endpoints,

```math
 \sum_{v\ \mathrm{active}}\sum_d(1-q_{v,d})
 -t-E-W+\mathbf1_{s\lt a_g}(1-e^{-W})+L
 \ge 1/200.
 \tag{18}
```

Indeed this yields at most $`NM^{-1/200+o(1)}`$ tuples in the group, contradicting its choice. The weights can be fixed independently between the finitely many scale endpoints.

Take the minimal subtree spanning the active vertices, just one point if $`t=1`$. In each direction from an active vertex leading out of this subtree choose one leaf and give it weight $`1/2`$. All other weights are zero. Such directions are disjoint. Write $`b`$ now for the number of inactive degree-three vertices of the spanning subtree. The number of chosen leaves is

```math
 m=t+2+b,\qquad W=m/2,\qquad E\le t-1-b .
```

For the count, suppress inactive degree-two vertices. The resulting tree has $`t+b`$ vertices and the degree sum on the active ones is $`2(t+b-1)-3b`$. For the inequality, in the original spanning tree each inactive vertex has degree at least two. Each connected component of inactive vertices with $`j`$ branch vertices has $`2+j`$ attachments to active vertices by degree summation. Thus the active forest has at least $`1+b`$ components. These assertions include $`t=1`$.

Every direction at an active vertex contains a chosen leaf. If it leads into the subtree, continue to a terminal active vertex. If the three counts by direction at the given vertex are $`k_1,k_2,k_3`$, the three $`q`$'s are $`\exp(-(m-k_i)/2)`$. Their sum is at most $`2e^{-(m-1)/2}+e^{-1}`$, by convexity with $`k_i\ge1`$ and sum $`m`$.

The last two terms of (18) together contribute at least $`e^{-1}`$. Indeed, if $`s\lt a_g`$ they give $`1-e^{-m/2}`$. Otherwise, in the peeling case where the next neighbor is active, the first active vertex removed has only that one direction leading to other active vertices. Its other two directions each received one leaf, so its saving is $`e^{-1}`$. In all other cases the saving is one.

For $`t\ge4`$ the left side of (18) is therefore at least

```math
 t\left(\frac12-e^{-1}-2e^{-(t+1)/2}\right)+e^{-1}+b/2.
```

This is greater than $`0.23`$ at four and greater than $`0.36`$ from five onward. The same bound exceeds $`0.44`$ if $`t=3`$ and $`b\ge1`$. For $`t=3,b=0`$ the two ends have direction counts $`1,1,3`$ and the middle has $`1,2,2`$, even if edges have been subdivided. Using $`E\le2`$, the lower bound becomes

```math
 9-5e^{-2}-2e^{-1}-2e^{-3/2}-5-5/2+e^{-1}
 \gt 0.009.
```

If $`t=2`$ and the vertices are adjacent, they are the two highest and were reserved for the final sum. If nonadjacent, the first can only be removed toward an inactive vertex or in the final sum. For $`t=1,2`$ the last two terms of (18) thus give at least $`1-e^{-m/2}`$. The respective lower bounds are

```math
 3(1-e^{-1})-1-3/2+1-e^{-3/2}\gt0.17,
 \qquad
 4(1-e^{-3/2})+2(1-e^{-1})-3-2+1-e^{-2}\gt0.23 .
```

All inequalities follow, for example, by alternating Taylor bounds for $`e^{-1/2}`$ through degrees nine and ten. This completes the proof.

## Remaining case

With three summands, crossing already permits two distinct two-against-two splits. The edge representation (3) used compatible splits to isolate a common divisor on each link between the three-term identities. It supplies no such decomposition for crossing splits. The argument gives no interchange of the limits in (2) and no numerical evaluation of $`C`$.
