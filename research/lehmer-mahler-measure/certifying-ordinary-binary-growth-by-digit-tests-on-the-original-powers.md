# Certifying ordinary binary growth by digit tests on the original powers

Fix $`C,\kappa>0`$, let $`n=\lceil C\ln p\rceil`$, and suppose $`x\in\mathbb F_p^\times`$ has order at least $`\kappa n`$. For independent fair bits $`\xi_i`$ put $`E=-\ln\max_y\Pr(\sum_{i<n}\xi_i x^i=y)`$, with indices starting at zero. A set of sites passes the $`D`$-digit test if all sums using digits $`0,\ldots,D-1`$ on those sites are distinct. All tests below use the original positions $`0,\ldots,n-1`$.

Let $`F_n=(\ln n/\ln\ln n)^3`$. Fix $`0<\epsilon<1`$ and take $`r`$ to be the least power of two at least $`A_\epsilon F_n`$, with $`A_\epsilon`$ sufficiently large. At **every sufficiently large prime**, at least one of these two conclusions holds.

1. $`E>c_{C,\kappa}n\ln\ln n/\ln n`$.
2. For some power of two $`e\le n`$, partition the positions into $`r`$ classes $`J_a(e,r)=\{0\le i<n:\lfloor i/e\rfloor\equiv a\pmod r\}`$. Every subset of every class contains a subset of relative size at least $`1-\epsilon`$ passing the binary test.

Test the full classes of the $`1+\lfloor\log_2 n\rfloor`$ possible layouts. If every layout has a class that loses more than an $`\epsilon`$ fraction, the first bound holds. In the second case one class supplies at least $`(1-\epsilon)n/r`$ ordinary independent bits. A test is a finite enumeration. The digit estimate below uses **all** classes at once. In the small-$`E`$ case it can certify $`(1-o(1))nH`$ from the finite list, where $`H`$ is the logarithmic Mahler measure of the exact algebraic lift defined below.

## From colored digit boxes to ordinary bits

Partition any list in a finite abelian group into $`r\ge2`$ classes. Suppose $`m_a`$ sites of class $`a`$ pass the $`D`$-digit test, $`D\ge2`$. With $`k=2\lfloor r/2\rfloor`$ put

```math
 B_{k,D}=\frac1D\sum_{j=0}^{D-1}\cos^k\left(\frac{\pi j}{D}\right),
 \qquad
 E\ \ge\ \frac{\sum_a m_a}{r}\ln\frac1{B_{k,D}} .                    \tag{1}
```

For every even $`r`$ and every $`D`$, equality holds for $`r`$ copies of a basis of $`(\mathbb Z/D\mathbb Z)^m`$, with one basis per class. Each coordinate is an independent binomial modulo $`D`$ and its largest atom is $`B_{r,D}`$. Also $`B_{k,D}\le\min(1,D^{-1}+\sqrt{2/(\pi k)})`$, by $`|\cos(\pi v)|\le\exp(-\pi^2\|v\|_{\mathbb R/\mathbb Z}^2/2)`$ and comparison of the resulting decreasing Gaussian sum with its integral.

Fourier inversion bounds any atom by the average product of the moduli of the bit transforms. Discard unselected factors and apply Hölder with exponent $`r`$ over the classes. Replacing the $`r`$th power of each factor by its $`k`$th power increases the product. At a character phase $`v`$, $`|\cos(\pi v)|^k`$ is the transform of a centered $`\mathrm{Bin}(k,1/2)`$ coefficient. Thus the average for a class is bounded by the return probability for independent centered binomial coefficients on its selected sites.

Let $`u_j`$ be the mass function of this centered binomial on the integers. Cover it by nonnegative multiples $`c_j`$ of the indicators of intervals $`[j,j+D-1]`$. Starting at its left endpoint, choose $`c_j=\max(0,u_j-\sum_{j-D<i<j}c_i)`$. The cumulative cost satisfies $`C_j=\max(C_{j-1},u_j+C_{j-D})`$, with initial values zero. This is precisely the recurrence for the largest total mass on a subset of $`(-\infty,j]`$ whose sites are spaced at least $`D`$ apart. For the full symmetric unimodal $`u`$, this largest total is the maximum mass of one residue class modulo $`D`$. Indeed, keep the nearest selected positions $`a\le0<b`$ on the two sides of the mode (add zero-mass positions if a side is empty). Move them toward the mode to positions $`a'\ge a`$ and $`b'\le b`$ with $`a'\le0<b'`$ and $`b'-a'=D`$. Compact all sites to their left and right to successive positions on this progression. All selected positions move weakly toward the mode, so their total mass can only increase. The central residue class is a maximizer, because the binomial law modulo the radix has nonnegative Fourier coefficients $`\cos^k(\pi j/D)`$. Its mass is $`B_{k,D}`$.

Tensor the interval cover over the $`m_a`$ sites. Each product of intervals contains at most one coefficient vector hitting any given target by injectivity of the $`D`$-digit box. Therefore the return probability is at most $`(\sum_j c_j)^{m_a}=B_{k,D}^{m_a}`$. Hölder proves (1), also for empty classes.

## Transferring digit tests at every prime

Write $`c=c_{C,\kappa}`$. If $`E\le cn\ln\ln n/\ln n`$, the observed-atom lift supplies a monic unit polynomial marked at $`x`$, with a root $`\alpha`$, degree $`d`$, and $`H=\ln M(\alpha)`$ satisfying

```math
 d\ll_C\frac{E}{\ln(2+n/E)},\qquad H\ll_C E/n .                       \tag{2}
```

The cyclotomic alternative in that result would give $`E\gg_C\min(n,\mathop{\mathrm{ord}}(x))`$, which exceeds this threshold for large $`p`$. Thus $`H>0`$. On decreasing $`c`$, (2) gives $`2d\ln n+nH<\ln p`$ uniformly, since the denominator in (2) is at least $`(1/2)\ln\ln n`$ for large $`n`$ and $`n/\ln p\to C`$. If an integer polynomial $`G`$ of degree below $`n`$, with coefficients of modulus below $`D\le n`$, vanishes at $`x`$ but not at $`\alpha`$, its nonzero norm is divisible by $`p`$. The product over conjugates is at most $`(nD)^d e^{(n-1)H}<p`$. Native zeros reduce to zero by the marking. Hence **all** such digit differences transfer in both directions, simultaneously. Dobrowolski's theorem and the finitely many small degrees give $`H\gg 1/F_n`$ since $`d\le n`$. [Observed-atom lift and norm inequality](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom). [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

For every dyadic $`r\ge1`$ there is a dyadic $`t=er`$ with $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^t)]\le d`$. Starting at $`t=1`$, doubling $`t`$ either leaves the relative degree unchanged or doubles it. Thus $`t/e`$ stays put or doubles, and is unbounded. The unit $`\beta=\alpha^t`$ satisfies $`\ln M(\beta)=rH`$ by counting embeddings. A sum on class $`a`$, where $`0\le a<r`$, has the form

```math
      \alpha^{ae}\sum_{b=0}^{e-1}\alpha^b G_b(\beta).                  \tag{3}
```

Here $`G_b`$ uses the positions $`ae+b+tl<n`$ with $`l\ge0`$. The powers $`1,\ldots,\alpha^{e-1}`$ are independent over $`\mathbb Q(\beta)`$. Consequently digit tests on these individual streams combine into one injective digit box in this class. Equation (1) combines the classes without requiring their joint digit box to inject.

## Erasing sites for an arbitrary digit alphabet

For any algebraic unit $`\beta`$, put $`M=M(\beta)`$. For any finite set of exponents $`U`$ and integer $`D\ge2`$, write $`V=M/(D-1)`$. If $`V\ge2`$, some subset passes the $`D`$-digit test and omits a fraction at most

```math
                     O\big((1+\ln V)/V^2\big).                         \tag{4}
```

Here is a proof uniform in the degree and the exponents. Put $`l=|U|>0`$ and let $`\Lambda`$ be the lattice of integer polynomials supported on $`U`$ vanishing at $`\beta`$. Let $`P`$ be the monic minimal polynomial of $`\beta`$, and $`\vartheta(s)=\sum_{j\in\mathbb Z}e^{-sj^2}`$. For every $`a>0`$,

```math
                 \sum_{G\in\Lambda}e^{-a\|G\|_2^2}
                         \le\vartheta(aM^2)^l.                          \tag{5}
```

Reflect the roots of $`P`$ inside the unit circle, replacing each factor $`z-\gamma`$ there by $`1-\bar\gamma z`$. The resulting polynomial $`B`$ has $`|B(0)|=M`$ and the same boundary modulus as $`P`$. Write $`G=PQ`$ with integral $`Q`$. Choose an integral basis of the cofactor lattice in increasing order of its first nonzero coefficient positions, with nonzero integer pivots. By Parseval, $`\|PQ\|_2=\|BQ\|_2`$. Retain the pivot coefficients of $`BQ`$ in its squared norm. Summing the integer basis coordinates in reverse order gives a factor at most $`\vartheta(aM^2)`$ at each pivot because the spacing is at least $`M`$, and a shifted Gaussian sum is largest at shift zero by Poisson summation. There are at most $`l`$ pivots. Rank zero gives the same bound.

For $`0<z<1`$, sum $`z^{|\mathrm{supp}(G)|}`$ over the relations $`G`$ with coefficients of modulus at most $`D-1`$, including zero. At $`z=e^{-a(D-1)^2}`$ this sum is at most (5). Let $`b`$ be the largest fraction passing the test and retain sites independently with probability $`v<z`$. A maximal disjoint collection of nonzero bounded-coefficient relations on the retained sites leaves at most $`bl`$ uncovered, and the sum of the collection is again a bounded-coefficient relation. Weight each supported relation by $`(z/v)^{|\mathrm{supp}(G)|}`$ and take expectations. The generating sum is at least $`(1-v+z)^l(v/z)^{bl}`$. If $`b<z`$, taking $`v=b(1+z)/(1+b)`$ gives log lower bound per site at least $`(z-b)^2/4`$ by the second derivative $`1/[b(1+b)]\ge1/2`$. Thus $`b\ge z-2\sqrt{\ln\vartheta(aM^2)}`$. A single site is injective in characteristic zero, so $`b>0`$. Set $`a=(4\ln V+2)/M^2`$ and use $`\ln\vartheta(u)\le2/(e^u-1)`$ to get (4). An empty stream needs no erasures.

## Choosing the radix and its weight

For the binary alternative above put $`D=2`$. Then (2) and Dobrowolski give $`rH\gg A_\epsilon`$ for the prescribed $`r`$, so (4) discards at most an $`\epsilon`$ fraction in each stream, including after restriction to any submask. Equations (2)–(3) transfer the conclusion to the finite field. If the native source is specified, $`r\asymp_\epsilon 1/H`$ suffices as $`H\downarrow0`$. To see sharpness for fixed sources at growing widths, observe that any such coloring contains at least $`(1-\epsilon)n/r`$ independent sites in one class. The native binary support has size at most $`O_\alpha((1+n)^d)e^{nH}`$, by counting lattice points of $`\mathbb Z[\alpha]`$ in its conjugate-coordinate box with side lengths $`O_\alpha(n\max(1,|\sigma\alpha|^{n-1}))`$. The same upper bound holds upon reduction. Therefore $`r\ge(1-\epsilon)\ln2/(H+o_\alpha(1))`$.

In the small-$`E`$ case (2) gives $`H=o(1)`$ uniformly. Choose the least dyadic $`r`$ with $`rH\ge\tfrac1{10}\ln(1/H)`$ and set $`h=rH`$, $`D=\lfloor e^h/h\rfloor`$. For large $`n`$ we have $`D\ge2`$, $`h<\tfrac15\ln(1/H)`$, $`D=o(\sqrt r)`$, and $`D\le n`$ by Dobrowolski. In (4) we have $`V\ge h`$, so the surviving counts in the $`r`$ classes sum to $`(1-O(\ln h/h^2))n`$. Moreover $`B_{k,D}\le (1+o(1))/D`$ and $`\ln D=h-\ln h+o(1)`$. The computed right side of (1) is therefore at least

```math
                          nH\left(1-O\left(\frac{\ln\ln(1/H)}{\ln(1/H)}\right)\right).        \tag{6}
```

The error terms in (6) tend to zero with $`H`$, independently of the signature and degree. The parameters can be found by enumeration over dyadic $`r,e\le n`$ and $`2\le D\le n`$ since the successful $`r`$ is $`O(F_n\ln(2F_n))`$. The same search also sees the degree. Take the least dyadic $`r\ge n/d`$. For large $`n`$ it is at most $`n`$ since (2) and $`H\to0`$ force $`d\to\infty`$. Each stream in (3) then has at most $`\lceil n/(er)\rceil\le d/e=\deg\beta`$ consecutive sites, so its full $`n`$-digit test passes. The right side of (1) is at least $`(n/r)(\tfrac12\ln r-O(1))\gg d\ln(n/d)`$. The measure and the degree estimates can use different layouts. Both are lower bounds on the min-entropy of the same ordinary binary sum, and hence on its log support.

## Using ordinary residue classes alone

The layouts may also use single residue classes modulo a prime $`l`$. Call $`l`$ exceptional for the lift if $`[\mathbb Q(\alpha):\mathbb Q(\alpha^l)]>1`$. Then

```math
                   \prod_{l\ {\mathrm{exceptional}}}(l-1)\le d^2.           \tag{7}
```

Indeed a relative degree equal to $`l`$ gives $`l\mid d`$. For a relative degree $`1<f<l`$, the relative norm of $`\alpha`$ is $`\alpha^f\xi`$ with $`\xi^l=1`$. Use integers $`u,v`$ with $`uf+vl=1`$. The product of the $`u`$th power of the norm and $`(\alpha^l)^v`$ is $`\alpha\xi^u`$ and belongs to $`\mathbb Q(\alpha^l)`$. Hence $`\mathbb Q(\alpha)`$ contains an $`l`$th root of unity distinct from one, since otherwise the smaller field contains $`\alpha`$. The compositum of these distinct prime cyclotomic fields has degree $`\prod(l-1)\le d`$. The product of the distinct primes in the full-degree case is at most $`d`$, which proves (7).

For every other prime we have $`\ln M(\alpha^l)=lH`$. Thus every individual residue class modulo $`l`$ in the original window satisfies (4) with $`V=e^{lH}/(D-1)`$ whenever $`V\ge2`$, also after restriction. For the binary alternative, any prescribed menu of primes $`l\ge A_\epsilon F_n`$ with $`\prod(l-1)>n^2`$ must contain a successful layout. In $`[A_\epsilon F_n,2A_\epsilon F_n]`$ the proportion successful tends to one by (7) and the prime number theorem.

For the weighted estimate (6) take $`U=\ln(1/H)/(10H)`$ and use primes in $`[U,2U]`$. Estimate (2) and the small-$`E`$ hypothesis give $`U\gg_C c^{-1}\ln n`$ for sufficiently large $`n`$. The interval contains $`(1+o(1))U/\ln U`$ primes, and at most $`2\ln n/\ln(U-1)`$ can be exceptional. Taking $`c`$ smaller at the outset ensures at least half the primes work. For each of them put $`h=lH`$ and $`D=\lfloor e^h/h\rfloor`$ and apply (1) with $`r=l`$. The same inequalities proving (6) hold, including for odd $`r`$. This gives (6) from ordinary progressions sharing one prime stride, with each bit still taken from the original binary word.
