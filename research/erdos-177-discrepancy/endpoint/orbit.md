# The full orbit with primitive terminal vectors

[Vector theorem](README.md) · [Minor arcs](minor.md) · [Major arcs](major.md) · [Use of the estimates](trim.md)

We use the circle method to count continued fractions by a linear combination of **two** successive denominators. The coefficients will vary in size. Constants below can depend on the fixed alphabet and smooth function.

## Words and mass

Fix a sufficiently large integer $`A`$. Write

```math
 f_a=\begin{pmatrix}0&1\\1&a\end{pmatrix},
 \quad 1\le a\le A,\qquad
 \Gamma=\langle f_a f_b:1\le a,b\le A\rangle^+ .
```

Include the identity. Matrix action on slopes is by fractional linear maps, so $`f_a x=1/(a+x)`$. Length counts **pairs** of digits. Let $`N(g)=g_{22}`$. For each nonempty word all entries are positive and comparable to $`N(g)`$, with the bottom right entry largest. Indeed ratios of rows are controlled by the first digit and ratios of columns by the last. For all words,

```math
 N(g)N(h)\le N(gh)\le 2N(g)N(h).
```

Every new pair increases $`N`$ by a factor between $`2`$ and a constant $`D_A`$. The image $`g[0,1]`$ has length in $`[1/(2N(g)^2),1/N(g)^2]`$ by the determinant formula. Incomparable words have disjoint interval interiors. Irrational points with all digits at most $`A`$ form a compact set $`F`$, coded uniquely by infinite words. Write $`[g]=g F`$. Every tail lies in

```math
 I_0=[1/(A+1),(A+1)/(A+2)]\subset (0,1).
```

There is a probability $`\nu`$ on $`F`$ and a number $`\delta=\dim_H F`$ such that

```math
 \nu([g])\asymp N(g)^{-2\delta},
 \qquad \nu(J)\ll |J|^\delta \quad\text{for every interval }J.
 \tag{1}
```

Here is an elementary construction with the needed control of $`\delta`$. Put $`Z_k(s)=\sum_{|g|=k}N(g)^{-2s}`$. For $`s\in[0,1]`$, the product inequalities put $`Z_{j+k}`$ between $`2^{-2s}Z_j Z_k`$ and $`Z_j Z_k`$. Thus $`P(s)=\lim k^{-1}\log Z_k(s)`$ exists by subadditivity, and $`1\le Z_k(s)e^{-kP(s)}\le2^{2s}`$ by taking multiples of $`k`$. The bounds $`2^k\le N(g)\le D_A^k`$ give continuity and strict decrease. We have $`P(0)>0`$, and $`P(1)\le0`$ by disjointness and the interval lengths. At the zero $`s=\delta`$ take a weak limit of probabilities giving words of length $`k`$ weights proportional to $`N(g)^{-2\delta}`$, completing with a constant tail. Cylinders are relatively clopen. The product and partition sum bounds give the first estimate in (1).

Stop each branch when $`N`$ first reaches $`H\ge2`$. The disjoint cylinders in this partition have masses comparable to $`H^{-2\delta}`$. Their intervals have lengths comparable to $`H^{-2}`$ with disjoint interiors. Taking $`H=|J|^{-1/2}`$ for short intervals gives the second estimate in (1). The upper cover by the stopped intervals and the lower mass estimate for arbitrary covers now identify the dimension. Moreover $`\delta\to1`$ as $`A\to\infty`$. For the infinite alphabet the intervals at any fixed length cover all irrationals in $`(0,1)`$. The sum of $`N(g)^{-2}`$ at that length is therefore at least one. For any $`s<1`$, choose $`k`$ with $`2^{2k(1-s)}>4`$ and then truncate the alphabet so $`Z_k(s)>4`$. This gives $`P(s)>0`$. Fix

```math
 0\le 1-\delta<10^{-7}.
 \tag{2}
```

We will repeatedly use the bound $`O(H^{2\delta})`$ for the number of words with $`N(g)\asymp H`$ in a fixed multiplicative interval. It follows either by summing (1) or from the stopping rule, since each infinite branch can have only boundedly many prefixes in such a range.

## The estimates

Let $`V\ge1`$, $`V\le X^{1/20}`$, $`X`$ sufficiently large and real. Use

```math
 \mathcal V(V)=\{(s,t)^T\in\mathbb Z^2:0\le s\le t,\ V\le t<2V,\ \gcd(s,t)=1\},
 \qquad n(g,v)=e_2^T g v ,
```

where $`e_2=(0,1)^T`$. Fix a nonnegative smooth $`\Phi`$ supported in $`(1/2,3)`$ and equal to one on $`[1,2]`$. Define

```math
 S(\theta)=\sum_{v\in\mathcal V(V)}\sum_{g\in\Gamma}
       \Phi(n(g,v)/X)e(\theta n(g,v)),\qquad
 M=V^2(X/V)^{2\delta}.
```

The sum has $`O(M)`$ nonzero terms since $`n\asymp N(g)V`$. Put $`r(n)`$ equal to its coefficient of $`e(n\theta)`$. For $`X\le n\le 2X`$ this is an unweighted count. The following are the exact upper estimates needed. Write $`x_+=\max(x,0)`$.

**Orbit estimates.** With an absolute choice of exponents, there is a constant $`C`$ such that for each fixed $`D>0`$

```math
 \sum_{X\le n\le 2X}(r(n)-CM/X)_+\ll_D M(\log X)^{-D}.
 \tag{3}
```

For $`2\le T\le X^{1/20}`$, increasing $`C`$ if necessary,

```math
 \sum_{X\le n\le 2X}(r(n)-CT^{99/100}M/X)_+
 \ll M T^{-1-1/25}.
 \tag{4}
```

These bounds are uniform in $`V`$. Estimate (3) will be used only with fixed $`D`$.

## From arc estimates to excess counts

For $`2\le U\le X^{1/100}`$ take $`\mathfrak M(U)`$ to be the disjoint arcs

```math
 \theta=a/q+\beta,\qquad q\le U,\quad (a,q)=1,\quad |\beta|\le U/X
```

on the circle, one per reduced residue. Write $`r_U(n)`$ for the Fourier coefficient of $`S`$ restricted to these arcs. It is real by symmetry. The [minor arc bound](minor.md) and Parseval give

```math
 \sum_{n\in\mathbb Z}|r(n)-r_U(n)|^2
 \ll (M^2/X) U^{-1/4}.
 \tag{5}
```

For (4) take $`U=T^{1/5}`$ when this is at least two. The total arc length and the trivial bound for $`S`$ give $`|r_U(n)|\ll M U^3/X`$. Choose $`C`$ so this is at most $`CT^{99/100}M/(2X)`$. On the excess set we can bound the excess by $`2X|r(n)-r_U(n)|^2/(CT^{99/100}M)`$. The sum is $`O(M T^{-99/100-1/20})`$, as claimed. For bounded $`T`$ use $`\sum r(n)\ll M`$.

For (3), take $`U=(\log X)^B`$ for any fixed $`B>8D+8`$. Cauchy–Schwarz in (5) costs at most $`O(M U^{-1/8})`$ in total absolute error on $`[X,2X]`$. The [major arc calculation](major.md) bounds $`\sum_{X\le n\le2X}(r_U(n)-CM/X)_+`$ by $`O_B(M U^{-1/2})`$. This proves (3).
