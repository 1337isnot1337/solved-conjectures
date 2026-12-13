# Counting subset sums with two prescribed histograms

Fix a prime $`p`$ and a nonzero multiplier $`y`$ in the field of $`p`$ elements. Write $`S_n(y)`$ for the sums of subsets of the powers from $`1`$ through $`y^{n-1}`$. A binary word specifies one subset. Record how many selected sites lie in each residue class of positions modulo $`r`$, and also modulo $`r+1`$. These are integer counts. We prescribe both histograms before choosing the multiplier.

Put $`n=\lfloor\log_2p\rfloor`$, $`r=\lceil n/3\rceil`$ and $`w=n-2r-1`$. At every sufficiently large prime, the prescribed histograms below admit $`N=F_{w+2}`$ words, where $`F_1=F_2=1`$ are the Fibonacci numbers. For **each exact order** $`q>p^{1/3}`$ dividing $`p-1`$, the proportion of its multipliers for which fewer than $`(1-1/n)N`$ words are uniquely determined by their endpoint is at most
```math
 p^{-1/3+\sigma+o(1)},\qquad
 \sigma=\frac{\ln((1+\sqrt5)/2)}{3\ln2}=0.23141397\ldots,\qquad
 N=p^{\sigma+o(1)}.
```

The error exponent is uniform in the order. At every multiplier of the indicated orders on a density-one set of primes, the same histograms retain at least $`2^{c n(\ln\ln n/\ln n)^3}`$ endpoints for an absolute $`c>0`$. A uniform lower bound of $`p^\delta`$ for some fixed $`\delta>0`$ on this one pair of histograms is equivalent to the ordinary subset-sum criterion for Lehmer's conjecture. The theorem above leaves that bound open. [Finite-field criterion, Theorem 4 and its proof](https://arxiv.org/pdf/1810.13363#page=3)

## Which words share the prescribed counts?

More generally let $`n=2r+1+w`$ and $`1\le w\lt r`$. Prescribe the counts of the word with ones at exactly $`r,r+1,\ldots,r+w`$, with sites indexed from zero. Write its polynomial as $`B_*(T)`$. Put
```math
 P(T)=(T^r-1)(T^{r+1}-1),\qquad L(T)=P(T)/(T-1).
```
Equality of the counts means that the difference of the two word polynomials vanishes modulo both $`T^r-1`$ and $`T^{r+1}-1`$. Their monic least common multiple is $`L`$. For a word $`B(T)=\sum_{i<n} b_i T^i`$ with these counts, subtract from $`B-B_*`$ the polynomial
```math
 b_{2r} L(T)+P(T)\sum_{j=0}^{w-1}b_{2r+1+j}T^j.
```
This cancels every coefficient from degree $`2r`$ up. The remainder is divisible by $`L`$ and has degree below $`2r`$, so it is zero. At degree $`r-1`$ the coefficient of $`L`$ is $`-1`$ and no short switch contributes. Thus $`b_{2r}=0`$. Writing $`c_j=b_{2r+1+j}`$, the middle coefficients are $`1-c_{j-1}-c_j`$ for $`0\le j\le w`$, with out-of-range bits zero. The low and high coefficients are binary already. Consequently the entire set of words is
```math
 B_*(T)+P(T)\sum_{j=0}^{w-1}c_jT^j,\qquad
 c_j\in\{0,1\},\qquad c_jc_{j+1}=0\quad(0\le j\lt w-1).
```
The count $`F_{w+2}`$ follows by splitting according to the last bit. Denote the set of endpoints of the length-$`w`$ strings with no adjacent ones by $`H_w(y)`$. At any multiplier of order greater than $`r+1`$, the prescribed endpoints are an invertible affine image of $`H_w(y)`$.

## Counting collisions at a fixed order

For each ordered pair of distinct allowed strings, the difference of the free strings is a nonzero polynomial of degree at most $`w-1`$ with a coefficient equal to $`1`$ or $`-1`$. It has at most $`w-1`$ roots in the field. Summing across all multipliers, the number of ordered collisions between distinct free strings is at most $`(w-1)N(N-1)`$. At a multiplier where more than $`N/n`$ words fail unique decoding, there are more than $`N/n`$ ordered collisions. There are therefore at most $`n(w-1)(N-1)`$ such multipliers in the entire field. Dividing this number by $`\varphi(q)`$ gives the stated exception bound for each order. Indeed $`q/\varphi(q)\le1+\log_2q`$ by bounding the factor for the $`j`$-th distinct prime divisor by $`(j+1)/j`$. Finally $`w=n/3+O(1)`$.

## The worst multiplier on the same histogram

For the specified $`r=\lceil n/3\rceil`$, the difference $`s=n-3w`$ is one of $`3,5,7`$. Split the first $`3w`$ sites into three intervals of length $`w`$. On each interval the even and odd local sites give two sets of sums, each contained in a scalar multiple of $`H_w(y)`$. The remaining sites contribute at most $`2^s`$ sums. Hence at every multiplier
```math
 |H_w(y)|\le |S_n(y)|\le 2^7 |H_w(y)|^6 .
```
The lower bound on $`H_w(y)`$ at every high-order multiplier on a density-one set follows from the ordinary support bound in PR 1314. This comparison also transfers the existence of a fixed positive exponent in either direction. In the finite-field criterion, Lehmer implies the ordinary lower bound by Theorem 4(c). Conversely, if Lehmer fails, take a fixed nontorsion unit of sufficiently small measure. Lemma 5 of the same paper bounds its ordinary support at width $`n`$ by a fixed power of $`n`$ times its measure to the power $`n`$. Its degree-one reductions inherit that upper bound. Completely split primes have positive density, and the product of the nonzero norms of $`\alpha^j-1`$ for $`j\le(2X)^{1/3}`$ excludes only $`O_\alpha(X^{2/3})`$ primes from the dyad $`[X,2X)`$ to ensure the required order. This gives the converse with the order threshold used here. [Ordinary support estimate](https://github.com/sashakolpakov/solved-conjectures/blob/2f13ccb0c7c96d2f5941c1104ea36bd3446d36ab/research/lehmer-mahler-measure/independent-positions-and-the-boundary-integral-for-binary-subset-sums.md) · [Finite-field criterion and Lemma 5](https://arxiv.org/pdf/1810.13363#page=3)

## Eigenvalues near one

Use the normalized coordinate on the prescribed endpoints, so the occupied set is $`E=H_w(y)\setminus\{0\}`$. Compress the symmetric multiplication walk $`(U_y+U_y^{-1})/2`$ to functions on $`E`$, where $`U_y f(x)=f(yx)`$ on the nonzero field elements. Compression kills a step upon leaving $`E`$. For $`1\le t\le w`$, let $`h=t+1`$, assume $`q\ge2h`$ and count eigenvalues with multiplicity in the half-open interval
```math
 I_t=[\cos(\pi/h),\cos(\pi/(2h))).
```
The count $`K_t`$ satisfies
```math
 \frac{|H_{w-t+1}(y)|-1}{4h}\le K_t\le |H_w(y)|-1,\qquad
 |H_w(y)|\le |H_{w-t+1}(y)|F_{t+1}.
```
For every occupied path of length $`l`$ in vertices, its eigenangles are $`j\pi/(l+1)`$ for $`1\le j\le l`$. The count in the interval is $`\lfloor(l+1)/h\rfloor-\lfloor(l+1)/(2h)\rfloor`$, at least $`\max(0,l-t+1)/(2h)`$. A full multiplication cycle has angles $`2\pi j/q`$ and contributes $`2(\lfloor q/(2h)\rfloor-\lfloor q/(4h)\rfloor)\ge q/(4h)`$. These estimates count at least one eigenvalue per $`4h`$ consecutive windows of $`t`$ occupied vertices. Each nonzero endpoint from $`H_{w-t+1}(y)`$ starts such a window by shifting its representing word. Splitting a length-$`w`$ word after $`w-t+1`$ sites proves the second inequality. [Earlier interval count for unrestricted words](https://github.com/1337isnot1337/solved-conjectures/pull/1315)

In particular take $`t=\lceil\sqrt w\rceil`$. At each eligible exact order the same proportion of good multipliers has $`K_t=p^{\sigma+o(1)}`$. At every high-order multiplier on the density-one set the count in this shrinking interval is at least $`2^{c' n(\ln\ln n/\ln n)^3}`$, since the loss in its logarithm is $`O(\sqrt n+\ln n)`$. The matrix uses the occupied points of the constrained support. This gives an eigenvalue count there even for the exceptional multipliers.

## The Fibonacci formula for the spectrum before reduction

For comparison use the nonzero allowed word polynomials themselves as vertices. Join $`B`$ to $`TB`$ whenever both fit through width $`w`$. Every component is a path, consisting of translates of a unique polynomial with constant coefficient one. If its span is $`d`$ sites, the path has $`w-d+1`$ vertices. For $`1\le s\le w`$, there are $`F_s`$ such constant-coefficient-one polynomials of span at most $`s`$: fixing the first bit to one forces the second to zero when present. The path count in $`I_t`$ equals the number of positive odd $`j`$ with $`jh\le w-d+2`$. Summing by $`j`$ gives the exact formal count
```math
 K_t^0=\sum_{\substack{j\ge1,\ j\text{ odd}\\ j(t+1)\le w+1}}F_{w+2-j(t+1)}.
```

Define $`D_y`$ to be the number of ordered distinct pairs among **all** allowed words of width $`w+1`$ with the same endpoint. This includes pairs involving the zero word. Keep a nonzero formal vertex $`B`$ if both $`B`$ and $`TB`$ have unique evaluations in that wider dictionary. At most $`2D_y`$ formal vertices are deleted. The retained vertices have distinct nonzero images. An edge between two retained images is exactly an edge between the two words, since a modular equality between $`TB`$ and another word forces their formal equality. Deleting at most $`2D_y`$ vertices on the field side thus gives the same induced matrix. By eigenvalue interlacing, deleting $`a`$ vertices changes a count in any one half-open interval by at most $`a`$: each of the two cumulative counts changes by an amount between zero and $`a`$. Consequently, simultaneously for all the indicated intervals,
```math
 |K_t-K_t^0|\le4D_y,\qquad
 \sum_{y\in\mathbb F_p^\times}D_y\le w F_{w+3}(F_{w+3}-1).
```
The sum bound is the distinct-pair polynomial root count at width $`w+1`$.

For instance set $`T=\lfloor w/3\rfloor`$. The formal counts decrease in $`t`$ by the Fibonacci formula, and $`K_T^0=p^{2\sigma/3+o(1)}`$. In each order $`q>p^{1/3}`$, the fraction of multipliers with $`4D_y>K_T^0/n`$ is at most
```math
 \frac{4nw F_{w+3}^2}{\varphi(q)K_T^0}
 \le p^{-1/3+4\sigma/3+o(1)}=p^{-0.02478\ldots+o(1)} .
```
For every remaining multiplier, $`|K_t-K_t^0|\le K_t^0/n`$ simultaneously for $`1\le t\le T`$. This gives the count to relative accuracy even in a band at distance of order $`n^{-2}`$ from one. For the exceptional multipliers the earlier window lower bound still applies in that band: split the original sites into intervals of length at most $`w-T+1`$ and split each by parity. Each part contributes a scaled subset of $`H_{w-T+1}(y)`$, and the number of parts is bounded by an absolute constant. Thus the same stretched-exponential lower bound for $`K_T`$ holds at every high-order multiplier on the density-one set.

There is also an explicit limiting spectral measure for the formal graphs as $`w\to\infty`$. A path on $`l`$ vertices arises from span $`d=w-l+1`$. For fixed $`l`$ this gives $`F_d-F_{d-1}=F_{d-2}`$ paths for large $`w`$. Dividing by the total $`F_{w+2}-1`$ vertices gives the limiting path count per vertex $`\phi^{-l-3}`$, where $`\phi=(1+\sqrt5)/2`$. These account for all mass since $`\sum_{l\ge1}l\phi^{-l-3}=1`$. The limiting measure and its upper edge tail at integer $`h\ge2`$ are
```math
 \nu=\sum_{l\ge1}\phi^{-l-3}\sum_{j=1}^{l}
            \delta_{\cos(\pi j/(l+1))},\qquad
 \nu([\cos(\pi/h),1])=\frac{\phi^{-h}}{1-\phi^{-h}} .
```
For the tail, count all positive $`j`$ with $`jh\le l+1`$. Summing the geometric series in $`l\ge jh-1`$ gives $`\phi^{-jh}`$, then sum over $`j`$. This yields $`\lim_{u\downarrow0}\sqrt u\,\ln\nu([1-u,1])=-\pi\ln(\phi)/\sqrt2`$ by monotonicity between consecutive integer thresholds. The finite interlacing estimate controls the reduction even when the band moves with the prime.
