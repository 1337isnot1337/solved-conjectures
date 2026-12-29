# How many slow modes the affine graph always has

On the residues modulo an odd prime $`p`$, fix $`x\ne0`$ and draw the two directed edges $`z\mapsto xz`$ and $`z\mapsto xz+1`$. A length-$`n`$ path from zero ends at a binary subset sum of $`1,x,\ldots,x^{n-1}`$. Every such sum occurs. Write $`P_x`$ for the transition operator choosing each arrow with probability one half, and let $`S_x=(P_x+P_x^*)/2`$ choose equally among the arrows and their reverses.

At each prime, the undirected graph has many almost invariant vectors at every multiplier of sufficiently large order. Below we count these vectors and give a matching exponent for typical multipliers. The forward graph measures an additional quantity. For the independent fair-bit endpoint law $`\mu_n`$ it gives

```math
 \sum_z\mu_n(z)^2
 =\frac1p\mathop{\mathrm{tr}}\bigl((P_x^n)^*P_x^n\bigr)
 =\frac1p\sum_{h\bmod p}\prod_{j=0}^{n-1}\cos^2(\pi h x^j/p).
```

Indeed, the row at a starting point $`z`$ is a translate by $`x^nz`$ of the row at zero. The Fourier formula follows by taking the characteristic function of each independent bit. By Cauchy–Schwarz, the reciprocal of the displayed probability bounds the number of distinct endpoints from below.

There is also a graph whose return probability equals this trace divided by $`p`$. Subtract the positions of two independent forward paths. Their difference $`d`$ moves to $`xd`$ with probability $`1/2`$ and to each of $`xd-1,xd+1`$ with probability $`1/4`$. Starting at zero, a return at time $`n`$ means that the two original endpoints agree.

The converse holds at the level of exponential rates. Let $`b`$ be the largest number of positions on which all binary sums are distinct. The collision probability is at most $`2^{-b}`$ by first adding those independent bits. If there are $`Y`$ endpoints, choose the lexicographically first word for each. A set of positions on which these representatives exhibit all binary patterns must have distinct subset sums. Otherwise one could replace the larger of two equal-sum patterns wherever it occurs and obtain an earlier word at the same endpoint. The Sauer–Shelah bound gives $`Y\le\sum_{j\le b}\binom nj`$, with the sum starting at zero. Thus $`Y\ge e^{cn}`$ forces $`b\ge c'n`$ for a positive $`c'`$ depending only on $`c`$. Exponential forward growth is equivalent to exponential decay of the normalized trace at time $`n`$.

For example, modulo $`11`$ the primitive multipliers $`2`$ and $`7`$ reach respectively eight and seven residues in three steps. From $`2`$ the weights are $`1,2,4`$. From $`7`$ the weights are $`1,7,5`$ and $`7+5=1`$ in the field. The one-step operators have identical eigenvalues. On the nonconstant characters each is a single weighted cycle, and the weight product is $`2^{-10}`$, since $`\prod_{h=1}^{10}(1+e^{2\pi i h/11})=1`$. The path counts retain the order in which the weights occur.

## Almost invariant vectors at every high-order multiplier

There is a band of eigenvalues near one even when the forward paths reach exponentially many residues. Write $`q=\mathop{\mathrm{ord}}_p(x)`$ and take integers $`m\ge1`$, $`B\ge2`$ with $`q\ge2m+2`$. On mean-zero functions the symmetric operator has at least

```math
 \frac{\lceil p/B^m\rceil-1}{2m+3}
 \quad\text{eigenvalues at least}\quad
 \cos(\pi/B)\cos\bigl(\pi/(m+2)\bigr).
```

Indeed, put the $`p`$ points $`(h,hx,\ldots,hx^{m-1})/p`$ of the real torus into $`B^m`$ boxes of side $`1/B`$, using residue representatives in $`[0,p)`$. In a most populated box subtract a fixed point from all the others. Each resulting nonzero frequency starts a path of $`m`$ consecutive Fourier edges with modulus at least $`\cos(\pi/B)/2`$. Greedily select paths with at least one unused vertex between any two on the same orbit. Each selection excludes at most $`2m+3`$ starts. On its $`m+1`$ vertices, choose phases to make the internal edges positive and use the first Dirichlet sine vector. The displayed product bounds its Rayleigh quotient from below. Distinct selected paths have zero cross terms, so the min–max principle gives the count.

In particular, put $`Q=\ln p`$, fix $`0<a<1`$, and take $`m=\lfloor aQ/\ln Q\rfloor`$ and $`B=\lceil m\ln m\rceil`$ for large primes. For every $`q\ge2m+2`$, at least $`p^{1-a+o(1)}`$ linearly independent mean-zero modes have normalized Laplacian eigenvalue at most

```math
 \left(\frac{\pi^2}{2a^2}+o(1)\right)
 \left(\frac{\ln Q}{Q}\right)^2.
```

Here $`m\ln B=(a+o(1))Q`$. Thus a uniform spectral gap for the symmetrized graph is impossible throughout the high-order range. The forward collision statistic still distinguishes growth at the original word length.

## Typical multiplicities in the universal band

Put $`s=\ln p/\ln\ln p`$. Let $`N(\theta,x)`$ count the mean-zero eigenvalues of $`S_x`$ at least $`\cos\theta`$. For any fixed $`a>0`$, any angles satisfying $`\theta s\to\pi/a`$, and every nonempty $`\mathcal X\subseteq\mathbb F_p^\times`$,
```math
 \frac1{|\mathcal X|}\sum_{x\in\mathcal X}N(\theta,x)
 \le p^{1-a+o(1)}+\frac{p^{1+o(1)}}{|\mathcal X|}.                       \tag{A}
```
The errors are uniform in $`\mathcal X`$. For $`0<a<1`$ the typical count is therefore $`p^{1-a+o(1)}`$ among all multipliers, and among the generators of any order with $`\varphi(q)\ge p^{a-o(1)}`$. Specifically, for every fixed $`\epsilon>0`$, the proportion exceeding $`p^{1-a+\epsilon}`$ is at most $`p^{-\epsilon+o(1)}`$. To obtain the preceding lower bound at exactly this angle use $`m=\lceil(\pi/\theta)(1+1/\sqrt{\ln(1/\theta)})\rceil`$ and $`B=\lceil m\ln m\rceil`$. Then $`\cos(\pi/B)\cos(\pi/(m+2))\ge\cos\theta`$ eventually and $`m\ln B=(a+o(1))\ln p`$. At most $`O(m^2)`$ multipliers have order below $`2m+2`$. The upper bound (A) also applies directly to the preceding product-of-cosines cutoff. The relative Kazhdan estimate concerns the least simultaneous displacement by translation and dilation. Here the observable is the multiplicity throughout a specified spectral band.

On a Fourier cycle let $`v_i=|\cos(\pi h x^i/p)|`$. Take $`0<\delta<1/8`$ with $`\theta=o(\delta)`$, $`J=\lfloor(1-2\delta)\pi/(2\theta)\rfloor`$ and $`l=2J`$. For an absolute $`C`$,
```math
 N(\theta,x)\le\#\left\{h\ne0:
 \sum_{i=0}^{l-1}\bigl(1-\cos(2\pi h x^i/p)\bigr)\le C\theta/\delta\right\}.  \tag{B}
```
Restrict the matrix to any subset of Fourier vertices. For an eigenvector of this compression at $`\lambda\ge\cos\theta`$, extend its moduli $`u_i`$ by zero at deleted vertices and periodically along each cycle. The eigenvalue equation and the triangle inequality give everywhere
```math
 2\cos\theta\,u_i\le2\lambda u_i
 \le v_{i-1}u_{i-1}+v_i u_{i+1}\le u_{i-1}+u_{i+1}.                     \tag{C}
```
The two oriented contributions remain valid on a loop or a cycle of length two. Set the origin at a positive maximum $`M`$. Both neighbors are at least $`(2\cos\theta-1)M`$. Comparison with the equality recurrence in (C) gives $`u_j\ge M\cos((|j|+1/2)\theta)/\cos(\theta/2)`$ up to $`|j|\le J`$, since each nonnegative error propagates with coefficient $`\sin(k\theta)/\sin\theta\ge0`$ for $`k\theta\le\pi`$. Thus these values are all at least $`c\delta M`$.

All first differences have magnitude at most $`C\theta M`$. A positive first difference decreases by at most $`2(1-\cos\theta)M\le\theta^2 M`$ per step. Sum the differences over the next $`\lceil1/\theta\rceil`$ steps and use $`0\le u_i\le M`$. Reversing the indices deals with a negative difference. Summing (C) on $`-J\le i\le J`$ bounds the edge loss. It is at most the two boundary first differences in absolute value plus $`2(1-\cos\theta)(2J+1)M`$, in total at most $`C\theta M`$. Each internal edge contributes $`(1-v_i)(u_i+u_{i+1})`$, hence $`\sum_{-J\le i<J}(1-v_i)\le C\theta/\delta`$. The cosine cost in (B) is at most four times this sum. Delete every center of an interval satisfying this bound in the original graph. A high eigenvector of the compression would attain its positive maximum at a deleted vertex. Min–max bounds its original multiplicity by the number of deletions. Translating centers to starts is a permutation, and an interval winding around a short cycle counts all edge occurrences with multiplicity.

For $`t\ge1`$ set $`f_t(y)=\exp[-t(1-\cos(2\pi y/p))]`$ on the field. Its Fourier coefficients are nonnegative and sum to one, by expanding $`e^{-t}\exp((t/2)(e_p(y)+e_p(-y)))`$, with $`e_p(y)=e^{2\pi i y/p}`$. Its coefficient at zero is at most $`p^{-1}+C/\sqrt t`$ by $`1-\cos(2\pi y/p)\ge8\|y/p\|^2`$ and a Gaussian integral. It follows that for $`E>0`$,
```math
 \frac1{|\mathcal X|}\sum_{x\in\mathcal X}
 \#\left\{h\ne0:\sum_{i\lt l}(1-\cos(2\pi h x^i/p))\le E\right\}
 \le e^{tE}\left[p\left(p^{-1}+C/\sqrt t\right)^l
                   +\frac{p(l-1)}{|\mathcal X|}\right].                  \tag{D}
```
Dominate the indicator by $`e^{tE}\prod_{i\lt l} f_t(hx^i)`$. In its expansion the all-zero coefficient vector modulo $`p`$ has weight $`\widehat f_t(0)^l`$, including every integer frequency divisible by $`p`$. Each other vector defines a nonzero polynomial over the field of degree at most $`l-1`$. Summation over $`h\ne0`$ gives $`p-1`$ at each root and $`-1`$ elsewhere, proving (D). In (B) use $`\delta=1/\sqrt{\ln(1/\theta)}`$, $`E=C\theta/\delta`$ and $`t=\delta l^2`$. Then $`e^{tE}=\exp(O(l))=p^{o(1)}`$ and $`l\ln(\sqrt t/C)=(a+o(1))\ln p`$, proving (A).

For the top eigenvalue there is also a converse within a factor four in the gap. For every fixed $`a>2`$, all but $`o(p)`$ multipliers have $`N(\theta,x)=0`$ at the same angles. Thus the typical gap is at least $`(\pi^2/8-o(1))s^{-2}`$. Choose $`0<\eta<1/8`$ with $`a(1-3\eta)(1-2\eta)>2`$. Use (B)'s maximum-vector argument with $`\delta=\eta/2`$ and retain a shorter interval of length $`l'=\lfloor(1-3\eta)\pi/\theta\rfloor`$. A high eigenvector yields $`\gg_\eta s`$ choices of starting position inside the original interval with cost $`O_\eta(1/s)`$. Set $`K=\lfloor s^{\eta/2}\rfloor`$. Except at $`O(K^2s^2)`$ multipliers, all products of these starts by $`1\le d\le K`$ are distinct. A coincidence at different positions forces $`d x^j=e`$ for some $`1\le d,e\le K`$ and $`1\le j\ll s`$, giving the stated root count and also excluding wrapping coincidences. Multiplication by $`d`$ increases the energy by at most $`d^2`$ by the chord triangle inequality. Thus such a multiplier yields $`\gg_\eta sK`$ starts of cost $`O_\eta(K^2/s)`$. In (D) for the full multiplier set use $`l=l'`$ and $`t=s^{1-2\eta}`$. The prefactor is $`1+o(1)`$ and $`p(p^{-1}+C/\sqrt t)^{l'}=o(1)`$ by the choice of $`\eta`$. The mean number of these starts is therefore $`O(s)`$, and the exceptional proportion is $`O_\eta(1/K)+o(1)`$. The exact typical top-gap coefficient remains open.

## A constant-factor comparison at the original word length

Let $`N_n(p,x)`$ count the mean-zero eigenvalues at least $`\cos(\pi/(n+1))`$. Let $`C_n(x)`$ be the collision probability of two independent ordinary binary words of length $`n`$. For every odd prime, all $`x\ne0`$ and every integer $`n\ge1`$,
```math
 N_{n+512}(p,x)\le2\bigl(pC_n(x)-1\bigr),\qquad
 N_n(p,x)\le2^{513}pC_n(x).                                                \tag{E}
```
In particular, relative squared $`L^2`$ distance $`pC_n(x)-1<1/2`$ puts the top mean-zero eigenvalue strictly below $`\cos(\pi/(n+513))`$. The numerical constants are chosen for a uniform elementary argument.

In (C) take $`\theta=\pi/(N+1)`$, $`K=256`$, $`N=n+2K`$ and $`J=\lfloor(N+1)/2\rfloor-K`$. Then $`2J\ge n`$. In the proof of (B), summing first differences for $`\lceil1/\theta\rceil`$ steps bounds each boundary first difference by $`2\theta M`$. The total edge loss on $`[-J,J]`$ is therefore at most $`4\theta M+2(1-\cos\theta)(2J+1)M\le9\theta M`$. On the same interval the recurrence comparison gives
```math
 u_i\ge M\frac{\cos((J+1/2)\theta)}{\cos(\theta/2)}
 \ge M\sin((K-1/2)\theta)\ge M K\theta/\pi .
```
Here $`(K-1/2)\theta\le\pi/2`$. The internal edges consequently satisfy $`\sum(1-v_i)\le9\pi/(2K)`$. The product of their binary squared moduli is at least $`1-\sum(1-v_i^2)\ge1-9\pi/K>1/2`$. This also holds on the first $`n`$ edges of the interval. Deleting all centers giving such an $`n`$-edge product, as in (B), bounds $`N_N`$ by their number. Parseval gives the sum of these products over all nonzero starts as $`pC_n(x)-1`$, proving the first inequality of (E), with repeated edges allowed on a short cycle. For $`n>512`$, forcing the last $`512`$ pairs of independent bits to agree gives $`C_n(x)\ge2^{-512}C_{n-512}(x)`$. For shorter words use $`C_n(x)\ge2^{-n}`$ and $`N_n\le p-1`$. This proves the second inequality, with an absolute prefactor also when $`n\asymp\ln p`$.

There is a version for any integer digit law $`\nu`$ of finite variance $`V`$. If $`Z,Z'`$ are independent such digits, then $`1-|\widehat\nu(y)|^2=\mathbb E[1-\cos(2\pi y(Z-Z'))]\le2V(1-\cos(2\pi y))\le8V(1-|\cos(\pi y)|)`$ by the chord triangle inequality. Set $`K=\lceil256(1+V)\rceil`$. The same interval has a product of the $`\nu`$-digit squared moduli at least $`1-36\pi V/K>1/2`$. With $`C_n^\nu(x)`$ the corresponding collision probability, this proves $`N_{n+2K}(p,x)\le2(pC_n^\nu(x)-1)`$ for the same binary symmetric graph.

## Explicit integer multipliers and the largest gap

For $`X<p\le2X`$ put $`S=\ln X/\ln\ln X`$ and choose the same integer $`b=S^{\beta+o(1)}`$ at every prime, for fixed $`0<\beta\le1`$. For instance take $`b=\lfloor S^\beta\rfloor`$. At any fixed $`a>0`$, with $`\theta=\pi/(aS)`$,
```math
            \sum_{X\lt p\le2X}N(\theta,b)\le X^{\max(0,2-a\beta)+o(1)}.       \tag{F}
```
In (B) a qualifying start has length $`l=(a+o(1))S`$ and centered coordinates $`z_i=[h b^i/p]\in[-1/2,1/2)`$ satisfying $`\sum_{i<l}z_i^2\ll1/(\delta l)`$, with $`\delta=1/\sqrt{\ln S}`$. This uses $`1-\cos(2\pi z)\ge8z^2`$. The integer carries $`c_i=bz_i-z_{i+1}`$ satisfy $`\sum_{i<l-1}c_i^2\le2(b^2+1)\sum z_i^2\ll b^2/(\delta l)`$. Their absolute sum is at most $`R=O(b/\sqrt\delta)`$ by Cauchy–Schwarz. There are at most $`2^l\binom{l+\lceil R\rceil}{l}=X^{o(1)}`$ sign and magnitude strings since $`R/l\le S^{o(1)}`$. Each puts the initial coordinate
```math
                 z_0=\sum_{i=0}^{l-2}c_i b^{-i-1}+b^{-(l-1)}z_{l-1}
```
in an interval of length $`b^{-(l-1)}`$. Distinct prime–start pairs give distinct reduced fractions $`z_0`$, separated by at least $`1/(4X^2)`$. An interval contains at most $`1+4X^2 b^{-(l-1)}`$ pairs. Since $`(l-1)\ln b=(a\beta+o(1))\ln X`$, summing proves (F).

For fixed $`c<1/2`$, $`c>0`$, all but $`X^{2c+o(1)}`$ primes in the dyad have $`\mathop{\mathrm{ord}}_p(b)>p^c`$. The excluded primes divide the product of $`b^j-1`$ through $`j=\lfloor(2X)^c\rfloor`$, whose logarithm is $`O(X^{2c}\ln b)`$. At any fixed $`a<1/\beta`$ use $`m=\lceil(\pi/\theta)(1+1/\sqrt{\ln S})\rceil`$. Each integer $`1\le h\le p/(S^2 b^m)`$ starts an arc of $`m`$ edges all of whose centered turns have magnitude at most $`S^{-2}`$. The same separated sine vectors on the high-order cycles yield $`p^{1-a\beta+o(1)}`$ modes above $`\cos\theta`$. By (F) and Markov this is the exact logarithmic count for a density-one set of primes. For $`a>1/\beta`$, (F) makes the band empty outside $`o(X/\ln X)`$ primes.

Let $`\lambda_2(p,x)`$ be the largest mean-zero eigenvalue. Using successive dyads and taking fixed angles on either side of $`a=1/\beta`$, then approaching this threshold slowly enough, yields on a density-one set of primes
```math
  1-\lambda_2(p,b)\sim
  \frac{\pi^2\beta^2}{2}\left(\frac{\ln\ln p}{\ln p}\right)^2 .            \tag{G}
```
Indeed for each fixed accuracy the exceptional dyadic fraction tends to zero, permitting a diagonal choice of accuracies tending to zero with the same property. At $`\beta=1`$ this also gives the asymptotic maximum gap among **all** nonzero multipliers. To see the uniform upper bound even at small orders, in the first construction take $`m=\lfloor aS\rfloor`$, $`B=\lceil m\ln m\rceil`$ for fixed $`a<1`$. If $`q\ge m+2`$ the same sine paths and deletion bound hold, including when the excluded offsets overlap on the cycle. If $`q\le m+1`$, pigeonholing in just $`q`$ coordinates gives at least $`\lceil p/B^q\rceil-1`$ nonzero starts whose entire orbits have turns of magnitude at most $`1/B`$. On each such orbit a normalized constant vector has quotient at least $`(1+\cos(2\pi/B))/2`$, by the real parts of the directed edge weights. There are at least $`(\lceil p/B^q\rceil-1)/q`$ disjoint choices. This is $`p^{1-a+o(1)}`$ as a lower bound, and its gap is $`o(S^{-2})`$. Letting $`a\uparrow1`$ proves the uniform upper coefficient in (G) at $`\beta=1`$. The typical top gap over multipliers at each individual prime remains a separate question.

For every $`\beta`$ above, the same $`b`$ reaches at least $`\gg p/(\ln p)^2`$ endpoints at $`n=\lceil\log_2p\rceil`$, after deleting another vanishing proportion of primes. For two unequal binary words the difference $`D`$ has $`D(b)\ne0`$ by positional uniqueness and $`\ln|D(b)|\le n\ln b+O(1)`$. Averaging its number of prime divisors in the dyad gives $`\sum_p(C_n(b)-2^{-n})\ll n\ln b/\ln X\ll\ln\ln X`$ at each of the at most two possible widths. Thus $`C_n(b)\ll(\ln p)^2/p`$ except for $`O(X\ln\ln X/(\ln X)^2)`$ primes, giving the cardinality bound by Cauchy–Schwarz. Also at $`j=\lfloor(1-\epsilon)\log_2p\rfloor`$ for fixed $`0<\epsilon<1`$, a $`1-o(1)`$ fraction of all binary words have no other word at their endpoint on a density-one set of primes. The complementary fraction is at most $`2^j(C_j(b)-2^{-j})`$ by counting unequal ordered pairs. The dyadic sum of these bounds is $`X^{1-\epsilon+o(1)}`$ by the same divisor estimate.
