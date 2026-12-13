# When randomly selected powers first lose distinct binary sums

For an odd prime $`p`$ put $`n=\lfloor\log_2p\rfloor`$. If $`A\subseteq\{0,\ldots,n-1\}`$, write $`K(A)`$ for the number of distinct sums $`\sum_{i\in A}\varepsilon_i y^i`$ in $`\mathbb F_p`$, where each digit is zero or one. There is a set of primes of positive relative lower density with a multiplier $`y`$ of order greater than $`p^{1/3}`$ at each sufficiently large prime in the set, satisfying
```math
 K(\{0,\ldots,n-1\})\le p^{7/25}.
```
At each such prime sample $`A`$ uniformly from the sets of $`r`$ original positions. Along these primes the following three conclusions hold.

* If $`r=o(n^{4/5})`$, then $`K(A)=2^r`$ with probability tending to one.
* If $`r/n^{4/5}\to\infty`$, then with probability tending to one
```math
        c\,r^5/n^4\le \ln(2^r/K(A))\le C\,r^5/n^4
```
for absolute constants $`0<c<C`$. This includes $`r=n`$.
* If $`r/n^{4/5}\to t\in(0,\infty)`$, then $`\ln(2^r/K(A))/\ln(32/31)`$ converges in law to a Poisson variable of mean $`\nu t^5`$. The constant is $`\nu=24394/4097`$. In particular, the probability that every word remains distinct tends to $`\exp(-\nu t^5)`$.

These statements concern the number of ordinary subset sums at a fixed multiplier, with randomness only in the selected positions. The same multipliers give the exponential loss for adjacent complete blocks in the width-doubling construction. [Construction of the prime-field family](how-many-ordinary-endpoints-survive-in-widely-spaced-copies-of-one-power-list.md#a-linear-guard-can-still-lose-exponentially-many-endpoint-tuples)

## An explicit choice of field and block lengths

Take Lehmer's Salem number $`\beta`$, the root greater than one of $`P=1+X-X^3-X^4-X^5-X^6-X^7+X^9+X^{10}`$. Fix $`M=2048`$. On each dyad $`2^n\le p<2^{n+1}`$ choose the two largest distinct primes $`s`$ below $`n/(M+1/2)`$. The prime number theorem gives $`n/s\to M+1/2`$ for either choice as $`n\to\infty`$. Each exponent residue class modulo $`s`$ therefore contains $`M`$ or $`M+1`$ sites. The proportions of the two lengths among the $`s`$ classes both tend to $`1/2`$.

Write $`Y_m`$ for the number of native binary sums at $`\beta`$ on $`m`$ sites. A nonzero difference of two such sums has magnitude at least $`(1-\beta^{-1})m^{-8}`$ at the expanding embedding. Indeed its nonzero norm is an integer, its absolute value at the contracting embedding is at most $`(1-\beta^{-1})^{-1}`$, and each of its eight unit-circle conjugates has magnitude at most $`m`$. All positive readings belong to $`[0,(\beta^m-1)/(\beta-1)]`$. Consequently
```math
      Y_m\le (1+\beta/(\beta-1)^2)m^8\beta^m<2^{7m/25}
            \qquad(m=2048,2049).
```
For the strict numerical inequality the rational brackets $`1.176<\beta<1.1763`$ give $`1+\beta/(\beta-1)^2<40`$, and raising to the twenty-fifth power leaves integer comparisons. [Exact arithmetic verifier](verify_lehmer_four_site_independence.py)

For each candidate take $`\alpha_s^s=\beta`$ with degree $`s`$ over $`\mathbb Q(\beta)`$. The degree holds for all sufficiently large prime $`s`$ by taking the norm and using the finitely generated unit group. Thus the classes are independent over $`\mathbb Q(\beta)`$, and the full native support has size at most $`2^{7n/25}`$. The radical construction retains every distinct native endpoint after reduction at a positive-relative-lower-density set of primes, at a mark $`y`$ of order greater than $`p^{1/3}`$. In more detail, the dyadic prime divisors of norms of differences between all pairs of native endpoints, for both candidates, cost $`O(2^{14n/25}\ln n)`$ primes. Both indices can divide $`p-1`$ at only $`O_M(2^n/n^2+1)`$ integers in the dyad. On the remaining primes that split in the fixed splitting field of $`P`$, choose an index coprime to $`p-1`$ and the unique $`s`$th root of a reduction of $`\beta`$. The order estimate follows after excluding prime divisors of norms of $`\beta^j-1`$ through $`j=(2^{n+1})^{1/3}`$, a relative-density-zero exclusion. Every collision on any subset of sites now lifts to a native equality. In particular $`K(A)`$ factors as the product of the native support sizes of the selected sites in the separate residue classes.

## The minimum number of positions in a collision

Among the powers $`1,\beta,\ldots,\beta^{2048}`$ any four distinct powers are rationally linearly independent. This finite input has a reproducible certificate over $`\mathbb F_{65521}`$. Translate the first exponent to zero, write the powers modulo $`P`$ in the ten-element power basis, and quotient by the constant vector. For every second exponent $`a`$ quotient again by the column for $`\beta^a`$. All later columns are nonzero, and after dividing each by its first nonzero entry they are pairwise distinct. Thus any four original columns have rank four modulo that prime, and hence also over $`\mathbb Q`$. Five sites already give the signed identity
```math
              (X^2-X+1)P=1-X^5-X^6-X^7+X^{12}.
```
[Certificate for all four-site supports and the five-site identity](verify_lehmer_four_site_independence.py)

For $`\ell=M,M+1`$ let $`a_\ell`$ count the five-element subsets of $`\{0,\ldots,\ell-1\}`$ admitting a relation with coefficients all in $`\{-1,1\}`$ at $`\beta`$. Both counts are positive by the displayed identity. On any one such set exactly two of the 32 binary words have a common reading and the other 30 are distinct. Indeed the rational relation space has dimension one, and its only nonzero signed word differences are the primitive relation and its negative. Every other set of five sites has 32 binary readings.

In fact the six normalized five-site signed relations at $`\beta`$ have exponent spans 12, 14, 15, 15, 19 and 19. Write the exponents as $`0<a<b<c<d`$. At the positive real root the last term has magnitude at most $`4\beta^c`$, and the last pair has magnitude at least $`(\beta-1)\beta^c`$ and at most $`3\beta^b`$. Since $`\beta^{-1}`$ is a conjugate, the reversed relation also vanishes at $`\beta`$. The bounds $`\beta^9>4`$ and $`(\beta-1)\beta^{18}>3`$ therefore limit the four gaps to 8, 17, 17 and 8, respectively. The verifier computes the signed sums of the two last power columns and compares them with the negative sum of the first three, exhaustively over these ranges. It uses integer coefficients in the power basis of $`\mathbb Q(\beta)`$. All six patterns have signs $`(+,-,-,-,+)`$ when normalized at the constant term. A pattern of span $`d`$ gives exactly $`\ell-d`$ translates in a class of $`\ell`$ positions. Thus $`a_{2048}=12194`$ and $`a_{2049}=12200`$. [Complete exact five-site enumeration](verify_lehmer_four_site_independence.py)

## Uniform sampling of positions

Let $`L(A)=\ln(2^r/K(A))`$. Choose the five sites of the displayed identity in each residue class. Let $`H`$ count classes for which this specified set lies in $`A`$, and let $`U`$ count classes meeting $`A`$ in at least five positions. The exact native product gives the deterministic bounds
```math
       \ln(32/31)\,H\le L(A)\le (M+1)\ln(2)\,U.
```
Each of the $`s`$ specified sets is included with probability $`(r)_5/(n)_5`$, with falling factorial notation. For $`r\ge5`$ the expected value of $`U`$ is at most $`s\binom{M+1}{5}(r)_5/(n)_5`$ by the union bound. Therefore for $`r=o(n^{4/5})`$, with probability tending to one every selected word is distinct. Above this scale both expectations are of order $`r^5/n^4`$ and tend to infinity. Each count has variance at most its expectation. For $`H`$ the inclusion indicators for disjoint specified sets have nonpositive covariance by sampling without replacement. For $`U`$, condition on the number sampled in one class. The probability of at least five in a second class decreases with that conditional count, whereas the first indicator increases. Chebyshev's inequality proves the two-sided bound.

At the critical scale, the expected number of classes with at least six selected positions is $`O_M(n(r/n)^6)=o(1)`$. Let $`Z`$ count included five-element signed relation supports across all classes. There are $`B_n`$ possible supports, where
```math
           B_n/n\longrightarrow
            \nu=\frac{a_M+a_{M+1}}{2M+1}>0.
```
For every fixed $`k`$, ordered $`k`$-tuples of possible supports from distinct classes number $`B_n^k+O_{M,k}(n^{k-1})`$. Their contribution to $`\mathbb E(Z)_k`$ tends to $`(\nu t^5)^k`$, since their union has size $`5k`$. Tuples of distinct supports in only $`j<k`$ classes have at least $`5j+1`$ sites in their union. Their total contribution is $`O_{M,k}(n^j(r/n)^{5j+1})=o(1)`$. The factorial moments give the Poisson limit. With probability tending to one no class has six selected sites, and the five-site count then gives exactly $`L(A)=Z\ln(32/31)`$. This proves the asserted limit and the probability of complete injectivity.

In the sparse range $`n^{4/5}\ll r\ll n`$ this also gives the exact leading coefficient
```math
        \frac{\ln(2^r/K(A))}{r^5/n^4}
                 \longrightarrow \nu\ln(32/31)
                 \qquad\text{in probability}.
```
Indeed the contribution to $`|L(A)-Z\ln(32/31)|`$ is bounded by a constant times the number of classes with at least six selected sites, whose expectation is $`O_M(n(r/n)^6)`$. For $`Z`$, disjoint witness supports have nonpositive covariance. There are only $`O_M(n)`$ overlapping pairs, and their union contains at least six sites, so $`\mathop{\mathrm{Var}} Z\le \mathbb E Z+O_M(n(r/n)^6)`$. Finally $`\mathbb E Z\sim\nu r^5/n^4`$ in this range, which proves the claim.

The estimates describe one explicit family. A universal positive exponent for the original $`n`$-site support at every eligible multiplier remains open.
