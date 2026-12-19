# How many algebraic sources can explain a small dissociated rank?

For an element $`z`$ in a field, let $`b_n(z)`$ be the largest number of sites in $`0,\ldots,n-1`$ on which all binary sums of the powers of $`z`$ are distinct. Fix $`C>0`$, put $`n=\lceil C\ln p\rceil`$, and consider $`x\in\mathbb F_p^\times`$ of order at least $`(\log_2p)^2`$. Write $`b=b_n(x)`$ and $`\beta=b/n`$.

There are constants $`c_C,K_C>0`$ for which the following hold at every sufficiently large prime. If $`\beta\le c_C`$, then $`x`$ is a root modulo $`p`$ of a monic irreducible nontorsion unit polynomial $`P`$. For a complex root $`\alpha`$, write $`R=b_n(\alpha)`$, $`d=\deg P`$ and $`H=\ln M(P)`$. The source can be chosen to satisfy
```math
 b\le R\le (2+o_C(1))b,\qquad d\le R,\qquad H\le 20(\ln64) R/n .       \tag{1}
```
Here the error tends to zero as $`\beta\to0`$, uniformly in the prime. The same source has $`d\le b+O_C(b^2\ln(2n/b)/n)`$. Write $`Y`$ for the number of distinct binary endpoints. For some $`a_C>0`$, every integral modular relation of width $`n`$ and Euclidean coefficient norm at most
```math
                   a_C (p/Y)^{1/b}/\ln(2n/b)                              \tag{1a}
```
vanishes at $`\alpha`$. Consequently the complete width-$`n`$ binary partition agrees with the native one whenever (1a) is at least $`\sqrt n`$. This holds for $`b\le(2-\delta)\ln p/\ln n`$ at all sufficiently large primes for each fixed $`0<\delta<2`$.

For every integer $`1\le r\le c_C n`$, the number of eligible marks with $`b_n(x)\le r`$ and the number of sources needed to cover them are each at most
```math
                        \exp\bigl(K_C(1+r^2/n)\bigr).                    \tag{2}
```
For $`r\ln(2r)\le c'_C n`$, the chosen source preserves the rank of every subset of the original sites.

On a dyad $`X<p\le2X`$ put $`n_-=\lceil C\ln X\rceil`$. Uniformly for integers $`1\le r\le c_C n_-`$, discard at most
```math
                   3^{r+1}\exp\bigl(K_C(1+r^2/n_-)\bigr)                 \tag{3}
```
primes. At every remaining eligible mark, $`b_n(x)\le r`$ if and only if $`P(x)=0`$ for some monic irreducible nontorsion unit polynomial with $`b_n(\alpha)\le r`$. For each such polynomial and mark one has $`b_n(x)=b_n(\alpha)`$. The source list depends on $`n,r`$ alone. For fixed small $`r/n_-\approx\beta`$ the log exceptional budget in (3) is $`(\ln3)r+O_C(1+\beta r)`$. The earlier direct rank sieve protected the full binary partition and paid an additional entropy term of order $`r\ln(n_-/r)`$. [Earlier rank catalogue](the-density-of-slow-multipliers-at-orders-near-the-square-root.md#a-catalogue-selected-by-measured-rank)

## Testing a largest native dissociated set

In any binary cube take the lexicographically first word for each distinct output. If two patterns on some sites have the same sum, the later pattern cannot occur in these representatives: replacing it by the earlier one preserves the sum. Thus any shattered set of sites is dissociated. The Sauer bound on a window of $`s`$ sites of rank at most $`b`$ is $`\sum_{j=0}^{\min(b,s)}\binom sj`$ distinct outputs. In particular the full-window peak exponent $`E`$, the negative logarithm of the largest atom, satisfies $`E\le n h(\beta)`$, where $`h`$ is binary entropy in nats.

## A lattice cutoff from the measured rank

Write $`S=\ln Y`$, $`L=\ln p`$ and $`u=n/b`$. The rank bound for wider digit alphabets gives at most $`Y(M-1)^b`$ endpoints for digits from zero to $`M-1`$, for every $`M\ge2`$. It follows by counting binary faces in the coordinatewise downward compression of the canonical binary representatives. [Digit support at the measured binary rank](how-binary-dissociation-controls-the-size-of-every-wider-digit-box.md)

Choose a sufficiently large constant $`A_C`$ and use the slope cutoff
```math
                  w=(L-S)/b-\ln\ln(2u)-A_C .
```
Since $`S\le b\ln(\mathrm e u)`$, taking $`c_C`$ sufficiently small gives $`w\asymp_C u`$ and
```math
        k=\lfloor L/w\rfloor\le b+O_C\bigl((b^2/n)\ln(2u)\bigr)\le2b .
```
In the width-$`t`$ modular relation lattice $`L_t`$, minimize log covolume minus $`w`$ times rank among primitive sublattices, with maximal rank in a tie. Let $`V_t`$ be the real span of the minimizer. Every nonzero rank-$`j`$ sublattice in the orthogonal projection off $`V_t`$ has covolume greater than $`e^{wj}`$, and the projected rank is at most $`k`$. The low spaces embed under padding at either end. These facts follow by comparing the minimizer with kernels and saturated inverse images. [Slope filtration and consecutive equal codimensions](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

We show that $`V_t`$ cannot have full dimension for $`n\le t\le n+k+1`$. Give each digit $`Z`$ law proportional to $`e^{-\pi Z^2/\sigma^2}`$ on the integers with $`\sigma=K e^w\sqrt{\ln(2u)}`$ and a large absolute constant $`K`$. Write $`h_t`$ for the entropy of the resulting modular sum of independent digits. In the full-dimensional case all sublattices of $`e^w L_t^*`$ have covolume at least one. By Poisson summation the probability of any coset of $`L_t`$ is at most $`p^{-1}\sum_{v\in L_t^*}e^{-\pi\sigma^2\|v\|^2}`$, since the normalizing one-dimensional Gaussian sum is at least $`\sigma`$. The stable-lattice Gaussian mass bound makes this at most
```math
          p^{-1}(1-e^{-\sigma^2 e^{-2w}/(2\mathrm e)})^{-t}
                 \le p^{-1}e^{O(b)} .
```
Thus $`h_t\ge L-O(b)`$. [Letwin–Reis–Rothvoss, Corollary 4.4 and (4.6)](https://arxiv.org/pdf/2610.29238#page=19)

Take the least odd integer $`M\ge K'\sigma\sqrt{\ln(2u)}`$ for another large absolute constant. Write $`Z=A+MJ`$ with $`A`$ in the centered interval of $`M`$ integers. Gaussian tails give $`\Pr(|J|\ge j)\ll\exp[-c j^2 M^2/\sigma^2]`$ for $`j\ge1`$. Hence $`\mathbb E|J|\ll(2u)^{-4}`$. Comparison with the probability law proportional to $`(2u)^{-2|j|}`$ gives $`H(J)\ll1/u`$. Describe an endpoint by the sum of the centered digits and all the quotient digits. The wide-digit bound gives
```math
                   h_n\le S+b\ln M+O(b)\le L-(A_C-O(1))b .
```
The increments $`h_{j+1}-h_j`$ decrease with $`j`$. Each is the information about the first digit after the remaining digits add independent noise, since dropping the first site rescales the shorter list by $`x`$. Therefore $`h_t\le(t/n)h_n\le h_n+O_C(b)`$. Taking $`A_C`$ large contradicts the full-dimensional lower bound.

The positive codimensions cannot increase since $`\dim(V_t+TV_t)\ge1+\dim V_t`$ for these nonzero spaces. Two consecutive codimensions agree at some $`n\le t\le n+k`$. By the slope filtration argument, $`V_t`$ then consists of the multiples in that window of one primitive polynomial $`D`$ with $`\deg D\le k`$ and $`D(x)=0`$. At most $`\exp(n\epsilon)`$ projections occur in any binary fiber, where $`\epsilon=K_0(1+w)e^{-2w}`$ for an absolute $`K_0`$, by the Gaussian estimate recalled below. Some fiber contains at least $`2^n/Y>\exp(n\epsilon)`$ words for sufficiently small $`c_C`$. Two have the same projection. Their nonzero signed difference is a multiple of $`D`$ with unit leading and lowest nonzero coefficients. Consequently any irreducible factor $`P`$ of $`D`$ marked at $`x\ne0`$ is a unit polynomial up to sign. Under the original order cutoff it cannot be cyclotomic, since $`\deg P\le k<n`$ while the totient of every multiple of the reduced order exceeds $`n`$. Every nonnative modular integral relation projects to a nonzero vector of length greater than $`e^w`$, proving (1a) with $`a_C=e^{-A_C}`$. For $`b\le(2-\delta)L/\ln n`$ one has $`(b/2)\ln n\le(1-\delta/2)L`$ and $`S+b\ln\ln(2u)+A_C b\ll_C b\ln(2n/b)=o(L)`$ uniformly. This proves the full binary partition assertion.

For clarity, the resulting ambiguity bound on a mask of $`s`$ sites costs $`s`$, even when the full plateau width is larger. Apply the same slope cutoff to the modular relation lattice on these sites alone. Padding with zeros maps its low subspace into the full low subspace: a nonzero image in the high projection would have covolume greater than $`e^{wj}`$ in its rank $`j`$, while a quotient of the low lattice, followed by contraction, has covolume at most $`e^{wj}`$. In a modular fiber the projected mask words lie in a single translate of a lattice of rank at most $`s`$, in a ball of radius $`\sqrt s/2`$ about the projected cube center. The translated Gaussian estimate in the lifting theorem therefore bounds the number of native values in that fiber by $`\exp(s\epsilon)`$, with $`\epsilon=K(1+w)e^{-2w}`$ and absolute $`K`$. Also every signed modular return using at most $`e^{2w}`$ sites has zero projection, hence vanishes at $`\alpha`$.

A maximum native dissociated set of $`R`$ sites has $`2^R`$ native outputs. Its modular outputs thus number at least $`2^R e^{-R\epsilon}`$. If $`b<R/2`$, the Sauer bound and the fair binomial lower-tail estimate give
```math
          e^{-R\epsilon}\le 2^{-R}\sum_{j=0}^b\binom Rj
               \le \exp\bigl(-2R(1/2-b/R)^2\bigr).
```
Hence $`R\le b/(1/2-\sqrt{\epsilon/2})`$, also when $`b\ge R/2`$. Reduction gives $`b\le R`$. The first $`d`$ powers are independent over the rationals. The native dissociation density bound gives $`R/n\ge\min(1,H/(2\ln64))/10`$ at this finite width, since the asymptotic density is the infimum of the finite width densities by subadditivity. Taking $`c_C`$ small gives (1). [Native dissociation density](periodic-dissociated-powers-and-the-mahler-gap.md)

To count sources for $`b\le r`$, it now suffices to take $`d\le3r`$ and $`H\le K'_C r/n`$. This includes every native polynomial of rank at most $`r`$ as well: a degree at least $`n`$ would make the entire window independent. The uniform Dubickas–Konyagin estimate counts at most $`\exp(O(d\ln T+\sqrt d))`$ normalized degree-$`d`$ polynomials of measure at most $`T=\exp(K'_C r/n)`$ for this bounded range of $`T`$. At a contributing nontorsion degree, Dobrowolski gives $`\sqrt d\ll d\ln T`$. The sum over degrees and the factor $`d`$ for their reduction roots are absorbed in (2). [Uniform polynomial count and degree absorption](how-much-information-the-next-binary-power-adds.md) · [Dubickas–Konyagin, equation (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

## One native witness per source

For any nonzero native signed word $`F(\alpha)`$ of width $`n`$ and weight at most $`s`$, multiplication over the embeddings gives
```math
                 \ln|N(F(\alpha))|\le d\ln s+(n-1)H .                     \tag{4}
```
A reduction root at which this word vanishes forces $`p`$ to divide the norm. In particular if $`d\ln(b+1)+(n-1)H<\ln p`$, every modular signed return on at most $`b+1`$ sites is native. The same holds if $`e^{2w}\ge b+1`$ by the short-vector conclusion above. Either test gives exact rank on every mask: if its native rank exceeded its modular rank, a native independent subset of size one more than the latter would exhibit a nonnative signed return. By (1), the norm test applies whenever $`b\ln(2b)\le c'_C n`$.

For each of the $`O_C(1)`$ possible widths and each polynomial in the degree and measure catalogue, choose one maximum native dissociated set and take its first $`\min(R,r+1)`$ sites in increasing order. Discard dyadic primes dividing any nonempty signed word norm on these sites. There are fewer than $`3^{r+1}`$ words per polynomial. By (4) each costs at most $`O_C((r\ln(r+1)+r)/n_-)\ll_C 1+r^2/n_-`$ dyadic primes. The catalogue bound gives (3), enlarging $`K_C`$. At any surviving reduction this witness forces $`b_n(x)\ge\min(R,r+1)`$. Together with $`b_n(x)\le R`$ and the every-prime choice of source this proves the exact identification. It tests one full-window rank; the all-mask assertion above uses the separate norm or short-vector bound.

## The order cutoff in terms of the rank

In fact (1) and the every-prime count (2) apply whenever the multiplicative order exceeds $`K b_n(x)`$, with an absolute $`K`$ and sufficiently small $`c_C`$. In (3) it suffices to restrict to orders greater than $`Kr`$. The slope construction before cyclotomic exclusion works at every order, and the native-mask argument still gives $`R\le3b`$. For a cyclotomic source of conductor $`t`$, a prefix of length $`\ell=\lfloor\min(n,t)/A\rfloor`$ at the primitive root has peak at most $`e^{-c\ell}`$ for absolute constants $`A,c>0`$ and all sufficiently large $`\ell`$. Applying Sauer on this prefix gives $`R\gg\min(n,t)`$, using the first site when $`\ell`$ is bounded. Since the reduced order divides $`t`$, a cyclotomic source forces $`\mathop{\mathrm{ord}}(x)\le Kb`$ after shrinking $`c_C`$. Hence at a fixed prime the count without an order restriction is bounded by (2) plus $`\sum_{j\mid p-1,\ j\le Kr}\varphi(j)=O(r^2)`$. [Uniform cyclotomic prefix estimate and its use at every prime](binary-growth-from-the-order-or-a-moving-rational-return.md#separating-a-power-return)
