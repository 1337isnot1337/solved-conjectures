# How seldom a fast geometric list can be restarted and become slow

Fix a prime $`p`$, write $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$ and take independent fair binary digits. For an additive list $`a`$ let $`E(a)`$ be minus the logarithm of its collision probability. Let $`E_j(x)`$ be this entropy for the uninterrupted list $`1,x,\ldots,x^{j-1}`$. If $`a`$ consists of $`B`$ consecutive runs with a common nonzero ratio $`x`$, arbitrary nonzero starts and total length $`n`$, then
```math
                         E(a)\ge E_n(x)/B.                              \tag{1}
```
Indeed its longest run has length $`m\ge n/B`$. Convolution with the independent remaining digits cannot increase the collision probability, so $`E(a)\ge E_m(x)`$. Partition the uninterrupted word into at most $`B`$ segments of length at most $`m`$. If two independent words agree separately on each segment, they agree on the whole list. Hence $`E_n(x)\le B E_m(x)`$. Scaling all starts by one nonzero field element preserves both conclusions.

The factor $`1/B`$ is sharp even when the uninterrupted binary sums occupy $`p^{1-o(1)}`$ residues, all the displayed labels are distinct, the ratio has order above $`\sqrt p`$ and every nonzero Fourier channel stays farther from loss zero than any fixed negative power of $`p`$.

## A high-order ratio and distinct starts

Use primes $`p\equiv2\bmod3`$ with $`\mathrm{ord}_p(2)>\sqrt p`$. They have relative density $`1/2`$ among the primes, also in each sufficiently large dyad in the limiting sense. Indeed the square-root order sieve discards a vanishing proportion of dyadic primes, and the prime number theorem in progressions gives the congruence class. Choose any integer $`B=B(p)\to\infty`$ with $`B\ln(2B)=o(n)`$; it may grow arbitrarily slowly. Set $`m=\lceil n/B\rceil`$. Choose any growing power $`k`$ of three such that $`k\ln(2B)=o(m)`$ and $`k\ln(2n)=o(n)`$. Such a choice exists, for both $`m/\ln(2B)`$ and $`n/\ln(2n)`$ tend to infinity. There is a unique $`x\in\mathbb F_p^\times`$ with $`x^k=2`$. Raising to the $`k`$th power is an automorphism of the multiplicative group, so $`\mathrm{ord}_p(x)=\mathrm{ord}_p(2)`$. [Square-root order sieve for doubling](when-synchronized-power-orbits-share-a-binary-surviving-time.md#overlap-of-the-forward-and-reflected-intensities)

Choose run lengths $`m_b\in\{m-1,m\}`$ with sum $`n`$ and starts $`c_b=2b-1`$ for $`1\le b\le B`$. The $`b`$th run is $`c_bx^i`$, $`0\le i\lt m_b`$. Each run lies on the multiplicative coset $`c_b\langle x\rangle`$; the construction permits these cosets to differ. A common multiplier $`g\ne0`$ moves them to $`g c_b\langle x\rangle`$ without changing the estimates. If $`c_bx^i=c_{b'}x^{i'}`$, raising to the $`k`$th power gives $`c_b^k2^i=c_{b'}^k2^{i'}\bmod p`$. Both positive integers are less than $`p`$ for large $`p`$ because $`k\ln(2B)+m\ln2=o(Q)`$. Their odd parts and their powers of two must agree as integers. This proves that all labels are distinct. The same calculation with $`i=m_b`$ and $`i'=0`$ proves that the shift rule fails at precisely the $`B-1`$ boundaries.

## The two entropies

Let $`\beta=2^{1/k}`$, of degree $`k`$ by Eisenstein. No two binary words on a single uninterrupted run have equal value at $`\beta`$: grouping the exponents by their residue modulo $`k`$ produces independent power-basis coefficients, each a binary integer. For any nonzero signed difference $`W`$ of width $`j`$, its norm at $`\beta`$ is therefore a nonzero integer of absolute value at most $`j^k2^j`$, by evaluating at all $`k`$ roots of $`T^k-2`$. A modular equality at $`x`$ would make that norm divisible by $`p`$. Choose $`j=\lfloor(Q-k\ln(2n)-1)/\ln2\rfloor`$. All $`j`$-site words are distinct in the field, so $`Q-O(k\ln(2n))\le E_n(x)\le Q`$ and $`E_n(x)=(1-o(1))Q`$.

For the restarted word use a longest run. Its signed differences obey the same norm bound with $`j=m`$ and $`k\ln m+m\ln2=o(Q)`$. This run is injective, so $`E(a)\ge m\ln2`$. Conversely, after grouping the exponents of all runs modulo $`k`$, each of the $`k`$ integer coefficients is between zero and $`B^2 2^{\lceil m/k\rceil}`$, since $`\sum_b c_b=B^2`$. Thus
```math
 m\ln2\le E(a)\le\ln|\mathrm{supp}(a)|
                  \le m\ln2+O\!\big(k\ln(2B)\big).                      \tag{2}
```
Here the support is the set of binary endpoint sums. In particular both logarithms are $`(1+o(1))Q/B`$. All native equalities for the restarted word transfer exactly as well. If its two words give a nonzero difference at $`\beta`$, the difference polynomial has width at most $`m`$ and coefficients of magnitude at most $`B^2`$. Its norm is bounded by $`(B^2m)^k2^m\lt p`$, so its nonzero difference persists at $`x`$. A native equality reduces at every root of the same polynomial.

## The first independent twisted shifts and the intermediate loss

For a nonzero frequency $`h`$ write $`\ell_a(h)=-\ln\prod_j\cos^2(\pi h a_j/p)`$. In any one run of length at least $`k`$, take the centered integer vector $`v=([h c_bx^i]_p)_{0\le i\lt k}`$. Let $`U`$ send $`(v_0,\ldots,v_{k-1})`$ to $`(v_1,\ldots,v_{k-1},2v_0)`$. Its characteristic polynomial is the irreducible $`T^k-2`$. The first $`k`$ vectors $`v,Uv,\ldots,U^{k-1}v`$ are independent over $`\mathbb Q`$ because $`v\ne0`$. Modulo $`p`$ they are all scalar multiples of $`v`$, so their nonzero integer determinant is divisible by $`p^{k-1}`$. Each has Euclidean norm at most $`2\|v\|_2`$, since each coordinate passes through the twist at most once. Hadamard and $`-2\ln\cos(\pi t)\ge\pi^2t^2`$ on centered phases give, summing over the disjoint first $`k`$ positions of every run,
```math
              \min_{h\ne0}\ell_a(h)\ge \frac{\pi^2 B}{4}p^{-2/k}.        \tag{3}
```
The same first-$`k`$ estimate applies without a run-length asymptotic whenever the run contains $`k`$ positions. In particular for every fixed $`\lambda>0`$ the complete restarted list has $`\ell_a(h)>p^{-2\lambda}`$ at every nonzero frequency for all sufficiently large $`p`$. [Radical digit boxes and the closed-walk gap](binary-growth-at-moving-roots-of-two-in-a-prime-cycle.md#an-elementary-lower-bound-for-the-spectral-gap)

Finally take any $`L\to\infty`$ with $`E(a)L=o(Q)`$. The arbitrary-list moment estimate and the Kloosterman expansion in its product proof apply to this same list. For each $`y\ne0`$ there are $`p^{1-o(1)}`$ ordered representations $`hh'=y`$ with both losses at most $`E(a)e^{-L}`$. Equation (3) excludes losses at or below $`p^{-2\lambda}`$ for both factors. This realizes simultaneously the intermediate product counts, the absence of polynomially small losses and a fast high-order uninterrupted mark. In particular a theorem using only runs of a common ratio with an unbounded number of restarts cannot improve the constant in (1) uniformly. [Single-list moments and the product expansion](counting-frequencies-of-small-total-loss-from-one-binary-collision.md#every-nonzero-residue-is-a-product-of-two-frequencies-in-the-band)

## Every run on a single primitive orbit

There is also a construction at **every** sufficiently large prime in which all labels lie on one primitive orbit and $`B\to\infty`$ may be any integer sequence with $`B=o(n)`$. Put $`m=\lceil n/B\rceil`$, $`v=n-B(m-1)`$ and $`T_b=b(b+1)/2`$. Use the starts $`1,2,\ldots,B`$, with the first $`v`$ runs of length $`m`$ and all others of length $`m-1`$. For a proportion tending to one of the primitive $`x`$ in each field, simultaneously
```math
 \begin{aligned}
 E_n(x)&\ge Q-3\ln n,\qquad
 |\mathrm{supp}(a)|=(1+T_B)^{m-1}(1+T_v),
 \\ E(a)&=\big(\tfrac32+o(1)\big)\frac{n\ln B}{B},\qquad
 \ln|\mathrm{supp}(a)|=(2+o(1))\frac{n\ln B}{B}.
 \end{aligned}                                                         \tag{4}
```
For each fixed $`\lambda>0`$, every nonzero frequency at these same marks eventually has $`\ell_a(h)>p^{-2\lambda}`$. Every nonzero $`y`$ again has $`p^{1-o(1)}`$ intermediate-loss product representations whenever $`L\to\infty`$ and $`E(a)L=o(Q)`$.

Exclude the roots of all nonzero integer polynomials of degree at most $`m`$ with coefficient magnitudes at most $`2T_B`$. There are at most $`m(4T_B+1)^{m+1}=p^{o(1)}`$ excluded field elements: the coefficients are smaller than $`p`$, and $`m\ln(2B)=o(n)`$. At every other mark, the column sums in the restarted word have exactly their native integer equalities. In each of the first $`m-1`$ columns the possible integer values are the entire interval $`[0,T_B]`$; in the last column replace $`B`$ by $`v`$. The elementary interval assertion follows by adjoining the next integer $`j`$, which is at most $`1+T_{j-1}`$. Different columns use disjoint digits. These facts prove the support identity. The same polynomial exclusion gives distinct labels and exactly $`B-1`$ failures of the consecutive shift rule, including at the last site of a run.

For the collision law of one column on $`1,\ldots,b`$, Fourier inversion gives
```math
         u_b^{\mathrm{col}}=
         \int_{-1/2}^{1/2}\prod_{j=1}^b \cos^2(\pi j t)\,dt
                         \asymp (1+b)^{-3/2}.                            \tag{5}
```
On $`|t|\le1/b`$, the factors through $`\lfloor b/2\rfloor`$ bound the integrand above by $`e^{-c b^3t^2}`$ for $`b\ge2`$. On $`1/b\le |t|\le1/2`$ the geometric sum gives $`\sum_{j=1}^b\sin^2(\pi jt)\ge b/2-1/(2|\sin\pi t|)\ge b/4`$, hence the integrand is at most $`e^{-b/4}`$. Conversely it is bounded below by an absolute positive constant on $`|t|\le c b^{-3/2}`$, by $`-\ln\cos^2 z\ll z^2`$ for $`|z|\le1/4`$. Thus $`E(a)=-(m-1)\ln u_B^{\mathrm{col}}-\ln u_v^{\mathrm{col}}`$ has the asymptotic in (4). For the uninterrupted walk, averaging the random signed word difference over all multipliers gives $`\sum_x u_n(x)\le p2^{-n}+n-1\le n`$, since each nonzero difference has at most $`n-1`$ roots. Hence at most $`p/n^2`$ multipliers fail the first inequality in (4). This is a vanishing fraction even within the primitive marks: $`\varphi(p-1)\ge(p-1)/(1+\log_2 p)`$, by bounding the $`j`$th distinct prime divisor below by $`j+1`$ in the Euler product.

To protect the first run, set $`r=\lfloor\min(\sqrt m,Q^{1/4})\rfloor`$, so $`r\to\infty`$, and exclude marks admitting loss at most $`p^{-4/r}`$ on the first $`m-1`$ uninterrupted sites at any nonzero frequency. The short-tape pencil gives a primitive integer polynomial $`D`$ with $`D(x)=0\bmod p`$, degree $`1\le d\lt r`$ and $`M(D)^{m-O(r)}\le p`$. Here is why its constants allow this moving $`r`$. The centered integer tape has Euclidean norm at most $`p^{1-2/r}/\pi`$. The $`r`$ shifted columns have all $`r`$-minors divisible by $`p^{r-1}`$, while their absolute values are at most $`p^{r-2}`$. A dependence yields a bilateral recurrence after trimming at most $`r`$ observed sites. In its minimal recurrence of degree $`d\lt r`$, the first and last $`d`$-column square Hankel windows are invertible and separated by $`m-O(r)`$ shifts. The coefficients of their determinant pencil are divisible by $`p^{d-1}`$; on the unit circle the pencil has absolute value at most $`(2p^{1-2/r}/\pi)^d`$. Its primitive part is the power resultant of $`D`$ and therefore has measure $`M(D)^{m-O(r)}`$, as in the cited finite argument. Each coefficient of $`D`$ is thus bounded by $`2^r \exp[O(Q/m)]`$, and the number of possible roots across all such primitive polynomials is at most $`\exp[O(r^2+rQ/m)]=p^{o(1)}`$. This excludes every fixed polynomial loss eventually. The primitive ratio ensures that all the starts, including after arbitrary common nonzero scaling, lie on the same multiplicative orbit. The intermediate product counts now follow by the single-list argument used after (3). [Finite Hankel pencil before the original-width specialization](the-sharp-outer-edge-of-binary-affine-transmission.md#capturing-all-eligible-marks-by-a-finite-list)
