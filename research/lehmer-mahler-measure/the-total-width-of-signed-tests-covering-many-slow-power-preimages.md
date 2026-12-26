# The total width of signed tests covering many slow power preimages

At an odd prime $`p`$ put $`n=\lceil\log_2p\rceil`$. Write $`S_m(x)`$ for the sums of subsets of the first $`m`$ powers of $`x`$, starting at $`1`$, and $`E_m(x)`$ for minus the logarithm of the collision probability of two independent fair binary sums. A signed test is a nonzero polynomial with coefficients in $`\{-1,0,1\}`$, normalized by shifting its least exponent to zero. Its **width** is the difference between its largest and smallest occupied exponents. It returns at $`x`$ if it vanishes there. An *indecomposable* return has no nonempty proper vanishing subsum. Its spacing is the gcd of the differences of its occupied exponents.

Let $`\tau`$ be Lehmer's degree-ten Salem number. For every $`\varepsilon>0`$, a positive proportion of the primes in every sufficiently large dyadic interval have $`\gg_\varepsilon n`$ distinct multipliers $`x_b`$ of the same order greater than $`\sqrt p`$, indexed by integers $`b\asymp_\varepsilon n`$, such that
```math
                  p^{\log_2\tau}\le |S_n(x_b)|\le p^{\log_2\tau+\varepsilon}.       \tag{1}
```
Here $`\log_2\tau=0.23423\ldots`$. The sets of spacings of all indecomposable returns of width below $`n`$ are pairwise disjoint across these multipliers. Each set contains $`b`$, and all its elements are multiples of $`b`$. The shortest returning test at $`x_b`$ has width exactly $`10b`$ and is unique up to sign and translation. Its nine terms have $`\gg n`$ translates inside the original word.

For any subfamily indexed by $`B'`$, the least total width of a collection of signed tests of individual widths below $`n`$ returning at every mark in the subfamily is exactly
```math
                                     10\sum_{b\in B'} b.                         \tag{2}
```
Tests may be selected after all the marks are known. Covering the full family requires $`\gg_\varepsilon n`$ tests and total width $`\asymp_\varepsilon n^2`$. The order of the family size is optimal for disjoint nonempty spacing sets, since all spacings lie in $`[1,n-1]`$.

## What the elementary returns determine at an arbitrary mark

At any nonzero multiplier let $`g`$ be the gcd of the spacings of all its indecomposable returns of width below $`n`$. Take $`g=0`$ if there are none. For every $`k\ge1`$, the entire binary equality partition factors as the product of its partitions on the $`k`$ residue classes of exponents if and only if $`k\mid g`$. Indeed every signed return partitions into disjoint indecomposable subsums by removing minimal vanishing subsums successively. If $`k\mid g`$, each of these lies in one class. Conversely a minimal subsum meeting two classes gives a pair of binary words whose full equality cannot split along those classes.

In particular, writing $`a=\gcd(k,g)`$, one has
```math
       E_n(x)\ge \frac ak E_n(x^k),\qquad
       \ln|S_n(x)|\ge \frac ak\ln|S_n(x^k)|.                               \tag{3}
```
For either functional $`J`$, the exact partition at stride $`a`$ gives $`J_n(x)=\sum_{s<a}J_{m_s}(x^a)`$, where the lane lengths $`m_s`$ sum to $`n`$. For any stride $`t`$, retaining one lane gives $`J_m(y)\ge J_l(y^t)`$ at that lane's length $`l`$. For support this follows by setting other bits to zero, and for collision entropy it follows by convolution contraction in $`\ell^2`$. The sum over the $`t`$ lane lengths is at least $`J_m(y^t)`$ by concatenating independent blocks. Thus $`J_m(y)\ge J_m(y^t)/t`$. Apply this with $`t=k/a`$ to each of the $`a`$ lanes and concatenate once more to obtain (3), including empty lanes.

## Simultaneous native equality for every signed word

Fix a nontorsion algebraic unit $`\alpha`$ with $`H=\ln M(\alpha)<\ln2`$. Put $`K=\mathbb Q(\alpha)`$, $`d=[K:\mathbb Q]`$, and let $`P`$ be its minimal polynomial. Choose a homomorphism to $`\mathbb Z`$ on the unit group modulo torsion whose value at $`\alpha`$ is a nonzero integer $`v`$. Whenever $`(b,v)=1`$, the degree of $`\beta=\alpha^{1/b}`$ over $`K`$ is $`b`$. Indeed, if that degree is $`e`$, then $`N_{K(\beta)/K}(\beta)^b=\alpha^e`$. Applying the homomorphism gives $`b\mid ev`$, and the binomial equation gives $`e\le b`$. Hence $`P(T^b)`$ is the minimal polynomial of $`\beta`$.

Words at $`\beta`$ split into independent native lanes, one for each basis element $`1,\beta,\ldots,\beta^{b-1}`$ over $`K`$. The number of distinct native values of **all signed words** through length $`n`$ is at most
```math
                         \exp\{nH+O_\alpha(b\ln(2+n/b))\}.                    \tag{4}
```
At every embedding, the signed lane words of length $`m`$ have modulus at most $`m\max(1,|\sigma\alpha|^{m-1})`$. Disjoint translates of a bounded fundamental cell of the fixed power order give $`O_\alpha((2+m)^d e^{mH})`$ points by volume, counting both real dimensions at a complex place. Multiply these bounds at the actual lane lengths.

On $`X<p\le2X`$ there are at most two original widths. Fix $`\delta>0`$ sufficiently small in terms of the source and $`\varepsilon`$. Simultaneously for $`\delta n\le b\le2\delta n`$ with $`(b,v)=1`$, (4) is at most $`X^\kappa`$ for a fixed $`\kappa<1`$. Choose one signed representative per nonzero native value. Its absolute norm has logarithm at most $`bd\ln n+nH`$ because $`M(P(T^b))=M(P)`$. That integer has $`O_\alpha(\ln(2n))`$ prime divisors in the dyad. Deleting these divisors for all representatives and $`O(n)`$ strides removes $`o(X/\ln X)`$ primes. At every remaining reduction $`x_b`$ of $`\beta`$, every signed word taking value zero in the original window vanishes natively, and every native return reduces to zero. Indeed, words of the same native value have the same reduction.

A positive proportion $`\rho_\alpha`$ of the dyadic primes admit a reduction $`y`$ of $`\alpha`$ of order above $`\sqrt p`$, by the fixed-source order estimate on completely split primes. [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

At a positive proportion of these primes, $`\gg_{\alpha,\delta}n`$ integers in $`[\delta n,2\delta n]`$ are coprime to $`v(p-1)`$. Fix $`Y`$ larger than all prime divisors of $`v`$. First retain integers coprime to the product of primes through $`Y`$, of density $`c_Y=\prod_{\ell\le Y}(1-1/\ell)\gg1/\ln(2Y)`$ by Mertens' estimate. The number lost to larger prime divisors of $`p-1`$ is at most $`3\delta n\sum_{Y<\ell\le2\delta n,\,\ell\mid p-1}1/\ell`$, with $`\ell`$ prime. The average of this sum of reciprocals over all dyadic primes is $`O(1/Y)`$: apply Brun–Titchmarsh uniformly for $`\ell=O(\ln X)`$ and sum $`1/(\ell(\ell-1))`$. With $`Y`$ fixed sufficiently large, Markov's inequality removes fewer than $`\rho_\alpha/2`$ of the dyadic primes and leaves at least $`c_Y\delta n/4`$ candidate labels per remaining prime for large $`X`$. [Brun–Titchmarsh inequality, Lemma 2.6](https://www.numdam.org/item/10.5802/jtnb.1024.pdf#page=6)

Connect two candidate labels when their lcm is at most $`n`$. Adjacent labels have ratio $`i/j`$ with $`i,j\le1/\delta`$, so the degree of this graph is bounded in terms of $`\delta`$. Greedy selection retains $`\gg_{\alpha,\delta}n`$ labels with pairwise lcm greater than $`n`$. At each good prime fix one high-order $`y`$ and let $`x_b^b=y`$. The unique such $`x_b`$ is a root of $`P(T^b)`$ and has the order of $`y`$ since $`(b,p-1)=1`$. Distinct labels give distinct marks, since otherwise their difference would be a nonzero multiple of that order.

## Exact cost of covering the family

Native lane independence forces every indecomposable return at $`x_b`$ into one residue class modulo $`b`$. Distinct marks cannot share an elementary spacing below $`n`$ since their labels have lcm greater than $`n`$. More generally, any signed test of width $`w<n`$ vanishing at some of the marks is divisible over $`\mathbb Q[T]`$, after normalization, by each of their distinct irreducible polynomials $`P(T^b)`$. Thus $`w\ge d\sum b`$ over all marks hit by that test. Summing over any cover gives the lower bound in (2) when $`d=10`$.

For $`\alpha=\tau`$ the explicit minimal polynomial
```math
                        P(T)=T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1
```
is itself a signed test. Impose $`\delta<1/40`$ as well. At $`x_b`$, $`P(T^b)`$ attains width $`10b<n/2`$. A returning test of this width must be a scalar multiple of it after shifting, and its coefficients force scalar $`\pm1`$. No proper nonempty subsum vanishes, since a nonzero multiple of that degree must use all its terms. Its spacing is $`b`$, and $`n-10b`$ translates fit. The individual tests attain (2) for every subfamily and give $`g=b`$ in (3). [Lehmer's Salem polynomial](when-two-geometric-walks-have-the-same-dyadic-relation-code.md#an-explicit-pair-and-a-certificate-for-its-true-returns)

For completeness, $`|S_m(\tau)|\ge\tau^m`$. The real sums have endpoints zero and $`(\tau^m-1)/(\tau-1)`$ and gaps at most one. For the gap bound, add a translate by $`\tau^m`$ at each step, observing that its start is at most one above the preceding largest endpoint since $`\tau<2`$. Taking the exact native product over lanes gives the lower bound in (1). Estimate (4) gives the upper bound after decreasing $`\delta`$. Thus one nine-term shape works across all marks when its stride may depend on the mark, and no elementary spacing works at even two of them.

If Lehmer's conjecture fails, take $`\alpha`$ above with $`H`$ arbitrarily small. For every fixed $`\eta>0`$, decreasing $`\delta`$ makes the same linear family satisfy $`E_n(x_b)\le\ln|S_n(x_b)|<\eta n`$. There is a fixed indecomposable signed return $`G`$ at $`\alpha`$: a collision exists for a sufficiently large length by (4) at $`b=1`$, and one may take a minimal subsum. Decrease $`\delta`$ once more to fit $`G(T^b)`$ at every mark. The lower bound $`d\sum b`$ still holds and the individual tests $`G(T^b)`$ give a matching order of total width. The positive prime proportions and family-size constants may depend on $`\eta`$. An unconditional positive entropy rate at every high-order original multiplier remains open.
