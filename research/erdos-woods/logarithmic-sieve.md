# A logarithmic saving with partners of unrestricted height

**Update, 29 December 2026.** [Mingze Gao’s Lean theorem](https://github.com/JonahGao786/erdos-woods-lean/blob/52ae783c03156ce69982fb866ed52228b8ebf476/ErdosWoods/ErdosWoods.lean#L27-L29) gives injectivity for **five** consecutive terms. For **four**, [justin, version 2, Theorem 1](https://hexagonmath.org/pdf/2612.04228v2#page=1) reports a stronger one-sided statement. For $`1\le x\lt y`$, at some offset from zero through three a prime dividing $`y+i`$ fails to divide $`x+i`$. Thus the six-term sum below is empty. The argument here records what the sieve alone gives, including at length three. See the [comparison for length three](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/erdos-woods-research.md).

Let $`E_k(X)`$ count positive starts $`x\le X`$ admitting a positive partner $`y\ne x`$ with the same radicals at offsets $`0,\ldots,k-1`$. The partner has no height bound. The sieve gives the following estimates.

```math
E_3(X)\ll X/(\log X)^{1/30},\qquad
E_k(X)\ll_{k,\epsilon}X(\log X)^{1-(k-1)/2+\epsilon}\quad(k\ge4).
```

Consequently the reciprocals of **all** starts admitting a length-six match have finite sum. Neither estimate excludes one exceptional start. The first bound strengthens the [density-one theorem](almost-all-starts.md). [Erdős #850](https://www.erdosproblems.com/850)

## Two factorizations of the given start

Set $`K=k-1`$. At one of $`i=0,1`$ the ratio $`(y+i)/(x+i)`$ has nontrivial square class, by the [Pell lemma](pell-squareclasses.md). Its squarefree representative $`s>1`$ divides $`n=x+i`$. Put $`m=\min(s,n/s)`$ and $`v=n/m`$. Write $`h`$ for each of the $`K`$ nonzero shifts from this position to the other positions. As in the density proof, every prime $`p>2k`$ dividing $`mv+h`$ must satisfy $`(c_hm/p)=1`$, where $`(\cdot/p)`$ is the Legendre symbol. Take all $`c_h=1`$ if $`m=s`$, and take $`c_h=-h`$ if $`m=n/s`$. The latter follows by $`ms\equiv-h\pmod p`$. In the first case retain the condition that $`m`$ is squarefree and greater than one. We can count factorizations with $`m\le\sqrt{X+1}`$ and $`1\le v\le(X+1)/m`$ separately for the two cases and the two choices of $`i`$.

Write $`\chi_h(l)=(4c_hm/l)`$ for the Kronecker character and $`\sigma=1+1/\log z`$, with $`z`$ chosen below. At odd primes not dividing $`2k!m`$ this agrees with the Legendre symbol. In our sieves only primes $`p>2k`$ occur, and every prime of $`h`$ is then excluded. For $`p\mid m`$ none of the $`K`$ progressions can be hit.

## A mean estimate for the character factors

For each fixed nonzero integer $`c`$, consider $`L(\sigma,\chi_{4cm})`$ for $`D\le m<2D`$ and a fixed $`\sigma>1`$. Uniformly in $`\sigma`$, outside $`O_{c,B}(D/(\log D)^B)`$ values of $`m`$, every **nonprincipal** such value is $`O_{c,B}(\log\log(16D))`$, for any fixed $`B>0`$. Here $`\chi_{4cm}`$ denotes the same Kronecker character as above with $`c_h=c`$. All nonprincipal values are $`O_c(\log(3D))`$ by periodic cancellation after the modulus. In this argument finite bounded $`D`$ can be absorbed in constants.

For the mean estimate truncate the Dirichlet series at $`N=\lfloor D^{3/4}\rfloor`$. For a nonprincipal character of modulus $`O_c(D)`$, partial summation and Pólya–Vinogradov bound the tail by $`O_{c,\eta}(D^{1/2+\eta}/N)`$ for any fixed $`\eta>0`$. For an imprimitive character the same bound follows by inclusion-exclusion on the extra prime divisors and the divisor bound. [Pomerance, *Remarks on the Pólya–Vinogradov inequality*](https://math.dartmouth.edu/~carlp/pv.pdf)

Put $`U=(\log D)^{B+3}`$. The mean square over **all** $`m`$ in the interval of the terms with $`U<l\le N`$ is

```math
\ll_{c,\eta} \frac{\log(2U)}{U}+\frac{N^{1+2\eta}}{D}.
```

Indeed even $`l`$ have zero character. For odd $`l_1l_2`$ nonsquare the sum in $`m`$ is an incomplete nonprincipal Jacobi character sum times a constant of magnitude at most one. Pólya–Vinogradov bounds it by $`O_\eta((l_1l_2)^{1/2+\eta})`$. For the square products write $`l_1=b r^2`$, $`l_2=b s^2`$, with $`b`$ squarefree. The sum of $`1/(l_1l_2)`$ in this case is $`O(\log(2U)/U)`$, by summing $`O(1/(bU))`$ for $`b\le U`$ and $`O(1/b^2)`$ for $`b>U`$. Take $`\eta=1/16`$. Chebyshev's inequality now shows that the tail beyond $`U`$ is bounded by a constant off the indicated exceptional set. The initial sum is at most $`1+\log U`$.

For every fixed finite list of our characters, the mean on each dyadic interval of the product of their positive $`L`$-values to powers $`0\le b_h\le1`$ is therefore $`(\log\log(16D))^{O_k(1)}`$ when all are nonprincipal. Take $`B>2k`$ and use the individual logarithmic bound on the union of their exceptional sets. Summing with weight $`1/m`$ up to $`\sqrt{X+1}`$ costs at most $`(\log X)^{1+o(1)}`$ in total.

There is only one way a principal character can occur. In the complementary case $`i=1`$, the shift $`h=-1`$ has $`c_h=1`$, and this character is principal when $`m`$ is a square. The other $`c_h`$ are negative. For square $`m`$ all their nonprincipal characters are induced by fixed characters, up to removing Euler factors at primes dividing $`m`$; their $`L`$-values are at most $`(\log\log(16m))^{O_k(1)}`$. This follows from the fixed-modulus bound and $`\prod_{p\mid m}(1+1/p)\ll(\log\log(16m))^{O(1)}`$, by splitting the reciprocal prime sum at $`\log(3m)`$. The principal $`L`$-value is at most $`\zeta(\sigma)\ll\log z`$. Since $`\sum_{r\ge1}(\log\log(16r^2))^{O_k(1)}/r^2`$ converges, these square $`m`$ also cost at most $`(\log X)^{1+o(1)}`$ in the weighted sum of products.

## The finite sieve and its errors

Use $`R=\lceil C_k\log\log X\rceil`$ and $`z=\exp(\log X/(100R))`$. The constant $`C_k`$ may be taken arbitrarily large in terms of fixed $`k`$. For each $`m`$ and prime $`2k<p\le z`$ there are $`K`$ disjoint possible hits $`mv\equiv-h\pmod p`$ if $`p\nmid m`$. At a hit call its sign the corresponding character value. Put $`w_p=-1`$ at a negative hit, $`w_p=\alpha`$ at a positive hit, and $`w_p=0`$ otherwise. We will use $`\alpha=0`$ or $`\sqrt2-1`$. Define

```math
B(v)=\sum_{|S|\le R}\prod_{p\in S}w_p(v),
```

where $`S`$ ranges over subsets of the sieve primes. The expectation of $`B^2`$ over the interval of $`v`$ differs from $`\prod_{2k<p\le z}\mathbb E_p(1+w_p)^2`$ by $`O_k((\log X)^{-10k})`$. Here $`\mathbb E_p`$ is uniform expectation over the residues modulo $`p`$.

To verify this, each pair of subsets in the truncated square has period at most $`z^{2R}`$. Its interval average differs from its complete average by $`O(z^{2R}/\sqrt X)`$. There are at most $`z^{2R}`$ pairs, since a subset of size at most $`R`$ is identified by its product at most $`z^R`$. Chinese remaindering factors the complete averages. To compare to the untruncated independent product, sum the absolute expectations of the missing terms. For $`|S|>R`$ insert $`2^{|S|-R}`$ and sum also over all second subsets. The resulting bound is $`2^{-R}\prod_p(1+5K/p)`$, since $`\mathbb E_p|w_p|,\mathbb E_p w_p^2\le K/p`$. The same bound applies when the second subset is too large. The choice of $`C_k`$ absorbs this error.

Uniformly in a real Dirichlet character $`\chi`$, $`\sum_{p\le z}\chi(p)/p\le\log L(\sigma,\chi)+O(1)`$. Expand the absolutely convergent Euler product. Replacing $`p^{-\sigma}`$ up to $`z`$ by $`1/p`$ and omitting the tail beyond $`z`$ both cost $`O(1)`$ by partial summation with the Chebyshev prime bound.

When $`\alpha=0`$, the complete product is the probability of no negative hit. Its logarithm is at most
$`-(K/2)\log\log z+\frac12\sum_h\log L(\sigma,\chi_h)+O_k(1+\sum_{p\mid m}1/p)`$.
This follows by counting the negative signs as $`(1-\chi_h(p))/2`$ at $`p\nmid m`$ and omitting $`p\mid m`$. The last reciprocal sum is $`O(\log\log\log(32X))`$. At an admissible factorization $`B=1`$. Summing the resulting bound over $`m`$ by the mean estimate proves the asserted estimate for $`k\ge4`$.

## The three-term question

Here $`K=2`$. A typical given start $`n`$ has at least $`T=\lfloor(4/5)K\log\log z\rfloor`$ hits, counting all sieve primes dividing the two shifted terms. The number failing this is
$`O(X(\log X)^{-K(1-\theta+\theta\log\theta)+o(1)})`$, with $`\theta=4/5`$.

Indeed for the number $`V`$ of hits, the average of $`\theta^V`$ is at most $`\prod_{2k<p\le z}(1-(1-\theta)K/p)+O((\log X)^{-10k})`$. Use the even Bonferroni truncation through degree $`2R`$ for the local hit indicators weighted by $`1-\theta`$ (or thin hits independently with this probability). The periodic errors are $`O(z^{4R}/X)`$, and on the independent model the absolute omitted tail is at most $`2^{-2R}\prod_p(1+2K/p)`$. Markov's inequality at $`\theta^T`$ gives the stated estimate. This removal counts starts before summing over their possible factorizations.

Take $`\alpha=\sqrt2-1`$. The complete local mean of $`(1+w_p)^2`$ is now $`1+\sum_h\chi_h(p)/p`$, also valid at $`p\mid m`$. Thus the product is $`O_k(\prod_h L(\sigma,\chi_h))`$. At an admissible factorization all its hits are positive. Keeping all subsets of any $`T\le R`$ hits in $`B`$ gives $`B^2\ge(1+\alpha)^{2T}=2^T`$, since every remaining summand is nonnegative there. The weighted character estimate counts at most $`X(\log X)^{1-\theta K\log2+o(1)}`$ admissible retained starts. Both $`\theta K\log2-1`$ and $`K(1-\theta+\theta\log\theta)`$ exceed $`1/30`$, proving the first bound.

For $`k=6`$ the second bound permits any saving below $`3/2`$. Partial summation proves convergence of the reciprocal sum. Even convergence allows arbitrarily long isolated runs far out on the number line, so it gives no absolute upper bound on the matching length.
