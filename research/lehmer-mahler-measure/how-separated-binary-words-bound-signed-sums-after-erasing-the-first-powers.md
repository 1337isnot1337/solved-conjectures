# How separated binary words bound signed sums after erasing the first powers

Fix an odd prime $`p`$, put $`n=\lfloor\log_2 p\rfloor`$, and choose $`y\in\mathbb F_p^\times`$. For $`1\le k\lt n`$, let $`R_k(p,y)`$ be the smallest absolute value of a nonzero centered residue represented by $`\sum_{i=k}^{n-1}a_i y^i`$ with $`a_i\in\{-1,0,1\}`$. Let $`\lambda_k>1`$ be the unique solution of $`\lambda_k^k=\lambda_k^{k-1}+1`$. For **every** such $`p,y,k`$,
```math
R_k(p,y)\le\frac{p}{N_k(n-k)}\le p\,\lambda_k^{-(n-k)},
```
where $`N_k(m)`$ counts binary words on $`m`$ sites whose ones have pairwise distances at least $`k`$. This estimate also determines the last starting site from which a finite signed sum at any fixed Salem number can equal a nonzero integer.

## A collision gives one, and distinct words give a small gap

Write $`m=n-k`$ and index the words from site zero. If their values at $`y`$ are distinct, multiplication by $`y^k`$ gives $`N_k(m)`$ distinct residues on the retained sites. Their cyclic gaps sum to $`p`$. A shortest gap is a nonzero difference of two retained words and has circle distance at most $`p/N_k(m)`$.

If two words agree at $`y`$, delete their common prefix and move their first differing site to zero. Since $`y`$ is invertible, their difference $`D=A-B`$ still vanishes there, where $`A,B`$ are binary polynomials with $`k`$-separated ones. Choose the sign so $`A(0)=1`$ and $`B(0)=0`$. Below degree $`k`$, the only term of $`A`$ is its constant. The corresponding part of $`B`$ is zero or one monomial $`T^j`$ with $`0\lt j\lt k`$. In the first case put $`Q=1`$. In the second put $`q=\lceil k/j\rceil`$ and $`Q=1+T^j+\cdots+T^{(q-1)j}`$. Then $`QD\equiv1\bmod T^k`$, since $`Q(1-T^j)=1-T^{qj}`$ in the second case. Each of $`QA,QB`$ still has binary coefficients because the shifted copies of $`Q`$ at the ones of either word are disjoint. Thus $`1-QD`$ is a signed polynomial supported on sites $`k`$ through $`n-1`$ and has value one at $`y`$. This gives the asserted bound since $`N_k(m)\le 2^m\lt p`$.

Sorting words by their first bit gives $`N_k(m)=N_k(m-1)+N_k(m-k)`$ for $`m\ge1`$, with $`N_k(s)=1`$ for $`s\le0`$. Induction gives $`N_k(m)\ge\lambda_k^m`$.

## The last site allowing an integer at a Salem number

Let $`\beta`$ be a Salem number and $`b(\beta)`$ the largest starting site $`k\ge0`$ for which a finite signed sum equals a nonzero rational integer at $`\beta`$. Write $`H=\ln\beta`$. Then
```math
b(\beta)=\left\lceil\frac{-\ln(1-e^{-H})}{H}\right\rceil-1 .
```
The integer one occurs for every starting site through this cutoff. Indeed, a signed tail beginning at $`k`$ has absolute value strictly less than $`\beta^{-k}/(1-\beta^{-1})`$ at the reciprocal conjugate. If this bound is at most one, the tail cannot equal a nonzero integer.

For the converse, let $`\alpha`$ be any algebraic unit of degree $`d`$ and write $`M(\alpha)=\prod_{\sigma}\max(1,|\sigma\alpha|)`$ over all complex embeddings. The number of distinct signed sums of width $`m`$ at $`\alpha`$ is $`O_\alpha((m+1)^d M(\alpha)^m)`$. In the Minkowski embedding of the ring of integers, each value lies in a box of coordinate radii $`m\max(1,|\sigma\alpha|)^{m-1}`$. Enlarging by a fixed lattice fundamental cell bounds the count by the resulting volume, counting a complex coordinate twice. At $`\alpha=\beta`$, the measure is $`\beta`$. If $`\beta^{-k}/(1-\beta^{-1})>1`$, equivalently $`\beta\lt\lambda_k`$ for $`k\ge1`$, the separated words outnumber all possible values for large $`m`$. Normalizing a collision as above gives a finite signed representation of one from site $`k`$. Site zero works directly. Solving the strict inequality gives the stated ceiling, including the endpoint convention.

## Upper bounds from reductions of a fixed unit

For fixed $`k`$, let $`e_k`$ be the supremum of $`\epsilon\in[0,1]`$ such that on a set of primes of relative natural density one, $`R_k(p,y)\le p^{1-\epsilon}`$ for all sufficiently large $`p`$ and every $`y`$ of multiplicative order greater than $`p^{1/3}`$. The prime set may depend on $`k,\epsilon`$. The finite bound gives $`e_k\ge\log_2\lambda_k`$, since the fixed multiplicative constant is absorbed at every smaller exponent.

Suppose a fixed nontorsion algebraic unit $`\alpha`$ admits no finite signed tail from site $`k`$ equal to a nonzero integer. Then $`e_k\le\log_2 M(\alpha)`$. To prove this, take any $`\log_2 M(\alpha)\lt\epsilon\le1`$ and consider $`X=2^n\le p\lt2X`$. Pair each algebraic tail value $`z`$ of width $`n`$ with each integer $`0\lt |u|\le(2X)^{1-\epsilon}`$. The norm of $`z-u`$ is a nonzero integer of logarithmic absolute size $`O_\alpha(n)`$ by the coordinate bounds above. Each norm therefore has $`O_\alpha(1)`$ distinct prime divisors in the dyad. The number of excluded primes is at most
```math
O_\alpha\!\left((n+1)^d X^{1-\epsilon+\log_2 M(\alpha)}\right)=o(X/\ln X).
```
By Chebotarev's density theorem, a fixed positive proportion of primes in each sufficiently large dyad split completely in the normal closure of $`\mathbb Q(\alpha)`$. Also discard primes dividing any norm of $`\alpha^j-1`$ for $`1\le j\le(2X)^{1/3}`$. These norms are nonzero and their product has logarithmic absolute size $`O_\alpha(X^{2/3})`$, by bounding the conjugate factors. A positive proportion of primes in each dyad remains. Their reductions of $`\alpha`$ have the required order and miss every nonzero centered integer up to $`p^{1-\epsilon}`$. This contradicts the density-one requirement for $`\epsilon`$.

## Sharp exponents and the two gap questions

For $`1\le k\le5`$ one has the **unconditional equality** $`e_k=\log_2\lambda_k`$. For $`k=1`$ the lower bound is already one. For $`2\le k\le5`$, $`\lambda_k`$ is a Pisot unit. To check this, set $`P_k(T)=T^k-T^{k-1}-1`$. The second root for $`k=2`$ is $`-1/\lambda_2`$. For $`k=3`$, the cubic has only one real root and the other pair has squared modulus $`1/\lambda_3`$. For $`k=4`$, the derivative gives two real roots, $`\lambda_4`$ and $`-s`$, with $`s^3+s^4=1`$. Writing $`r=1/\lambda_4`$ gives $`r+r^4=1`$, hence $`s>r`$. The other pair has squared modulus $`1/(s\lambda_4)\lt1`$. For $`k=5`$, factor $`P_5=(T^2-T+1)(T^3-T-1)`$. The positive root belongs to the cubic, whose nonreal pair has squared modulus $`1/\lambda_5`$. Now take $`\alpha=1/\lambda_k`$. Its measure is $`\lambda_k`$ by the unit norm. Every finite tail has absolute value strictly below $`\alpha^k/(1-\alpha)=1`$ at this real embedding. The prime bound above gives equality.

If Salem numbers approach one, the same equality holds for **every fixed** $`k`$. Given such a sequence $`\beta_i\to1`$, take $`j_i=\lceil\ln\lambda_k/\ln\beta_i\rceil`$. Its powers satisfy $`\lambda_k\le\beta_i^{j_i}\lt\lambda_k\beta_i`$. Each power is Salem. The unique expanding embedding of $`\beta_i`$ is the only extension of the expanding embedding of its power, so the fields have equal degree and the reciprocal and unit-circle conjugates persist. The reciprocal conjugate excludes each nonzero integer, including when the infinite tail sums exactly to one. The sieve gives $`e_k\le\log_2(\beta_i^{j_i})`$ separately for each fixed $`i`$. Taking the limit proves equality. Thus a strict gain at a single $`k`$ would prove a gap above one for Salem numbers.

For example, Lehmer's degree-ten Salem number $`\tau`$ is the unique real root greater than one of $`T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$. Substituting $`1.176\lt\tau\lt1.177`$ in the tail bounds gives $`b(\tau)=11`$. Applying the sieve at $`k=12`$ yields the unconditional interval
```math
\log_2\lambda_{12}\le e_{12}\le\log_2\tau,\qquad
\log_2\lambda_{12}\approx0.2301424386,\quad\log_2\tau\approx0.2342325217 .
```
Whether the first inequality is strict remains open. [Smyth's survey of Salem numbers](https://www.maths.ed.ac.uk/~chris/papers/Salem_survey0814.pdf#page=5)

The **full Lehmer conjecture** is equivalent to $`\inf_{k\ge1}e_k>0`$. In the forward direction the finite-field criterion gives a uniform lower bound $`p^\delta`$ on the size of the ordinary binary support at width $`n`$ for the same high-order multipliers on a density-one set. Erasing $`k`$ sites reduces support size by a factor of at most $`2^k`$. Spacing the remaining support gives $`e_k\ge\delta`$ for every fixed $`k`$. Conversely, if Lehmer fails, for every $`\eta>0`$ there exists a nontorsion algebraic unit $`\alpha`$ with $`1\lt M(\alpha)\lt2^\eta`$. Indeed a polynomial of measure below two has unit leading and nonzero constant coefficients after removing powers of $`T`$ and choosing the positive leading sign, and one can take a noncyclotomic irreducible factor. The unit has a contracting conjugate of modulus $`r\lt1`$ by Kronecker's theorem and the unit norm. Choose a fixed $`k`$ with $`r^k/(1-r)\le1`$. The sieve gives $`e_k\lt\eta`$, proving the converse. The common positive exponent for all $`k`$ remains open. [Finite-field criterion, Theorem 4(c)](https://arxiv.org/pdf/1810.13363#page=3) · [Original-width quantifiers and proof](https://github.com/sashakolpakov/solved-conjectures/blob/e55694f92c78aa6aa71b7f6713a54786fedf3328/research/lehmer-mahler-measure/how-the-shortest-relation-controls-binary-collisions-and-closed-walk-meetings.md)
