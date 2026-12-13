# Independent positions and the boundary integral for binary subset sums

Let $`p`$ be an odd prime, $`n=\lfloor\log_2 p\rfloor`$ and $`y\in\mathbb F_p^\times`$. The endpoint of a binary word is $`\sum_{j=0}^{n-1}b_jy^j`$. Write $`S_n(y)`$ for the set of endpoints, $`r_n(y)`$ for the largest number of positions on which all binary words have different endpoints, and $`c_n(y)`$ for the probability that two independent fair words have equal endpoints. Set $`V_t=(\ln\ln(6t)/\ln(6t))^3`$.

On a density-one set of primes, every multiplier of order greater than $`p^{1/3}`$ satisfies, for an absolute $`c>0`$,

```math
 r_n(y)\ge c nV_n,\qquad |S_n(y)|\ge 2^{c nV_n},\qquad
 c_n(y)\le 2^{-c nV_n}.
```

The structured assertion concerns a sequence where $`\ln|S_n(y)|=o(n)`$. Group the positions by their largest stride $`g`$ for which the class endpoint sets add injectively. For every fixed $`0\lt \epsilon\lt 1`$, there is a scale $`Q`$ such that, for a proportion tending to one of the primes $`q\in[Q,2Q]`$, one can keep blocks of $`g`$ consecutive sites spaced $`gq`$ apart. Of the approximately $`n/q`$ sites sampled this way, one can retain at least a $`1-\epsilon`$ fraction, in whole blocks, with every binary word recoverable. Here $`Q=A_\epsilon/V_u`$, where $`u`$ is the shortest span of a signed relation in the compressed class defined below. All positions lie in the original word. The structured choice is the point of the estimate. Its unstructured numerical rate also follows from earlier rank bounds.

The ordinary collision is a Fourier coefficient of an explicit nonnegative density of mass $`1-1/p`$. A sparse periodic sampling rule can force angular equidistribution of the eigenvalues of its own punctured transition matrix regardless of the multiplier. The final two sections compute these statements on their respective matrices. Since $`V_n\to0`$, the estimate leaves open whether $`c_n(y)\le 2^{-\delta n}`$ for a fixed $`\delta>0`$. Such a uniform bound in the order and prime ranges above would imply the Mahler-measure gap. [Finite-field criterion and its converse proof](https://arxiv.org/pdf/1810.13363#page=3)

## Transferring the equalities at a slow base

There is one density-one set of primes on which the following applies to any sequence of nonzero bases $`z`$ with $`|S_n(z)|=p^{o(1)}`$ and order greater than $`p^{1/3}/n`$. There is a nontorsion algebraic unit $`\alpha`$, whose monic minimal polynomial $`P`$ vanishes at $`z`$ modulo $`p`$, such that equality of any two binary words of width $`n`$ at $`z`$ is equivalent to equality at $`\alpha`$.

Here is a direct short-list proof. On a dyad $`X\le p\lt 2X`$ put $`w=\lfloor\ln X/(32\ln3)\rfloor`$ and $`B=\lfloor X^{1/8}\rfloor`$. List all nonconstant monic irreducible factors of the nonzero signed polynomials of width $`w`$, after removing initial monomials and making them monic. This gives at most $`w3^w`$ factors, each of degree below $`w`$, with constant coefficient of absolute value one and Mahler measure at most $`\sqrt w`$ by Jensen's inequality and Parseval. For each factor, at each of the at most two possible widths $`n`$, fix binary representatives of $`\min(B+1,|S_n(\alpha)|)`$ different algebraic endpoints.

For each pair of distinct representatives with difference $`G`$, the nonzero integer $`\mathrm{Res}(P,G)`$ has log absolute value at most $`(\deg P)\ln n+(n-1)\ln M(P)`$ by the product over roots of $`P`$. Each such integer has $`O(\ln(2n))`$ prime divisors in the dyad. Excluding these primes for all pairs and factors costs at most $`O(w3^w(B+1)^2\ln(2n))=X^{9/32+o(1)}`$ primes. Summing dyads gives an exceptional set of density zero among primes.

At a slow base $`z`$ there is a nontrivial collision among the first $`w`$ positions for all sufficiently large sequence members, because $`2^w>|S_n(z)|`$. One of the listed factors $`P`$ consequently vanishes at $`z`$. The selected representatives remain distinct there. Since $`|S_n(z)|\le B`$ eventually, all algebraic endpoints had representatives selected, and reduction is injective on them. If $`P`$ were cyclotomic of conductor $`a`$, the order of $`z`$ would be at most $`a\le2(\deg P)^2`$, contradicting its lower bound. The last inequality follows from $`\varphi(a)^2\ge a/2`$ by taking prime powers. This proves the transfer assertion.

## Finding blocks that can be combined

A signed return is a nonzero difference of binary words with sum zero. Fix its nonzero signs and call it minimal if no nonempty proper subsum vanishes. A slow word has such returns. Let $`g`$ be the gcd of all index differences within all minimal returns. Every return decomposes into minimal ones by removing zero subsums. It follows that a stride separates every return into returns on its individual residue classes exactly when it divides $`g`$. Equivalently the addition map from the product of the class endpoint sets to the full set is injective. In particular, the $`g`$ class endpoint sets add injectively even when some of their positions are discarded.

Put $`z=y^g`$ and $`m=\lceil n/g\rceil`$. Each original class is a nonzero scalar times an initial segment at $`z`$. Partitioning the first $`n`$ powers of $`z`$ into consecutive blocks of these same lengths shows that $`|S_n(z)|\le |S_n(y)|`$, by the product formula just proved. Also $`g\lt n`$, so $`z`$ meets the order condition for transfer. An original minimal return lies within one class and gives a signed return among the first $`m`$ powers of $`z`$. Let $`u`$ be the least span (largest exponent minus smallest) of any such return. Transfer and division by an initial monomial give $`d=\deg P\le u\lt m`$.

Write $`H=\ln M(P)`$. Dobrowolski's degree bound gives $`H\ge c_0 V_u`$, including bounded degrees after decreasing $`c_0>0`$. Also $`u\to\infty`$ on a slow sequence. Indeed if $`u`$ stayed bounded along a subsequence, then $`d`$ would stay bounded and the largest conjugate modulus $`\rho`$ would satisfy $`\ln\rho\ge H/d\ge c_1>0`$. At a fixed stride $`a`$ large enough that $`\rho^a\ge2`$, dominance of the leading power precludes every nonzero signed relation at $`\alpha^a`$. Sampling indices $`0,a,2a,\ldots`$ separately in every original class would give at least $`n/a`$ dissociated positions, contradicting slow growth. [Voutier's explicit degree estimate](https://arxiv.org/abs/1211.3110)

For a prime $`q`$ let $`K=\mathbb Q(\alpha)`$ and $`L=\mathbb Q(\alpha^q)`$. The relative degree $`e=[K:L]`$ is at most $`q`$. If $`e=q`$ then $`q\mid d`$. If $`1\lt e\lt q`$ then $`(N_{K/L}\alpha)^q=(\alpha^q)^e`$. Since $`(e,q)=1`$, Bézout gives a $`q`$-th root of $`\alpha^q`$ in $`L`$. Its ratio with $`\alpha`$ is a primitive $`q`$-th root of unity in $`K`$. The product of $`q-1`$ over primes of this second type divides $`d`$, by taking the compositum of the corresponding cyclotomic fields. Thus only $`O(\ln(2u)/\ln(Q-1))`$ primes in $`[Q,2Q]`$ can lower the degree. At all the others $`\ln M(\alpha^q)=qH`$ by the product over conjugates. For $`Q=A_\epsilon/V_u`$ the exceptional count is $`o(Q/\ln Q)`$, and $`Q=o(m)`$.

## Recovering nearly every sampled bit

We give the digit estimate used here to make the proof independent of other research drafts. Fix an algebraic unit $`\beta`$ with minimal polynomial $`F`$, a positive integer width $`h`$ and an integer alphabet size $`L\ge3`$. Write $`M=M(F)`$, $`\vartheta(t)=\sum_{k\in\mathbb Z}e^{-tk^2}`$ and $`\Lambda`$ for the integer coefficient vectors of length $`h`$ divisible as polynomials by $`F`$. For $`a>0`$,

```math
 \sum_{v\in\Lambda}e^{-a\|v\|_2^2}\le\vartheta(aM^2)^h.
```

Indeed the consecutive shifts of the monic $`F`$ of degree below $`h`$ are an integral basis of $`\Lambda`$. In increasing order, each Gram–Schmidt length is at least $`M`$. Subtracting a real combination of earlier shifts gives $`F`$ times a monic real polynomial, of coefficient norm at least its Mahler measure, hence at least $`M`$. In the resulting triangular expression for the norm, sum one integer coordinate at a time starting with the first basis vector and fixing the later coordinates. A shifted Gaussian sum is at most its unshifted value by Poisson summation. There are at most $`h`$ factors. This includes the zero-rank case.

For independent uniform digits in $`\{0,\ldots,L-1\}`$ let $`C`$ be the endpoint collision probability at $`\beta`$. Counting pairs with each difference gives

```math
 L^h C=\sum_{v\in\Lambda}\prod_i(1-|v_i|/L)_+
       \le\vartheta(M^2/L^2)^h .
```

Here $`(1-t)_+\le e^{-t^2}`$ for $`t\ge0`$. By Cauchy–Schwarz at least $`L^h\vartheta(M^2/L^2)^{-h}`$ different endpoints occur. Choose the lexicographically first word at each endpoint. Its positions with digits strictly between the two alphabet boundaries are binary dissociated: any signed relation there could be added in either direction, and one direction makes the word earlier while preserving its endpoint.

For any $`0\lt \eta\lt 1`$, choose $`L=\lceil 8/\eta\rceil`$. In a uniform word the number $`b`$ of boundary digits has $`\mathbb E 2^b=(1+2/L)^h`$. Thus the fraction with $`b\ge\eta h`$ is at most $`\exp[-(\eta\ln2-2/L)h]`$. If $`M`$ exceeds a constant depending only on $`\eta`$, then $`\ln\vartheta(M^2/L^2)\lt \eta\ln2-2/L`$. The representatives outnumber these boundary-heavy words. One representative supplies a binary dissociated set with more than $`(1-\eta)h`$ positions. Only the resulting binary relations need transfer to the prime field.

In the prime-stride construction put $`\beta=\alpha^q`$ and $`\eta=\epsilon/2`$. Enlarge $`A_\epsilon`$ so that $`M=\exp(qH)`$ exceeds this threshold. For $`h=\lceil\lfloor n/g\rfloor/q\rceil`$ take the same dissociated set of compressed indices $`j\lt h`$ in every class. Each has $`qj\lt m`$, so all its binary equalities transfer. Scaling and the injective addition of the $`g`$ classes show that all bits on the sites $`i+gqj`$, $`0\le i\lt g`$, $`j`$ selected, are jointly recoverable. The periodic sample allowing every $`j\ge0`$ up to the end has $`n/q+O(g)`$ sites, and the complete blocks account for a fraction tending to one since $`q=o(m)`$. This proves the asserted $`1-\epsilon`$ fraction.

Finally, if the first bound of the statement failed there would be a high-order sequence with $`r_n(y)/(nV_n)\to0`$. Among the binary words keep one lexicographically first representative per endpoint. Every coordinate set shattered by these representatives is dissociated, since a collision on that set would allow the later restricted pattern to be replaced by an earlier pattern. The Sauer–Shelah bound now gives $`|S_n(y)|\le\sum_{j\le r_n(y)}\binom nj=\exp(o(n))`$. The construction above gives $`r_n(y)\gg nV_u\gg nV_n`$ on this sequence, a contradiction. Conditioning on all bits outside a dissociated set bounds every endpoint probability by $`2^{-r_n(y)}`$, and hence gives the collision bound.

## The boundary integral for the original walk

Let $`D`$ be the row transition matrix on $`\mathbb F_p`$ of $`x\mapsto yx+B-B'`$ for fresh independent fair bits, and $`K`$ its principal submatrix on the nonzero states. Reversing digit order shows $`(D^n)_{00}=c_n(y)`$. Use the complex Euclidean inner product, linear in the second argument. Put $`v=e_0-p^{-1}{\bf1}`$ and let $`B_0`$ denote $`D`$ restricted to the orthogonal complement of the constants. The stationary term in the diagonal resolvent cofactor is explicit:

```math
 \frac{\det(I-zK)}{\det(I-zD)}-\frac{1}{p(1-z)}
   =\langle v,(I-zB_0)^{-1}v\rangle .
```

On nonconstant Fourier modes the digit-difference convolution multiplies by $`\cos^2(\pi k/p)`$ and dilation permutes the modes. Thus $`\|B_0\|=\cos^2(\pi/p)\lt 1`$. The right side has a finite Abel boundary value at each fixed prime. For $`R=(I-e^{i\theta}B_0)^{-1}`$ let $`f_y(\theta)=\|(I-B_0^*B_0)^{1/2}Rv\|^2`$. The identity $`R+R^*-I=R^*(I-B_0^*B_0)R`$ and the convergent resolvent series give

```math
 \int_0^{2\pi} f_y(\theta)\frac{d\theta}{2\pi}=1-\frac1p,\qquad
 \int_0^{2\pi}e^{-in\theta} f_y(\theta)\frac{d\theta}{2\pi}
      =c_n(y)-\frac1p \quad(n\ge1).
```

Thus the mass is fixed. The original subset-sum estimate bounds a specific oscillatory Fourier coefficient.

## Annular counts under periodic sampling

Take a period $`L`$ with $`a`$ active phases. Active phases use the full digit-difference update and inactive phases use only the dilation. Advance the phase at each step, and delete the physical zero at every phase. Write $`T`$ for the chronological product of the $`L`$ punctured one-step matrices and $`\mathcal K`$ for the punctured transition matrix including the phase. Then $`\det(I-z\mathcal K)=\det(I-z^L T)`$ by the trace expansion near zero and polynomial continuation. Indeed closed phase paths have lengths divisible by $`L`$, and $`\mathop{\mathrm{Tr}}\mathcal K^{Lj}=L\mathop{\mathrm{Tr}}T^j`$.

Each inactive matrix is a permutation. Permuting rows at an active phase gives a tridiagonal path matrix with diagonal $`1/2`$ and adjacent entries $`1/4`$. The leading minors of four times this matrix satisfy $`d_0=1`$, $`d_1=2`$ and $`d_k=2d_{k-1}-d_{k-2}=k+1`$. Its absolute one-step determinant is consequently $`p4^{-(p-1)}`$. All moduli are at most one by substochasticity and nonzero by the determinant. Counting eigenvalues with algebraic multiplicity gives

```math
 \frac{1}{L(p-1)}\sum_{\lambda\in\mathop{\mathrm{Spec}}\mathcal K}
       -\ln|\lambda|=\frac aL\left(\ln4-\frac{\ln p}{p-1}\right).
```

Each eigenvalue of $`T`$ supplies all $`L`$ equally spaced roots in the phase spectrum. In any radial band containing $`N`$ eigenvalues, a half-open angular interval of relative length $`s`$ contains $`sN`$ eigenvalues up to an error at most $`N/L`$. If $`a/L\to0`$ and $`L\to\infty`$, the mean loss formula places all but a vanishing fraction outside every fixed radius below one. The normalized counting measure therefore converges to uniform arclength on the unit circle for every multiplier. For the unmodified walk the preceding boundary integral retains the dependence on the multiplier that this sampling limit loses.
