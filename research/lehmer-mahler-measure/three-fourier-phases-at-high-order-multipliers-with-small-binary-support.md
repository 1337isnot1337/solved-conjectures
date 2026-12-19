# Three Fourier phases at high-order multipliers with small binary support

For an odd prime $`p`$ put $`n=\lfloor\log_2 p\rfloor`$. For a nonzero multiplier $`y`$, let $`\mu_y`$ be the law of the ordinary sum of independent fair bits times $`1,y,\ldots,y^{n-1}`$. Let $`K_2(y)=1/\sum_a\mu_y(a)^2`$ be its effective support size, bounded above by its ordinary support size. Set $`e_p(t)=\exp(2\pi i t/p)`$.

There is a set of relative prime density one on which the following holds for every sufficiently large $`p`$. If $`\mathop{\mathrm{ord}}_p(y)>2n^2`$ and $`K_2(y)\le p^{0.30}`$, then for every triple of distinct original positions $`0\le i,j,k<n`$ and all three circle arcs $`I,J,L`$,

```math
 \left|\Pr\{X_i\in I,\ X_j\in J,\ X_k\in L\}
             -\Pr\{X_i\in I\}\Pr\{X_j\in J\}\Pr\{X_k\in L\}\right|
          \le C(\ln p)^{13} K_2(y)/p,                                    \tag{1}
```

where $`X_i=(\xi y^i\bmod p)/p`$ for one uniform $`\xi\in\mathbb F_p`$. All positions here belong to the same logarithmic window. The order cutoff includes $`\mathop{\mathrm{ord}}_p(y)>p^{1/3}`$ for large $`p`$.

This gives a growth test in the original cyclic group. If some triple has box discrepancy at least $`\Delta`$, then $`K(y)\ge K_2(y)\ge\min(p^{0.30},c\Delta p/(\ln p)^{13})`$. For fixed subplastic units, a separate argument below gives discrepancy at most $`C_\beta(\ln p)^{12}/p`$ regardless of the effective support. An explicit Salem number has this three-site property and an exact relation at four sites.

## The cost in Mahler measure of any trinomial

Let $`\vartheta`$ be the real root greater than one of $`X^3-X-1`$. Every nontorsion algebraic unit $`\alpha`$ satisfying a trinomial with arbitrary nonzero rational coefficients has Mahler measure at least $`\vartheta`$. After shifting the exponents, write the relation as $`A+B\alpha^u+C\alpha^v=0`$, with $`0<u<v`$. For a nonreciprocal unit this follows from Smyth's theorem. For a reciprocal unit, $`\alpha^{-1}`$ is a conjugate. Multiplying the two expressions for $`-C\alpha^{\pm v}`$ gives
```math
            \alpha^u+\alpha^{-u}=(C^2-A^2-B^2)/(AB)\in\mathbb Z .
```
Integrality follows since $`\alpha`$ is a unit. This integer has absolute value at least three, since the other possible values give only roots of unity. Thus $`z=\alpha^u`$ generates a real quadratic field $`E`$. Put $`d=[\mathbb Q(\alpha):E]`$ and $`w=N_{\mathbb Q(\alpha)/E}(\alpha)`$. Then $`w^u=z^d`$, so $`w`$ is a nontorsion unit and its absolute logarithmic Weil height satisfies $`h(w)=d h(\alpha)`$. A reciprocal irreducible polynomial of a nontorsion unit has even degree and constant term one. Hence $`N_{E/\mathbb Q}w=1`$. Its integer trace has absolute value at least three, giving $`M(\alpha)=\exp(2h(w))\ge (3+\sqrt5)/2`$. For a binomial, a nonzero algebraic unit root has a rational power, necessarily $`\pm1`$. [Smyth's theorem for nonreciprocal algebraic integers](https://doi.org/10.1112/blms/3.2.169)

## A finite collision bound at each factor

A monic irreducible unit polynomial $`P`$ of measure $`M>1`$ has the following elementary atom bound for fair binary sums at any of its roots at every length $`n`$:
```math
              \max_x\mu_\alpha(x)\le
                 \exp[-n(1-M^{-2})/2].                                    \tag{2}
```
Here is a proof retaining the constant used below. Take a real companion $`T`$ for the product of the complex linear factors of $`P`$ whose roots lie strictly inside the unit disk. This factor is real, and $`|\det T|=a=M^{-1}`$ by the unit constant term. For a cyclic vector $`b`$, the convergent positive definite matrix $`G=\sum_{j\ge0}T^jbb^\mathsf{T}(T^\mathsf{T})^j`$ gives $`A=G^{-1/2}TG^{1/2}`$ with $`AA^\mathsf{T}=I-\delta^2 vv^\mathsf{T}`$, where $`v`$ is a unit vector and $`\delta^2=1-a^2`$. This follows by subtracting the shifted series and taking determinants.

Start from the standard Gaussian density $`\phi`$, and apply a step $`w\mapsto Aw\pm a\delta v`$ with a fair sign. The resulting density divided by $`\phi`$ is
```math
            a^{-1} e^{-\delta^2/2}e^{-s^2/2}\cosh s,\qquad
                     s=\delta v^\mathsf{T}w/a ,
```
as can be seen in an orthonormal basis with first vector $`v`$. Since $`\cosh s\le e^{s^2/2}`$, iterating the positive transition bounds the density by $`(a^{-1}e^{-\delta^2/2})^n\phi`$. Each group of words with the same translation center contributes its weight times $`a^{-n}\phi(0)`$ at that center. Its weight is at most $`e^{-n\delta^2/2}`$. Equal scalar readings at $`\alpha`$ give equal centers because $`P(A)=0`$. Changing signs to binary digits is an affine change. This proves (2). [Earlier optimized Gaussian bound](https://github.com/1337isnot1337/solved-conjectures/blob/c63660c57a04d3f92bea9dd3eccb99ea2ae5e7c7/research/lehmer-mahler-measure/the-sharp-lehmer-bound-and-signed-polynomial-gcds.md)

Put $`u_0=(1-\vartheta^{-2})/2`$, so $`u_0/\ln 2>0.30`$. For the root of any noncyclotomic irreducible factor of a binomial or trinomial, the native fair collision probability is at most $`e^{-n u_0}`$. For unit roots use (2) and the preceding measure bound. For any nonzero root which is not an algebraic unit the binary words are all distinct, since a nonzero signed word difference, after removing an initial monomial, has leading and constant coefficients $`\pm1`$. In that case the collision probability is $`2^{-n}`$.

## A simultaneous prime sieve with coefficient products

Let $`D_3(y)`$ be the least product of the magnitudes of the nonzero coefficients of a nonzero integer relation supported on at most three distinct sites in $`[0,n)`$ and vanishing at $`y`$ modulo $`p`$. Divide out any common factor coprime to $`p`$ and trim leading zero sites. An ordinary two-site relation shows $`D_3\le p/2`$ for $`n\ge2`$, so a minimizing relation has no nonzero coefficient divisible by $`p`$. On a density-one set of primes we claim
```math
                \sum_a\mu_y(a)^2\le e^{-n u_0}
                               + C D_3(y)n^{10}/p                         \qquad(3)
```
for every multiplier satisfying the order cutoff.

Work on the dyad $`X=2^n\le p<2X`$. For a dyadic cap $`D\le 2X`$ there are $`O(D n^4)`$ possible binomials and trinomials $`Q`$ after trimming, choosing signs and requiring coefficient product at most $`D`$. Indeed there are at most $`O(n^2)`$ exponent patterns, and $`\sum_{a b c\le D,\ a,b,c\ge1}1\le D(1+\ln D)^2`$. Take primitive polynomials. At a prime not dividing all the coefficients, a root of $`Q`$ is a root of an irreducible integer factor $`P`$. At an eligible mark such a factor cannot be cyclotomic. If $`P=\Phi_m`$, then $`\varphi(m)\le n`$ implies $`m\le2n^2`$ by the prime factorization formula, whereas $`y^m=1`$. Every factor here has nonzero constant term.

For each factor $`P`$, sample the difference $`F`$ of two independent fair binary words. When $`P`$ divides $`F`$ over the rationals, the total probability of this event is the native collision probability and is at most $`e^{-nu_0}`$ for a noncyclotomic $`P`$. Otherwise $`\mathop{\mathrm{Res}}(P,F)`$ is a nonzero integer and has absolute value at most $`n^{\deg P}M(P)^{n-1}`$ by the root formula. Here $`M(P)\le M(Q)\le 3D`$. Each such resultant has $`O(n)`$ prime divisors in the dyad. At a prime where $`P`$ marks $`y`$, every modular collision of this second type forces the resultant to vanish modulo $`p`$. One may choose a worst marked root at each prime before sampling $`F`$. Summing the excess above the native bound over primes, then over the at most $`n`$ factors per label, costs $`O(D n^6)`$ for the whole cap. Markov's inequality with threshold $`D n^{10}/X`$ discards $`O(X/n^4)`$ primes. Union over the dyadic caps costs $`O(X/n^3)`$ primes per dyad, a relative-density-zero exclusion. Applying the smallest cap above $`D_3`$ proves (3).

If $`K_2\le p^{0.30}`$, then for sufficiently large $`p`$, $`1/K_2\ge2e^{-n u_0}`$. Hence $`1/D_3\le C n^{10}K_2/p`$.

## Boxes in three frequencies

For three arc indicators use normalized additive Fourier series on $`\mathbb F_p`$. Each nonzero coefficient of frequency $`k`$, represented in $`[-(p-1)/2,(p-1)/2]`$, has magnitude at most $`1/(2|k|)`$, by the geometric sum. The difference from independent marginals has only terms on nonempty supports with $`\sum_\nu k_\nu y^{i_\nu}=0`$. Singletons cannot contribute. The same argument applies to any functions whose coefficients are bounded by $`A_\nu/\max(1,|k|)`$, with an extra factor $`\prod A_\nu`$.

For a fixed nonempty support of size $`r\le3`$, fix the signs of its nonzero frequencies and sort their magnitudes into dyadic ranges $`[H_\nu,2H_\nu)`$. A nonempty box must have $`\prod H_\nu>D_3/2^r`$. Partition its integer coordinates into subboxes of side lengths $`h_\nu`$ which are powers of two dividing $`H_\nu`$. If $`D_3\ge2`$, take $`\prod h_\nu`$ to be the smaller of $`\prod H_\nu`$ and the largest power of two strictly below $`D_3`$. If two distinct points in such a subbox solved the congruence, their difference, after dropping zero coordinates, would be a nontrivial relation with coefficient product at most $`\prod h_\nu<D_3`$. Thus each subbox contains at most one solution. There are $`O(\prod H_\nu/D_3)`$ subboxes in an occupied box, including the case where no subdivision was needed. For $`D_3=1`$ the same count follows by taking singleton subboxes. Each box therefore contributes $`O(1/D_3)`$ after the Fourier weights are applied. There are $`O(n^3)`$ dyadic boxes and sign choices. Combining with (3) proves (1).

## An exact test at a fixed algebraic source

More generally fix a nontorsion algebraic unit $`\beta`$, a positive integer $`r\ge2`$ and a fixed constant $`C_0>0`$. The following condition is equivalent to the stated equidistribution for reductions of $`\beta`$.

* Every set of at most $`r`$ distinct nonnegative powers of $`\beta`$ is linearly independent over $`\mathbb Q`$.
* On all but a relative-density-zero set of rational primes, at every reduction in the prime field and every width $`n\le C_0\ln p`$, every selection of at most $`r`$ distinct sites has joint box discrepancy $`O_{\beta,r,C_0}((\ln p)^{3r+3}/p)`$ from the uniform product grid.

For sufficiency enumerate all nonzero polynomials with at most $`r`$ terms at sites below $`C_0\ln(2X)`$ and coefficient products at most $`D=X/(\ln X)^{2r+3}`$ on a dyad $`[X,2X)`$. There are $`O_r(D(1+\ln D)^{r-1}(\ln X)^r)`$ candidates. Each $`Q(\beta)`$ is nonzero. If $`d=\deg\beta`$ and $`H=\ln M(\beta)`$, its absolute norm is at most $`(rD)^d\exp(C_0H\ln(2X))`$ by taking the product in all embeddings. Each candidate excludes $`O_{\beta,r,C_0}(1)`$ dyadic prime divisors. Thus $`O(X/(\ln X)^4)`$ discarded primes suffice. At every remaining reduction the box estimate just proved, with at most $`r`$ coordinates, costs $`O_r((\ln p)^r/D)`$.

For necessity take a fixed rational dependence with $`s\le r`$ sites and nonzero integer coefficients $`a_i`$. At every sufficiently large reducing prime the phases always satisfy $`\sum a_i X_i=0\bmod1`$. Take a box centered at a point with $`\sum a_i X_i=1/2\bmod1`$, using side lengths at most $`1/(4\sum |a_i|)`$. It misses the dependent phases and has a positive limiting product-grid mass. There is a positive density of completely split primes by Chebotarev, so no density-one exclusion can give the asserted property.

In particular, a Salem number of degree at least four has no rational trinomial relation at all. A unit-circle conjugate of a Salem number stays on the unit circle under every positive power and is never a root of unity. A conjugate of the real quadratic unit $`z`$ above cannot have that modulus. Thus the three-site discrepancy bound applies to Lehmer's degree-ten Salem number $`\beta=1.1762808\ldots`$, with the stronger fixed-source error $`O_\beta((\ln p)^{12}/p)`$. Nevertheless on the positive-density splitting set its ordinary support satisfies $`K(y)\le p^{\log_2\beta+o(1)}`$, where $`\log_2\beta\approx0.234`$, and hence its full collision probability is at least $`p^{-0.234\ldots-o(1)}`$. Indeed its native endpoints have at most $`O_\beta(n^{10}\beta^n)`$ lattice points in their conjugate bounding box. The reductions have order greater than $`p^{1/3}`$ off a density-zero set, by counting the dyadic prime divisors of the norms of $`\beta^j-1`$ through $`j=(2X)^{1/3}`$. [Two-phase calculation and prime-order estimate](two-correlated-fourier-phases-force-nearly-full-binary-growth.md)

An example with a known first failure is the larger root $`\beta>1`$ of $`P=X^4-X^3-X^2-X+1`$. It is a Salem number below two. In fact $`P/X^2=t^2-t-3`$ with $`t=X+X^{-1}`$. Its two trace values are $`(1\pm\sqrt{13})/2`$, one in $`(2,5/2)`$ and one in $`(-2,2)`$. The quadratic in $`X`$ over this real quadratic field has nonsquare discriminant $`t^2-4`$ since its real conjugate is negative, proving irreducibility. All three-site tests pass with the fixed-source error, while $`(X-1)P=X^5-2X^4+2X-1`$ gives an exact four-site constraint at every reduction. The missing step for the Lehmer gap is control of simultaneous concentration across a growing number of original phases.

## Growing sets of phases at the same multipliers that lose adjacent sums

Write $`\theta=\log_2\beta=0.2342325\ldots`$ for Lehmer's Salem number. Fix $`\tau>0`$. On a set of primes of positive relative lower density there are multipliers of order greater than $`p^{1/3}`$ with all of the following properties, for constants $`b,\kappa>0`$ depending only on $`\tau`$.

* The full support satisfies $`K\le p^{\theta+\tau}`$, and the adjacent sum has $`|S_{2n}(y)|\le K^2e^{-\kappa n}`$ endpoints. Every interval of $`\lfloor bn\rfloor`$ sites inside the original word has all $`2^{\lfloor bn\rfloor}`$ binary sums distinct.
* Put $`R=\lfloor n/(\ln n)^2\rfloor`$. Every arithmetic progression of $`R`$ sites inside the original word gives a joint phase law with box discrepancy $`p^{-1+o(1)}`$ from the product of its grid marginals.
* For $`r=\lfloor n^{3/4}/\ln n\rfloor`$, a uniformly chosen set of $`r`$ original sites has that same box discrepancy with probability $`1-O_\tau((\ln n)^{-4})`$. The probability here is over sites at each retained prime and multiplier. The error bound is uniform over every box on every qualifying site set.

Use the two prime indices $`n/(M+1)<s<n/M`$ and the radical $`\alpha_s^s=\beta`$ from the adjacent-block construction, choosing $`M>10`$ large enough for the desired band. It gives the first two cardinality bounds and preserves every distinct native reading on the original word after reduction. The elements $`1,\alpha_s,\ldots,\alpha_s^{s-1}`$ are independent over $`\mathbb Q(\beta)`$. In an interval of at most $`10s`$ sites, each residue class modulo $`s`$ has at most ten consecutive powers of the degree-ten number $`\beta`$, independent over $`\mathbb Q`$. Hence that interval is injective on binary words, even after reduction. One may take $`b=10/(M+1)`$. More generally, any choice of sites meeting every residue class in at most three positions consists of rationally independent native powers, by the Salem trinomial argument. [Radical construction and adjacent-block bounds](how-many-ordinary-endpoints-survive-in-widely-spaced-copies-of-one-power-list.md#a-linear-guard-can-still-lose-exponentially-many-endpoint-tuples)

To transfer this last independence to high-dimensional boxes, set $`X=2^n`$ and $`D= X n^{-5R-10}`$. For each of the two candidate indices, sieve all polynomials $`Q`$ with at most $`R`$ original sites, product of nonzero coefficient magnitudes at most $`D`$, and $`Q(\alpha_s)\ne0`$. The label count is at most $`R(2n)^R D(1+\ln D)^{R-1}`$. Each nonzero norm has logarithm at most $`10s\ln(RD)+(n-1)\ln\beta=O_M(n^2)`$, so each label discards at most $`O_M(n)`$ dyadic primes. Together these cost $`O_M(X/n^4)`$ primes, preserving positive relative lower density. At either retained reduction and any qualifying set of sites there is now no nonzero modular relation of coefficient product at most $`D`$, including relations on subsets.

In the box argument above, on each support of size $`k\le R`$ an occupied dyadic box of side-length product $`V`$ has $`V>D/2^k`$. Its contribution is at most $`2^{k+1}/D`$ after subdivision, uniformly in $`k`$. Summing over coordinate supports, signs and dyadic ranges costs at most $`(Cn)^R/D=p^{-1+o(1)}`$, since $`R\ln n=o(n)`$. For any $`R`$-term progression inside the original word its positive stride is less than $`s`$ and $`R<s`$ for large $`n`$. Primality of $`s`$ makes all its residues distinct. Finally every residue class has at most $`M+1`$ original sites. The expected number of four-element subsets of a uniformly sampled $`r`$-set lying in one residue class is at most $`s\binom{M+1}{4}\binom{r}{4}/\binom{n}{4}=O_M(r^4/n^3)`$. This proves the random-site assertion as well.
