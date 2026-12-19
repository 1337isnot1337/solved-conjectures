# A single prime certificate for a unit below any prescribed Mahler measure

Fix a real number $`1<B<2`$ and put $`u=\ln B`$. In the additive group of the prime field let $`S_r(y)`$ denote all binary subset sums of $`1,y,\ldots,y^{r-1}`$. For a positive integer $`q`$, $`qS_r(y)`$ is the ordinary $`q`$-fold sumset of this set. Set

```math
 q_r=\max\left(2,\left\lceil B^2\ln(16r)/\pi^2\right\rceil\right).
```

At each odd prime $`p`$ put $`m=\lfloor\log_2p\rfloor`$. Among the multipliers $`x`$ with $`{\rm ord}_p(x^2)>p^{1/3}`$ and $`|S_m(x)|<B^m`$, count the distinct ones for which some positive $`k,r`$ satisfy

```math
 kr\le m,\qquad p>(q_r r^{3/2})^{r-1},\qquad
 {\rm ord}_p(x^k)>2r^2,\qquad |q_r S_r(x^k)|\lt B^r .                 \tag{1}
```

Write $`V_p(B)`$ for their number. For an algebraic threshold one can choose the cap by integer comparisons alone. Put $`j=\lceil8B^2\rceil`$ and take the least integer $`q_r\ge2`$ with $`(16r)^j\le2^{112q_r}`$. All results hold with this alternative since it grows logarithmically and $`\pi^2>14\ln2`$. The alternatives below include equality at the prescribed Mahler measure.

- If $`V_p(B)>0`$ at **one** prime, there exists a nontorsion algebraic unit with Mahler measure strictly below $`B`$. An explicit polynomial for such a unit can be extracted from that prime and the successful pair $`k,r`$.
- If a nontorsion unit of measure strictly below $`B`$ exists, then for **every** fixed $`A>0`$ a positive lower proportion of primes in every sufficiently large dyadic interval satisfy $`V_p(B)>A\ln p`$.

In particular there is an exact question about ordinary binary subset sums and their iterated sumsets for $`B=\tau=1.176280818\ldots`$, Lehmer’s degree-ten number. One success would give a smaller measure among all nontorsion algebraic units. The absence of a success for all primes at **some** fixed $`B>1`$ is equivalent to Lehmer’s conjecture. The truth of that absence is open. The extra test in (1) singles out a subset of the ordinary slow multipliers. The conclusion about a single prime uses that test.

## Why the sumset at a short prefix certifies the height exactly

Write $`H=\ln M(z)`$ for a nontorsion algebraic unit with minimal polynomial $`P`$ of degree $`d<r`$. Consider a word of width $`r`$ with each digit the sum of $`q`$ independent fair bits. Its support is $`qS_r(z)`$. The collision probability of two such words is at least the reciprocal of this support size. Put

```math
 \Theta(v)=\sum_{a\in\mathbb Z}e^{-va^2},\qquad
 C_q(H)=\ln\Theta(e^{2H}/q).
```

The reflected Gaussian estimate gives the finite inequality

```math
 \frac{\ln |qS_r(z)|}{r}\ \ge
 C_q(0)-(1-d/r)C_q(H).                                                 \tag{2}
```

Indeed on the character torus of $`\mathbb Z[z]`$ the collision integrand is the product of $`\cos^{2q}(\pi t_j)`$ at the power coordinates. Each factor is bounded by the characteristic function of an integer Gaussian of variance parameter $`q/2`$. This follows from $`|\cos(\pi t)|^{2q}\le e^{-q\pi^2\|t\|^2}`$ and pairing opposite translates in the Poisson formula. The integral is consequently at most the Gaussian mass of the integral relations divided by $`\Theta(1/q)^r`$. Those relations are the coefficient vectors of $`P`$ times integral polynomials of degree below $`r-d`$. Reflect the roots inside the unit circle across the circle, using factors $`1-\bar\alpha T`$ in place of $`T-\alpha`$. The coefficient norm is preserved by Parseval and the new constant coefficient has modulus $`M(z)`$. Sum over the cofactor coefficients in descending order, retaining the first $`r-d`$ squared output coordinates. In each row a real integer variable has spacing $`M(z)`$, and a shifted Gaussian sum is largest at zero. Thus the numerator is at most $`\Theta(e^{2H}/q)^{r-d}`$. This proves (2). [Reflected Gaussian bound at a single algebraic unit](https://github.com/1337isnot1337/solved-conjectures/blob/2e2b2f7b6115b89260263207564c5e4388ceea84/research/lehmer-mahler-measure/what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

The right side of (2) increases with $`H`$. At $`H=u`$ its first difference $`C_q(0)-C_q(u)`$ falls below $`u`$ by at most $`2e^{-Y}/(1-e^{-3Y})`$, where $`Y=\pi^2q/B^2`$. This follows by the theta transformation and $`j^2\ge1+3(j-1)`$ for $`j\ge1`$. For $`q=q_r`$, $`Y\ge\ln(16r)`$, so the loss times $`r`$ is less than $`1/7`$. Also $`C_q(u)\ge\ln(1+2e^{-2})>1/5`$ since $`q\ge2`$ and $`B<2`$. The degree contribution in (2) exceeds the loss. Thus

```math
                 |q_r S_r(z)|\le B^r\quad\Longrightarrow\quad M(z)\lt B.
                                                                         \tag{3}
```

Conversely, if $`M(z)<B`$, then $`|q_r S_r(z)|<B^r`$ for all sufficiently large $`r`$. In the simultaneous conjugate embedding the possible sums lie in a box with side lengths bounded by $`q_r r\max(1,|\sigma z|^r)`$. Counting points in the fixed lattice $`\mathbb Z[z]`$ by adding a bounded fundamental cell gives $`|q_r S_r(z)|\ll_z (1+q_r r)^d M(z)^r`$. The prefactor is subexponential in $`r`$.

## Recovering the polynomial from a successful prime

Set $`y=x^k`$. The deficit in (1) implies a binary collision since $`S_r(y)\subseteq q_r S_r(y)`$ and $`B<2`$. Trim its signed difference to a monic integer polynomial $`W`$ with constant coefficient $`\pm1`$. Some monic irreducible factor $`P`$ has $`P(y)=0\bmod p`$. It is a unit polynomial, has degree $`d\le r-1`$, and has $`M(P)\le M(W)\le\|W\|_2\le\sqrt r`$. A cyclotomic factor of degree below $`r`$ has order at most $`2r^2`$ by $`\varphi(j)\ge\sqrt{j/2}`$. It cannot vanish at this $`y`$.

Let $`U`$ be any nonzero difference between two width-$`r`$ words of digits zero through $`q_r`$. If $`P\nmid U`$, then

```math
 0<|{\rm Res}(P,U)|\le (rq_r)^d M(P)^{r-1}
                       \le(q_r r^{3/2})^{r-1}\lt p .
```

Indeed every conjugate evaluation costs at most $`rq_r\max(1,|\alpha|)^{r-1}`$. Thus reduction preserves exactly the wide word equalities at a root of $`P`$. Equation (3) proves $`M(P)<B`$. To recover a polynomial, compute one repeated binary sum at $`y`$, factor its trimmed difference over the integers, and take any irreducible factor vanishing at $`y`$ modulo $`p`$. All these operations are finite. They apply to an individual prime, including at $`B=\tau`$.

## Why one small unit supplies arbitrarily many logarithmic exceptions

Suppose a nontorsion unit $`\eta`$ has $`M(\eta)<B`$, and write $`P`$ for its minimal polynomial. By the upper box bound choose one fixed $`r`$ with $`|q_r S_r(\eta)|<B^r`$. The binary box bound also gives a fixed $`J\ge r`$ with $`|S_j(\eta)|<B^j`$ for every $`j\ge J`$. For every $`k\le m/J`$ and every $`x`$ with $`P(x^k)=0\bmod p`$, all the required support upper bounds hold. The width-$`m`$ binary words split into $`k`$ residue classes modulo $`k`$. Each class is a word at $`x^k`$ of length at least $`J`$. Multiplying the class bounds gives a total strictly below $`B^m`$. The single fixed wide certificate also reduces at every marked root. The resultant cutoff in (1) is automatic for all sufficiently large primes.

Outside a set of primes of dyadic density zero every root of $`P`$ has order greater than $`2(2X)^{1/3}`$ for $`X<p\le2X`$. Indeed all primes failing this condition divide a product of the nonzero norms of $`\eta^j-1`$ through this limit, whose absolute log is $`O_\eta(X^{2/3})`$. Every preimage passes both order conditions. Here is a direct count using that single root. Fix a large primorial $`h=\prod_{l\le z}l`$, including all ramified primes of $`P`$, and require complete splitting in the splitting field of $`P(T^h)`$. This has positive prime density. Each root $`y`$ of $`P`$ is then an $`h`$th power. For $`l>z`$ the splitting field is unramified at $`l`$, hence disjoint from $`\mathbb Q(\zeta_l)`$. Chebotarev and the Brun–Titchmarsh tail estimate give conditional limiting mean $`\sum_{l>z}1/[l(l-1)]\ll1/z`$ for $`\sum_{l>z,\,l\mid p-1}1/l`$. A positive lower fraction of split primes have this last sum $`O(1/z)`$. The fixed small-prime sieve then leaves $`\gg U/\ln z`$ integers $`v\le U`$ coprime to $`p-1`$ for every sufficiently large $`U`$. Indeed the integers avoiding all primes up to $`z`$ have density $`\prod_{l\le z}(1-1/l)\gg1/\ln z`$, and removing the larger divisors costs $`O(U/z)`$. The implied constants in these two bounds can be chosen independent of the fixed $`z`$. For the conditional mean, first sum over finitely many primes $`l`$ by Chebotarev. The unconditional dyadic mean of the reciprocal tail for $`Y<l\le\sqrt X`$ is $`O(1/Y)`$ by Brun–Titchmarsh in the progression $`1\bmod l`$ and $`\sum_{l>Y}1/[l(l-1)]\ll1/Y`$. The terms with $`l>\sqrt X`$ contribute $`O((\ln X)/\sqrt X)`$ per prime. Division by the fixed positive splitting density permits $`Y\to\infty`$. [Montgomery and Vaughan, the Brun–Titchmarsh inequality](https://doi.org/10.1112/S0025579300004708)

Choose a root $`y`$ at any surviving prime and put $`V=\lfloor m/J\rfloor`$. For each $`t\mid h`$ use $`k=tv`$ with $`v\le V/t`$ coprime to $`p-1`$. Since $`\gcd(k,p-1)=t`$ and $`y`$ is an $`h`$th power, exactly $`t`$ residues solve $`x^k=y`$. Distinct $`k`$ have disjoint preimage sets since $`{\rm ord}(y)>V`$. The resulting total is $`\gg V 2^{\pi(z)}/\ln z`$, where $`\pi(z)`$ counts the primes up to $`z`$. The coefficient of $`m`$ becomes arbitrarily large as the fixed primorial grows, which proves the positive-density assertion. This count works for the minimal polynomial of every small unit.

The two counting statements reduce the global strict threshold to a uniform bound on the number of successes in (1). Neither the resultant estimate nor the counting theorem supplies such an upper bound at any fixed positive rate.


## A test using the full width at the original multiplier

There is also a single sumset test at $`x`$ itself. Take $`m=\lfloor\log_2p\rfloor\ge\ln p`$ and $`L=\lceil512\ln(32m)\rceil`$. Suppose $`\varphi({\rm ord}_p x)>m/2`$ and $`p>e^{1/4}B^m`$. Then

```math
       |L S_m(x)|\le B^m
       \quad\Longrightarrow\quad
       P(x)=0\bmod p\text{ for a nontorsion unit polynomial } P
       \text{ with }M(P)\lt B .                                        \tag{4}
```

This version uses the finite congruence-lattice inequality. Put $`T=\ln(32m)`$, $`K=(1-e^{-1/(2e)})^{-1}`$, and $`e^w=\sqrt\pi L/(4\sqrt e\,T)`$. The inequality gives either $`\ln |L S_m(x)|\ge\ln p-8me^{-T}`$, or a noncyclotomic irreducible marked $`P`$ of degree $`d\ge1`$ with
```math
 m\ln M(P)+\big(w-\ln K-2(\ln p)/m\big)d
       \le \ln|L S_m(x)|+8me^{-T}.
```
The displayed totient condition suffices at each individual prime. Here $`w>2(\ln p)/m`$. The error is $`1/4`$. The coefficient of $`d`$ exceeds $`1/4`$ since $`K\le1+2e<7`$, $`e^w\ge128\sqrt{\pi/e}>128`$, and $`\ln(128/7)-2>1/4`$. The first alternative contradicts $`p>e^{1/4}B^m`$, and the second gives $`\ln M(P)<\ln |L S_m(x)|/m`$. Since this is at most $`\ln B<\ln2`$, both extremal coefficients of the primitive $`P`$ have absolute value one. This proves (4).

For a prefix of length $`t\le m`$ let $`\Lambda_t`$ be the determinant-$`p`$ congruence lattice of integral polynomials vanishing at $`x`$ modulo $`p`$. Choose a maximum-dimensional rational subspace $`U_t`$ minimizing $`\ln\det(\Lambda_t\cap U)-w\dim U`$. Write $`B_t=\Lambda_t\cap U_t`$, $`\Delta=\det B_t`$, $`\Gamma_t`$ for the orthogonal projection of $`\Lambda_t`$ off $`U_t`$, and $`k_t=t-\dim U_t`$. Every positive-rank sublattice of $`e^wB_t^*`$ has determinant at least one, and every such sublattice of $`e^{-w}\Gamma_t`$ has determinant strictly greater than one. These facts follow by comparing the minimizing subspace with a kernel and an inverse image. Both padding maps, inclusion and multiplication by the indeterminate, preserve low subspaces $`U_t\to U_{t+1}`$. [Subspace minimization and padding maps](https://github.com/1337isnot1337/solved-conjectures/blob/b3e0248d9591a89de7f98f73cc4acd76ba0ba5b1/research/lehmer-mahler-measure/lifting-a-large-prime-field-binary-atom.md#a-subspace-of-the-lattice-of-congruences)

Let $`g^2=\pi L^2/(8T)`$ and $`\rho_g(\Lambda)=\sum_{v\in\Lambda}\exp(-\pi\|v\|^2/g^2)`$. Give the integer digits independent centered Gaussian laws with this parameter. By Poisson summation, a translated lattice has Gaussian mass at most its centered mass. Summing successively over the projection and its fibers bounds the probability of any modular endpoint by $`\rho_g(B_t)\rho_g(\Gamma_t)/g^t`$. For a rank-$`h`$ lattice whose sublattices have determinant at least one, the Gaussian mass at parameter $`s`$ is at most $`(1-e^{-1/(2\mathrm e s^2)})^{-h}`$. Poisson summation on $`B_t`$, where $`g^2/e^{2w}=2\mathrm eT`$, costs at most $`(1-e^{-T})^{-(t-k_t)}g^{t-k_t}/\Delta`$. On the high quotient use Poisson summation to bound $`\rho_{s}(e^{-w}\Gamma_t)\le s^{k_t}\rho_1(e^{-w}\Gamma_t)`$ for $`s=g/e^w\ge1`$. The maximum endpoint mass is therefore at most $`\Delta^{-1}(Ke^{-w})^{k_t}(1-e^{-T})^{-t}`$. [Letwin, Reis and Rothvoss, Corollary 4.4, equation (4.6)](https://arxiv.org/html/2610.29238v2#S4.SS4)

One digit lies outside $`[-L/2,L/2]`$ with probability at most $`3e^{-T}`$. To see this, take $`e^{-\pi L^2/(8g^2)}`$ out of the Gaussian tail and bound the remaining sum by $`1+\sqrt2g`$, while its normalization is at least $`g\ge1`$. The retained digits translate into $`0,\ldots,L`$. Since $`T\ge2`$ and $`3e^{-T}<1/2`$, the log mass retained is at least $`-6te^{-T}`$. The log cost from $`(1-e^{-T})^{-t}`$ is at most $`2te^{-T}`$. Comparing the retained mass with the largest fiber gives
```math
      \ln |L S_t(x)|\ge\ln\Delta+(w-\ln K)k_t-8te^{-T}.
```

If $`k_t=0`$ at any prefix, then $`\Delta=p`$, giving the first alternative. Otherwise $`1\le k_t\le b=\lfloor(\ln p)/w\rfloor<m/2`$ because $`\det\Lambda_t=\Delta\det\Gamma_t`$ and $`\Delta\ge1`$. From $`t=b+1`$ onwards the low subspaces are nonzero; padding grows their dimension by at least one, so $`k_t`$ is nonincreasing. Among these $`m-b>b`$ integers there is a last consecutive equal pair at $`t,t+1`$ with common value $`k`$. Subsequent strict drops imply $`m-t\le k`$. At equality the low subspace consists of the first $`t-k`$ shifts of one primitive integral polynomial $`F`$ of degree at most $`k`$. Every integral vector in it already belongs to $`B_t`$, since an index $`p`$ there would give $`\Delta\ge p`$ while $`\det\Gamma_t>1`$. Thus $`F(x)=0\bmod p`$. [Consecutive equal codimensions and the shift-space argument](https://github.com/1337isnot1337/solved-conjectures/blob/b3e0248d9591a89de7f98f73cc4acd76ba0ba5b1/research/lehmer-mahler-measure/lifting-a-large-prime-field-binary-atom.md#the-codimension-stays-positive-through-a-repeated-value)

The coefficient vectors of those shifts form a basis of $`B_t`$ by Gauss's lemma. Reflecting the roots as in (2) preserves their Gram matrix and gives a triangular minor with diagonal of modulus $`M(F)`$. Hence $`\Delta\ge M(F)^{t-k}`$. It follows that $`(m-2k)\ln M(F)+wk<\ln p`$, so $`\ln M(F)<(\ln p)/m`$ since $`w>2(\ln p)/m`$. A marked irreducible factor $`P`$ has degree $`1\le d\le k<m/2`$. A cyclotomic root would have multiplicative order whose totient is at most its degree, contradicting the hypothesis. Using $`\ln\Delta\ge(m-2k)\ln M(P)`$ in the prefix bound, and $`\ln M(P)\le\ln M(F)<(\ln p)/m`$, gives the asserted inequality with $`d`$ in place of $`k`$ because the coefficient of $`k`$ is positive.

If $`M(\eta)<B`$, take a fixed $`J>0`$ sufficiently large in terms of $`\eta,B`$. For all large $`p`$, every $`j\ge J\ln L`$ has $`|L S_j(\eta)|<B^j`$ by the conjugate box bound $`O_\eta((1+jL)^d M(\eta)^j)`$. Splitting into residue classes now applies to all $`k\le m/(2J\ln L)`$. The fixed-primorial argument gives, for every fixed $`A>0`$, more than $`A m/\ln L`$ distinct high-order $`x`$ satisfying the full-width test on a positive lower proportion of each sufficiently large dyad. Thus (4) also detects existence at the same strict threshold for all units, with an abundance scale of $`(\ln p)/\ln\ln\ln p`$. Its forward implication uses the observed logarithmic width without the short-prefix resultant restriction.

## An upper bound within an iterated logarithm at every prime

Put $`t_0=1`$ and $`t_{j+1}=2^{t_j}`$. Count a multiplier in $`W_p(B)`$ if it passes the rules for $`V_p(B)`$ with at least one witness $`r,k`$ also satisfying
```math
              6^r k\le m,\qquad \gcd(k,p-1)\in\{t_0,t_1,t_2,\ldots\}.
```
This remains a count of distinct ordinary slow multipliers. With $`\log^*m`$ the number of base-two logarithms needed to reach at most one, one has at every prime
```math
 W_p(B)\le2m\,\#\{j:t_j\mid p-1,\ t_j\le m\}
             \le2m(1+\log^*m).                                         \tag{5}
```
For every integer $`j\ge1`$ the upper dyadic proportion of primes with $`W_p(B)>2jm`$ is at most $`1/\varphi(t_j)`$ in the limit at fixed $`j`$. A bound $`O(1/\varphi(t_j))`$ holds uniformly in $`j`$ on all large dyads. In particular the prime means of every fixed positive power of $`W_p(B)/m`$ are bounded.

At prefix width $`r`$ there are at most $`r3^r`$ possible seeds $`y=x^k`$ at a prime. A binary collision forces $`y`$ to be a root of one of fewer than $`3^r`$ nonzero signed polynomials of degree below $`r`$. For each permitted gcd $`t`$, at most $`m/(6^r t)`$ exponents are multiples of $`t`$, and $`x^k=y`$ has at most $`t`$ solutions when $`\gcd(k,p-1)=t`$. Summing over $`r`$ costs $`\sum_{r\ge1}r/2^r=2`$. This proves (5). The divisibility chain implies $`W_p(B)>2jm`$ only if $`t_j\mid p-1`$ and $`t_j\le m`$. The prime number theorem in fixed progressions gives the limiting upper bound. For a uniform estimate, its modulus is at most $`\log_2(2X)`$ on the dyad or the event is empty, so Brun–Titchmarsh applies. The resulting tails are summable against every fixed power of $`j`$. [Montgomery and Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

If a nontorsion unit of measure below $`B`$ exists, then $`W_p(B)>A m`$ on a positive lower proportion of every sufficiently large prime dyad for each prescribed $`A>0`$. Use the same source $`\eta`$, certificate width $`r`$ and binary block threshold $`J`$ as above. For a fixed integer $`s`$, take primes splitting completely in the splitting field of $`P(T^{t_s})`$. The primes ramified in this field divide $`2\,{\rm disc}(P)`$, independently of $`s`$, because $`P(0)=\pm1`$ and $`t_s`$ is a power of two. The conditional sieve above therefore admits a fixed $`z`$ and a lower bound $`c_P U`$ on the number of $`v\le U`$ coprime to $`p-1`$, on a positive lower proportion of these split primes. The constant $`c_P>0`$ is independent of $`s`$. The density of split primes may depend on $`s`$. For each $`0\le i\le s`$, take $`k=t_i v\le m/\max(J,6^r)`$ with $`v`$ coprime to $`p-1`$. A fixed root $`y`$ of $`P`$ is a $`t_s`$th power, so each selected $`k`$ gives exactly $`t_i`$ distinct preimages. Their order separates the different $`k`$ as before. Together these levels give at least $`c_P(s+1)m/\max(J,6^r)`$ multipliers up to integer-rounding errors absorbed for sufficiently large $`m`$. Choose $`s`$ large before letting the prime grow.

Thus the existence of a constant $`A`$ for which $`W_p(B)\le A\ln p`$ outside a density-zero set of primes is equivalent to the absence of a nontorsion unit below $`B`$. The all-prime and moment bounds above fall short of this constant bound. More generally the test can use any fixed increasing sequence of powers of two, starting at one. Given any nondecreasing $`h(m)\to\infty`$, select such a sequence with $`h(t_j)\ge j`$ for $`j\ge1`$. The same proof gives $`W_p(B)\le2m(1+h(m))`$ pointwise and retains the positive-density implication. This last assertion changes the test with $`h`$. Equation (5) uses one fixed test.

For the larger count $`V_p(B)`$ from (1), set $`Q=\ln p`$. Its resultant cutoff gives $`r\le(2/3+o(1))Q/\ln Q`$. The first $`d`$ powers of a degree-$`d`$ seed are linearly independent, so $`(q_r+1)^d<B^r`$ and $`d\le(2u/3+o_u(1))Q/(\ln Q\ln\ln Q)`$. For small $`r`$ the claim follows directly, and for large $`r`$ use $`\ln(q_r+1)=\ln\ln r+O_u(1)`$ and monotonicity of the resulting envelope. Each seed polynomial has $`\ln M(P)<u`$ and supplies at most $`d\sum_{k\le m} k`$ multipliers. The height-sensitive polynomial count consequently gives
```math
 \limsup_{p\to\infty}
  \frac{(\ln Q)^2\ln\ln Q}{Q}\ln(1+V_p(e^u))\ll u^2\ln(e/u)
                   \qquad(0\lt u<\ln2\text{ fixed}).
```
The implicit constant is absolute. [Height-sensitive polynomial count](https://github.com/1337isnot1337/solved-conjectures/blob/b3e0248d9591a89de7f98f73cc4acd76ba0ba5b1/research/lehmer-mahler-measure/counting-polynomials-of-small-log-mahler-measure.md)

## The exact fixed-width signed criterion for all units

Fix an integer width $`m`$ before taking the prime mean. Use the membership rule (1) for $`V_p(B)`$, with this $`m`$ in place of $`\lfloor\log_2p\rfloor`$. For a prime exponent $`\ell`$, sum the weights $`\#\{a\in\mathbb F_p^\times:a^\ell=x\}-1`$ over the selected $`x`$ and take the dyadic prime mean. Denote its limit by $`D_{m,\ell}^{*}(u)`$. Then

```math
 \begin{aligned}
 D_{m,\ell}^{*}(u)>0\text{ at some width}
 &\quad\Longleftrightarrow\quad
   M(b)\lt B^{1/\ell}\text{ for some nontorsion algebraic unit }b
 \\ &\quad\Longleftrightarrow\quad
   \liminf_{m\to\infty}D_{m,\ell}^{*}(u)/m>0 .
 \end{aligned}                                                          \tag{6}
```

At fixed width the ordinary binary collision leaves finitely many monic unit factors for $`x`$. All further predicates involving $`r,k`$ use finitely many word differences. Excluding the prime divisors of their nonzero resultants gives exact transfer to the algebraic roots. Fixed nontorsion candidates pass both order tests outside density-zero prime sets by the same norm argument as above. The dyadic mean counts each qualifying irreducible polynomial with multiplicity equal to the number of irreducible factors of $`T^\ell-x`$ over $`\mathbb Q(x)`$ minus one. This follows by applying Chebotarev and the orbit count to the $`\ell`$th roots and the bases separately. The multiplicity is positive exactly when $`x=b^\ell`$ with $`b\in\mathbb Q(x)`$. Indeed a factor of degree smaller than $`\ell`$ supplies an $`\ell`$th root in the base field by taking a relative norm and using Bézout. [Fixed-width signed counting formula](https://github.com/1337isnot1337/solved-conjectures/blob/b3e0248d9591a89de7f98f73cc4acd76ba0ba5b1/research/lehmer-mahler-measure/quadratic-residues-among-slow-binary-multipliers.md#what-the-prime-average-counts)

For such a label equation (3) gives $`\ln M(x^k)<u`$. Since $`[\mathbb Q(x):\mathbb Q(x^k)]\le k`$, multiplicativity of absolute height gives $`\ln M(x)\le\ln M(x^k)`$. Equality of the fields of $`b`$ and $`x=b^\ell`$ gives $`\ell\ln M(b)=\ln M(x)<u`$.

Conversely start with a nontorsion unit $`b`$ of log measure below $`u/\ell`$. Replace $`b`$ by $`b^\ell`$ while the field degree drops by exactly $`\ell`$. Every such step preserves its log measure. At the first relative degree less than $`\ell`$ put $`y=b^\ell`$. The norm argument makes $`y`$ an $`\ell`$th power in its own field and $`\ln M(y)\le\ell\ln M(b)<u`$. Choose $`r,J`$ for this source as in the unweighted proof. For each $`k\le m/J`$ coprime to $`\ell`$, all $`k`$th roots $`x`$ of $`y`$ satisfy both subset-sum tests. They are $`\ell`$th powers in $`\mathbb Q(x)`$ by Bézout since $`x^k`$ already is. Distinct $`k`$ give distinct minimal polynomials by their different absolute heights $`h(y)/k`$. Thus the mean counts at least $`(1-1/\ell)m/J+O(1)`$ polynomials. This proves (6). The unrestricted signed binary statistic can include extra contributors that fail (1).

## A finite calculation

At $`B=19/10`$, take $`p=2808334678964783572842446849`$ and $`x=1803983064196720679612577440`$. Here $`p=2323\cdot2^{80}+1`$ and $`x^{(p-1)/2}\equiv-1\pmod p`$, giving a Proth primality certificate and an order for $`x^2`$ divisible by $`2^{79}`$. At $`k=1,r=13`$ the prefix has 986 ordinary sums and its twofold sumset has 3915. Both meet the relevant cutoffs, and $`m=91=7r`$ gives $`|S_m(x)|\le986^7<B^{91}`$. One repeated binary sum is $`x^2=x+1`$. It recovers the irreducible polynomial $`T^2-T-1`$ and its measure $`(1+\sqrt5)/2<1.9`$. [Reproduce the modular counts and integer comparisons](verify_single_prime_mahler_certificate.py)

At the unresolved threshold $`B=\tau`$, the known degree-through-54 result and reciprocity imply $`d\ge56`$ for any successful certificate. The first $`d`$ powers are rationally independent, so their digits zero through $`q_r`$ already have $`(q_r+1)^d\ge3^{56}`$ distinct values. Hence $`r\ge379`$ by $`\tau^{378}<3^{56}`$. The resultant cutoff in (1) then implies $`p>10^{1575}`$. These numerical restrictions apply to (1) and quantify the reach of direct enumeration for this particular test. [Mossinghoff, Rhin and Wu, *Minimal Mahler measures*](https://doi.org/10.1080/10586458.2008.10128872)
