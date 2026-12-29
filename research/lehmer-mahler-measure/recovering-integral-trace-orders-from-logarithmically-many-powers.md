# Recovering integral trace orders from logarithmically many powers

Let $`t`$ be an algebraic integer of degree $`d`$, let $`R=\mathbb Z[t]`$, and write $`C_k(z+z^{-1})=z^k+z^{-k}`$. The unital order $`R_m=\mathbb Z[C_m(t)]`$ records measurements after passing to the $`m`$-th power. Put $`L=\lfloor\log_2(2d)\rfloor`$. For **every** collection of more than $`L`$ pairwise coprime positive integers,
```math
                          \sum_m R_m=R
                 \quad\text{as additive groups}.                         \tag{1}
```
In particular any $`L+1`$ distinct prime iterates suffice, regardless of their size. The bound is attained for infinitely many degrees on actual Salem trace fields. On those same fields the fraction of integer iterates that preserve a specified full denominator can be as small as order $`1/\log(2+L)`$. We prove a matching lower bound at each denominator prime, and a lower bound of the same order for retaining any fixed fraction of the *logarithm* of the entire denominator.

## A rank bound for vanishing on progressions

Suppose $`a_k`$, indexed by $`k\in\mathbb Z`$, is a nonzero scalar sequence over a field whose translates span a vector space of dimension at most $`r`$. Suppose it vanishes on every multiple of each of the pairwise coprime positive integers $`m_1,\ldots,m_s`$. Choose $`w`$ with $`a_w\ne0`$. Choose $`u_i\equiv w\bmod m_i`$ and $`u_i\equiv0\bmod m_j`$ for all $`j\ne i`$ by the Chinese remainder theorem. Index the rows and columns of a matrix by subsets of $`\{1,\ldots,s\}`$, in order of nondecreasing cardinality, and put
```math
                A_{S,T}=a_{\,w-\sum_{i\in S}u_i+\sum_{j\in T}u_j}.
```
If $`i\in S\setminus T`$, the index is divisible by $`m_i`$. Thus $`A`$ is upper triangular with constant nonzero diagonal $`a_w`$. Its columns are restrictions of translates of the sequence, so $`2^s\le r`$. No assumption on separability or on the characteristic is needed.

To prove (1), a proper additive subgroup $`\sum R_m`$ would be killed by a nonzero functional $`\Lambda:R\to\mathbb F_p`$ for some prime $`p`$, since the quotient is finitely generated. As $`\Lambda(1)=0`$, the sequence $`a_k=\Lambda(C_k(t))`$ is nonzero. Indeed $`1,C_1(t),\ldots,C_{d-1}(t)`$ is an integral basis of the order. If $`Q`$ is the monic minimal polynomial of $`t`$, the reciprocal polynomial $`X^dQ(X+X^{-1})`$ gives a recurrence of order $`2d`$ for $`a_k`$. To see this, work in $`R[z]/(z^2-tz+1)`$ where both $`z`$ and $`z^{-1}`$ satisfy that polynomial. Its constant term is one, so the recurrence holds in both directions. The identity $`C_{jm}=C_j\circ C_m`$ gives $`a_{jm}=0`$ for every integer $`j`$ at each selected $`m`$. The rank bound proves (1). For an ordinary unit $`x`$ of degree $`n`$, the same proof gives $`\sum_m\mathbb Z[x^m]=\mathbb Z[x]`$ once $`2^s>n`$, using $`a_k=\Lambda(x^k)`$ and the minimal polynomial of $`x`$.

## Counting losses at a fixed functional

Let $`\ell:R\to\mathbb Q`$ be additive with $`\ell(1)\in\mathbb Z`$. Let $`D`$ and $`D_m`$ be its least positive denominators on $`R`$ and $`R_m`$, so $`D_m\mid D`$. For each prime $`p\mid D`$, the fixed reduction $`\Lambda_p=D\ell\bmod p`$ is nonzero, vanishes at $`1`$, and kills $`R_m`$ exactly when $`v_p(D_m)<v_p(D)`$. Killing $`R_m`$ is equivalent to $`a_{jm}=0`$ for all $`j`$, because $`1`$ and the monic polynomials $`C_j`$ span the integral polynomial ring. Consequently at most $`L`$ members of a pairwise coprime menu $`S`$ lose any precision at a specified $`p`$. In particular
```math
            \sum_{m\in S}\log(D/D_m)\le L\log D .                       \tag{2}
```
Every menu of more than $`L`$ coprime iterates has $`\mathrm{lcm}_{m\in S}D_m=D`$. If the menu has size $`s>L`$, its geometric mean denominator is at least $`D^{1-L/s}`$. These estimates measure a fixed rational functional throughout.

There is also a density statement over all positive integers. The recurrence modulo $`p`$ has an invertible shift on its finite state space, hence a period $`N_p`$. Loss of precision depends only on $`\gcd(m,N_p)`$, because this specifies the subgroup of sampled indices in $`\mathbb Z/N_p\mathbb Z`$. For each $`0<\epsilon\le1/2`$, a set of natural density
```math
                 \gg\frac1{\log(2+L/\epsilon^2)}
```
retains $`D_m\ge D^{1-\epsilon}`$. At a specified prime of $`D`$, a set of density $`\gg1/\log(2+L)`$ retains the full primary denominator. The implied constants are absolute. Full primary valuations, and therefore $`D_m`$, are also periodic in $`m`$: use the same invertible recurrence modulo each $`p^{v_p(D)}`$ to test each possible drop.

Here are the estimates. Choose an integer $`s=\lceil4L/\epsilon\rceil`$ and $`y=\lceil 2s/\epsilon\rceil`$. Take $`s`$ independent residues uniformly modulo the least common multiple of all the periods and the primes up to $`y`$, conditioned to avoid those small primes. For a fixed $`p\mid D`$, the expected number of pairs of samples sharing a prime factor of $`N_p`$ exceeds zero only through primes $`q>y`$ and is at most
```math
                  \binom{s}{2}\sum_{q>y}q^{-2}\le\binom{s}{2}/y .
```
Removing at most one sample per colliding pair leaves pairwise coprime values of $`\gcd(m,N_p)`$. Occurrences of $`1`$ always preserve the primary denominator. By the rank bound, at most $`L`$ of the other survivors can lose it. Therefore the conditional probability of losing even one digit at $`p`$ is at most $`L/s+(s-1)/(2y)\le\epsilon/2`$. Weighting these inequalities by $`v_p(D)\log p`$ gives expected logarithmic loss at most $`(\epsilon/2)\log D`$. Markov's inequality retains the desired denominator on at least half the conditioned residues (the case $`D=1`$ is immediate). Their unconditioned density follows from Mertens' product theorem $`\prod_{q\le y}(1-1/q)\asymp1/\log y`$. Taking $`\epsilon=1/2`$ gives the full primary statement directly from its loss probability.

## Uniform counts in short intervals

For fixed $`\delta>0`$ and $`0<\epsilon\le1/2`$ the conclusions hold already in **every** interval of $`X\gg_{\epsilon,\delta}(1+L)^{2+\delta}`$ consecutive positive iterates. At least $`\gg_{\epsilon,\delta}X/\log(2+L)`$ iterates individually retain $`D_m\ge D^{1-\epsilon}`$. At any one specified prime the same count retains full precision. The lower bound is uniform in the starting point and the input.

Choose $`y=\lceil C_{\epsilon,\delta}L\log^2(2+L)\rceil`$. Enlarge the implied constant in the interval length so that $`X\ge y^{2+\delta/2}`$. The dimension-one lower sieve gives $`M\gg_\delta X/\log y`$ integers in the interval free of primes up to $`y`$. Indeed the count of multiples of each squarefree $`a`$ is $`X/a+O(1)`$ uniformly in the interval. Sieve at level $`y^{2+\delta/4}`$: the lower sieve function is positive there and the sum of the absolute remainders is $`O(y^{2+\delta/4})=o(X/\log y)`$. Enlarging $`y`$ by a fixed constant handles bounded parameters. [Linear sieve, Theorem 2](https://terrytao.wordpress.com/2015/01/29/254a-supplement-5-the-linear-sieve-and-chens-theorem-optional/).

Form a graph on these $`M`$ integers with an edge whenever two have a common prime. Every such prime is at most $`X`$ because it divides a nonzero difference. Counting even composite possible common divisors $`a>y`$ bounds the number of edges by
```math
      E\le\sum_{y\lt a\le X}\frac{(X/a+1)(X/a)}2
       \le\frac{X^2/y+X(1+\log X)}2 .
```
For a fixed $`p\mid D`$, the subgraph induced by the $`B_p`$ integers losing a digit has independence number at most $`L`$. The elementary Turán bound $`B_p^2/(2E+B_p)\le L`$ yields $`B_p\le L+\sqrt{2LE}`$. Dividing by $`M`$ bounds the bad fraction by
```math
         O_\delta\!\left(\log y\left[\frac L X+
           \sqrt{\frac L y+\frac{L(1+\log X)}X}\right]\right).
```
This is at most $`\epsilon/2`$ by the choice of $`C_{\epsilon,\delta}`$. Averaging with the weights $`v_p(D)\log p`$ and applying Markov again proves the claimed window counts.

## Consequence for every Salem geodesic

Let $`\lambda`$ be a Salem number of degree $`2d`$, with trace $`t=\lambda+\lambda^{-1}`$, and $`F=\mathbb Q(t)`$. A totally positive $`\eta\in F`$ of trace one specifies positive weights $`\sigma(\eta)`$ on its real traces and the functional $`\ell(v)=\mathrm{Tr}_{F/\mathbb Q}(\eta v)`$. Its sampled measurements are the weighted traces of $`C_{jm}(t)`$. For $`h=\log\lambda`$ and $`G(h)=h^{-1/3}\log(1/h)`$, along every hypothetical sequence $`h\to0`$ one has
```math
               \liminf_{h\to0}\frac{\log D}{G(h)}
                        \ge \frac{2^{1/3}}3 .                             \tag{3}
```
Indeed $`D\eta`$ lies in the trace dual of the monogenic order $`R`$, so $`D\eta Q'(t)\in R`$ has nonzero integral norm. Positivity and arithmetic-geometric mean give $`|\mathrm{disc}(Q)|^{1/d}\ge d/D`$. For the minimal polynomial $`P(X)=X^dQ(X+X^{-1})`$ one has $`|\mathrm{disc}(P)|=|\mathrm{disc}(Q)|^2|Q(2)Q(-2)|`$, whence $`2d/|\mathrm{disc}(P)|^{1/(2d)}\le2D`$. Salem numbers preserve degree under every positive power: each symmetry identifying a pair of distinct powered conjugates could be conjugated to identify a power of the unique largest root with another. Equation (3) now follows from Matveev's discriminant estimate, in its inverted form. [Matveev's theorem](https://www.mathnet.ru/eng/mzm1729) and [the inversion with its constant](frobenius-and-cyclotomic-padding-in-an-integral-moment-certificate.md).

Combining (2) and (3), the logarithm of the geometric mean on any $`s>L`$ coprime iterates is at least $`(1-L/s)(2^{1/3}/3-o(1))G(h)`$. On a set of all iterates of density $`\gg1/\log(2+L/\epsilon^2)`$, the logarithmic cost is at least $`(1-\epsilon)(2^{1/3}/3-o(1))G(h)`$. All these bounds use the original translation length $`h`$, even when the iterates have arbitrarily large lengths. If the same positive normalized weight has bounded denominators on $`s\ge(1+c)L`$ coprime iterates, for fixed $`c>0`$, there is a uniform lower bound for $`h`$ depending only on $`c`$ and the denominator bound. Integrality on just $`L+1`$ coprime iterates already gives $`D=1`$. Obtaining such measurements on every Salem field with uniformly bounded cost remains open.

## An intrinsic condition in every reciprocal signature

Let $`P=X^d Q(X+X^{-1})`$ be any irreducible, reciprocal, nontorsion unit polynomial such that the degree of its roots is preserved by every positive power. Put $`h=\log M(P)`$. The preceding discriminant argument works in a trace field of any signature with $`2D`$ replaced by $`2DW`$, where $`W=\sum_{\sigma:F\hookrightarrow\mathbb C}|\sigma(\eta)|`$ and $`\mathrm{Tr}(\eta)=1`$. Indeed the norm bound on $`D\eta Q'(t)`$ uses the absolute values at all embeddings, and $`W\ge1`$. Consequently $`\log(D_mW)`$ satisfies the same lower bound as the logarithmic Salem cost on the stated fraction of every short window.

In particular set $`\eta=1/d`$, so $`W=1`$. Write $`s_j=\sum_{P(\alpha)=0}\alpha^j=\mathrm{Tr}_{F/\mathbb Q} C_j(t)`$. The intrinsic integer
```math
             D_m=\frac{d}{\gcd(d,s_m,s_{2m},\ldots,s_{(d-1)m})}
```
then has $`\log D_m\ge(1-\epsilon)(2^{1/3}/3-o(1))G(h)`$ for $`\gg_{\epsilon,\delta}X/\log(2+L)`$ values of $`m`$ in every interval of length $`X\gg_{\epsilon,\delta}(1+L)^{2+\delta}`$ on any sequence $`h\to0`$. The formula for $`D_m`$ follows since $`1,C_m(t),\ldots,C_{(d-1)m}(t)`$ span $`R_m`$ using the monic Chebyshev basis. This test uses only the ordinary Newton sums of the integral input. Power-stable reciprocal representatives suffice to test the full Lehmer infimum by [the torsion-class reduction](forcing-even-degree-in-lehmers-problem.md).

## Denominator loss forces a large discriminant at the same prime

The unweighted functional above has an additional local restriction. Put $`g_m=d/D_m`$, write $`\Delta_Q=|\mathrm{disc}(Q)|`$, and let $`p^a\mid g_m`$ with $`a\ge1`$. Write $`m'=m/p^{v_p(m)}`$. If $`r_p`$ is the number of distinct roots of $`Q\bmod p`$ over $`\overline{\mathbb F}_p`$, then
```math
           r_p\le d\min(1,m'/p^a),\qquad
           \frac{v_p(\Delta_Q)}d\ge (1-m'/p^a)_+.                       \tag{4}
```
The reduction may be inseparable or ramified. Here $`x_+=\max(x,0)`$.

Indeed the trace of every integral polynomial in $`C_m(t)`$ is divisible by $`p^a`$. Take all the conjugates $`u_i=C_m(t_i)`$ in a finite $`p`$-adic splitting field with residue field $`\mathbb F_{p^f}`$. For any $`j\ge1`$, take limits of $`\sum_i u_i^{jp^{fk}}`$ as $`k\to\infty`$. A unit converges under these powers (before raising to $`j`$) to the Teichmüller lift of its residue, and a nonunit converges to zero. Thus if $`\omega`$ runs over the distinct lifted residues including zero when present, each occurring with multiplicity $`n_\omega`$, then
```math
                   \sum_\omega n_\omega\omega^j\in p^a\mathcal O
                   \qquad(j\ge0).
```
For $`j=0`$ the sum is $`d`$. The Vandermonde on the distinct lifts has unit determinant, since their reductions differ. Hence every rational integer $`n_\omega`$ is divisible by $`p^a`$. There are at most $`d/p^a`$ possible powered traces. In characteristic $`p`$, $`C_m=C_{m'}^{p^{v_p(m)}}`$, since $`C_p(T)=T^p`$ there. Each powered value has at most $`m'`$ preimages. Finally the multiplication matrix of $`Q'(t)`$ on $`R`$ has determinant of absolute value $`\Delta_Q`$ and has nullity $`\deg\gcd(\overline Q,\overline{Q'})\ge d-r_p`$ modulo $`p`$. Its Smith factors prove (4).

For any menu of iterates, sum over distinct primes after taking at each prime the strongest bound in (4). The sum weighted by $`\log p`$ is at most $`(\log\Delta_Q)/d`$; each prime consumes this budget just once. For a single large prime divisor $`p\mid d`$, absence of its full native degree contribution, in the sense $`p\mid g_m`$, implies
```math
          \log\!\left(\frac{d}{\Delta_Q^{1/d}}\right)
             \le \log(d/p)+(m'/p)\log p .                               \tag{5}
```
For prime trace degree $`d=p`$ this is especially direct. Write $`\delta_P=2d/|\mathrm{disc}(P)|^{1/(2d)}`$. The only two possible $`D_m`$ are 1 and $`d`$. Every iterate satisfies
```math
        m' \lt \frac d{\log d}\log(\delta_P/2)
                \quad\Longrightarrow\quad D_m=d.                        \tag{6}
```
Indeed $`d/\Delta_Q^{1/d}\ge\delta_P/2`$, and (5) forbids $`g_m=d`$ in that range. Along a hypothetical reduced sequence of prime trace degrees and $`h\to0`$, the bound on $`m'`$ on the right of (6) is at least $`(2^{1/3}/3-o(1))dG(h)/\log d`$. Thus *every* iterate with such a small prime-to-$`d`$ part has a Newton sum of full denominator $`d`$ after normalization by $`d`$, including iterates divisible by arbitrarily large powers of $`d`$. The thresholds describe valuations and denominators. They do not bound the archimedean size of the witnessing Newton sum.

There is a spacing condition even when the exponents are arbitrarily large. Let $`m,n`$ be distinct positive integers and let $`e'`$ be the prime-to-$`p`$ part of $`\gcd(m,n)`$. Then
```math
       p^{v_p(g_m)+v_p(g_n)}r_p\le 2d^2 e'.                              \tag{7}
```
Indeed, as $`t_i`$ ranges over residual traces, the pair $`(C_m(t_i),C_n(t_i))`$ has at most $`d^2/p^{v_p(g_m)+v_p(g_n)}`$ values by the multiplicity result. Lift $`t_i=z+z^{-1}`$. For each given pair the values of $`z^m,z^n`$ are specified up to two independent inversions. Bézout expresses $`z^{\gcd(m,n)}`$ as a fixed product of powers of these two values. Simultaneous inversion preserves its trace, so there are at most two possibilities for $`C_{\gcd(m,n)}(t_i)`$. Each has at most $`e'`$ preimages in characteristic $`p`$. This proves (7).

In prime trace degree $`d=p`$, two indices with $`D_m=D_n=1`$ must therefore be separated by at least $`r_p/2`$, since $`e'\le|m-n|`$. Also $`r_p\ge d\log(\delta_P/2)/\log d`$ by the discriminant corank bound. Consequently **every** interval of $`X`$ consecutive iterates has at most $`1+2(X-1)/r_p`$ failures of the full denominator, whether or not $`p`$ ramifies. In particular the failure density on a hypothetical near-one sequence of prime trace degrees is $`O(\log d/(dG(h)))`$, and any two distinct iterates closer than $`r_p/2`$ cannot both fail.

At a prime $`p\mid d`$ with $`p\nmid\mathrm{disc}(P)`$, the coprime-menu bound also improves for these intrinsic numerators:
```math
                         \prod_{m\in S}p^{v_p(g_m)}\le 2d.              \tag{8}
```
To prove it, take a uniformly random root $`Z`$ of $`\overline P`$. The $`2d`$ oriented roots are distinct. The preceding Teichmüller and Vandermonde argument applied to their ordinary power sums shows every fiber of $`Z\mapsto Z^m`$ has cardinality divisible by $`p^{v_p(g_m)}`$. Thus its conditional entropy satisfies $`H(Z\mid Z^m)\ge v_p(g_m)\log p`$. All roots belong to one finite cyclic group. Separate its prime-primary coordinates into the disjoint sets of primes dividing each $`m\in S`$ and a final group of unused coordinates. The value $`Z^m`$ determines every coordinate outside the block for $`m`$. By the chain rule and reduction of entropy under conditioning, $`\sum_{m\in S}H(Z\mid Z^m)\le H(Z)=\log(2d)`$. This proves (8). It gives at most $`\lfloor\log_p(2d)\rfloor`$ defective coprime iterates at that prime without any bound on the iterates themselves.

## Sharpness on actual Salem fields

For any even $`s\ge2`$ choose distinct odd primes $`q_1,\ldots,q_s`$ and a prime $`p\equiv1\bmod\prod q_i`$. Pick $`\zeta_i\in\mathbb F_p^\times`$ of order $`q_i`$. The $`2^s`$ distinct elements $`x_e=\prod_i\zeta_i^{e_i}`$, $`e_i=\pm1`$, occur in inverse pairs. Their traces $`t_e=x_e+x_e^{-1}`$ have $`d=2^{s-1}`$ distinct values. The coefficient $`b_e=\prod_i e_i`$ is invariant under global reversal, and its sum over pairs is zero. The functional on the split trace algebra that takes the sum of evaluations with these weights has sequence
```math
       a_k=\sum_{e\bmod\pm}b_e C_k(t_e)
           =\prod_{i=1}^s(\zeta_i^k-\zeta_i^{-k}).
```
It is nonzero at $`k=1`$. It vanishes on the multiples of $`m`$ precisely when some $`q_i\mid m`$. This supplies exactly $`s=L`$ pairwise coprime failures.

These residue polynomials lift to Salem trace polynomials. Fix a second prime $`r\ne p`$. By coefficientwise Chinese remaindering choose a monic degree-$`d`$ polynomial $`Q_0`$ reducing to $`\prod_{e\bmod\pm}(T-t_e)`$ at $`p`$ and Eisenstein at $`r`$. Let $`V_{d-1}(T)=U_{d-1}(T/2)`$ be monic integral, with its $`d-1`$ distinct zeros in $`(-2,2)`$. For large positive integers $`K`$ the polynomial
```math
                       Q_K=Q_0-Kpr^2 V_{d-1}
```
retains the two congruence conditions and has a real root near each zero of $`V_{d-1}`$ by sign changes. They account for $`d-1`$ roots and the last is real and tends to positive infinity by the sum of the roots. Thus $`Q_K`$ is irreducible and totally real with exactly one root above two, the others strictly between minus two and two. At any compact place $`t^2-4`$ is negative, so is nonsquare in the trace field. The reciprocal lift of $`Q_K`$ is consequently irreducible of degree $`2d`$ and defines a Salem number.

One can choose an actual positive normalized trace weight whose full denominator is a power of $`p`$. Lift the residue functional to $`\xi_0\in R^\vee`$, the lattice trace-dual of $`R`$. Since its trace vanishes modulo $`p`$ and $`1`$ belongs to an integral basis of $`R`$, subtract a multiple of $`p`$ times a dual element $`\xi_1`$ of trace one to achieve $`\mathrm{Tr}(\xi_0)=0`$. For large $`k`$ write $`p^{k-1}=dM+r_0`$, $`0\le r_0<d`$. Then $`\xi=\xi_0+pM+p r_0\xi_1`$ is totally positive, has trace $`p^k`$, and still gives the specified nonzero functional modulo $`p`$. The weight $`\eta=\xi/p^k`$ has $`D=p^k`$. Therefore the exact density of iterates with $`D_m=D`$ is $`\prod_i(1-1/q_i)`$. Taking the first $`s`$ odd primes makes this $`\asymp1/\log(2+L)`$ by Mertens' theorem and the prime number theorem. This proves sharpness of the density for full primary precision; the constructed Salem numbers have unbounded house.

[Exact finite checks of the rank bound and sharp examples](verify_coprime_trace_order_recovery.py)
