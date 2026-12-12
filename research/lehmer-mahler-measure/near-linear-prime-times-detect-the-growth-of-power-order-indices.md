# Near-linear prime times already detect the growth of the power-order index

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$, with conjugates $`z_i`$, logarithmic Mahler measure $`h`$, and
```math
 \Gamma=\sum_{i\lt j}\big|\log|z_i|-\log|z_j|\big|,\qquad
                       dh\le\Gamma\le2(d-1)h .
```
Set $`J_q=[\mathbb Z[\alpha]:\mathbb Z[\alpha^q]]`$ when the power preserves the degree. Call a prime time deficient if the degree drops or $`2\log J_q<(q-1)\Gamma/2`$. The number of deficient primes, over **all** prime times, is
```math
                        O\left(d+\frac{d^2}{\Gamma\log(2d)}\right).       \tag{1}
```
The degree here counts conjugates of the original unit. There can be $`d(d-1)`$ distinct ratios of two conjugates.

A quadratic angular estimate below sharpens (1) to $`O(d)`$ for every measure and gives two-sided relative control.

There are absolute $`c,C>0`$ with the following finite conclusion. Given
```math
                 X\ge C\left(d\log(2d)+\frac{d^2}{\Gamma}\right),
```
a positive absolute proportion of the primes $`q\in[X,2X)`$ preserve the degree, satisfy $`2\log J_q\ge(q-1)\Gamma/2`$, and have **every** prime divisor of $`J_q`$ greater than $`cX/d`$. Consequently, at a prime time $`q\ll d\log(2d)+d/h`$, the number of components of the fixed set of conjugation on the endomorphism torus grows from time one by a factor at least $`\exp(c d^2)`$. Every prime below $`cX/d`$ has the same centralizer at these two times at every depth. These statements include Salem units, for which $`\Gamma=2(d-1)h`$, and units in every signature without a condition on torsion ratios. [Centralizer identity and entropy](all-prime-centralizer-counts-of-the-integral-power-operator.md).

## Counting very close phases by the number of conjugates

Write $`\theta_i=\arg(z_i)/(2\pi)`$ in $`\mathbb R/\mathbb Z`$. Take any $`Y\ge3`$, put $`B=\lceil\log_2(2d)\rceil`$, and mark each prime $`q\le Y`$ such that
```math
       \left\|\theta_i-\theta_j-\frac aq\right\|<(4Y)^{-4B}
                  \qquad(i\ne j,\quad 1\le a\lt q) .                     \tag{2}
```
There are fewer than $`2d`$ marks. Choose one unordered edge $`ij`$ per marked prime. The same edge cannot occur twice because distinct reduced fractions, allowing either sign, are separated by at least $`Y^{-2}`$. On a simple cycle of length $`l`$, the signed sum of the associated fractions is nonintegral. After multiplication by the product of their distinct prime denominators, its numerator is nonzero modulo each of them. Its distance from an integer is at least $`Y^{-l}`$, whereas the angle differences telescope and give an upper bound $`l(4Y)^{-4B}`$. This excludes $`l\le2B+1`$. A simple graph with at least twice as many edges as vertices has a nonempty subgraph of minimum degree three, by deleting smaller-degree vertices. With no cycle of length at most $`2B+1`$, its ball of radius $`B`$ around a vertex has at least $`1+3(2^B-1)>d`$ vertices, a contradiction. Arbitrary phases can mark $`d-1`$ primes by assigning the differences on a path exactly, so the linear order in the marking lemma is sharp.

## Truncating the logarithms at prime times

Write $`D=d(d-1)`$. For each ordered pair $`i\ne j`$, fold $`z_i/z_j`$ to its inverse when its modulus is greater than one, and denote the resulting number by $`w_{ij}`$. The determinant of the change of power basis and the unit norm give
```math
  2\log J_q=(q-1)\Gamma+\sum_{i\ne j}\log|\Phi_q(w_{ij})|.             \tag{3}
```
A degree drop corresponds to a zero factor. For every nontorsion ratio, Stewart's estimate applied to its irreducible polynomial of degree at most $`D`$ gives $`\log|N\Phi_q|\ge(q-1)\log M/2`$ for every prime $`q>C_0 d^8`$, with an absolute effective constant. Indeed his Theorem 1.1 bounds the exceptional orders by a constant times the fourth power of the degree. A root-of-unity ratio contributes a nonzero integral norm at these times, since a primitive $`q`$th root would have degree $`q-1>D`$. Partitioning the ordered ratios into full Galois orbits, retaining multiplicities, proves that none of these prime times is deficient. [Stewart, *Exceptional units and cyclic resultants, II*, Theorem 1.1 and section 3](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf).

It suffices to count the primes in $`[d,Y]`$ with $`Y=\max(3,C_0d^8)`$, apart from $`O(d)`$ smaller primes. Discard the marks in (2), so no remaining time has a degree drop. Put $`b_q(w)=\log^-|\Phi_q(w)|`$, where $`\log^- v=\max(0,-\log v)`$. We use the following two consequences of the [uniform truncated prime moment](averaging-reflected-counts-over-prime-cycle-lengths.md#a-uniform-estimate-on-a-dyadic-interval-of-primes).

- If $`b_q(w)>u`$ for $`u`$ above an absolute constant and $`0<|w|\le1`$, the angle of $`w`$ is within $`C_1e^{-u}/q`$ of a nonzero fraction of denominator $`q`$. The zero fraction is excluded by $`\Phi_q(w)=(1-w^q)/(1-w)`$ and the power series at one.
- For fixed $`A`$ the exponential moment of $`\min(b_q(w),A\log(2X))`$ with an exponent $`c_A>0`$ is bounded uniformly over $`w`$ and prime times in $`[X,2X)`$, with uniform averaging over those primes.

For a given pair and all remaining $`q`$, the first observation and (2) give $`b_q(w_{ij})\ll\log^2(2d)`$. Moreover it can exceed $`A\log(2q)`$ at **most once** over $`d\le q\le Y`$. Choose the absolute $`A`$ large enough that $`C_1(2d)^{-A}<1/(3Y^2)`$. The same angle cannot then meet two distinct primitive fractions even after using its inverse. Thus the part of the losses above $`A\log(2q)`$, summed over all unmarked times and ordered pairs, is $`O(D\log^2(2d))`$. The number of times when this part reaches $`(q-1)\Gamma/4`$ is $`O(D\log^2(2d)/(d\Gamma))`$, which is $`O(d^2/(\Gamma\log(2d)))`$.

On a dyadic interval starting at $`X\ge d`$, the remaining terms are bounded by $`v_{ij,q}=\min(b_q(w_{ij}),2A\log(2X))`$. The exponential moment for each pair and Jensen's inequality give a uniform bound for the mean of $`\exp(c\sum_{ij}v_{ij,q}/D)`$. A deficient time whose loss above the cutoff was smaller than $`(q-1)\Gamma/4`$ must have $`\sum v_{ij,q}\ge(q-1)\Gamma/4`$. Its frequency in the interval is $`O(\exp(-c'X\Gamma/D))`$. Summing over $`X=2^j d`$, use $`\#\{q\in[X,2X)\}\ll X/\log(2d)`$ and $`\sum_j 2^j d\exp(-c'2^j d\Gamma/D)\ll D/\Gamma`$. Adding the discarded primes proves (1). The same proof holds for any fixed fractional loss in place of one half, with constants depending on that fraction.

## A quadratic angular estimate removes the measure from the time bound

For each fixed $`0<\eta<1`$, only $`O_\eta(d)`$ prime times drop the degree or satisfy
```math
       \left|2\log J_q-(q-1)\Gamma\right|>\eta(q-1)\Gamma .             \tag{6}
```
Thus a positive fraction of the prime times in $`[Cd\log(2d),2Cd\log(2d))`$ detect the native exponential rate, with relative error tending to zero as $`d\to\infty`$ if $`C`$ is a sufficiently large absolute constant. This time bound is uniform even when the Mahler measure tends to one. At that scale the guaranteed absolute log gain is of order $`d^2h\log(2d)`$. The larger threshold in the introduction still gives the unconditional $`c d^2`$ log gain.

We first control the upper deviation at every degree-preserving time. Remak's discriminant bound gives
```math
              2\log J_q\le q\Gamma+d\log d-\log|\Delta|,
                 \qquad \Delta=\mathop{\mathrm{disc}}P_\alpha .         \tag{7}
```
For completeness, sort the conjugates by increasing modulus. In the folded product over unordered pairs, the normalized radii $`|z_i/z_j|^q`$, $`i\lt j`$, are consecutive products of the ratios of adjacent sorted radii to the power $`q`$. Regard each adjacent ratio as a separate complex variable in the closed unit disk. The folded Vandermonde is a polynomial in these variables. On the distinguished boundary their phases can be absorbed into the $`d`$ angular coordinates, so its modulus is at most $`d^{d/2}`$ by Hadamard on the unit circle. The same bound holds in the polydisk. Restoring the larger radii contributes $`q\Gamma`$ to the squared log bound since the original norm is a unit. [Dubickas and Smyth, Remak's inequality (1.4)](https://doi.org/10.1017/S001309159900098X).

For the lower deviation keep $`Y=C_{0,\eta}d^8`$ as in the Stewart argument, taking his relative tolerance smaller than $`\eta`$. Set $`\delta=(4Y)^{-4B}`$. The graph argument discards fewer than $`2d`$ primes $`q\le Y`$. For an unmarked time, every folded ratio has complex distance at least $`c\delta`$ from each nontrivial $`q`$th root of unity. Indeed $`|1-re^{it}|\ge (1+r)|1-e^{it}|/2`$ for $`0\le r\le1`$. Let $`T=\lceil 10d^3Y/\delta\rceil`$, $`\rho=1-1/T`$. For every such time the product expression for $`\Phi_q`$ gives
```math
 \sum_{i\ne j}\log|\Phi_q(w_{ij})|
 \ge \sum_{i\ne j}\log|\Phi_q(\rho w_{ij})|-O(1),
 \qquad \log T\ll_\eta\log^2(2d).                                     \tag{8}
```
Moving $`w_{ij}`$ to $`\rho w_{ij}`$ increases each log distance to a primitive root by at most $`1/(c T\delta)`$, and there are at most $`d^2Y`$ distances. This comparison only uses the nontrivial roots of unity, so ratios near one are allowed.

For $`x_i=\log|z_i|`$, put
```math
 V(k)=\sum_{i,j} e^{-k|x_i-x_j|}
                 \cos\big(2\pi k(\theta_i-\theta_j)\big)\ge0 .
```
The kernel $`e^{-k|x-y|}`$ is positive semidefinite by its nonnegative Fourier transform $`2k/(k^2+\xi^2)`$ on the real line. Testing it on $`e^{2\pi i k\theta_j}`$ gives the displayed sum. The off-diagonal contribution is exactly $`\sum_{i\ne j}\mathop{\mathrm{Re}}(w_{ij}^k)=V(k)-d`$. In particular $`V(k)\le d^2`$. By the convergent power series for the logarithm,
```math
 W=\sum_{k\ge1}\frac{\rho^k V(k)}k
   =d\log T-\sum_{i\ne j}\log|1-\rho w_{ij}|
   \le d\log T+\Gamma-\log|\Delta|-\tfrac12d(d-1)\log\rho .            \tag{9}
```
Here $`\sum_{i\ne j}\log|1-w_{ij}|=\log|\Delta|-\Gamma`$ and $`|1-\rho w|\ge\sqrt{\rho}\,|1-w|`$. Integrality gives $`|\Delta|\ge1`$, whence $`W\le d\log T+\Gamma+1`$.

For each prime $`q`$, the smoothed log numerator $`\sum_{i\ne j}\log|1-(\rho w_{ij})^q|`$ is at least $`-H_q`$, where
```math
                 H_q=\sum_{m\ge1}\frac{\rho^{qm}V(qm)}m .
```
Its smoothed log denominator is at most $`d\log T`$ by (9) and positivity. Each integer $`k\le T^2`$ has at most $`2\log T/\log d`$ different prime divisors at least $`d`$. Therefore
```math
          \sum_{d\le q\le Y,\ q\ \mathrm{prime}}\frac{H_q}{q}
             \le \frac{2\log T}{\log d}\,W+O(1).                      \tag{10}
```
Indeed the left side weights $`\rho^kV(k)/k`$ by the number of these prime divisors. At $`k>T^2`$ that count is at most $`k`$, and $`V(k)\le d^2`$ makes the omitted contribution at most $`d^2T\exp(-T)`$.

For $`q\ge d`$, the loss $`d\log T+O(1)`$ in (8) and the denominator is $`o(q\Gamma)`$ uniformly as $`d\to\infty`$. Indeed $`\Gamma\ge dh`$ and Dobrowolski gives $`1/h\ll\log^3(2d)`$. The same reasoning handles the upper deviation in (7). Thus an unmarked prime in $`[d,Y]`$ losing any fixed fraction of $`(q-1)\Gamma`$ costs at least $`c_\eta\Gamma`$ in (10). Their number is
```math
       O_\eta\left(\frac{\log T}{\log d}
                    \left(1+\frac{d\log T}{\Gamma}\right)\right)
                 =O_\eta\big((1+1/h)\log^3(2d)\big).
```
By Dobrowolski this is $`O_\eta(\log^6(2d))`$. For bounded $`d`$, the threshold $`Y`$ absorbs all exceptions by adjusting the constant. The primes below $`d`$, the graph marks, and the unmarked exceptions now give (6). At large $`d`$ all but $`o_\eta(d)`$ of the exceptions above $`d`$ are among the same $`2d`$ marks if one uses a common polynomial cutoff $`Y`$ for the tolerances under consideration. For the interval beginning at $`Cd\log(2d)`$ it suffices to fix any absolute tolerance cutoff $`Y=C_0d^8`$ covering the interval; (8)–(10) then apply to every fixed tolerance with the same discarded marks. Since the interval has $`(C+o(1))d`$ primes, diagonal selection proves the positive-proportion relative convergence asserted above. The $`O(d)`$ marks alone do not yield an interval of prime times of size $`O(d)`$.

## A residue prime can detect only finitely many independent prime orders

Fix a rational prime $`p`$ and reduce all conjugates in a splitting field at one place above it. Let $`\mathcal Q_p`$ contain the primes $`q\ne p`$ occurring as the exact order of a quotient of two reduced roots. Then
```math
                         \sum_{q\in\mathcal Q_p}
                         \mathop{\mathrm{ord}}\nolimits_q(p)\le2(d-1).  \tag{4}
```
Here $`\mathop{\mathrm{ord}}\nolimits_q(p)`$ is the multiplicative order of $`p`$ modulo $`q`$. The roots have nonzero reductions in a finite cyclic group. The set of distinct reduced roots is invariant under the map $`x\mapsto x^p`$, even at a ramified prime. Process the prime orders in any order, quotienting the cyclic group by their Sylow subgroups in succession and tracking the distinct images of the roots. A witnessing pair for a new $`q`$ still has quotient of exact order $`q`$. One endpoint has nontrivial $`q`$-primary component. Its orbit under $`p`$th powering has at least $`\mathop{\mathrm{ord}}\nolimits_q(p)`$ distinct projected endpoints. Every one has a distinct neighbor becoming equal to it upon removal of the $`q`$-primary component. The fibers meeting these endpoints all have size at least two. Removing that Sylow subgroup therefore lowers the number of distinct root images by at least half the orbit length. Telescoping proves (4).

For $`p\ne q`$ and a degree-preserving prime time, $`p\mid J_q`$ is equivalent to $`q\in\mathcal Q_p`$: in the product of the power-basis difference quotients, $`\Phi_q`$ vanishes in characteristic $`p`$ precisely at the elements of order $`q`$. Since $`p^{\mathop{\mathrm{ord}}\nolimits_q(p)}\ge q+1`$, (4) bounds the number of times $`q\in[X,2X)`$ touched by a given $`p\ne q`$ by $`2(d-1)\log p/\log X`$. The number touched by *any* $`p\le Y_0<X`$ is at most $`O(dY_0/\log X)`$ by Chebyshev's estimate. Take $`Y_0=cX/d`$. By the prime number theorem and (1), a sufficiently large $`C`$ in the finite conclusion and small $`c`$ leave a positive absolute fraction of the interval. Here $`\log(2d)\asymp\log X`$ at the threshold since Dobrowolski gives $`h\gg 1/\log^3(2d)`$; for larger $`X`$ the prime count increases. The local orders generated over $`\mathbb Z_p`$ by the two integral multiplication matrices are equal whenever $`p\nmid J_q`$. Their reductions therefore have identical centralizers over every $`\mathbb Z/p^a\mathbb Z`$.

At $`q>d+1`$ there is also an exact formula for the time prime's contribution. Choose a place above $`q`$ and normalize its valuation by $`v(q)=1`$. For each unordered pair with the same residue, both entries have distance of valuation at least $`1/d`$ to their common Teichmüller lift. Indeed this lift belongs to the maximal unramified subfield of each local root field, whose total degree is at most $`d`$. Thus $`v(z_i/z_j-1)\ge1/d>1/(q-1)`$. The binomial expansion of the $`q`$th power gives $`v(\Phi_q(z_i/z_j))=1`$. Different residues contribute zero. Hence $`v_q(J_q)`$ equals the number of coincident unordered residue pairs. In particular the total of $`2v_q(J_q)\log q`$ over these prime times is at most $`d\log|\mathop{\mathrm{disc}}P_\alpha|`$, because each coincident pair contributes at least $`1/d`$ to its local difference valuation in the discriminant. For bounded $`h`$, the primes dividing this discriminant in the interval number $`O(d\log(2d)/\log X)`$ by Hadamard's inequality. They too may be omitted in the positive-proportion conclusion by increasing $`C`$. Thereafter every supporting prime realizes an actual residue ratio of exact order $`q`$.

## Growth visible at the first residue layer

Write $`C_{p,1}(q)`$ for the number of matrices commuting with multiplication by $`\alpha^q`$ modulo $`p`$, divided by $`p^d`$ at a degree-preserving time. If $`p\ne q`$ divides $`J_q`$, then
```math
   \log_p\frac{C_{p,1}(q)}{C_{p,1}(1)}
          \ge |\langle p,-1\rangle\text{ in }(\mathbb Z/q\mathbb Z)^*|
          \ge\mathop{\mathrm{ord}}\nolimits_q(p).                      \tag{5}
```
Over the algebraic closure of the residue field, raising an invertible Jordan block to the $`q`$th power preserves its size since $`p\nmid q`$. Two distinct original residue eigenvalues whose ratio has order $`q`$ now yield a common eigenvalue. At least one new intertwiner between their two generalized eigenspaces is available for each such ordered pair. Frobenius translates and reversal give ratios running through the orbit of one primitive $`q`$th root under $`\langle p,-1\rangle`$. Different ratios count distinct ordered pairs, proving (5). Old commuting matrices still commute with the power at every prime.

For a positive fraction of the times in the finite conclusion there is a prime $`p\ne q`$ dividing $`J_q`$. For $`h\le1`$ omit the time primes dividing the original discriminant as above. For $`h>1`$ the time prime supplies at most $`d(d-1)\log q`$ to $`2\log J_q`$, smaller than the lower bound by increasing $`C`$. Thus on these times even the depth-one gain is at least $`q+1`$. Multiplying over them gives a cumulative first-layer gain of at least $`\exp(cX)`$. For each fixed unit, every sufficiently large prime time is nondeficient by Stewart and avoids the original discriminant. Consequently the lower limit of the cumulative first-layer log gain over prime times up to $`X`$, divided by $`X`$, is at least one, by the prime number theorem. In this last sum one may take only the degree-preserving times and only residue primes different from the time prime.

The threshold for the absolute log gain grows with $`d^2/\Gamma`$. Although the index growth at the detected time is at least exponential in $`d^2`$, dividing its logarithm by both time and degree still gives a quantity on the scale of $`h`$. A positive lower bound for that normalized growth uniformly over the fields would resolve Lehmer's question. [Exact arithmetic and finite-orbit checks](verify_prime_time_power_order_growth.py).
