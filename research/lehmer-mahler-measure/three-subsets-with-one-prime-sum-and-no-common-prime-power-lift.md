# Three subsets with one prime sum and no common prime-power lift

For an odd prime $`p`$, a nonzero $`x\bmod p`$ and $`R\ge2`$, let $`T_R(p,x)`$ be the first width at which three binary words $`A,B,C`$ have the same endpoint at $`x`$, but no $`y\equiv x\pmod p`$ satisfies
```math
                  A(y)=B(y)=C(y)\pmod {p^R}.
```
Here a word is a polynomial on the first consecutive powers with coefficients zero or one. The test uses three subsets and ordinary integer arithmetic. Allow repetitions in the definition. In the existence results below the three words may also be required to be distinct.

**Lehmer's conjecture is equivalent to the existence of two absolute constants $`R\ge2`$ and $`A_0`$ such that $`T_R(p,x)\le A_0\ln p`$ at every sufficiently large prime and every $`x`$ of order greater than $`\sqrt p`$.** It gives the same conjecture if required only on one set of primes of relative density one. For an unconditional version put $`Q=\ln p`$, $`D(Q)=(\ln(3+Q)/\ln\ln(5+Q))^3`$. One can take width $`O(QD(Q))`$ and precision $`R=O(D(Q)^2)`$ at every eligible multiplier.

## A finite interpolation bound on the candidate lifts

Let $`k\ge2`$, $`R_k=(k-1)^2+1`$ and fix an integer representative $`a`$ of $`x`$. If an integral polynomial $`U`$ is nonzero modulo $`p^k`$ at even one integer above $`x`$, at most $`k-1`$ classes above $`x`$ modulo $`p^k`$ extend to roots of $`U`$ modulo $`p^{R_k}`$.

Indeed suppose there are $`k`$ such classes, with roots $`y_i`$ distinct modulo $`p^k`$. Divide $`U(T)`$ by the monic product $`\prod_i(T-y_i)`$ over the integers. At any $`y\equiv a\pmod p`$ the product is divisible by $`p^k`$. By Lagrange interpolation the remainder at $`y`$ is
```math
             \sum_{i=1}^k U(y_i)
                        \prod_{j\ne i}\frac{y-y_j}{y_i-y_j}.
```
Each denominator factor has valuation at most $`k-1`$, and each numerator factor in the product has valuation at least one. Every term has valuation at least $`R_k+(k-1)-(k-1)^2=k`$. This makes $`U(y)=0\bmod p^k`$ throughout that class. The indicated precision is sharp for unrestricted integer polynomials, even on one fixed class at primes $`p\ge k`$. For $`U=(T-a)^{k-1}`$, the $`p`$ distinct classes $`a+jp^{k-1}\bmod p^k`$ all give roots modulo $`p^{R_k-1}`$, while $`U(a+p)`$ is nonzero modulo $`p^k`$.

At width $`N`$, let $`\mu_s`$ be the ordinary probability of the endpoint $`s`$ at $`x`$. On a nonempty endpoint fiber define $`b_{s,k}`$ as the largest atom of the word evaluated modulo $`p^k`$, conditional on this endpoint, maximized over lifts of $`x`$ modulo $`p^k`$. Fix **any** word $`A`$ of that fiber, and draw $`B,C`$ independently and uniformly there. Then
```math
   \Pr\big(\exists y\equiv x\bmod p:\ A(y)=B(y)=C(y)\bmod p^{R_k}\big)
                      \le k b_{s,k}.                                    \tag{1}
```
At the one prescribed lift $`a\bmod p^k`$, agreement of $`B`$ with $`A`$ costs at most $`b_{s,k}`$. Otherwise the interpolation bound applied to $`A-B`$ leaves at most $`k-1`$ candidate classes. Given $`B`$, the independent word $`C`$ agrees with $`A`$ at any of these with probability at most $`b_{s,k}`$ each. A repeated pair of words has probability at most $`3b_{s,k}`$ in total. Each individual word has conditional probability at most that of its evaluation at any lift.

## Existence at every multiplier and the converse

Write $`\rho_k`$ for the largest **unconditional** binary atom at width $`N=\lceil k\log_2p\rceil`$ over all lifts of the chosen $`x`$ modulo $`p^k`$. Then $`b_{s,k}\le\rho_k/\mu_s`$. Under Lehmer the prime-power inverse estimate gives $`\rho_k\le e^{-c_*N}`$ for an absolute $`c_*>0`$ whenever $`2\le k\le Q`$ at sufficiently large eligible primes. Choose a fixed $`k`$ large enough that $`\rho_k\le p^{-4}`$. Unconditionally the same inequality with $`p^{-4}`$ holds at $`k=\lceil C D(Q)\rceil`$ for a sufficiently large absolute $`C`$. These are peak estimates, as needed for a prescribed word in (1). [Prime-power inverse estimate for the largest atom](when-one-average-of-binary-collisions-modulo-a-prime-power-detects-the-mahler-gap.md#a-uniform-bound-over-a-prime-power-ring)

For every $`s`$ with $`\mu_s\ge p^{-2}`$ and **every** reference word in its fiber, the failure probability in (1), including repeated words, is at most $`(k+3)p^{-2}`$. Such fibers have total ordinary mass at least $`1-p^{-1}`$. This proves both upper bounds.

Conversely, if the gap fails, for any proposed width constant $`A_0`$ fix a nontorsion unit $`\alpha`$ of positive log measure $`H<1/A_0`$. Write $`P`$ for its monic irreducible polynomial of degree $`d`$. At every large prime with $`P(x)=0\bmod p`$, every signed modular return of width $`m\le A_0\ln p`$ is divisible by $`P`$ over the integers. Otherwise its nonzero norm at $`\alpha`$ is divisible by $`p`$ and has modulus at most $`m^d e^{(m-1)H}<p`$. Exclude the finitely many primes of the polynomial discriminant. At any precision $`R`$ the simple root $`x`$ lifts to a root of $`P`$, and every endpoint equality in the original window persists there. A positive proportion of primes in every sufficiently large dyadic interval have a reduction of this fixed unit of order greater than $`\sqrt p`$. Hence a density-one prime set cannot support the proposed uniform bound. [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## What one such triple proves about ordinary sums at the same mark

Write $`n=\lceil\log_2p\rceil`$ and $`S_n(x)`$ for the distinct original binary sums. On one density-one set of primes, uniformly over all $`R\ge2`$, $`A\ge1`$ and eligible $`x`$,
```math
              T_R(p,x)\le A n
               \quad\Longrightarrow\quad |S_n(x)|\ge p^{c/A}            \tag{2}
```
with $`c>0`$ absolute. The absence of one common lift for the three words is enough evidence, irrespective of their coefficient supports.

To see this let $`E`$ be minus the log collision probability at the original width. A fixed positive lower bound for $`E/n`$ already gives (2). Otherwise the full-partition lifting estimate selects one reciprocal nontorsion $`P`$ marked at $`x`$. It makes every ordinary equality native through at least $`J=n\lfloor B/\ln|S_n(x)-S_n(x)|\rfloor`$ sites with $`B\ge Q/2`$, after choosing a sufficiently small fixed threshold for $`E/n`$. We can also require the selected root to be simple. Indeed on each dyadic entropy budget $`s=\lceil E\rceil`$ the list used there has $`\exp[O(1+s^2/n)]`$ polynomials of degree $`O(n)`$ and bounded measure. Each has nonzero discriminant with log absolute value $`O(n\ln(2n))`$ by the Vandermonde bound. Removing its prime divisors for every member of these lists costs $`O(X^{1/2})`$ primes on $`X<p\le2X`$ for a sufficiently small entropy threshold. Thus all those equalities lift simultaneously to one root at **every** precision. A triple witnessing $`T_R`$ forces $`An>J`$, whence $`\ln|S_n(x)-S_n(x)|>B/(A+1)`$. Since that difference set has at most $`|S_n(x)|^2`$ elements, (2) follows. [Full-partition lifting and the dyadic catalogue](how-long-the-full-binary-partition-lifts-at-a-slow-prime-multiplier.md)

## Precision two at the reductions of every sufficiently small fixed unit

Take any fixed nontorsion algebraic unit of log measure $`0<H\le\ln\sqrt3`$ with irreducible polynomial $`P`$. Let $`s`$ be the exponential growth rate, in natural logs per site, of its distinct ordinary binary endpoints. At any sufficiently large prime and any reducing root $`x`$ one has
```math
     \frac{1}{H}\le\liminf_{p\to\infty}\frac{T_2(p,x)}{\ln p}
       \le\limsup_{p\to\infty}\frac{T_2(p,x)}{\ln p}\le\frac1s.        \tag{3}
```
The limits range over the reducing primes and roots. In particular they are between $`1/H`$ and $`(1+Ce^{-c/H})/H`$ as $`H`$ tends to zero over fixed sources. The constants in the large-prime threshold may depend on each source.

First there is a fixed signed multiple $`U`$ of $`P`$ divisible by $`P`$ just once. Two fair width-$`l`$ words agree at the unit with probability at least $`e^{-lH}/O_P((1+l)^d)`$ by counting native endpoint values in the conjugate-coordinate box. Their agreement modulo $`P^2`$ costs at most $`e^{-lI(2H)}`$, where $`I(2H)>H`$ throughout the indicated range by the finite binary atom inequality. For large $`l`$ this leaves a difference of multiplicity one. Outside the primes dividing the discriminant of $`P`$ or its resultant with $`U/P`$, the first-order root of $`U`$ at $`x`$ selects exactly the same lift modulo $`p^2`$ as $`P`$. [Binary atom estimate and its strict inequality through log three](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

The native binary support is submultiplicative under concatenation, hence has at least $`e^{ms}`$ points at each width $`m`$. Also $`s\ge I(H)>H/2`$ by the same atom bound. At $`m=\lfloor Q/s\rfloor+1`$ take two words $`B,C`$ with distinct native endpoints and the same residue at $`x`$. Their difference has nonzero norm at the unit of size at most $`m^d e^{mH}<p^2`$ for large $`p`$. It cannot vanish at the distinguished lift modulo $`p^2`$. Indeed the surjection from the order $`\mathbb Z[\alpha]`$ onto $`\mathbb Z/p^2`$ given by that lift would factor through the quotient by this nonzero difference, whose order is its absolute norm.

Write $`U=U_+-U_-`$ as the difference of binary words on separate positions. Then $`B+T^mU_+`$, $`B+T^mU_-`$ and $`C+T^mU_+`$ give the required three words at a cost of just the fixed width of $`U`$ beyond $`m`$. The first two force the distinguished lift and the first and third disagree there. The lower bound in (3) is the norm obstruction from the converse. The sharper small-$`H`$ estimate uses $`s\ge H-CH e^{-c/H}`$ from the native scalar collision bound and Cauchy–Schwarz. [Finite native scalar estimate](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

For every fixed Salem number $`1<\lambda<\vartheta`$, with $`\vartheta`$ the plastic number, degree $`d`$ and $`H=\ln\lambda`$, the sharper finite point count gives
```math
        T_2(p,x)=\frac{\ln p-(d-2)\ln\ln p}{\ln\lambda}+O_\lambda(1)   \tag{4}
```
at every sufficiently large reduction. The native support of width $`m`$ has cardinality comparable to $`m^{d-2}\lambda^m`$ and the absolute norm of any signed difference is at most a constant times that quantity. Use the first width at which the support lower bound exceeds $`p`$. At that width nonzero difference norms are $`O_\lambda(p)<p^2`$. Below the same threshold by a sufficiently large fixed number of sites all norms are smaller than $`p`$. The fixed suffix above proves (4). This applies to Lehmer's degree-ten example. Obtaining a fixed-width multiple at precision two for all high-order multipliers remains open. [Finite support and norm at small Salem numbers](how-many-binary-subset-sums-does-a-small-salem-number-have.md)

## Finding the first obstruction using only arithmetic in the prime field

At precision two, choose $`0\le a<p`$ representing $`x`$. For a word $`F`$ in the fiber $`s`$, with $`0\le s<p`$, record its derivative and carry as a point in $`\mathbb F_p^2`$.
```math
      (d_F,b_F)=\left(F'(a)\bmod p,\ (F(a)-s)/p\bmod p\right).
```
At the lift $`a+pt`$ the second digit of its endpoint is $`b_F+t d_F`$. Thus a whole fiber admits a common lift exactly when its points lie on a line $`b+td=u`$ for some $`t,u\in\mathbb F_p`$. A vertical pair with distinct second coordinates or three affinely independent points certify failure. In particular any fiber failing this test already supplies at most three words.

The first width can be computed in $`O(mp)`$ field operations through width $`m`$. At each residue keep representatives for an affine basis of the points reached so far. Appending one bit takes the union of two translated sets, and their two affine bases suffice to compute the affine hull of the union. Including site $`i`$ adds $`i a^{i-1}`$ to the derivative (zero at site zero) and sends the residue $`s`$ to $`s'=(s+a^i)\bmod p`$. It adds $`(s+a^i-s')/p`$ to the second digit modulo $`p`$. All translations within a fixed input fiber are therefore the same. The solver records actual subsets through the first failing fiber, using at most three representatives per residue. Through width $`m`$ their bit masks occupy $`O(pm)`$ bits in total. For example $`p=101`$, $`x=4`$ first fails at width seven. The subsets of exponent indices $`\{0,1,4,5\}`$, $`\{0,2,6\}`$ and $`\{3,4,6\}`$ all give $`73\bmod101`$. Their three second digits never agree at the same lift. [Exact finite-field solver](first_incompatible_prime_square_lift.py)

One unconditional bound explains how far this finite computation ever needs to go. Let $`Y_j=|S_j(x)|`$. For any $`j,t\ge1`$,
```math
                  t(Y_j-1)\ge p\quad\Longrightarrow\quad
                        T_2(p,x)\le2jt.                                    \tag{5}
```
Suppose first that one lift $`y\bmod p^2`$ preserves every downstairs equality through $`jt`$. Its binary endpoint set then projects injectively modulo $`p`$ and has trivial additive stabilizer in $`\mathbb Z/p^2`$, because every nonzero subgroup contains $`p\mathbb Z/p^2`$. It is the sum of $`t`$ dilates of the width-$`j`$ set at $`y`$, each of size at least $`Y_j`$. Kneser's addition theorem gives size at least $`1+t(Y_j-1)>p`$, a contradiction. [Kneser’s addition theorem](https://arxiv.org/abs/1303.3539)

For each signed return $`U`$ of this width the compatible second digits satisfy one affine equation in $`t'`$, from $`U(a+pt')=0\bmod p^2`$. Its solutions are empty, a singleton, or all of $`\mathbb F_p`$. When the total intersection is empty, two equations already have empty intersection, allowing a repeated one. Write the two differences as $`A-B`$ and $`C-D`$ and put $`q=jt`$. The words $`A+T^q C`$, $`B+T^q C`$, $`A+T^q D`$ have no common lift since $`y`$ is a unit. This proves (5). In particular $`T_2(p,x)\le2p`$ even without an order assumption, by taking $`j=1`$.
