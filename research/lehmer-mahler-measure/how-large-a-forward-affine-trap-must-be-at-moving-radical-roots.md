# How large a forward affine trap must be at moving radical roots

For the two fair arrows $`z\mapsto xz`$ and $`z\mapsto xz+1`$ on $`\mathbb F_p`$, let $`N_x(r)`$ be the least number of vertices in a nonempty set whose killed transition matrix has spectral radius at least $`r`$. There are high-order multipliers for which a modest increase over radius $`1/2`$ already requires a polynomial number of vertices. The exponent can be computed for an interval of prescribed radii.

For example, fix $`0<c<1/(2\ln3)`$. On a positive proportion of the primes in every sufficiently large dyad $`X<p\le2X`$ there is one $`x`$ of order greater than $`\sqrt p`$ such that, simultaneously for all $`1/2\le r\le 2^{-2/3}`$,
```math
               \frac{\ln N_x(r)}{\ln p}=2c\ln(2r)+o(1).                  \tag{1}
```
Here $`x`$ is a root of $`x^{2L}-x^L-1=0`$ for a prime $`L=(c+o(1))\ln X`$ chosen once per dyad. The error tends to zero uniformly in $`r`$. A separate example below has a trap of radius above $`0.84`$, but every trap of radius at least $`0.60`$ at the same multiplier still needs polynomially many vertices.

## Preserving the freely chosen digits at a prime

Fix a nontorsion algebraic unit $`\beta`$ with a binary collision, meaning that two distinct binary words of the same length have equal values at $`\beta`$. Write $`\ell`$ for the least such length and $`b=\ell-1`$. Fix $`\epsilon>0`$ and choose, in each dyad, any prime $`L=L(X)\to\infty`$ satisfying
```math
                        bL\ln3\le(1-\epsilon)\ln X.                      \tag{2}
```
For a positive proportion of the primes in every sufficiently large dyad, a degree-one reduction $`y`$ of $`\beta`$ admits a unique $`L`$-th root $`x\in\mathbb F_p`$. This root has order greater than $`\sqrt p`$, and **all** binary words on its first $`bL`$ powers have distinct sums.

To see this, put $`K=\mathbb Q(\beta)`$ and choose $`\alpha^L=\beta`$ in characteristic zero. For all sufficiently large primes $`L`$, this extension has degree $`L`$ over $`K`$. Indeed, a proper irreducible factor of degree $`j<L`$ gives the product $`v\in K`$ of its roots, with $`v^L=\beta^j`$. Bézout then gives an $`L`$-th root of $`\beta`$ in $`K`$. Such roots would have positive absolute height $`h(\beta)/L`$ and bounded degree, which is impossible for unbounded $`L`$ by Northcott's theorem. The basis $`1,\alpha,\ldots,\alpha^{L-1}`$ now separates the residue classes of the exponents modulo $`L`$. In each class the first $`bL`$ powers give $`b`$ powers of $`\beta`$ with distinct binary sums. Thus every nonzero signed difference $`F`$ on those $`bL`$ sites is nonzero at $`\alpha`$.

Write $`d=[K:\mathbb Q]`$ and $`H=\ln M(\beta)`$. Each embedding of $`K`$ has $`L`$ extensions, so $`\ln M(\alpha)=H`$. The integer norm of every such signed difference satisfies
```math
       0<|N_{\mathbb Q(\alpha)/\mathbb Q}F(\alpha)|
                   \le (bL)^{dL}\exp(bL H).
```
There are fewer than $`3^{bL}`$ differences to test. Summing their numbers of prime divisors greater than $`X`$ deletes at most $`X^{1-\epsilon+o(1)}`$ primes by (2). At all remaining primes, every reduction of $`\alpha`$ preserves the claimed distinctness.

Completely split primes in the fixed normal closure of $`K`$ occupy a positive proportion of each sufficiently large dyad. After removing $`o(X/\ln X)`$ primes, all their reductions of $`\beta`$ have order greater than $`\sqrt{2X}`$. Indeed the product of the norms of $`\beta^j-1`$ for $`j\le\sqrt X/\ln^2X`$ has logarithm $`O_\beta(X/\ln^4X)`$. Ford's shifted-prime divisor bound excludes $`o(X/\ln X)`$ primes for which $`p-1`$ has a divisor between that cutoff and $`\sqrt{2X}`$. An order greater than $`p^a`$ with fixed $`a<1/2`$ needs only the norm estimate. Finally, Brun–Titchmarsh bounds the number of primes $`p\equiv1\bmod L`$ by $`O(X/[(L-1)\ln(2X/L)])=o(X/\ln X)`$. On the surviving primes the $`L`$-th power map permutes $`\mathbb F_p^\times`$, so $`x`$ exists uniquely and has the order of $`y`$. Evaluation at this root reduces the order $`\mathbb Z[\alpha]`$, since the monic minimal polynomial of $`\alpha`$ is the minimal polynomial of $`\beta`$ evaluated at $`T^L`$. The positive proportion here depends only on the fixed base unit after the dyad is sufficiently large. [High-order reductions and Ford's interval estimate](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## The size of a trap at the reduced root

For a mark just constructed, every row of the unrestricted walk at time $`bL`$ assigns mass at most $`2^{-bL}`$ to each vertex. The row sums of a killed walk starting in a set of size $`k`$ are at most $`k2^{-bL}`$ at that time. Consequently
```math
                       \ln N_x(r)\ge bL\ln(2r) .                          \tag{3}
```
For the reverse bound, the characteristic-zero construction from two colliding words of width $`\ell`$ provides a set of radius at least $`r`$ and size at most $`\exp(bL\ln(2r)+O_\ell(\ln(2L)))`$ whenever $`1/2\le r\le2^{1/\ell-1}`$. It assigns the two closed word paths to selected coordinates among the $`L`$ copies of $`K`$, with evenly staggered starting phases. Every coordinate used is either zero or a vertex on one of the two fixed closed paths at $`\beta`$. Thus their denominators exclude only finitely many primes, independently of $`L`$ and $`r`$. [Two closed words in the radical coordinates](the-exact-size-exponent-of-a-forward-trap-at-radical-roots.md#staggering-two-closed-words-across-the-radical-coordinates)

Explicitly, a tuple $`(z_0,\ldots,z_{L-1})`$ reduces to $`\sum_j x^j\bar z_j`$. It sends the two coordinate updates $`(\beta z_{L-1}+a,z_0,\ldots,z_{L-2})`$, $`a=0,1`$, to the two prescribed affine arrows. The image of a native trap has at most its original cardinality and at least its original spectral radius. Each surviving digit string maps to a surviving string with the same labels and probability. Comparing the maximum row sums at every time and taking roots proves the assertion even when vertices coincide after reduction. Together with (3) this gives
```math
           bL\ln(2r)\le \ln N_x(r)
              \le bL\ln(2r)+O_\ell(\ln(2L))
              \quad(1/2\le r\le2^{1/\ell-1}).                            \tag{4}
```
For the golden ratio the first two powers have distinct binary sums and $`\beta^2=\beta+1`$, so $`\ell=3`$. Take the first prime $`L\ge c\ln X`$, for which $`L=(c+o(1))\ln X`$ by the prime number theorem. Equations (2) and (4) give (1).

## Two polynomial size scales at larger radii

Let $`e_\beta`$ be the limiting fair minimum entropy per digit at $`\beta`$. For every fixed $`1/2<r_0<r_1<e^{-e_\beta}`$, there are constants $`0<\eta_0<\eta_1<1`$ such that on a positive proportion of the primes in every large dyad a single mark of order greater than $`\sqrt p`$ satisfies
```math
             N_x(r_0)>p^{\eta_0},\qquad N_x(r_1)\le p^{\eta_1}.           \tag{5}
```
Choose a finite native set $`B\subset K`$ of radius above $`r_1`$. Such sets exist by taking the union of the closed paths from a most probable sufficiently long binary endpoint. In the radical coordinates, the killed walk on $`B^L`$ after $`L`$ steps is the tensor product of $`L`$ copies of the killed matrix on $`B`$. During the sweep each coordinate undergoes precisely one base update and must remain in $`B`$. Thus $`B^L`$ has the same radius as $`B`$, and its reduction supplies the upper bound $`N_x(r_1)\le|B|^L`$. The lower bound (3) holds at the same mark. Choose $`c>0`$ small enough for (2) and $`c\ln|B|<1`$, take $`L=(c+o(1))\ln X`$, and choose $`0<\eta_0<c b\ln(2r_0)`$ and $`\max(\eta_0,c\ln|B|)<\eta_1<1`$. This proves (5). [Finite traps from a most probable native endpoint](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

The conjugate-coordinate bound on native binary sums gives $`e_\beta\le\ln M(\beta)`$. Lehmer's explicit Salem unit has $`M(\beta)=1.17628\ldots`$, so (5) applies unconditionally with $`r_0=0.60`$ and $`r_1=0.84`$. The same proof allows $`L\to\infty`$ arbitrarily slowly subject to (2). Then there are traps of size at most $`|B|^L`$ with radius above $`r_1`$, while all traps of size $`\exp(o(L))`$ have radius at most $`1/2+o(1)`$ at those same marks. If Lehmer's conjecture fails, choose fixed units with measures arbitrarily close to one before choosing the dyads. This brings the two prescribed radii arbitrarily close to one; the primes and the constants in (5) can depend on the unit and the radii. [Lehmer's explicit Salem polynomial](when-random-interleaved-power-progressions-first-collide.md)
