# Negative sign correlations at the untwisted five-flow

Condition the cubic row construction on its ordinary binary parity. What remains is a probability distribution on signs around the cycles, and the ordinary five-flow count is positive exactly when the all-positive sign class has positive probability. For every fixed odd $`g\ge7`$ and integer $`k\ge1`$, there are simple cubic graphs of girth and cyclic edge connectivity $`g`$ on which $`k`$ such cycle signs converge jointly to independent signs of mean
```math
                             -\frac{2}{3^g-1}.                            \tag{US1}
```
All the graphs in the construction already have an ordinary four-flow. Thus neither positivity of the Fourier coefficients nor a uniform lower comparison with $`2^{-k}`$ for the simultaneous all-positive probability follows from high cyclic connectivity, even under actual flowability. [The cubic shift construction and its parity count](FIVE-FLOWS-ON-EXPONENTIALLY-MANY-CYCLIC-COVERS.md).

## Exact coefficient above parity zero

Let $`G`$ be connected, simple and cubic. Select uniformly and independently an exceptional incidence at every vertex, with value $`2^{-1}`$ there and $`1`$ on the other two, in $`\mathbb F_5^\times`$. The normalized multiplicative shift $`h`$ assigns exponents in $`\mathbb Z/4`$ to the chords of a fixed spanning tree. Its parity vanishes with positive probability. In this event $`h/2`$ belongs to the binary cohomology of the graph. The cycle sign for an even edge set $`C`$ is $`(-1)^{\langle C,h/2\rangle}`$. Denote its conditional expectation by $`b(C)`$. Such a $`C`$ is a union of disjoint circuits. Write $`m=|C|`$, let $`c`$ be their number and put $`H=G-E(C)`$, retaining every vertex.

For any spanning subgraph $`J`$ let $`Z_J`$ be the uniform spin average of $`\prod_{uv\in E(J)}(1-\sigma_u\sigma_v/3)`$, with $`\sigma_v=\pm1`$. The corresponding probability expectation, proportional to that positive product, is $`\langle\cdot\rangle_J`$. For each circuit $`A`$ of $`C`$ define
```math
                  K_A(\sigma)=\Re\prod_{v\in A}(1+i\sqrt{15}\,\sigma_v).
```
Then the exact conditional Fourier coefficient is
```math
       b(C)=(-1)^m\,\frac{2^c}{3^m}\frac{Z_H}{Z_G}
                       \left\langle\prod_A K_A(\sigma)\right\rangle_H.   \tag{US2}
```
The measurable sign event at the ordinary point is thereby expressed using positive spin measures but observables of both signs. The earlier [four-state tensor expansion](FOURIER-LOOPS.md) sums directly to the total flow count. Formula (US2) computes each character of the conditional sign distribution individually.

To prove it, Fourier-expand the indicator of parity zero. If $`r=|E|-|V|+1`$, the unnormalized numerator of $`b(C)`$ is $`2^{-r}`$ times the sum of all full shift characters whose dual $`\mathbb Z/4`$ circulations reduce to $`C`$ modulo two. Orienting the circuits of $`C`$ gives one such lift, and adding twice any binary circulation exhausts the others. The matching of opposite socket currents contributes $`(-1)^m`$ to each character, since $`-1=2^2`$ in $`\mathbb F_5`$.

On edges of $`H`$, let $`F`$ be the set carrying dual current two. Outside the circuits, a vertex meets zero or two edges of $`F`$. Its local character mean is respectively $`1`$ or $`-1/3`$, by the three possible exceptional incidences. Let $`I`$ be the set of leaves of $`F`$ on $`C`$. Around any oriented circuit $`A`$ the odd dual current stays the same except at sites of $`I`$, where it changes between $`1`$ and $`3`$. Consequently $`|I\cap A|`$ must be even, and there are exactly two choices of starting odd current per circuit. At unmarked circuit sites the local mean is $`1/3`$. At consecutive change sites its numerator alternates between $`-1+2i`$ and $`-1-2i`$, so the product gains a factor $`5`$ per pair. With $`d_2`$ the number of occupied vertices outside $`C`$, the resulting weight apart from the common prefactor is $`(-1/3)^{d_2}5^{|I|/2}`$.

Since $`|F|=d_2+|I|/2`$, this weight is $`(-1/3)^{|F|}(-15)^{|I|/2}`$. For fixed $`I`$ summing the first factor over $`F`$ with odd-degree set $`I`$ gives $`Z_H\langle\prod_{v\in I}\sigma_v\rangle_H`$, by expanding the edge factors. Summing the second factor over the even selections on each circuit gives exactly $`\prod_A K_A`$. The denominator of the conditional probability is $`2^{-r}Z_G`$ by the parity formula, proving (US2).

As a direct sign check, take one rim of the prism $`C_g\mathbin{\square}K_2`$. In $`H`$ each rim socket is now a leaf with conditional mean equal to $`-1/3`$ times the spin at its neighbor. Integrating them leaves the cycle expansion with edge weight $`t=-1/3`$ and odd-vertex weight $`u=-i\sqrt{15}/3`$. For consecutive edge-occupancy bits $`a,b`$ its two-state transfer is $`t^b u^{a\mathbin{\mathrm{xor}}b}`$. Its trace is $`2/3`$ and determinant $`-8/9`$, so
```math
                Z_H\langle K_{C_g}\rangle_H=(4/3)^g+(-2/3)^g>0.
```
Thus every odd prism has a strictly negative rim coefficient. The [exact checker](verify_untwisted_sign_coefficients.py) independently enumerates actual cubic rows and all conditional characters on four graphs, obtaining $`-7/43`$ and $`-31/971`$ on the triangular and pentagonal prisms.

## Separated odd circuits and simultaneous suppression

Choose $`k`$ vertex-disjoint circuits of length $`g`$. Suppose any two of them are at graph distance at least $`R`$, and any two distinct vertices of each one have distance at least $`R`$ after deleting that circuit's own edges. For any subfamily retain its union $`C`$. The $`m`$ circuit vertices are then leaves at pairwise distance at least $`R`$ in $`H`$.

Their spin law in $`H`$ converges to the uniform independent law as $`R`$ grows with $`k,g`$ fixed. Indeed, pin any previously exposed terminal signs, compare them with all those pins reversed, and use the [self-avoiding path recursion](FIVE-FLOWS-ON-EXPONENTIALLY-MANY-CYCLIC-COVERS.md#uniform-control-of-the-signed-correlations). The absolute conditional mean at the new leaf is bounded by the sum of $`3^{-|P|}`$ over simple paths ending at the first pin they reach. To see the bound for several pins, stop the same recursion at any pin, where the difference has distance one. There are at most two choices per forward step, and first-hit paths form disjoint binary prefix events of masses $`2^{-|P|}`$. The sum is therefore at most $`(2/3)^R`$. Spin reversal makes the two conditional fields opposite. Sequential exposure now bounds the total variation distance from uniform by $`m(2/3)^R/2`$.

The expectation of $`\prod_A K_A`$ at independent spins is one. Also $`Z_G/Z_H`$ is the $`H`$-expectation of the product of the missing circuit-edge factors. At independent spins this equals $`\prod_A(1+(-1/3)^g)`$, since a circuit has just two even edge sets. Both functions are bounded for fixed $`m`$. Thus (US2) tends to the product of the single-circuit values in (US1). This holds for every subfamily, so binary Fourier inversion proves joint convergence.

For completeness the required separations can hold together with prescribed cyclic connectivity. In the free product $`C_g*C_2`$ use a generator $`a`$ of order $`g`$ and the involution $`b`$. The Cayley graph consists of $`g`$-cycles linked by $`b`$-edges. These linking edges are bridges by the free-product normal form. Residual finiteness gives a sequence of finite quotients injective on successively larger word balls, still projecting to $`C_g\times C_2`$ by intersection of kernels. For large balls the corresponding cubic Cayley graphs are simple of girth $`g`$, and the cubic vertex-transitive cyclic-connectivity theorem gives cyclic connectivity $`g`$. They cover the prism, whose even Hamilton circuit and complementary matching give a three-edge-coloring. [Finite Cayley construction and primary sources](THIN-PARITY-JOINS-AND-A-BOUNDED-CYCLIC-BOND.md#it-suffices-to-find-one-cyclic-set-around-each-mark).

A path shorter than $`R`$ in the exterior of a native $`a`$-circuit between two of its vertices would close up with at most $`g`$ native steps. Injectivity on the ball of radius $`R+g`$ would give the same exterior return in the infinite graph, contrary to its bridge structure. For fixed $`R`$ the balls around a bounded number of chosen circuits have bounded total order, while the quotients have unbounded order. Thus $`k`$ circuits at mutual distance at least $`R`$ can be chosen. Letting $`R`$ tend to infinity gives the asserted sequence.

In that sequence, the probability that all $`k`$ selected signs are positive, divided by $`2^{-k}`$, tends to $`(1-2/(3^g-1))^k`$. Meanwhile the sum of absolute conditional Fourier coefficients over their binary span tends to $`(1+2/(3^g-1))^k`$. Taking $`k`$ large defeats an absolute-coefficient domination argument by an arbitrarily large factor at the ordinary point. These computations concern the law weighted by the number of compatible cubic choices; other groupings of shifts can have different positivity properties.
