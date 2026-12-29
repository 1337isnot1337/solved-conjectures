# How early can a denominator enter the powers of a reciprocal trace?

Let $`\alpha`$ be a nonrational reciprocal algebraic unit of degree $`2n`$, let $`t=\alpha+\alpha^{-1}`$ generate its trace field $`F`$, and put $`H=\log M(\alpha)`$. Use the monic polynomials $`C_j(z+z^{-1})=z^j+z^{-j}`$ for $`j\ge1`$, with the constant basis element one. Write $`V_d=\mathbb Q+\sum_{j=1}^d\mathbb Q C_j(t)`$ for $`1\le d\lt n`$. These assertions about the original field require no hypothesis on the Galois group.

* At bounded measure and for any $`c\lt\log 2`$, all integers in $`V_d`$ have **integral polynomial coefficients** whenever $`d\le cn/\log n`$ and $`n`$ is sufficiently large.
* At bounded measure, fix $`\delta>0`$ and $`d=o(\sqrt n/\log n)`$. Among integers $`y\in V_d`$, the only candidates with $`n^{-1}\sum_{\sigma:F\hookrightarrow\mathbb C}|\sigma y|^2\le3-\delta`$ are zero, $`\pm1`$ and $`\pm C_j(t)`$ for $`1\le j\le d`$. A radial test below determines which candidates qualify. This conclusion uses all embeddings and holds in every signature.
* For Salem numbers with $`1\lt\alpha\le2`$, set $`d=\lfloor(\log n)^2\rfloor`$ for sufficiently large $`n`$. A uniform Salem gap is equivalent to an $`O(\log n)`$ upper bound on the **number of native integers in $`V_d`$ with mean squared norm at most $`5/2`$**. The estimate that would prove this gap remains open.

## A denominator costs a power of the index

The following finite statement applies to any algebraic integer $`t`$ of degree $`n`$. Set $`I=[\mathcal O_F:\mathbb Z[t]]`$ and
```math
                       E(n,d)=\sum_{a=0}^{n-1}\lfloor a/d\rfloor .
```
Let $`Q_d`$ be the least positive integer clearing all power-basis coefficients of $`\mathcal O_F\cap V_d`$. Then $`Q_d^{E(n,d)}\mid I`$. The same clearing integer applies to the monic Chebyshev basis by its unitriangular change of basis.

To see the divisibility, take a coefficient denominator of maximal depth $`p^h`$ at a prime in this intersection. Localize at $`p`$ and clear the coefficients by $`p^h`$. This gives a polynomial $`f`$ of degree at most $`d`$ with $`f(t)\in p^h\mathcal O_{F,(p)}`$ and at least one coefficient a unit at $`p`$. Its reduction has degree $`1\le e\le d`$, since a nonzero constant modulo $`p`$ cannot evaluate to zero. Modulo $`p^h`$ one can factor $`f=UW`$, where $`W`$ is monic of degree $`e`$ and $`U`$ reduces to a nonzero constant modulo $`p`$. Start modulo $`p`$ by pulling out the leading coefficient. To lift a factorization from $`p^l`$ to $`p^{l+1}`$, divide the reduced error $`(f-UW)/p^l`$ by the monic reduction of $`W`$. Add $`p^l`$ times its quotient to $`U`$ and $`p^l`$ times its remainder divided by the constant reduction of $`U`$ to $`W`$. Since $`U(t)`$ is a unit modulo $`p^h`$, this gives $`W(t)\in p^h\mathcal O_{F,(p)}`$.

For $`0\le a\lt n`$, the expressions $`t^{a\bmod e}W(t)^{\lfloor a/e\rfloor}`$ are monic of successive degrees $`a`$, so are a localized basis of the power order. The $`a`$th vector belongs to $`p^{h\lfloor a/e\rfloor}\mathcal O_{F,(p)}`$. Taking determinants in a basis of the maximal order proves $`p^{hE(n,d)}\mid I`$. Repeating for every denominator prime proves the claim.

In fact $`Q_0=1,Q_1,\ldots,Q_d`$ are the Smith factors of the power span inside $`\mathcal O_F\cap V_d`$. For each degree $`j`$ set $`h_j=v_p(Q_j)`$. The construction above gives a monic polynomial of degree at most $`j`$ with value divisible by $`p^{h_j}`$. Multiplying by the requisite power of $`X`$ gives such a monic polynomial $`W_j`$ of degree exactly $`j`$. For $`h_j=0`$ take $`X^j`$. The values $`W_j(t)`$ form a basis of the localized power span. The values $`W_j(t)/p^{h_j}`$ form a basis of its saturation. To see this, cancel the leading coefficient of an integral polynomial value using the last of these vectors and descend in degree. Since the $`h_j`$ are nondecreasing, this is the asserted local Smith form at every prime. In particular $`I=\prod_{j=0}^{n-1}Q_j`$. Multiplying two monic witnesses also gives $`Q_iQ_j\mid Q_{i+j}`$ for $`i+j\lt n`$, since the leading coefficient of the resulting integral polynomial value has denominator of exactly the summed local depth. [Poteaux and Weimann on triangular integral bases](https://weimann.users.lmno.cnrs.fr/integral_bases.pdf#page=1).

For a reciprocal trace put $`\Delta_F=|\mathrm{disc}(F)|`$. The trace Vandermonde determinant in the monic Chebyshev basis gives
```math
 Q_d^{2E(n,d)}\Delta_F\le I^2\Delta_F
   =|\mathrm{disc}(t)|\le (4n)^n\exp(2(n-1)H).
```
Indeed the row at inverse pair $`i`$ has norm at most $`2\sqrt n\exp((n-1)u_i)`$, where $`u_i`$ is its absolute log radius and $`\sum_i u_i=H`$. Thus an actual denominator already gives an explicit lower bound on $`H`$ in terms of its degree of first appearance. For example, $`2E(n,d)\ge n(n-1)/d-2n`$. For $`d\le cn/\log n`$ and $`c\lt\log2`$, a denominator of two or more forces $`H\ge ((\log2)/c-1)(\log n)/2-O_c(1)`$. This proves the first assertion.

The index exponent can be attained at prime-power depth. For $`W=X^2-X-1`$ and $`t`$ a root of $`W^3-128`$, the index is $`4096=4^{E(6,2)}`$. The five consecutive clearing denominators for $`d=1,\ldots,5`$ are $`1,4,4,16,16`$. In particular $`W(t)/4`$ and $`W(t)^2/16`$ are integers. A further sextic, $`(X^2-2X-4)^3-8192`$, attains $`Q_3=Q_1Q_2=32`$ with $`Q_1=2`$ and $`Q_2=16`$. [Exact Smith computations in the native maximal orders](verify_mixed_conjugate_power_lattices.gp).

## The native quadratic form on low powers

Write $`t_i`$ for the conjugates of $`t`$ and $`\theta_i`$ for the argument of one member of inverse pair $`i`$. The symmetric measure on the angles $`\pm\theta_i`$ has interval discrepancy $`\Delta\ll_B\log(3n)/\sqrt n`$ at any fixed ceiling $`M(\alpha)\le B`$. This uses the distinct roots at power one. It follows from the reflected-root energy bound and the Erdős–Turán inequality with cutoff $`\lfloor\sqrt n\rfloor`$. [Proof of the angular discrepancy estimate](the-first-trace-hull-of-a-primitive-reciprocal-unit-in-every-signature.md#torsion-traces-in-every-signature).

Write $`P(t)=a_0+\sum_{j=1}^d a_j C_j(t)`$ with real coefficients, and $`A=a_0^2+2\sum_{j=1}^d a_j^2`$. On the circle $`R(\theta)=P(2\cos\theta)`$ has mean square $`A`$. By Cauchy–Schwarz and Parseval, its square has total variation at most $`4\pi d A`$, and $`\sup |R|^2\le(2d+1)A`$. Integration by parts against the empirical distribution therefore gives angular mean square $`A+O(d\Delta A)`$.

Drop the sites where $`u_i>1/d`$. There are at most $`dH`$, so they account for at most $`(2d+1)dHA/n`$ in the angular mean. At each retained site $`|C_j(t_i)-2\cos(j\theta_i)|\le 2\mathrm e j u_i`$. Summing in $`j`$ by Cauchy–Schwarz and using $`\sum_{\mathrm{retained}}u_i^2\le H/d`$, the root mean square error in the polynomial values on these rows, with denominator $`n`$, is $`O(d\sqrt{H/n})\sqrt A`$. The triangle inequality on the retained rows now gives
```math
            \frac1n\sum_i |P(t_i)|^2\ge (1-o(1))A
            \qquad (d=o(\sqrt n/\log n)).
```
At a fixed measure ceiling the error is uniform in the coefficients. For an integer in $`V_d`$ the denominator theorem makes those coefficients integers. Hence the energy cutoff forces $`A\le2`$ for large $`n`$, giving precisely the candidate list.

In the Salem case this argument also determines the spectrum of the native Gram matrix. Use the real basis $`1,C_1/\sqrt2,\ldots,C_d/\sqrt2`$ and normalize the sum over embeddings by $`n`$. Removing the single expanding site from the angular mean costs $`O(d/n)A`$. All remaining rows coincide with their angular values. Restoring the actual expanding row $`v=(1,\sqrt2\cosh H,\ldots,\sqrt2\cosh(dH))^{\mathsf T}`$ therefore gives
```math
              G=I+\frac{vv^{\mathsf T}}n+R,\qquad
              \|R\|_{\mathrm{op}}\ll d\Delta+d/n .
```
In particular all but one eigenvalue lie within $`O(d\Delta+d/n)`$ of one, and the largest lies within the same error of $`1+\|v\|^2/n`$. This concerns the Gram matrix of polynomial evaluation in the native field.

For $`j\ge1`$ the exact energy of an individual candidate is
```math
  \frac1n\sum_i |C_j(t_i)|^2
      = 2+\frac2n\sum_i\cos(2j\theta_i)
                    +\frac4n\sum_i\sinh^2(ju_i).
```
The oscillating term is $`O(j\Delta)=o(1)`$ uniformly in this range. For a Salem number the radial sum reduces to $`\sinh^2(jH)`$. Consequently for the cutoff $`5/2`$ there is an absolute constant $`K`$ such that all $`j\le d`$ with $`2jH\le\log n-K`$ qualify and all with $`2jH\ge\log n+K`$ fail, uniformly for large degree at $`\alpha\le2`$. Distinct signed powers in this list give distinct field elements by the power basis. If $`H`$ is bounded below this gives $`O(\log n)`$ candidates. Conversely on any sequence with $`H\to0`$, the number of qualifying powers divided by $`\log n`$ tends to infinity when $`d=\lfloor(\log n)^2\rfloor`$. Such a sequence must have unbounded degree by finiteness of monic polynomials of bounded degree and measure. This proves the stated equivalence.

The cyclotomic case shows how much the compact spectrum alone permits. For $`t=\zeta_p+\zeta_p^{-1}`$ at an odd prime $`p`$, write $`n=(p-1)/2`$. Every $`C_j(t)`$ for $`1\le j\lt n`$ has mean square exactly $`2-1/n`$, since the sum of a nontrivial additive character over the nonzero residues is minus one. For $`d=\lfloor(\log n)^2\rfloor`$ and large $`n`$, the classification therefore gives exactly $`2d+3`$ native integers at the same cutoff. This exhibits the need for an upper-bound argument that uses the expanding place of a Salem unit.

## Counting sums of several conjugate hulls

Now take the normal closure $`L`$ of $`F`$ and its lattice $`\mathcal O_L`$. Suppose the Galois action on the $`t_i`$ admits $`r`$ blocks of size $`s`$, with independent $`A_s`$ on each block for $`s\ge6`$, or independent $`S_s`$ for $`s\ge2`$. Write $`\mathcal D`$ for the product of the within-block discriminants of the base trace, and take $`d\lt s`$. For each $`j\le d`$ let $`P_j`$ be the convex hull of the actual elements $`C_j(t_i)`$ in $`L\otimes\mathbb R`$, and let $`B_j`$ be the hull of their block averages. Suppose no prime satisfies $`p^{2rE(s,d)}\mid\mathcal D`$. For arbitrary nonnegative integer dilations $`m_j`$, every point in the native lattice of the Minkowski sum $`\sum_j m_jP_j`$ has a unique description by the following data.

* For every layer and block choose nonnegative integer offsets $`v_{ji}`$ with minimum zero on that block. Put $`l_j=m_j-\sum_i v_{ji}\ge0`$.
* Choose an integer $`w\in\sum_j l_j B_j`$ in the normal closure of the block field. The required point is $`w+\sum_{ji}v_{ji}C_j(t_i)`$.

Indeed rational coefficients $`u_{ji}`$ suffice for any integral point. For fixed labels $`i,i'`$ in one block the [group-ring isolation of differences](ehrhart-counts-of-reciprocal-trace-conjugates-in-the-normal-closure.md#isolation-of-a-coefficient-difference) shows that for $`f=\sum_j(u_{ji}-u_{ji'})C_j`$ one has $`f(t_a)-f(t_b)\in\mathcal O_L`$ on **every** within-block pair, by conjugating the isolated expression. If the coefficient vector has $`p`$-denominator $`p^h`$, clear it locally by $`p^h`$. Its reduction is nonconstant by monicity of the positive-degree basis. On each block subtract its value at a reference root. Apply the monic factor lifting above over $`\mathcal O_{L,(p)}`$; the reduced leading coefficient is still a rational unit. This yields on that block a monic $`W`$ of degree at most $`d`$ taking values divisible by $`p^h`$. The columns indexed by $`X^{a\bmod e}W(X)^{\lfloor a/e\rfloor}`$ in the block Vandermonde matrix therefore charge the rational discriminant product a factor $`p^{2hrE(s,d)}`$. This proves coefficient-difference integrality under the criterion. Without the criterion, the same argument bounds the common denominator of all such differences at all layers by a single $`Q`$ satisfying $`Q^{2rE(s,d)}\mid\mathcal D`$.

A rational relation among the layers makes the isolated polynomial constant on all $`s`$ distinct base roots of a block. Since $`d\lt s`$, each of its positive-degree coefficients vanishes. This gives uniqueness of the offsets after subtracting the layerwise block minima. The remainder and the converse follow by evenly distributing barycentric coefficients of the residual block hulls. For a relative-interior count, require $`l_j>0`$ for each positive layer and $`w`$ in the relative interior of the residual sum. This follows by projecting the product of the layer simplices. A relative-interior point of that image has a preimage in their relative interior, for example by mixing in a sufficiently small positive weight on the image of the product barycenter. Zero dilations are omitted here.

Thus the mixed counting series is the product of $`\prod_{j=1}^d ((1-z_j^s)/(1-z_j)^s)^r`$ and the mixed counting series of the block hulls. When $`r=1`$ the entire residual count is the one congruence
```math
                           n\mid\sum_{j=1}^d l_j\,\mathrm{Tr}_F(C_j(t)).
```
At bounded measure $`|\mathcal D|\le(4s)^n\exp(2(s-1)H)`$ by the same Chebyshev determinant row bound applied separately on the blocks. Thus the criterion holds for all $`d\le cs/\log s`$ with any fixed $`c\lt\log2`$ as $`s\to\infty`$. In particular the initial powers can be counted together through a growing range of degrees.

The [exact maximal-order computation](verify_mixed_conjugate_power_lattices.gp) checks both closed and relative-interior counts for two cubic trace polynomials of discriminant $`-23`$ in their common splitting field, using the layers $`t`$ and $`C_2(t)`$. With one copy of each layer the counts are twelve and ten, respectively. A reduced reciprocal sextic with trace polynomial $`X^3-X^2-2X-8`$ shows why the simultaneous arithmetic condition matters. Each individual layer has saturated edge lattice, but their sum contains sixteen points where the congruence alone predicts ten. In this example $`(C_2(t_i)-t_i)/2`$ is integral for every conjugate.
