# How long exact even and odd splitting survives squaring

At an odd prime $`p`$ put $`n=\lceil\log_2p\rceil`$. Write $`Y_m(x)`$ for the number of subset sums of $`1,x,\ldots,x^{m-1}`$ in $`\mathbb F_p`$, with $`Y_0=1`$ and $`x\ne0`$. Put $`a=\lceil n/2\rceil`$ and $`b=\lfloor n/2\rfloor`$. Call the split **exact** at $`x`$ if the total determines both its even and odd contributions, equivalently $`Y_n(x)=Y_a(x^2)Y_b(x^2)`$. All splits below are tested at the **same original width** $`n`$. [Original even and odd support test](when-the-even-and-odd-powers-give-a-unique-binary-sum-at-one-support-size.md)

At every exact split, squaring strictly decreases the support:
```math
       Y_n(x^2)\le Y_n(x)-\tfrac12 Y_b(x^2)
                    \le Y_n(x)-\sqrt{Y_n(x)/8}.                           \tag{1}
```
If the first $`r`$ points $`x,x^2,\ldots,x^{2^{r-1}}`$ all split exactly, then for $`k=2^r`$ and $`\rho=(\ln Y_n(x))/n`$,
```math
 k\lt n,\qquad Y_n(x)\ge(1+\lfloor n/k\rfloor)^k,\qquad
 k\le\frac{n\rho}{\ln(1+(\ln2)/(2\rho))}.                               \tag{2}
```
Thus one of the first $`\lceil\log_2n\rceil`$ marks splits strictly. On density-one primes every multiplier minimizing $`Y_n`$ among marks of order above $`\sqrt p`$ already splits strictly.

The logarithmic length in (2) is attained up to a bounded additive term. For a fixed nontorsion algebraic unit $`\alpha`$, let $`\sigma,\tau_{\pm}`$ be the limiting base-two log support per site of its binary and signed words, respectively. Both limits exist by subadditivity. If $`\sigma<\gamma<1`$ and $`\tau_{\pm}<1`$, a fixed positive proportion of the primes in **every** sufficiently large dyad have an $`x`$ with
```math
 \begin{split}
 &r\ge\log_2 n-O_{\alpha,\gamma}(1),\qquad
                  Y_n(x^{2^j})\lt p^\gamma\quad(0\le j\le r),
 \\ &x,x^2,\ldots,x^{2^{r-1}}\ \text{all split exactly},\qquad
 \mathop{\mathrm{ord}}_p(x^{2^j})=\mathop{\mathrm{ord}}_p(x)>\sqrt p
                    \quad(0\le j\le r).
 \end{split}                                                             \tag{3}
```
The common order is odd. The signed hypothesis holds if $`\sigma<\log_3 2`$ or if $`M(\alpha)<2`$. Thus (3) applies to every fixed unit with $`\sigma<\gamma\le\log_3 2`$. Lehmer's known Salem unit gives (3) unconditionally for every $`\log_2 M(\alpha)<\gamma<1`$ at that unit. This construction keeps the endpoint of the run eligible too.

## A collision across two consecutive blocks

Set $`y=x^2`$ and take the shortest length $`g`$ of a nonzero signed word returning to zero at $`y`$. At an exact split $`Y_a(y)Y_b(y)=Y_n(x)\le p<2^n`$, so one of the lanes has a collision and $`2\le g\le a\le b+1`$. Both end coefficients of the chosen word are nonzero, and $`Y_{g-1}(y)=2^{g-1}`$.

Now read words at $`y`$ in **consecutive** blocks of lengths $`a,b`$. Place the signed word with its first coefficient at site $`a-1`$. It is the difference of two binary words differing only within those $`g`$ sites. Equal, arbitrary choices on the first $`a-1`$ and last $`b-g+1`$ sites translate the two block sums. In the product of the two block supports (including $`y^a`$ in the second) this gives at least $`Y_{a-1}(y)Y_{b-g+1}(y)`$ distinct directed edges, each of one fixed displacement $`(s,-s)`$ with $`s=\pm y^{a-1}\ne0`$. Its endpoints give the same total at $`y`$. The edges form disjoint paths: a cycle would project onto all $`p`$ first coordinates, whereas $`Y_a(y)\le2^a<p`$. Thus the number of edges bounds below the deficit between the product size and the size of its sum image. Each extra bit increases support by a factor at most two, so this deficit is at least $`Y_a(y)Y_b(y)/2^g\ge Y_b(y)/2`$. As $`Y_a(y)\le2Y_b(y)`$, (1) follows.

Exact splitting persists at every shorter width by zero padding. Iterating it shows that an original total determines all the contributions from positions modulo $`k`$. For $`k\ge n`$ this determines all the bits, contradicting $`2^n>p`$. Otherwise each class has at least $`\lfloor n/k\rfloor`$ sites. A new nonzero coefficient increases a proper subset-sum support by at least one, since a nonzero additive translation cannot preserve a nonempty proper subset of $`\mathbb F_p`$. Each class of length $`l<p`$ therefore contributes at least $`l+1`$ choices, independently. This proves the product bound in (2). With $`t=n/k`$ we have $`t\rho\ge\ln(1+\lfloor t\rfloor)\ge\ln2`$. Substituting $`\lfloor t\rfloor\ge t/2\ge(\ln2)/(2\rho)`$ proves the last inequality.

On all but a relative density-zero set of primes $`p\in(X,2X]`$, the power of two dividing $`p-1`$ is at most $`(\ln X)^2`$, by counting one residue class modulo the first larger power of two. Ford's shifted-prime divisor estimate also excludes, at relative density zero, a divisor of $`p-1`$ in $`[\sqrt X/(\ln X)^2,\sqrt{2X}]`$. Hence the odd part of every order above $`\sqrt p`$ is still above $`\sqrt p`$. Squaring preserves eligibility on these primes, so (1) excludes exact splitting at every minimum-support eligible mark. This minimum test by itself supplies no lower bound on the attained support. [Ford's estimate in this range](when-the-even-and-odd-powers-give-a-unique-binary-sum-at-one-support-size.md#many-identical-partitions-within-a-shrinking-window)

## An odd-order orbit at the original prime

Choose compatible $`2^i`$-th roots $`\alpha_i`$ of $`\alpha=\alpha_0`$. From some fixed $`i_0`$ onward each square extension has degree two. Indeed a homomorphism of the unit group of $`K=\mathbb Q(\alpha)`$ to $`\mathbb Z`$ takes $`\alpha`$ to a nonzero integer $`c`$. Applying it to the relative norm of $`\alpha_i^{2^i}=\alpha`$ gives $`2^i\mid c[\mathbb Q(\alpha_i):K]`$. The degree doubles or stays unchanged at each step, so only finitely many steps fail to double. Put $`\beta=\alpha_{i_0}`$. At every selected $`h`$-th root of $`\beta`$ for $`h`$ a power of two, its first $`h`$ powers are a basis over $`\mathbb Q(\beta)`$. The binary and signed rates at $`\beta`$ are no greater than those at $`\alpha`$, by splitting positions modulo $`2^{i_0}`$ and bounding support by the product over classes.

There is a fixed positive-density family of primes where $`\beta`$ has a reduction $`y`$ of **odd** order. To see this, let $`F_s=\mathbb Q(\beta,\mu_{2^s},\beta^{1/2^s})`$, with compatible roots. The rank-one Kummer degree bound gives $`[F_s:\mathbb Q]\gg_\beta4^s`$. Each step has degree at most four. If $`\mu_{2^{s+1}}\subset F_s`$, that step has degree at most two. Only finitely many steps can do this by the lower bound. Fix $`s\ge1`$ with $`\mu_{2^{s+1}}\not\subset F_s`$. In the normal closure of $`F_s(\mu_{2^{s+1}})`$ choose an automorphism fixing $`F_s`$ but acting nontrivially on $`\mu_{2^{s+1}}`$. Chebotarev gives a fixed positive dyadic proportion of primes with this Frobenius conjugacy class. A prime ideal giving the chosen representative restricts to a degree-one prime of $`F_s`$, and $`v_2(p-1)=s`$. The reduction $`y`$ of $`\beta`$ is a $`2^s`$-th power, hence has odd order. The fixed-unit order estimate removes $`o(X/\ln X)`$ primes per dyad to ensure $`\mathop{\mathrm{ord}}_p(y)>\sqrt p`$. [Rank-one Kummer degrees](the-density-tail-of-multipliers-coming-from-one-algebraic-unit.md#small-divisors-of-the-residual-index) · [Order of a fixed reduction](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

Choose $`\sigma<\gamma'<\gamma`$ and $`\tau_{\pm}<\lambda<1`$. For all lengths $`l\ge L`$ with fixed $`L\ge2`$, the binary and signed native supports at $`\beta`$ have sizes at most $`2^{\gamma' l}`$ and $`2^{\lambda l}`$ respectively. Set $`r=\lfloor\log_2(n/L)\rfloor`$. For each $`h=2^j`$ with $`0\le j\le r`$, the native binary and signed supports at $`\beta^{1/h}`$ in width $`n`$ are products over $`h`$ lanes of lengths at least $`L`$, by the power basis. They are bounded by $`2^{\gamma'n}`$ and $`2^{\lambda n}`$.

The complete binary partitions transfer simultaneously at all these strides. For each distinct nonzero signed native value choose one signed representative $`W`$ of width $`n`$. The logarithm of its nonzero absolute norm is at most $`h[\mathbb Q(\beta):\mathbb Q]\ln n+(n-1)\ln M(\beta)`$, by bounding each conjugate and using the minimal polynomial $`P_\beta(T^h)`$, whose measure is $`M(\beta)`$. Any prime where the value vanishes divides its norm. The number of excluded primes in a dyad $`(X,2X]`$ is therefore at most $`X^{\lambda+o(1)}`$, after summing over the $`O(\ln n)`$ strides and the at most two widths on the dyad. At every remaining prime the partition transfers at every $`h`$-th root of $`y`$.

Squaring is bijective on the odd-order subgroup. Take its unique solution $`x^{2^r}=y`$. At $`x^{2^j}`$ the native partition for $`h=2^{r-j}`$ is realized exactly, so the split is exact for $`j<r`$ by independence of the $`h`$ lane directions. Its size, including at $`j=r`$, is at most $`2^{\gamma'n}<p^\gamma`$ for large $`p`$. Every point has the same order as $`y`$, as does $`y^{2^{i_0}}`$, a reduction of the original $`\alpha`$. All $`r+1`$ orbit points are distinct: a repetition would require that odd order to divide $`2^v-1`$ for some $`1\le v\le r`$, whereas $`2^r\le n<\sqrt p`$ for large $`p`$. This proves (3).

Finally the binary cube face bound gives $`\tau_{\pm}\le(\log_2 3)\sigma`$. Alternatively the conjugate-lattice count bounds the signed support of a fixed unit by $`O_\alpha((1+l)^d M(\alpha)^l)`$, where $`d=[\mathbb Q(\alpha):\mathbb Q]`$. These give both stated sufficient conditions. [Binary cube face bound](how-many-multipliers-can-have-binary-support-below-the-lehmer-number-threshold.md#how-many-signed-differences-a-binary-support-can-have) · [Native conjugate-lattice count](the-total-width-of-signed-tests-covering-many-slow-power-preimages.md)
