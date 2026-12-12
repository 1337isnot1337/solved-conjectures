# One signed collision failing at every lift

Let $`p`$ be prime, $`x\in\mathbb F_p^\times`$, $`a`$ an integer representative of $`x`$, and $`Q=\ln p`$. Two ordinary binary words give a signed difference $`W(T)=\sum_{i<N}(B_i-B_i')T^i`$. **Lehmer's conjecture is equivalent to a single-return test at precision two.** There is an absolute $`A`$ such that, at every sufficiently large prime and every $`x`$ of order greater than $`\sqrt p`$, some $`W`$ of width $`N\le A Q`$ satisfies
```math
 W(x)=0\pmod p,\qquad
 W(y)\ne0\pmod {p^2}\quad\text{at every }y\equiv x\pmod p.            \tag{1}
```
The equivalence also holds if the upper bound is required only on one set of primes of relative density one. Unconditionally, (1) holds at every such multiplier at width $`O(QF(Q)\ln(2+F(Q)))`$, where $`F(v)=(\ln(3+v)/\ln\ln(5+v))^3`$. The two binary words agree even in their first derivative modulo $`p`$, and $`W(y)/p\bmod p`$ is a fixed nonzero residue on the whole class.

## Prescribing the leading difference on a residue class

Fix $`r\ge2`$, take $`p>r`$, and retain the stated order condition. For **every** nonzero $`G\in\mathbb F_p[Z]`$ of degree below $`r`$, there are two ordinary binary words whose difference satisfies
```math
 W(a+pz)\equiv u p^{r-1}G(z)\pmod {p^r}
 \quad(z\in\mathbb Z),\qquad u\in\mathbb F_p^\times.                  \tag{2}
```
The width is $`O_r(Q)`$ under Lehmer and $`O_r(QF(Q)\ln(2+F(Q)))`$ unconditionally. All lifts agree through precision $`r-1`$. At precision $`r`$ the surviving second digits can be any prescribed set of at most $`r-1`$ residues by taking $`G`$ to be the product of the corresponding linear factors, with the empty product equal to one. The width bound holds simultaneously for all choices of representative and polynomial, with the words allowed to depend on both.

Use the finite local ring
```math
 \mathcal{B}_r=\mathbb Z[\epsilon]/(p,\epsilon)^r,\qquad
 s=r(r+1)/2,\qquad \beta=a+\epsilon .                                  \tag{3}
```
The coefficient of $`\epsilon^i`$ is taken modulo $`p^{r-i}`$ for $`0\le i<r`$, so the ring has $`p^s`$ elements. Its residue field is $`\mathbb F_p`$, the element $`\beta`$ is a unit of residue $`x`$, and $`1,\beta,\ldots,\beta^{r-1}`$ generate its additive group by the triangular binomial expansion. For each fixed $`0<\eta<1/2`$, the largest atom $`\rho`$ of $`\sum_{i<N}B_i\beta^i`$ satisfies
```math
 \rho\le p^{-s+\eta}
 \quad\text{at }N\ll_{r,\eta}Q\text{ under Lehmer},\qquad
 N\ll_{r,\eta}QF(Q)\ln(2+F(Q))\text{ unconditionally}.                \tag{4}
```
Indeed the local-ring estimate for consecutive binary powers applies with evaluation-lattice index $`p^s`$. A polynomial $`D`$ with $`D(x)\ne0`$ evaluates to a unit, so the first $`r`$ multiples of $`D(\beta)`$ by powers of $`\beta`$ generate all $`p^s`$ outputs. This verifies the marking step in the ring (3). The resulting dual lattice estimate bounds $`p^s\rho`$ after $`2j`$ blocks of width $`t`$ by $`(1-e^{-cj})^{-t}`$, where $`t\ll_r Q`$ under Lehmer and $`t\ll_r QF(Q)`$ unconditionally. Taking $`j\gg\ln(2+t/(\eta Q))`$ gives (4). [Local-ring estimate and its lattice proof](precision-two-at-every-high-order-multiplier.md#the-two-alternatives-for-the-evaluation-lattice)

Write $`G=\sum_{i<r}g_iZ^i`$ and put $`v_G=\sum_{i<r}g_i p^{r-1-i}\epsilon^i`$ in (3). Both $`p`$ and $`\epsilon`$ annihilate the nonzero element $`v_G`$. Thus $`J_G=\mathbb F_pv_G`$ is an ideal of order $`p`$ and $`|\mathcal{B}_r/J_G|=p^{s-1}`$. By (4) the binary support has at least $`p^{s-\eta}>p^{s-1}`$ elements. Two distinct outputs therefore lie in the same coset of $`J_G`$, giving $`W(\beta)=u v_G`$ for some $`u\ne0`$. Evaluation at $`\epsilon=pz\bmod p^r`$ proves (2). Equivalently, the Hasse derivatives satisfy
```math
 W^{[i]}(a)\equiv u g_i p^{r-1-i}\pmod {p^{r-i}}
 \qquad(0\le i\lt r).                                                    \tag{5}
```
For $`r=2`$ and $`G=1`$, this gives (1).

There are many choices for the scalar $`u`$. If two independent fair words agree in $`\mathcal{B}_r/J_G`$, the conditional probability of a nonzero difference in $`J_G`$ is at least $`1-p^{-1+\eta}`$. Indeed the full collision probability is at most $`\rho`$ and the quotient collision probability is at least $`p^{1-s}`$. More precisely, quotient fibers of ordinary mass at least $`p^{-(s-1)-\eta}`$ have total mass at least $`1-p^{-\eta}`$. In each such fiber, for **every** fixed reference word, independent uniform sampling within the fiber gives each specified difference multiplier probability at most $`p^{-1+2\eta}`$. Thus at least $`p^{1-2\eta}-1`$ distinct nonzero scalars are attainable from that reference.

There is a uniform version when $`r`$ grows. Assume $`2\le r<p`$ and $`\varphi(\mathop{\mathrm{ord}}_p(x))>sQ`$, and fix $`0<\eta<1/2`$. With $`L=sQ`$, take
```math
 \begin{aligned}
 N &\ll L\ln(2+s/\eta) &&\text{under Lehmer},
 \\ N &\ll L F(L)\ln(2+sF(L)/\eta) &&\text{unconditionally}.
 \end{aligned}                                                           \tag{6}
```
These widths suffice for (2), (4)'s atom estimate and (5). In the finite local-ring estimate use slope one and degree cap $`\lfloor L\rfloor`$. The order condition rules out cyclotomic factors through this degree. The lower bound on the native Shannon rate is absolute under Lehmer and $`\gg1/F(L)`$ by Dobrowolski otherwise. Thus the starting width can be taken to be $`C L`$ or $`C L F(L)`$, respectively, exceeding $`\lfloor L\rfloor+s`$ for large $`p`$. The lattice estimate then gives the same orders for $`t`$ with absolute constants in the unconditional case. The block choice in (4) yields (6). [Degree-uniform lower bound for the Mahler measure](https://doi.org/10.4064/aa-34-4-391-401)

## Why a uniform width implies the Mahler gap

If Lehmer's conjecture fails, choose a fixed nontorsion algebraic unit $`\alpha`$ of log measure $`0<H<1/A`$ with monic minimal polynomial $`P`$ of degree $`d`$. At every sufficiently large reducing prime, any signed difference of width $`N\le A\ln p`$ vanishing at a reduction $`x`$ must vanish at $`\alpha`$. Otherwise its nonzero integral norm, divisible by $`p`$, has absolute value at most $`N^d e^{(N-1)H}<p`$. After excluding finitely many discriminant primes the marked root is simple, so all such differences vanish at its common Hensel lift at every precision. Each fixed nontorsion unit admits a reduction of order greater than $`\sqrt p`$ at a positive proportion of primes on every sufficiently large dyad. This contradicts (1) even on a density-one set, proving the converse. [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks) · [The corresponding three-subset criterion](three-subsets-with-one-prime-sum-and-no-common-prime-power-lift.md)
