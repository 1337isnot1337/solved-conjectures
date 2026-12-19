# A sharp testing threshold for a signed relaxation of Erdős 864

**Partial result, 12 December 2026.** The [Erdős–Freud question](https://www.erdosproblems.com/864) asks about *sets*. Here real signed weights attain the larger constant $`\sqrt2`$ while passing simultaneously any prescribed $`\exp(o(\sqrt n))`$ bounded tests of the quartet identities below. For every fixed $`c>0`$, some $`\exp(c\sqrt n)`$ tests detect a positive discrepancy for every extremizer of this relaxation. This identifies a limitation of weighted fourth-order tests. The signs matter and the argument gives no integer counterexample.

## What is tested

Let $`n`$ tend to infinity through odd integers, put $`G=\mathbb Z/n\mathbb Z`$, and represent its elements in the centered interval of length $`n`$. Write $`H`$ for the ordered quadruples in $`G^4`$ of sum zero. Convolutions use counting measure. Consider even real functions $`f`$ with
```math
 |f|\le1,\qquad \sum f=\sum f^2=k>0,\qquad
 0\le (f*f)(t)\le2\quad(t\ne0).
 \tag{1}
```
The last condition is modular. Dropping integrality and imposing a modular condition are separate changes to the interval problem. Summing gives
```math
 k^2-k\le2(n-1),\qquad k\le K=\frac{1+\sqrt{8n-7}}2.
```

For a deterministic real test $`|W|\le1`$ on $`H`$, define
```math
 T_f(W)=\frac1{k^2}\sum_{x\in H}W(x)\prod_{i=1}^4 f(x_i),
 \qquad
 P(W)=\frac1{n^2}\sum_{a,b\in G}
 \big(W(a,-a,b,-b)+W(a,b,-a,-b)+W(a,b,-b,-a)\big).
```
These are the actual quartet sum and the uniform pairing prediction. A symmetric set whose only repeated sum is zero has only paired zero-sum quadruples. For ordinary integer sums this assertion uses just the zero-carry slice of $`H`$. Indeed, comparing the unordered pairs $`(x_1,x_2)`$ and $`(-x_3,-x_4)`$ gives either equality of the pairs or two zero sums. Counting all three pairings over the set overcounts by only $`O(k)`$ ordered quadruples. For equidistributed sets and continuous macroscopic weights the pairing prediction therefore follows, with the test restricted to zero carry. The result below permits arbitrary bounded tests fixed in advance, including restriction to any carry. It imposes no smoothness.

**Theorem.** For any families $`\mathcal W_n`$ with $`\log(2+|\mathcal W_n|)=o(\sqrt n)`$ there exist functions satisfying (1) with $`k=K`$ and
```math
 \max_x|f(x)|=O(n^{-1/4}\sqrt{\log n}),\qquad
 \sup_{W\in\mathcal W_n}|T_f(W)-P(W)|=o(1).
 \tag{2}
```
Conversely, for each $`c>0`$ there are families of at most $`\exp(c\sqrt n)`$ tests and a constant $`\eta(c)>0`$ for which the supremum is at least $`\eta(c)`$ for every function in (1) with $`k=K`$, for all sufficiently large $`n`$.

The first assertion also gives uniform first and second weighted moments on any prescribed families of the same size. Include $`W(x)=g(x_1)`$ and $`W(x)=g(x_1)\mathbf1_{x_2=-x_1}`$ for each $`|g|\le1`$. At equality in (1),
```math
 f*f=(K-2)\mathbf1_{\{0\}}+2,\qquad f*f*f=(K-2)f+2K.
 \tag{3}
```
The second test gives $`K^{-1}\sum g f^2=n^{-1}\sum g+o(1)`$. By (3) the first then gives $`K^{-1}\sum g f=n^{-1}\sum g+o(1)`$. Taking real and imaginary parts permits complex weights. For example one may include all interval and residue-class restrictions, in addition to all polynomially many sampled Fourier phases.

## 1. The random construction

Write $`e(t)=\exp(2\pi it/n)`$, $`\lambda=K-2`$, $`\mu=K/n`$. For independent fair signs $`\epsilon_j`$ put
```math
 f(x)=\mu+Z(x),\qquad
 Z(x)=\frac{\sqrt\lambda}{n}\sum_{j=1}^{(n-1)/2}
              \epsilon_j\big(e(jx)+e(-jx)\big).
```
The Fourier coefficients off zero are $`\pm\sqrt\lambda`$ with identical signs on opposite frequencies. Squaring the coefficients gives exactly (3), since $`K^2=\lambda+2n`$. Thus all of (1) except the pointwise bound holds deterministically. For fixed $`x`$ the sum of squares of the sign coefficients is at most $`2\lambda/n`$. The bound $`\cosh u\le\exp(u^2/2)`$ and a union bound give the first bound of (2) with probability tending to one.

We will prove the following estimates uniformly in the test. For every even integer $`p\ge2`$, norms refer to the random signs.
```math
 \left|\mathbb E T_f(W)-P(W)\right|\ll n^{-1/2},
 \qquad
 \left\|T_f(W)-\mathbb E T_f(W)\right\|_p
 \ll \sum_{j=1}^3(\sqrt p\,n^{-1/4})^j+
      \frac p{\sqrt n}+\sqrt{\frac pn}+\frac{p^2}n .
 \tag{4}
```
Choose even $`p=o(\sqrt n)`$ tending to infinity with $`p\ge2\log(2+|\mathcal W_n|)`$. Markov's inequality at $`e`$ times the norm bound, with $`e`$ here Euler's number, gives failure probability at most $`\exp(-p)`$ per test. This proves simultaneous existence once (4) is established.

## 2. The expectation and the cancellation

The covariance is
```math
 C(x,y)=\frac{\lambda}{n}
 \left(\mathbf1_{x=y}+\mathbf1_{x=-y}-\frac2n\right).
```
The expectation of four centered variables is the sum of three covariance products plus the fourth joint cumulant. A fair sign has fourth cumulant $`1-3=-2`$. Independence and character orthogonality give the cumulant exactly as
```math
 -\frac{\lambda^2}{n^4}\sum_{\sigma\in\{-1,1\}^4}
 \left(n\mathbf1_{\sum_i\sigma_i x_i=0}-1\right).
 \tag{5}
```
On $`H`$ the two constant sign patterns contribute $`-2\lambda^2/n^3`$ apart from $`O(n^{-3})`$. This cancels the deterministic product to leading order, since
```math
 \mu^4-2\lambda^2/n^3=O(n^{-5/2}).
```
Each other sign pattern selects only $`O(n^2)`$ tuples, because two opposite signs give an invertible determinant of absolute value two after adjoining the equation for $`H`$. Thus the total error so far, divided by $`K^2`$, is $`O(n^{-1/2})`$.

The six terms $`\mu^2 C(x_i,x_j)`$ contribute $`O(n^{-1/2})`$ in normalized absolute sum, using $`\sum_{x,y}|C(x,y)|=O(\sqrt n)`$ and $`n`$ choices for the remaining pair. Odd centered moments vanish. In a product of two covariances the two opposite-pair indicators give one of the three pairing sums, with relative factor $`\lambda^2/K^2=1+O(n^{-1/2})`$. Any choice using a same-sign equality and a second equality leaves only $`O(n)`$ tuples in $`H`$. With just one equality there are at most $`n^2`$ choices, and with none there are $`n^3`$. Each missing equality carries a factor $`2/n`$. This proves the expectation bound.

## 3. Controlling fluctuations in mean square

Expand the four factors into $`\mu`$ and $`Z`$. Denote by $`U_J`$ the normalized weighted sum using $`Z`$ exactly at the positions in a nonempty subset $`J`$, and put $`j=|J|`$. We claim
```math
 \mathop{\mathrm{Var}} U_J\ll
 \begin{cases}
 n^{-j/2}&j=1,2,3,
 \\ n^{-1}&j=4.
 \end{cases}
 \tag{6}
```

In the covariance of two copies, expand the joint moments of the $`2j`$ centered variables into partitions with even blocks. Only partitions with a block meeting both copies survive subtraction of the product of expectations. To see this directly, use the logarithm of the joint moment generating function. It is a sum over independent signs of $`\log\cosh`$ of a linear form. Its derivative on a block of size $`r`$ is zero for odd $`r`$ and otherwise a constant depending only on $`r`$ times the sum over frequencies of the product of the $`r`$ sign coefficients. Differentiating its exponential gives the partition expansion, including each partition once.

For even $`r`$ the same orthogonality as in (5) bounds the block contribution by
```math
 O\left(n^{-3r/4}\left(1+n\sum_{\sigma\in\{-1,1\}^r}
 \mathbf1_{\sum_i \sigma_i x_i=0}\right)\right).
```
Here $`i`$ runs over that block in the two copies. Select the indicated constraint in $`b`$ blocks and the constant term in the others. The constraints have disjoint supports. Including the two quartet equations leaves at most $`n^{6-b}`$ choices if $`j\lt4`$ and $`n^{7-b}`$ if $`j=4`$. Indeed, take one pivot variable per selected block. For $`j\lt4`$ each copy has an unused variable for its own quartet equation. For $`j=4`$ at least one additional variable is forced. If some variable is uncovered, use its quartet equation. Otherwise a selected block meets both copies. Pick its pivot in the first copy, so one variable in the second remains free with coefficient $`\pm1`$ in the second quartet equation after the block eliminations.

The two normalizations and the constant factors contribute $`O(n^{-2}n^{-(8-2j)/2})`$. The blocks contribute $`O(n^{-3j/2+b})`$ per allowed tuple. Multiplication proves (6).

## 4. Higher moments and the fourth-degree term

For a homogeneous multilinear polynomial of degree $`d`$ in fair signs, its $`L^p`$ norm is at most $`C_d p^{d/2}`$ times its $`L^2`$ norm. Here is a short proof for fixed $`d`$. Randomly color the sign indices with $`d`$ colors and keep only monomials of distinct colors. Averaging recovers a fraction $`d!/d^d`$ of the polynomial. For a fixed coloring apply the linear sign moment bound $`\|\sum a_i\epsilon_i\|_p\ll\sqrt p\,(\sum a_i^2)^{1/2}`$ successively in the independent color classes, using the triangle inequality in $`L^{p/2}`$ for sums of squares. The linear bound follows by integrating the Gaussian tail from Section 1. The final coefficient norm is bounded by the original $`L^2`$ norm by orthogonality.

After reducing squares of signs to one, the different multilinear degrees are orthogonal. This proves all the terms of the norm bound in (4) for $`j\lt4`$ by (6). For $`j=4`$ the centered polynomial has degrees two and four. Degree two costs $`O(p/\sqrt n)`$. Applying the generic inequality in degree four would lose too much. We use the quartet equation.

Color the indices with four colors and require that the frequency used at position $`i`$ have color $`i`$. The degree-four part is $`4^4`$ times the average of these restricted polynomials, since repeated indices cannot pass. For each coloring the four sign vectors are now independent. We can bound the norm by a constant times the norm with independent standard real Gaussians replacing the signs. Indeed multiply the signs by independent absolute Gaussians and use conditional Jensen, losing just the fourth power of the inverse mean absolute Gaussian.

For each position the matrix from its Gaussian vector to $`Z(x)`$ has operator norm at most $`\sqrt{2\lambda/n}`$ by orthogonality of the cosine columns. Add independent centered Gaussian noise in each position to make the covariance $`(2\lambda/n)I`$, using the positive semidefinite difference. By multilinearity and conditional Jensen this can only increase the norm. The new coordinates are independent. Since $`K^{-2}(2\lambda/n)^2=O(n^{-2})`$, it remains to bound the norm of
```math
 n^{-2}\sum_{x\in H} W(x) G_1(x_1)G_2(x_2)G_3(x_3)G_4(x_4)
```
for four independent vectors of independent standard real Gaussians. In its even moment expansion every Gaussian monomial has nonnegative expectation. Replacing $`W`$ by one can therefore only increase the bound.

Let $`\widehat G_i`$ be the unitary discrete Fourier transform. The last expression with unit weights is
```math
 \frac1n\sum_{t\in G}
 \widehat G_1(t)\widehat G_2(t)\widehat G_3(t)\widehat G_4(t).
```
Group opposite frequencies together. These real summands before division by $`n`$ are independent and centered by orthogonality of the real Fourier basis and independence of the four vectors. Each has $`L^r`$ norm at most $`Cr^2`$ for integers $`r\ge2`$, by the Gaussian moment bound.

For clarity, if $`X_i`$ are at most $`n`$ such independent variables, the multinomial expansion of the even moment gives
```math
 \mathbb E\left|\sum X_i\right|^p
 \le p! C^p \sum_{m=1}^{p/2}
 \frac{n^m}{m!}
 \sum_{\substack{r_1+\cdots+r_m=p\\r_i\ge2}}
 \prod_{i=1}^m \frac{r_i^{2r_i}}{r_i!}.
```
Use $`r!\ge(r/e)^r`$ and $`r^r\le 4^r p^{r-2}`$ for $`2\le r\le p`$. There are at most $`2^p`$ compositions. Since $`p^m/m!\le e^p`$, the right side is at most
```math
 (C' p^2)^p\sum_{m=1}^{p/2}(n/p^3)^m.
```
Taking roots and dividing by $`n`$ gives $`O(\sqrt{p/n}+p^2/n)`$. This finishes (4).

## 5. The matching test-family size

It suffices to use $`W(x)=g(x_1)`$ for sign vectors $`g`$. By (3)
```math
 T_f(W)-P(W)=K^{-1}\sum_x g(x)h(x),
 \qquad h=(1-2/K)f^2+2f-3K/n.
```
For all sufficiently large $`n`$, $`\|h\|_\infty\le4`$ and $`K/2\le\sum h^2\le9K`$. Indeed the uncentered expression has mean $`3K/n`$ and absolute value between $`|f|`$ and $`3|f|`$. Subtracting its mean reduces the squared norm by $`9K^2/n=O(1)`$.

Fix a sufficiently small constant $`0<\delta<1/8`$. Under independent signs biased to mean $`\delta h(x)`$, the variable $`\sum g h`$ has mean at least $`\delta K/2`$ and variance at most $`9K`$. Thus for large $`n`$ it exceeds $`\delta K/4`$ with probability at least one half. The density of this biased law relative to fair signs is $`\prod_x(1+\delta h(x)g(x))`$. Its second moment under fair signs is at most $`\exp(9\delta^2 K)`$. Cauchy–Schwarz gives fair probability at least $`\tfrac14\exp(-9\delta^2 K)`$ for the same event.

Choose $`\delta`$ so that $`9\delta^2 K\le c\sqrt n/2`$. Take $`\lfloor\exp(c\sqrt n)\rfloor`$ independent tests. For a fixed $`h`$ their failure probability is at most $`\exp(-\exp(c\sqrt n/3))`$ for large $`n`$. Partition $`[-4,4]^n`$ into boxes of side at most $`\delta K/(8n)`$ and take one feasible $`h`$ per occupied box. There are at most $`\exp(O_\delta(n\log n))`$ representatives. A union bound allows simultaneous success. The change of the linear form within a box is at most $`\delta K/8`$. This gives the second assertion with $`\eta=\delta/8`$.

## Scope and sources

The [short-difference argument](short-differences.md) supplies the $`\sqrt2`$ interval upper constant. [Erdős, pp. 39–40](https://hrj.episciences.org/125/pdf) asks for $`2/\sqrt3`$, which would require a strict improvement. [Kawane](https://doi.org/10.5281/zenodo.25070126) studies asymmetric bounds and low-degree relaxations. The earlier [fourth-order endpoint analysis](https://github.com/AlecKriebel/Math/blob/8e05472e846a8381aed8ac3f4dd1f086b84c875d/unsolved_math_prioritization/attempts/2350_fourier_endpoint/FOURIER_ENDPOINT_PROOF.md) gives scalar signed countermodels. Here the signed model has exact mass, square mass and modular autocorrelation, and handles arbitrary prescribed bounded quartet tests with a sharp growth threshold for their number. A [finite check](check-signed-tests.py) enumerates small sign laws and checks the pairing, covariance and fourth-cumulant identities.

This obstruction leaves open methods using nonnegativity, exact occupancy, adaptive tests, smaller error scales or higher correlations. In particular (2) cannot describe nonnegative functions with equal positive mass and square mass, since their maximum would be at least one. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1120) records the bounded prior-work search. Mathematical self-check only, with no independent review or Lean verification.
