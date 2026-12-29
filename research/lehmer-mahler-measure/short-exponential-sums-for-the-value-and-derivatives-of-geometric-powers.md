# Short exponential sums for the value and derivatives of geometric powers

Fix $`r\ge1`$ and $`0<\eta,\gamma<1`$. At an odd prime $`p`$ let $`x\in\mathbb F_p^\times`$ have order at least $`p^\gamma`$. In $`R=\mathbb F_p[\varepsilon]/(\varepsilon^r)`$ put $`y=x+\varepsilon`$. For some $`c=c(r,\eta,\gamma)>0`$, every nontrivial additive character $`\chi`$ of $`R`$ and every interval $`I`$ of consecutive integers of length at least $`p^\eta`$ satisfy
```math
             \left|\frac1{|I|}\sum_{i\in I}\chi(y^i)\right|\ll_{r,\eta,\gamma}p^{-c}.       \tag{1}
```
This includes phases $`e_p(f(i)x^i)`$ for every nonzero polynomial $`f\in\mathbb F_p[T]`$ of degree less than $`r`$, with $`e_p(a)=\exp(2\pi i a/p)`$ and $`p>r`$. The powers of the ring generator have coordinates $`\binom ij x^{i-j}`$. The power saving in (1) holds even when both the multiplier and all the coefficients vary. The argument below also treats several distinct bases with high-order ratios.

For the difference of two independent fair binary words propagated on $`R`$, delete the physical origin from the transition matrix $`D`$ to obtain $`K`$. At any prescribed $`B>0`$, all but $`p^{o(1)}`$ eigenvalues of $`K`$ lie in
```math
                   |\ln(4|\lambda|)|\le (\ln p)^{-B}.                   \tag{2}
```
The count includes algebraic multiplicities. At the original width $`n=\lceil\log_2 p\rceil`$ put $`E=-\ln D^n(0,0)`$. Along every sequence with $`E=o(n)`$, there is a radius $`\delta=o(1)`$ for which the disk $`|1-\lambda|<\delta`$ contains at least
```math
               \left\lfloor\frac{r\ln p-4\ln(2n)}{E}\right\rfloor        \tag{3}
```
nonreal eigenvalues. Both statements hold at each eligible multiplier with no prime exceptions. The cancellation of the bulk trace in the proof of (3) removes the ambient factor $`p^r`$ at the binary word length.

## Additive flattening in the truncated polynomial ring

It suffices to prove (1) for lengths $`T\in[\lceil p^\eta\rceil,2\lceil p^\eta\rceil]`$ and start zero. A change of start composes the character with multiplication by a unit, and longer intervals partition into such pieces. Write $`\mu`$ for the uniform law of $`y^i`$ for $`0\le i<T`$, counted with repetitions. For a probability law $`\nu`$ use the counting-measure norm $`\|\nu\|_2^2=\sum_a\nu(a)^2`$. Let $`\pi:R\to\mathbb F_p`$ be the constant coefficient and $`\check\mu`$ the additive reflection. We show that for every fixed $`\xi>0`$ there is a bounded $`k=k(r,\eta,\gamma,\xi)`$ such that
```math
              \nu_k=(\mu*\check\mu)^{*k},\qquad
              \|\nu_k\|_2^2\le p^{-r+\xi}.                               \tag{4}
```
All convolutions here are additive. Start with a fixed $`k_0`$ such that the scalar marginal of $`\nu_{k_0}`$ has point masses at most $`2/p`$. Bourgain's short scalar power estimate bounds every nontrivial Fourier coefficient of $`\pi_*\mu`$ by $`O(p^{-c_0})`$. If $`T`$ exceeds the multiplicative order, subdivide into intervals of lengths between $`p^a`$ and $`2p^a`$ first, for $`a<\min(\eta,\gamma)/2`$. Fourier inversion after taking the $`2k_0`$th power gives the stated marginal for all larger $`k`$. [Bourgain, Theorem 3.2](https://www.numdam.org/item/10.1016/j.crma.2004.06.013.pdf#page=5)

Put $`a=\min(\eta,\gamma)/4`$ and $`L=\lfloor p^a\rfloor`$. Fix a small $`\kappa>0`$, to be chosen below. Suppose at some bounded $`k\ge k_0`$ the norm satisfies $`\|\nu_k*\nu_k\|_2\ge p^{-\kappa}\|\nu_k\|_2`$. The weighted Balog–Szemerédi–Gowers lemma provides a symmetric additive approximate group $`H`$ and a translate $`g+H`$ with
```math
  |H|\le p^{O(\kappa)}\|\nu_k\|_2^{-2},\qquad \nu_k(g+H)\ge p^{-O(\kappa)} .
```
Here $`H+H`$ is covered by $`p^{O(\kappa)}`$ translates of $`H`$, and the absolute implied constants may be enlarged for large primes. [Weighted flattening lemma, Lemma 1](https://terrytao.wordpress.com/2012/01/13/254b-notes-4-the-bourgain-gamburd-expansion-machine/)

For $`0\le i<L`$, multiplication by $`y^i`$ changes $`\mu`$ in total variation by at most $`i/T`$, and changes $`\nu_k`$ by at most $`2ki/T`$. With $`\kappa`$ sufficiently small, each $`C_i=y^i(g+H)`$ has $`\nu_k`$-mass at least $`p^{-O(\kappa)}`$. The mean intersection mass over independent uniform $`i,j`$ equals the integral of the squared mean indicator. Cauchy–Schwarz makes it at least $`p^{-O(\kappa)}`$. Thus at least a $`p^{-O(\kappa)}`$ fraction of the pairs have intersection mass at least $`p^{-O(\kappa)}`$. Each such intersection has cardinality at least $`p^{-O(\kappa)}\|\nu_k\|_2^{-2}\ge p^{-O(\kappa)}|H|`$. There are at most $`L`$ pairs per difference, giving a set $`S`$ of differences $`h=j-i`$ with at least $`p^{a/2}`$ distinct scalar values $`x^h`$. Indeed $`2L<\mathop{\mathrm{ord}}_p x`$ eventually.

For each $`h\in S`$, some translate of $`y^hH`$ meets $`H`$ in a set $`C`$ of size at least $`p^{-O(\kappa)}|H|`$. The Ruzsa triangle inequality bounds $`|H+y^hH|\le |H-C||C+y^hH|/|C|\le p^{O(\kappa)}|H|`$. The covering lemma then covers $`y^hH`$ by $`p^{O(\kappa)}`$ translates of $`H-H`$, hence of $`H`$ with a larger exponent. If two operators obey this covering property, so do their sum, difference and product. For a sum use $`(u+v)H\subset uH+vH`$ and the covering of $`H+H`$. For a product apply $`u`$ to a cover of $`vH`$ before covering $`uH`$. A bounded expression in $`1,y^h`$ therefore has covering exponent $`C\kappa`$, with $`C`$ depending only on its expression size.

By the Glibichuk–Konyagin additive basis theorem, every element $`b\in\mathbb F_p`$ is a bounded sum of products of bounded length from $`\{x^h:h\in S\}`$, with bounds depending only on $`a`$. Choose a lift $`R_b`$ using the same expression in $`y^h`$. For $`r\ge2`$ choose any nonzero $`h\in S`$. Among
```math
                  R_b+R_d-R_{b+d},\qquad R_1-1,\qquad R_{x^h}-y^h
```
there is an element $`A`$ with zero constant coefficient and nonzero linear coefficient. Otherwise the linear coefficients of $`R_b`$ give an additive map on the prime field which vanishes at one, yet takes the nonzero value $`h x^{h-1}`$ at $`x^h`$. [Glibichuk and Konyagin, Theorem 1.2](https://arxiv.org/pdf/math/0702729#page=2)

The scalar marginal bound gives $`|\pi H|\ge p^{1-O(\kappa)}`$. Choose one representative in $`H`$ of each value in $`\pi H`$. Sums of representatives with consecutive weights $`1,A,\ldots,A^{r-1}`$ are distinct, by the first coefficient where two choices differ. The covering property therefore gives
```math
        p^{r-O_r(\kappa)}\le |\pi H|^r
            \le |H+AH+\cdots+A^{r-1}H|\le p^{O_{a,r}(\kappa)}|H|.
```
For $`r=1`$ use the scalar projection bound directly. Choose $`\kappa`$ after the expression size and $`\xi`$, sufficiently small to force $`\|\nu_k\|_2^2\le p^{-r+\xi}`$ whenever doubling fails to flatten. In the other case doubling $`k`$ decreases the norm by a factor $`p^{-\kappa}`$. Since it is always at least $`p^{-r/2}`$, a bounded number of doublings proves (4). Taking the largest such $`k`$ works uniformly by monotonicity. Its size is independent of $`p`$, as required in the total variation estimate.

Take $`\xi=a/4`$. Parseval gives $`\sum_\chi |\widehat\mu(\chi)|^{4k}\le p^\xi`$. For any nonzero $`\chi`$, its first $`L`$ shifts by $`y^i`$ are distinct since $`y^i-y^j`$ is a unit for distinct indices in this range. The Fourier coefficients at those shifts differ from the initial coefficient by at most $`2L/T`$. Consequently $`|\widehat\mu(\chi)|\le 2L/T+(p^\xi/L)^{1/(4k)}`$, proving (1).

## Several distinct bases in the same sum

For fixed multiplicities $`r_i`$, (1) also holds for phases $`e_p(\sum_i f_i(j)x_i^j)`$ with $`\deg f_i<r_i`$, at least one nonzero polynomial, if the orders of all $`x_i`$ and all ratios $`x_i/x_l`$ for $`i\ne l`$ are at least $`p^\gamma`$. Work in the product of the truncated rings with generator $`y=(x_i+\varepsilon_i)_i`$. Each scalar marginal is flat after the same bounded initial convolution. The intersection argument gives a shared set $`S`$ which projects to at least $`p^{a/2}`$ distinct powers in each scalar coordinate.

For each pair $`i\ne l`$, choose the bounded expressions $`R_b`$ using coordinate $`i`$. At least one of the three displayed expressions in the single-ring proof vanishes in scalar coordinate $`i`$ and is nonzero in scalar coordinate $`l`$, using $`R_{x_i^h}-y^h`$ for a nonzero $`h\in S`$. Otherwise $`b\mapsto \pi_l R_b`$ would be additive, equal to one at one, and take $`x_l^h\ne x_i^h`$ at $`x_i^h`$. Call the separating operator $`C_{il}`$. Then $`U_i=\prod_{l\ne i} C_{li}^{r_l}`$ vanishes in every factor except $`i`$ and is a unit there. As above one has an operator $`A_i`$ of valuation one in coordinate $`i`$ when $`r_i\ge2`$. Sum the sets $`U_i A_i^j H`$ over $`0\le j<r_i`$ and all $`i`$, interpreting the zeroth power as one. This sum contains at least $`\prod_i|\pi_i H|^{r_i}`$ distinct elements by successive coefficients. All operators have bounded covers, so the same proof gives (4) with $`r=\sum_i r_i`$ and proves the asserted cancellation.

## The bulk and its signed trace

The nonconstant Fourier restriction $`D_\perp`$ of the closed transition is a weighted permutation with weights $`w(t)=\cos^2(\pi t)`$ along the phases $`\chi(y^i)=e^{2\pi i t_i}`$. For any arbitrarily small fixed $`\eta>0`$ take $`T=\lceil p^\eta\rceil`$. Estimate (1) applies to all nonzero harmonics modulo $`p`$ of the phase of any nonprincipal character. Erdős–Turán and the bounded-variation inequality applied to $`\max(\ln w,-3\ln p)`$ give
```math
         T^{-1}\sum_{i\lt T}\ln w(t_i)=-\ln4+O(p^{-c'})
```
for some $`c'>0`$ depending on the fixed parameters. The clipped function agrees on the odd prime grid, has variation $`O(\ln p)`$ and integral $`-\ln4+O(p^{-3/2}\ln p)`$. Thus both $`D_\perp^{T}`$ and its inverse have norm within the respective upper bounds $`\exp[T(\mp\ln4+O(p^{-c'}))]`$. All full nonconstant eigenvalues have log radius $`-\ln4+O(p^{-c'})`$. [Clipped logarithm and cofactor estimates for a weighted cycle](the-angular-resonance-count-for-a-single-deleted-affine-state.md#fourier-cycles-and-both-sides-of-the-annulus)

Put $`\sigma=(\ln p)^{-B}`$. In $`|z|\le4e^{-\sigma/2}`$ the analytic cofactor $`J(z)=\det(I-zK)/\det(I-zD_\perp)`$ has $`J(0)=1`$ and $`\ln\max|J|=O(T)`$. Indeed $`J=p^{-r}+(1-z)V(z)`$, where $`V(z)=\sum_{j\ge0}(D^j(0,0)-p^{-r})z^j`$. The first block of the centered resolvent has norm $`\exp(O(T))`$, and successive blocks have ratio at most $`e^{-T\sigma/4}`$. For the lower side use $`G(\lambda)=\langle e_0,(\lambda I-D)^{-1}e_0\rangle=\det(\lambda I-K)/\det(\lambda I-D)`$ on $`|\lambda|\le e^{-\sigma/2}/4`$. Every inverse weight is at least one, so a shorter inverse product costs at most the full $`T`$-step maximum. Splitting the inverse series into blocks again gives $`\ln\max|G|=O(T)`$. At zero, $`|G(0)|`$ is the average inverse weight over all Fourier characters and is at least one. Jensen's formula bounds either exceptional count by $`O(T/\sigma)`$. Allowing arbitrarily small fixed $`\eta`$ proves (2). [Physical cofactor on the jet](how-many-jet-resonances-can-approach-the-unit-circle.md#counting-the-outer-eigenvalues)

Fix $`s=1/2`$ and let $`q=\mathop{\mathrm{ord}}_p x`$. There is a uniform $`M=p^{o(1)}\ge2`$ bounding the count of eigenvalues of $`K`$ outside radius $`s`$ and the mean of $`|\ln|J||`$ on radius $`1/s`$. For the latter use $`J(0)=1`$, Jensen and the preceding upper bound for $`\ln\max|J|`$. For $`1\le t<q`$, every closed nonconstant Fourier cycle has length at least $`q`$, so $`\mathrm{Tr}(D_\perp^t)=0`$. Taking the $`t`$th Fourier coefficient of $`\ln|J|`$ on this circle gives
```math
             \left|\sum_{|\lambda|\le s}\lambda^t\right|
                         \le (2t+1) M s^t .                              \tag{5}
```
In fact a factor with $`|\lambda|\le s`$ contributes $`(\lambda/s)^t`$ after multiplying the log coefficient by $`-2t`$. Each outer factor contributes $`(s/\bar\lambda)^t`$, of modulus at most one. The closed denominator contributes zero because its roots are all below $`s`$ and its trace vanishes. Boundary logarithms are integrable even at equality. Estimate (5) uses the signed bulk trace before taking an absolute value.

## Nonreal resonances at the original binary width

The hard hole has a real Perron eigenvalue $`\rho\ge1-O(p^{-r})`$. In the compression of the digit convolution add $`1/4`$ to each holding probability at $`\pm1`$. After the permutation by $`y`$ this gives a doubly stochastic repair on $`p^r-1`$ sites. Under its uniform stationary law, each step has mean log original-to-repaired path likelihood $`-3\ln(3/2)/(2(p^r-1))`$. Jensen applied to surviving path weights and the spectral radius formula give the claim. For $`1\le t<q`$, each word has exactly one closed start since $`y^t-1`$ is a unit. Thus $`1-\mathrm{Tr}(K^t)\ge u_t=D^t(0,0)`$. These probabilities decrease with $`t`$ by their nonnegative Fourier products, and $`u_{kn}\ge u_n^k`$ by independent subsequent blocks. [Path comparison and trace defects](how-many-jet-resonances-can-approach-the-unit-circle.md#why-slow-collisions-require-many-nonreal-resonances)

Put $`A=E+\ln(2+M)`$, $`\delta=200A/n`$, $`L=\lceil4/\delta\rceil`$, $`b=\lceil10A\rceil`$ and $`m=n-b(L-1)`$. Along a slow sequence $`\delta\to0`$ and $`m\ge3n/4`$ eventually. Use the probability polynomial $`z^m\Phi(z)^b`$ with $`\Phi(z)=L^{-1}\sum_{i<L}z^i`$. Its $`k`$th power averages traces at times $`km\le t\le kn`$. Off $`|1-z|<\delta`$ in the unit disk, $`|\Phi(z)|\le1/2`$. Up to the cutoff in (3), $`kn=O_r(n^2)<q`$ because $`E\ge\ln2`$. The averaged trace defect is at least $`e^{-kE}\ge(2n)^4 p^{-r}`$. Removing one Perron root costs at most $`O(kn p^{-r})`$ in the stationary-minus-Perron difference. By (5) the averaged bulk costs at most $`(2kn+1)M s^{km}=o(e^{-kE})`$, uniformly over this range. The other eigenvalues outside the disk cost at most $`M2^{-kb}<e^{-kE}/4`$. Hence the power sums of $`\lambda^m\Phi(\lambda)^b`$ over the remaining disk modes are negative through the cutoff. Each real disk mode contributes nonnegatively. For the remaining nonreal multiset $`v_i`$, the formal identity
```math
            \prod_i(1-v_i z)=\exp\left(-\sum_{k\ge1}\frac{z^k}{k}\sum_i v_i^k\right)
```
makes every coefficient through the cutoff positive. The degree proves (3). There is still room between this growing lower count and the subpower upper bound in (2). The short-power estimate (1) is proved at polynomial lengths in $`p`$ and its exponent depends on the length exponent. A uniform exponential rate for the original scalar binary words at logarithmic length remains open.
