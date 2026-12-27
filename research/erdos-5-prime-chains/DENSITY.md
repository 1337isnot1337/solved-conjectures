# Where a limiting distribution of prime gaps has positive density

OpenAI Codex and Cinna Davis, 26 December 2026

A bounded density can vanish on a set of positive measure even when every interval has positive mass. We show that each weak limit of the normalized prime-gap distributions has a density positive almost everywhere on some interval starting at zero. The interval may depend on the limit.

We use the notation and results of *A positive proportion of chains of large prime gaps* and give the stronger constants that follow from *Four prescribed locations for normalized prime gaps*.

## Statements

Fix an integer $`m\ge1`$. On the primes $`X\lt p_n\le 2X`$ with equal mass, take the distribution $`\nu_X`$ of the vector

```math
 y_n=\left(\frac{p_{n+j}-p_n}{\log X}\right)_{1\le j\le m}.
```

These are cumulative spans. Subtraction of successive entries, starting at zero, gives consecutive gaps by a linear transformation of determinant 1. The measures are tight by telescoping the last entry's numerator over all $`n`$ in the block, since the sum is $`O_m(X)`$ by the prime number theorem. Replacing $`\log X`$ by $`\log p_n`$ or $`\log n`$ leaves the weak limits unchanged by uniform convergence of the ratios to 1 and tightness.

Let $`\nu`$ be any subsequential weak limit as $`X\to\infty`$.

**1. Absolute continuity.** The measure $`\nu`$ has a bounded Lebesgue density $`f`$ on $`\mathbb R^m`$. Let $`E`$ be the set of Lebesgue density-one points of $`\{y:f(y)=0\}`$ and put $`S=\mathbb R^m\setminus E`$. Thus $`S`$ agrees almost everywhere with $`\{f>0\}`$.

**2. Prescribed locations.** Every $`N`$ distinct real numbers $`\beta_1\lt \cdots\lt \beta_N`$ have indices $`i_0\lt \cdots\lt i_m`$ with

```math
 (\beta_{i_j}-\beta_{i_0})_{1\le j\le m}\in S .
```

Here $`N=8m^2+1`$ suffices, or $`N=5`$ when $`m=1`$. With the additional linear sieve estimate of the four-location proof one can use $`N=8m^2`$, or $`N=4`$ when $`m=1`$.

**3. Positive density near zero.** For $`m=1`$ there exists $`c_\nu>0`$ such that $`\nu`$ and Lebesgue measure are mutually absolutely continuous on $`(0,c_\nu)`$. In particular $`f>0`$ almost everywhere there. No common value of $`c_\nu`$ for different limits is asserted.

## An upper bound on small rectangles

Put $`L=\log X`$. Choose $`s_m\in(0,1/(4m))`$ and a real smooth detector $`G`$ as there, with $`G(0)=1`$, vanishing for arguments at least $`s_m`$. Put $`c_G=\int_0^\infty |G'|^2`$. Take the profile budgets so small that

```math
 2\sum_R\rho_R + 2m s_m\lt 1/2 .
```

When using the four-location extension, also meet its smaller budget requirement. Here $`A=1+T`$ denotes the deletion operator from the chain argument. All powers $`A^r`$, $`0\le r\le m+1`$, can be tuned at the same time. In the proof of the tuning lemma, let the number of integrated variables range up to $`m+1`$, replace twice the support endpoint in the cutoff margin by $`(m+1)`$ times that endpoint, and omit at most $`2(m+1)`$ boundary levels. For fixed $`m`$ all estimates are unchanged.

For bounded nonnegative offsets in units of $`L`$, consider the weighted expected counting measure on ordered tuples of $`m+1`$ distinct integer shifts $`v_0,\ldots,v_m`$, all belonging to the same region $`R`$, at which every $`u+v_i`$ is prime. The measure puts mass at $`(v_0/L,\ldots,v_m/L)`$ and expectation is under $`W/EW`$. On any fixed bounded box, every weak limit of this measure is bounded above by

```math
 c_G^m \frac{\|A^{m+1} f_R\|_{\lambda_R}^2}{w_R}
 \quad\text{times Lebesgue measure}. \tag{1}
```

Fix every family before taking $`X`$ to infinity.

Indeed delete all $`m+1`$ selected positions by the exact identity on the prime event. Majorize the event times $`Z^2`$ by the square of the deleted product times

```math
 \frac{\vartheta(u+v_0)}{L}\prod_{j=1}^m D_G(u;\{v_j\})^2 .
```

These pointwise majorants define measures whose integrals over rectangles converge to the coefficient in (1) times rectangle volume restricted to the limiting region in each coordinate. To see this, apply Proposition 5.1, equations (13) and (14), of <https://raw.githubusercontent.com/openai/math/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf> exactly as in the factorial-moment calculation. The $`m`$ extra paired fibers give $`c_G^m`$. The mark and these fibers supply $`L^{-(m+1)}`$ after normalization, balanced by the ordered shift count. All other subsets must match within each region.

The singular-series average in Lemma 5.4 works equally for intervals of lengths $`b_i L+O(1)`$ with any fixed $`b_i>0`$ inside an interval of diameter $`O(L)`$. Its proof uses the minimum of those lengths in the primorial truncation and bounds total variation in each interval by the modulus divided by its length. One can split at cell endpoints and ignore intervals of bounded length by the uniform $`(\log L)^{O(1)}`$ singular-series bound (28) and the loss of one factor $`L`$. Thus arbitrary fixed subrectangles are allowed. Convergence on rectangles gives the claimed domination for continuous nonnegative tests by upper and lower step approximations. This also proves the analogous unweighted bound with coefficient $`c_G^m`$ by taking the constant family.

To transfer the unweighted bound to $`\nu`$, let $`\psi`$ be a continuous nonnegative function supported in $`[-M,M]^m`$. For each $`p_n\in(X+\lceil L\rceil,2X]`$ with $`\psi(y_n)>0`$, there are $`\lfloor L\rfloor`$ translates for which $`v_0=p_n-u`$ is in $`(0,L]`$ and all other $`v_j=p_{n+j}-u`$ lie in $`[0,(M+1)L]`$. The lost primes contribute $`o(1)`$ to the empirical average. Count such tuples using the unweighted majorants on the box with first coordinate in $`[0,1]`$ and all others in $`[0,M+1]`$, tested against $`\psi(t_1-t_0,\ldots,t_m-t_0)`$. Since $`\lfloor L\rfloor\,\#\{n:X\lt p_n\le2X\}/X\to1`$ and the change from the last $`m`$ coordinates to their differences from the first has Jacobian 1,

```math
 \int \psi\,d\nu\le c_G^m\int_{\mathbb R^m}\psi(y)\,dy .
```

This proves assertion 1. The weighted estimate will also control how much mass can accumulate as the cells shrink.

## Conditioning and taking the limit

Fix the $`\beta_i`$ and take the equal windows $`H_i`$ of normalized width $`b`$ from the main proof, for arbitrarily small fixed $`b`$. The region $`R`$ comprises their union. Suppress its complement between the extreme windows. Use the parameters of Theorem 1 or Theorem 2 there, with $`\mu>0`$ and the margin $`\xi`$ chosen independently of $`b`$. For each fixed $`b`$ tune the families with $`a_R^2=\mu/b`$. Include the extra requirement

```math
 \frac{\|A^{m+1} f_R\|_{\lambda_R}^2}{w_R}\le 2(\mu/b)^{m+1}.
```

This is possible by the simultaneous tuning above. The counting proof supplies an event of weighted probability at least $`\eta>0`$, with $`\eta`$ independent of $`b`$, on which there are $`m+1`$ consecutive primes in strictly increasing cells. Require all primes to lie in $`(X,2X]`$. The deletion of $`O_b(L)`$ translates costs $`o(1)`$ in weighted probability by Cauchy–Schwarz since the family is fixed for this $`b`$. Reduce $`\eta`$ by a factor of two if necessary. No bound independent of $`b`$ is needed for $`EW^2`$.

Select one witnessing chain per such translate, for example the first. Let $`\lambda_{b,X}`$ be the subprobability measure on its span vector, under the weighted measure and restricted to these successes. Along the sequence giving $`\nu`$, extract a further weak limit $`\lambda_b`$ using the bounded span. It has total mass at least $`\eta`$. We use two bounds on this measure.

First, $`\lambda_b`$ is absolutely continuous with respect to $`\nu`$. For every continuous bounded $`\psi`$, Cauchy–Schwarz and the ordinary count of at most $`N\lfloor bL\rfloor`$ translates per first prime give

```math
 \left|\int\psi\,d\lambda_{b,X}\right|^2
 \le \frac{EW^2}{(EW)^2}
 \frac{N\lfloor bL\rfloor}{X}\,\#\{n:X\lt p_n\le2X\}
 \int|\psi|^2\,d\nu_X .
```

The prefactor is bounded for fixed $`b`$. Pass to the limit, then approximate compact null sets by continuous cutoffs, using regularity.

Second, for each choice $`I=(i_0,\ldots,i_m)`$ of increasing cells write $`y_I=(\beta_{i_j}-\beta_{i_0})_{1\le j\le m}`$. Then

```math
 d\lambda_b(y)\ \le
 2c_G^m\mu^{m+1} b^{-m}
 \sum_I 1_{\{\|y-y_I\|_\infty\le 2b\}}\,dy. \tag{2}
```

For a continuous nonnegative test, discard the selection rule and bound by all prime tuples in the chosen cells using (1). Passing to span coordinates integrates the first coordinate over an interval of length at most $`b`$. Each limiting cell is within $`b`$ of its target, so all resulting differences are within $`2b`$ of the required differences. Summing over $`I`$ proves (2).

If every $`y_I`$ were in $`E`$, each cube in (2) would have volume $`o(b^m)`$ outside $`E`$ as $`b\downarrow0`$. The set $`E`$ is $`\nu`$-null by assertion 1 and the Lebesgue density theorem. Hence $`\lambda_b(E)=0`$ by the first bound, while the second would give $`\lambda_b(\mathbb R^m)=o(1)`$. This contradicts the fixed $`\eta`$. The auxiliary subsequence defining $`\lambda_b`$ may depend on $`b`$, since both bounds refer to the same original limit $`\nu`$. This proves assertion 2.

## Positive density almost everywhere near zero

Assume $`m=1`$ and that $`E`$ has positive measure in every $`(0,t)`$. Then there exist arbitrarily long lists of points whose positive differences all belong to $`E`$. Here is a measure argument that avoids any openness assumption. For $`k\ge1`$ put

```math
 I_k=\int_{0\lt x_1\lt \cdots\lt x_k\lt 1}
         \prod_{i\lt j}1_E(x_j-x_i)\,dx_1\cdots dx_k.
```

We have $`I_1=1`$. To add a point at $`x_1+t`$ immediately after $`x_1`$, keep the original integrand and multiply by

```math
 1_{\{x_1+t\lt 1\}}\prod_{j=2}^k 1_{\{x_1+t\lt x_j\}}1_E(x_j-x_1-t).
```

The integral of this product with the original integrand tends to $`I_k`$ as $`t\downarrow0`$, by translation continuity in $`L^1`$ of $`1_{E\cap[-1,1]}`$ and the fact that the lost boundary regions have volume tending to zero. For the translation bound one can integrate first over $`x_j`$ with $`x_1`$ fixed, bounding all other factors by 1, and telescope the product. Thus if $`I_k>0`$, integrating the new expression against $`1_E(t)\,dt`$ for small positive $`t`$ proves $`I_{k+1}>0`$. Taking $`k=N`$ contradicts assertion 2. Consequently $`E`$ is null on some initial interval, proving assertion 3.

One additional quantitative consequence needs no regularity of $`f`$. In the simplex $`0\lt y_1\lt \cdots\lt y_m\lt T`$, the set where $`f>0`$ has volume at least

```math
 \frac{T^m}{(m+1)!\binom N{m+1}} .
```

Indeed choose $`N`$ independent uniform points of $`[0,T]`$. Each subset of $`m+1`$ labeled points, sorted and based at its minimum, has density $`(m+1)!(T-y_m)/T^{m+1}`$ on the simplex. Assertion 2 and a union bound give the claim. In dimension one the strengthened four-point conclusion permits a sharper measure bound. The argument in *A uniform difference-set bound and its application to prime clusters* gives lower Banach density at least $`1/2`$ for $`S\cap[0,\infty)`$ and therefore also for $`\{y\ge0:f(y)>0\}`$.

The argument leaves open convergence of the empirical laws and the full set of prescribed limits in Erdős problem 5 at <https://www.erdosproblems.com/5>.
