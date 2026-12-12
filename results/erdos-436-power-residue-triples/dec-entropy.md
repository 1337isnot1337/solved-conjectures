# A finite-distance criterion for logarithmic correlations

This argument supplies the cancellation step in the [density bound](dec-density.md). It works for moving inputs, including a mixture of multiplicative functions and indicators stable under dilation. Only a pointwise limit on the primes is required of the multiplicative inputs.

We use Tao and Teräväinen, [*The structure of logarithmically averaged correlations of multiplicative functions, with applications to the Chowla and Elliott conjectures*](https://arxiv.org/pdf/1708.02610v2) (TT below, numbering in v2). For fixed multiplicative inputs their Theorem 1.2(ii) and Corollary 1.6 give cancellation unless the product weakly pretends to a Dirichlet character. In their condition the partial sums in (1) are $`o(\log\log x)`$ up to $`x`$. Here they have to be bounded. TT's Remark 3.7 discusses a quantitative refinement of the exceptional scales.

## Statement

Let $`r\ge 1`$ be fixed and $`h_1,\ldots,h_r`$ be integers, with repetitions allowed. Write $`I_j=[L_j,R_j]`$ where $`1\le L_j\le R_j`$ and $`R_j/L_j\to\infty`$. A logarithmic average on an interval uses weights $`1/n`$ divided by their sum over positive integers in the interval. Extend inputs by zero on nonpositive integers.

**Theorem.** For each index $`i`$ let $`u_{i,j}:\mathbb N\to\mathbb C`$ be bounded in modulus by one. Use either of the following hypotheses at that index.

- Each $`u_{i,j}`$ is multiplicative and $`u_{i,j}(p)\to g_i(p)`$ for each prime $`p`$.
- For every fixed prime $`p`$ the logarithmic mean of $`|u_{i,j}(pn)-u_{i,j}(n)|`$ on $`I_j`$ tends to zero. Put $`g_i(p)=1`$.

Write $`G(p)=\prod_i g_i(p)`$. If
```math
\limsup_{j\to\infty}
\left|\mathbb E^{\log}_{n\in I_j}\prod_{i=1}^r u_{i,j}(n+h_i)\right|>0,
```
then some Dirichlet character $`\chi`$ satisfies
```math
\sum_p \frac{1-\mathop{\mathrm{Re}}\big(G(p)\overline{\chi(p)}\big)}p
<\infty. \tag{1}
```

In particular the fixed-input logarithmic Elliott criterion based on the **product** holds with ordinary pretentious distance. This says nothing about cancellation when the product is identically one, as in the even orders of the Chowla conjecture. It also gives no rate uniform in the prime values of the functions before taking limits.

### Stationary model

Pass to a subsequence on which the displayed correlation has a nonzero limit. Translating $`n`$ by any fixed integer changes the logarithmic mean of any bounded array by $`o(1)`$, by summing the differences of successive weights and accounting for the endpoints. Also, dilating the endpoints by any fixed positive factor changes the mean by $`o(1)`$, since the total harmonic weight of the symmetric difference is bounded. Both facts are uniform for arrays with a common bound, with the translation or dilation held fixed.

Sample $`n`$ with these weights. For every $`i,t`$ with $`1\le i\le r`$ and $`t\in\mathbb Z`$, round $`u_{i,j}(n+t)`$ to a variable $`Z_{i,t}`$ taking values $`\pm1\pm\mathrm i`$ with conditional expectation $`u_{i,j}(n+t)`$. Use independent signs for the real and imaginary coordinates, with the prescribed means, independently over all pairs $`(i,t)`$ conditional on $`n`$. Include the residue variable $`N=n\in\widehat{\mathbb Z}`$, the profinite integers. Pass to a further subsequence with a joint limiting law of $`(Z,N)`$ by compactness, or by diagonal extraction on the finite coordinates.

Let $`S`$ shift the time coordinate of $`Z`$, so $`(SZ)_{i,t}=Z_{i,t+1}`$. Translation invariance of logarithmic means makes the law invariant under $`(Z,N)\mapsto(SZ,N+1)`$. In particular $`N`$ is uniform modulo each integer and its residues $`N_p`$ modulo distinct primes are independent. There is no assumption of independence from $`Z`$.

Put $`\Phi_b(Z)=\prod_i Z_{i,bh_i}`$ and $`F(b)=\mathbb E\Phi_b(Z)`$ for $`b\in\mathbb Z`$. Conditional independence in the rounding shows that $`F(b)`$ is the limit of the original logarithmic correlations with shifts $`bh_i`$, even for coincident shifts. Thus $`|F|\le 1`$ and $`F(1)\ne 0`$. The same calculation works with any fixed congruence restriction on $`n`$.

For every positive integer $`a`$ and every prime $`p`$ we have
```math
\left|\mathbb E\big[p\mathbf{1}_{N_p=0}\Phi_{ap}(Z)\big]-G(p)F(a)\right|
\le \frac{2r}{p}. \tag{2}
```
Indeed, substitute $`n=pm`$ before taking the limit. The factor $`p`$ cancels the change in harmonic weights, and the rescaled interval can be replaced by $`I_j`$ with a vanishing error. At a multiplicative index use
$`u_{i,j}(p(m+ah_i))=u_{i,j}(p)u_{i,j}(m+ah_i)`$
except where $`p\mid m+ah_i`$, a set of limiting weight $`1/p`$. Each exceptional factor costs at most two. At the other indices the stability hypothesis with a fixed translation suffices. This proves (2) by telescoping the product of the original, unrounded inputs.

If $`F(1)\ne 0`$, then also
```math
\sum_p\frac{1-|G(p)|}{p}<\infty. \tag{3}
```
For a multiplicative index $`i`$ and any finite prime set $`B`$, bound the absolute product before rounding by
$`\prod_{p\in B,\ p\parallel n+h_i}|u_{i,j}(p)|`$
when $`n+h_i>0`$. The exact first-power divisibility events become independent in the limit by uniformity modulo $`\prod_{p\in B}p^2`$. Hence
```math
|F(1)|\le\prod_{p\in B}
\left(1-\left(\frac1p-\frac1{p^2}\right)(1-|g_i(p)|)\right).
```
Use $`1-t\le e^{-t}`$ and then sum over indices, since $`1-|G(p)|\le\sum_i(1-|g_i(p)|)`$.

### A uniform sum over primes

We show that
```math
\sup_{a\ge1}\sum_{p\nmid a}\frac{|F(ap)-G(p)F(a)|^2}{p}<\infty. \tag{4}
```
The uniformity will allow us to average over the shift parameter. Work with the process sampled at **spacing $`a`$**, which is stationary under $`(Z,N)\mapsto(S^aZ,N+a)`$. This keeps the entropy cost independent of $`a`$. We use natural logarithms for entropy and mutual information.

Fix $`a`$ and set $`H=\max_i |h_i|`$. For each integer $`m\ge1`$, put $`L=2^m`$, take the primes $`L\le p<2L`$ with $`p\nmid a`$, and let $`R_m`$ be the vector of their residues $`N_p`$. Write $`R_{<m}`$ for all previous such bands. Define the block and normalized conditional entropy
```math
B_m=(Z_{i,at}:1\le i\le r,\ -2HL\le t<(2H+1)L),
\qquad e_m=\frac{\mathcal H(B_m\mid R_{\lt m})}{L}.
```
The block with twice the length splits into two translates of this one. Shifting a block by a multiple of $`a`$ translates each conditioning residue by a deterministic amount, a bijection. Subadditivity therefore gives
```math
e_{m+1}
\le \frac{\mathcal H(B_m\mid R_{\lt m},R_m)}{L}
=e_m-\frac{I(B_m;R_m\mid R_{\lt m})}{L}.
```
Independence of the residues and conditional subadditivity give
```math
\sum_{\substack{L\le p<2L\\p\nmid a}} I(B_m;N_p)
\le I(B_m;R_m\mid R_{\lt m}).
```
Indeed $`\mathcal H(R_m\mid R_{<m})=\sum_p\mathcal H(N_p)`$ in this band, whereas $`\mathcal H(R_m\mid R_{<m},B_m)\le\sum_p\mathcal H(N_p\mid B_m)`$.

For each such prime define a statistic of just the block and its single residue by
```math
Y_p=\frac1L\sum_{t=0}^{L-1}
\big(p\mathbf{1}_{N_p+at=0\bmod p}-1\big)
\Phi_{ap}(S^{at}Z).
```
All sample indices in units of $`a`$ are $`t+ph_i`$, within the block. Since $`p\nmid a`$ and $`L\le p`$, there is at most one hit, so $`|Y_p|\le 3\cdot 2^{r/2}`$ for **every** pair of block and residue. Its expectation under the product of the two marginals is zero. By stationarity its joint expectation is
$`\mathbb E[p\mathbf{1}_{N_p=0}\Phi_{ap}]-F(ap)`$.
Pinsker's inequality, in total variation normalized as half the $`\ell^1`$ distance, gives
```math
|\mathbb E Y_p|^2\le 18\cdot 2^r I(B_m;N_p).
```
This uses only one residue at a time. Multiply by $`1/p\le1/L`$, sum and telescope. The resulting bound is $`18\cdot 2^r e_1`$, where $`e_1\le(4H+1)r\log 4`$. The errors in (2) contribute a bounded sum since $`\sum_p p^{-3}<\infty`$. This proves (4).

### Periodic approximation

For clarity we give the passage from (4) to uniform approximation on the positive integers. This is the nilsequence step of TT, Sections 4–6, applied to the stationary model above. The hypotheses here permit moving inputs, so invoking their fixed-input conclusion directly would need justification.

Put $`w(p)=\overline{G(p)}`$. By (3), (4), and the finiteness of the primes dividing each fixed $`a`$,
```math
\sum_p\frac{|F(a)-w(p) F(ap)|^2}{p}<\infty
\qquad (a\ge 1).
```
For each $`a`$ the means of these squared errors over the dyadic prime bands, now including all primes, have convergent sum with weights $`1/m`$ by the prime number theorem. Choose an increasing sequence of bands on which the means tend to zero for every fixed $`a`$. Indeed, for each $`j`$ one can make the sum of the first $`j`$ means (indexed by $`1\le a\le j`$) less than $`1/j`$ arbitrarily far out, by divergence of $`\sum_m1/m`$.

Use $`\mathcal L_p`$ for a fixed ultralimit of the normalized prime averages along this sequence. It is linear, bounded by the supremum norm and agrees with ordinary limits of these averages. By Cauchy–Schwarz and then iteration,
```math
F(a)=\mathcal L_p\,w(p)F(ap)
=\mathcal L_p\,\mathcal L_q\,w(p)w(q)F(apq). \tag{5}
```
The second equality uses the inner identity for each fixed $`ap`$. The limits are ordered.

Apply TT Theorem 4.4 to the shift on the marginal law of $`Z`$ with bounded functions $`Z\mapsto Z_{i,0}`$. It writes $`F=F_1+F_2`$ where $`F_1`$ is a nilsequence and TT Proposition 4.5 gives $`\mathbb E_{q\le y,\ q\ \mathrm{prime}}|F_2(bq)|\to0`$ for each fixed nonzero $`b`$. Thus the inner limit removes $`F_2`$, with $`b=ap`$. A bound tending to zero over primes up to a cutoff also suffices over a dyadic band here by the prime number theorem.

By TT Proposition 5.6, for any $`\eta>0`$ approximate $`F_1`$ uniformly within $`\eta`$ by a periodic function $`P`$ plus finitely many linear images of irrational nilcharacters. Each nilcharacter $`\xi`$ stays irrational after $`n\mapsto an`$, by the symbol dilation law TT (29) since $`a>0`$. For each fixed $`a`$, TT Lemma 5.8 applied with the bounded weights $`w(p),w(q)`$ makes its ordered double average in (5) zero. Indeed the lemma takes the inner prime cutoff sufficiently large depending on the outer one. Restricting each average to a dyadic band follows by differencing the upper-cutoff averages with bounded ratios of prime counts. No threshold uniform in $`a`$ is needed, since the contribution after taking both limits is exactly zero for every $`a`$.

We get
```math
\left|F(a)-\mathcal L_p\,\mathcal L_q\,w(p)w(q)P(apq)\right|\le\eta
\qquad (a\ge1).
```
The approximant has the period of $`P`$. Consequently $`F`$ on the positive integers extends uniquely to a continuous function on $`\widehat{\mathbb Z}`$ by uniform convergence of these periodic approximants. We use the same letter for the extension.

### From dilation errors to a Dirichlet character

Take normalized additive Haar measure $`da`$ on $`\widehat{\mathbb Z}`$. For every finite set of primes the corresponding sum in (4), with the indicator $`p\nmid a`$, is continuous on this space. Its bound on the dense positive integers holds everywhere. Integrate and restore the terms with $`p\mid a`$, at a total cost of at most $`4\sum_p p^{-2}`$ since $`|F|\le1`$. By monotone convergence,
```math
\sum_p \frac{1}{p}\int |F(pa)-G(p)F(a)|^2\,da<\infty. \tag{6}
```

Choose a modulus $`Q`$ and a function $`\psi`$ modulo $`Q`$ with $`|\psi|\le 1`$ such that
```math
c=\int F(a)\psi(a)\,da\ne0,\qquad
\psi(ua)=\overline{\chi(u)}\psi(a)\quad ((u,Q)=1)
```
for some Dirichlet character $`\chi`$ modulo $`Q`$. Indeed $`F`$ is continuous and nonzero at $`1`$. The integral against an indicator of a sufficiently small class $`1\bmod Q`$ is nonzero, and this indicator is a linear combination of conjugate Dirichlet characters modulo $`Q`$. We may take $`\psi=\overline\chi`$.

Write $`K=F\psi`$. For $`p\nmid Q`$, multiplication by $`p`$ sends Haar probability to uniform probability on the subgroup $`p\widehat{\mathbb Z}`$, so
```math
\int F(pa)\psi(a)\,da
=\chi(p)\int K(pa)\,da
=\chi(p)(c+d_p),\qquad
d_p=\int K(a)(p\mathbf{1}_{p\mid a}-1)\,da.
```
The centered indicators $`p\mathbf{1}_{p\mid a}-1`$ are orthogonal for different primes and have squared norms $`p-1`$. Bessel's inequality gives $`\sum_p |d_p|^2/(p-1)\le\|K\|_2^2`$. By (6) and Cauchy–Schwarz,
```math
\sum_{p\nmid Q}\frac{|\chi(p)(c+d_p)-G(p)c|^2}{p}<\infty.
```
Since $`c\ne0`$ this gives $`\sum_{p\nmid Q}|G(p)-\chi(p)|^2/p<\infty`$. Now use
```math
2(1-\mathop{\mathrm{Re}}(G(p)\overline{\chi(p)}))
=|G(p)-\chi(p)|^2+1-|G(p)|^2\qquad (p\nmid Q)
```
and (3). This proves (1).

For a product in a fixed finite group of roots of unity, (1) says that the set of primes with $`G(p)\ne\chi(p)`$ has convergent reciprocal sum. The conclusion follows from the positive minimum of the nonzero costs in (1) on the two finite ranges.
