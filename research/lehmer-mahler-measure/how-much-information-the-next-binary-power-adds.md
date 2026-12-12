# How much information the next binary power adds

Write $`Q=\ln p`$ for an odd prime $`p`$. Let $`B_i`$ be independent fair bits and let $`x`$ have multiplicative order $`q`$ in $`\mathbb F_p^\times`$. Put $`X_m=\sum_{i<m}B_i x^i`$, $`h_m=H(X_m)`$ in nats, $`D_m=Q-h_m`$ and $`g_m=h_{m+1}-h_m`$. The number $`g_m`$ is the mutual information between the next bit and the new endpoint. Set $`F(v)=(\ln(4+v)/\ln\ln(4+v))^3`$. In estimates involving bounded arguments we can replace this function by a comparable increasing function.

Fix positive $`c_0,\kappa`$. At every sufficiently large prime, if $`q\ge\kappa Q`$ and $`c_0 Q\le m\le Q^2`$, then
```math
 g_m\gg_{c_0,\kappa}
 \min\left\{\frac1{F(Q)},
 \frac{D_m}{m\bigl(\ln\ln(4+m)+\ln(2+m/D_m)\bigr)}\right\}.                 \tag{1}
```
The second expression is zero by continuity when $`D_m=0`$. At the original width $`m=\lceil\log_2p\rceil`$ this gives $`g_m\gg_\kappa1/F(Q)`$ even for a deficit as small as a constant times $`Q(\ln\ln Q)^4/(\ln Q)^3`$. In particular, at fixed positive relative deficit, this lower bound holds for each next bit. An earlier finite estimate bounds the increment of the support cardinality. [One increment of the support](what-one-increment-of-binary-power-sums-forces.md)

For each fixed $`0<\varepsilon<1`$ there exists $`A_{\varepsilon,\kappa}<\infty`$ such that
```math
 h_{\lceil QF(Q)^{A_{\varepsilon,\kappa}}\rceil}\ge(1-\varepsilon)Q
 \qquad(q\ge\kappa Q).                                                      \tag{2}
```
Consequently the ordinary consecutive binary sums have at least $`p^{1-\varepsilon}`$ distinct values by this width. The conclusion concerns Shannon entropy. For bounds on total variation and on the maximum atom in affine walks see [Breuillard and Varjú](https://arxiv.org/abs/1909.09053).

## A test using larger digits

The sequence $`g_t`$ is decreasing. The information about the first bit in $`X_{t+1}`$ is $`h_{t+1}-h_t`$ by dilation, and adding a further independent summand decreases that information. Let $`\Delta_t=H(X_t-X_t')-h_t`$ for an independent copy. If $`X,Y,Z`$ are three independent copies of $`X_t`$, the pair $`(X+x^tY,Z+x^tY)`$ determines $`X-Z`$ and retains entropy $`h_t`$ conditional on $`X,Z`$. Its two marginals have entropy $`h_{2t}`$. Thus $`\Delta_t\le2(h_{2t}-h_t)`$. For $`t\ge m`$ we obtain $`h_t\le h_m+(t-m)g_m`$ and $`\Delta_t\le2t g_m`$.

Write $`h_{2^j}(t)`$ for the entropy with independent uniform digits $`0,\ldots,2^j-1`$. Then
```math
                   h_{2^j}(t)\le h_t+3(j-1)\Delta_t.                       \tag{3}
```
Indeed $`(X+Y+Z,Y-Z)`$ determines $`X+2Y`$ and has conditional entropy $`h_t`$ given $`X,Y`$. The entropy gain from adding an independent summand can only decrease after convolving with more independent noise. Thus $`H(X+2Y)\le H(X+Y+Z)+H(Y-Z)-h_t\le h_t+3\Delta_t`$ by symmetry. Build the digit alphabet by independent binary planes, using the immediately preceding plane for comparison at each addition.

## From an unusually small increment to a native word

Let $`N=m+1`$, choose $`w=A\ln\ln(4+m)`$ with $`A`$ sufficiently large in terms of $`c_0,\kappa`$, and let $`b=\lfloor Q/w\rfloor`$. For large primes $`1\le b<N-1`$. At width $`t`$ the integer evaluation kernel $`L_t`$ has determinant $`p`$. Among its primitive sublattices choose one minimizing $`\ln\det M-w\,\mathop{\mathrm{rank}}M`$, with largest rank in a tie. Let $`V_t`$ be its real span, $`k_t`$ its codimension, and $`\Gamma_t`$ the orthogonal projection of $`L_t`$ off $`V_t`$. Comparing with primitive kernels and saturated preimages gives determinant at most $`e^{wi}`$ for each rank-$`i`$ quotient of $`M`$, and greater than $`e^{wi}`$ for every nonzero rank-$`i`$ sublattice of $`\Gamma_t`$. Thus $`k_t\le b`$. Padding by zero on either end carries $`V_t`$ into $`V_{t+1}`$ by these same quotient inequalities. [Evaluation-kernel filtration and its plateau](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

Suppose $`D=D_m>0`$. If $`k_t=0`$ at some $`N\le t\le N+b+1`$, the Euclidean covering bound applied to the dual-stable lattice $`e^{-w}L_t`$ supplies representatives of all $`p`$ cosets of one-norm at most $`R=C_1e^wt`$. Translating a fiber of a digit cube of side $`s`$ by these representatives gives disjoint integer points. The ratio of the volume containing their unit cells to the original cube volume is at most $`\sum_i\binom ti(2R/s)^i/i!\le\exp(2\sqrt{2tR/s})`$. Choose the least power of two $`s=2^j\ge C_2 e^w(1+m/D)^2`$. Since $`t\le2m`$ for sufficiently large $`p`$, an absolute $`C_2`$ makes the logarithm of this volume ratio at most $`D/4`$. Every atom is then at most $`p^{-1}e^{D/4}`$. It follows that $`h_s(t)\ge Q-D/4`$. [Letwin, Reis and Rothvoss, Theorem 1.2](https://arxiv.org/pdf/2610.29238#page=4)

On the other hand $`j\ll 1+w+\ln(2+m/D)`$, so (3) gives $`h_s(t)\le Q-D+O(mg_m(1+w+\ln(2+m/D)))`$. Unless the second lower bound in (1) already holds with a sufficiently small constant, every such $`k_t`$ is positive. These codimensions are nonincreasing, because $`V_t+TV_t\subseteq V_{t+1}`$ and top degree gives $`\dim(V_t+TV_t)\ge1+\dim V_t`$ whenever $`V_t\ne0`$. There is an unchanged positive codimension at two successive widths, starting at some $`N\le t\le N+b`$. Equality in the dimension bound gives $`V_t=D_0\mathbb R[T]_{<\dim V_t}`$ for a primitive integral polynomial $`D_0`$ of degree at most $`b`$. All integer points in $`V_t`$ vanish at $`x`$: otherwise the minimizing lattice would have index $`p`$ in these points, and determinant at least $`p`$, whereas $`\det\Gamma_t>1`$. Hence a primitive nonmonomial irreducible factor $`P`$ of $`D_0`$ is marked at $`x`$. Let $`\alpha`$ be a complex root of $`P`$.

Pad binary words at both widths $`l=m,m+1`$ to the same $`t`$. Write $`h_l(\alpha)`$ for the entropy of their native endpoints. A native equality implies a modular equality by Gauss's lemma. Projection off $`V_t`$ determines the native endpoint since $`P\mid D_0`$. The conditional Shannon bound for that projection gives
```math
 0\le h_l(\alpha)-h_l
 \le\ln\sum_{v\in\Gamma_t}e^{-\|v\|^2/2}
 \le -k_t\ln\!\left(1-\exp[-e^{2w}/(4\pi\mathrm e)]\right).                \tag{4}
```
For the unconditioned projected law of an ordinary binary word, the Hellinger overlap of its masses with their translate by $`v`$ is at most $`e^{-\|v\|^2/2}`$. Conditioning on each modular coset, summing the conditional order-$`1/2`$ Rényi entropies with the coset probabilities and applying Jensen bounds conditional Shannon entropy by the logarithm of the indicated lattice sum. This argument requires only the projection and its lattice, so it applies to the plateau just obtained without an assumption on $`h_m/m`$. The last inequality is the Gaussian mass estimate on the scaled lattice. [Conditional entropy of a native word](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#decoding-the-native-value-of-an-ordinary-word)

In (4) the upper bound is $`o(1/F(Q))`$ uniformly over the entire range. If $`P`$ is not a unit polynomial, no nonzero binary difference can vanish at $`\alpha`$: trimming its zero coefficients at the two ends gives a monic polynomial up to sign with unit constant term. Thus every native bit contributes $`\ln2`$. If $`P`$ is cyclotomic of order $`r`$, then $`r\ge q\ge\kappa Q`$ and $`\deg P=\varphi(r)\gg\kappa Q/\ln\ln Q>b`$ by the standard lower bound for Euler's totient and the choice of $`A`$. Otherwise $`P`$ is a nontorsion unit polynomial of degree at most $`b`$. Its native Shannon increments decrease to the entropy rate, which is at least an absolute constant times $`\min(1,\ln M(P))`$. Dobrowolski's theorem and $`b\le Q`$ give $`h_{m+1}(\alpha)-h_m(\alpha)\gg1/F(Q)`$. Applying (4) proves (1). [Native entropy bound](binary-entropy-at-small-mahler-measure.md) · [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

## Time needed to retain a prescribed fraction of the field entropy

For all sufficiently large $`Q`$ and all $`QF(Q)\le m\le Q^2`$, one has, for some $`0<c_\kappa\le1`$,
```math
       \frac{D_m}{Q}\ll_\kappa
         \left(\frac{\ln F(Q)}{\ln(m/Q)}\right)^{c_\kappa}.                  \tag{5}
```
Indeed apply (1) with $`c_0=1`$ starting at $`M_0=\lceil QF(Q)\rceil`$. Until the deficit first falls below $`Q/F(Q)`$, we have $`\ln(2+m/D_m)\ll\ln(m/Q)`$, since $`m/Q\ge F(Q)`$. Also $`\ln\ln(4+m)\ll\ln F(Q)`$ uniformly for $`m\le Q^2`$. Both entries in the minimum in (1) are consequently at least a constant times $`D_m/[m\ln(m/Q)]`$. Each step reduces the deficit by at least this amount. Multiplying the resulting bounds for $`D_{j+1}/D_j`$ and comparing $`\sum_{j=M_0}^{m-1}1/[j\ln(j/Q)]`$ with its integral proves (5) before the crossing. After it, monotonicity gives $`D_m/Q\le1/F(Q)`$, which is smaller than the right side of (5) even at $`m=Q^2`$. Rounding the initial endpoint changes only the absolute multiplicative constant.

Taking $`A_{\varepsilon,\kappa}\ll_\kappa\varepsilon^{-O_\kappa(1)}`$ sufficiently large proves (2). In particular any sequence of widths with $`\ln(m/Q)/\ln F(Q)\to\infty`$ has $`h_m=(1-o(1))Q`$, using monotonicity beyond $`Q^2`$. This argument leaves open a fixed positive information gain per bit throughout the original logarithmic window.

## Doubling the width of the actual support

Under the hypotheses of (1), let $`S_j`$ be the full binary support at $`x`$, and put $`D=\ln(p/|S_m|)`$. The original consecutive powers satisfy
```math
 \ln\frac{|S_{2m}|}{|S_m|}\gg_{c_0,\kappa}
 \min\left\{\frac{m}{F(Q)},\,
 \frac{D}{\ln\ln(4+m)+\ln(2+m/D)}\right\}.                            \tag{6}
```
At $`m\asymp Q`$ and $`|S_m|\le p^{1-\varepsilon}`$, the next $`m`$ positions therefore multiply the support by at least $`\exp(c m/F(Q))`$. Equation (6) uses the observed cardinality at the earlier endpoint. The Shannon estimate (1) by itself gives a lower bound on the final cardinality without comparing it to this earlier cardinality.

Write $`A=S_m`$, $`z=x^m`$, $`v=\ln(|A+zA|/|A|)`$. If $`|A|>p/2`$ then $`A+zA=\mathbb F_p`$ and $`v=D`$. Otherwise Cauchy–Davenport gives $`v\ge\ln(3/2)`$. Center $`A`$ about half the sum of its jumps. By symmetry and Ruzsa's triangle inequality, both $`|A+A|`$ and $`|A+z^2A|`$ are at most $`e^{2v}|A|`$. Thus $`U=A\cup zA\cup z^2A`$ has doubling at most $`9e^{2v}`$. Up to translation $`S_{3m}\subseteq3U`$, so Plünnecke's inequality on $`U`$ gives $`|2 S_{3m}|\le|6U|\le e^{O(v)}|A|`$.

An integer box image $`B`$ with doubling $`K`$ satisfies $`|s B|\le K^{1+6\lfloor\log_2 s\rfloor}|B|`$. Indeed put $`E=B-B`$ and take a maximal family of disjoint translates of $`B`$ with centers $`T\subset B+2\cdot E`$, where the dot denotes scalar dilation. Centering or translating the original box to contain zero yields $`B\subset E`$ and $`B+2\cdot E\subset T+E`$. Counting the disjoint translates in $`4B-2B`$ gives $`|T|\le K^6`$ by Plünnecke–Ruzsa. Binary expansion of the coefficients through $`s`$ allows one to replace successive highest copies by $`E`$ and its translates using this inclusion. Since $`|E|=K|B|`$ by box symmetry, the bound follows. Applying it to $`S_{3m}`$ gives $`\ln|s S_t|\le Q-D+O(v\ln(2s))`$ at every $`t\le3m`$.

Use the preceding projection proof with $`N=2m`$ and the same $`w,b`$. In the covering estimate take $`s`$ the least power of two above $`C_2e^w(1+m/D)^2`$, increasing the absolute constant for $`t\le3m`$. If any codimension is zero for $`N\le t\le N+b+1`$, the digit-cube entropy and therefore its log support is at least $`Q-D/4`$. The last paragraph then gives the second lower bound in (6). Otherwise use the positive plateau and its marked root $`\alpha`$ as before.

For all words with coefficients from zero to three through width $`2m`$, each modular output now has at most $`e^\Lambda`$ possible native values, where $`\Lambda=o(m/F(Q))`$. In fact each native value is determined by the projected integer vector, which belongs to one coset of $`\Gamma_t`$ and has norm at most $`3\sqrt{2m}`$. Majorize its ball indicator by $`\exp(18\pi m e^{-w})\exp(-\pi e^{-w}\|v'\|^2)`$. The Gaussian mass of a lattice coset is at most its mass at zero by Poisson summation. The same stable-lattice estimate as in (4) at squared Gaussian scale $`e^w`$ bounds the log count by $`18\pi m e^{-w}-b\ln(1-\exp[-e^w/(2\mathrm e)])`$. This is the claimed error for sufficiently large fixed coefficient in $`w`$.

Write $`A_\alpha=S_m(\alpha)`$, $`d=\deg\alpha`$. The native dyadic log ratio is at most $`v+\Lambda`$, since every native equality reduces. Nonunit roots give native ratio $`2^m`$, and the degree bound excludes cyclotomic roots as before. For a unit, $`1,\ldots,\alpha^{d-1}`$ is an integral basis of the order $`\mathbb Z[\alpha]`$ and $`d\le b<m`$. In $`3A_\alpha`$ one can add an arbitrary binary choice on this basis to twice any member of $`A_\alpha`$. Reduction modulo $`2\mathbb Z[\alpha]`$ recovers that choice, giving $`|3A_\alpha|\ge2^d|A_\alpha|`$. The modular triple sum has size at most $`e^{6v}|A|`$ by Plünnecke. The fiber bound implies $`d\ln2\le6v+\Lambda`$.

Finally let $`J=(1-e^{-2\ln M(\alpha)})/2`$. The native translate-packing inequality gives a dyadic log ratio at least $`mJ-O(r\ln(2+mJ/r))`$ for some $`1\le r\le d`$. If $`r`$ exceeds a sufficiently small absolute multiple of $`mJ`$, the degree bound gives $`v+\Lambda\gg mJ`$. Otherwise the error is at most $`mJ/2`$, giving the same conclusion. Dobrowolski gives $`mJ\gg m/F(Q)`$, so the fiber error is absorbed. [Native packing with a full preceding window](the-density-of-slow-multipliers-at-orders-near-the-square-root.md#counting-native-labels-for-the-support-test)

## Pointwise mixing and the effect of a linear order cutoff

The earlier whole-window estimate already gives relative pointwise mixing at fixed accuracy by $`O(QF(Q)\ln Q)`$ steps if $`\varphi(q)>Q`$. For the remaining linear orders take any $`\beta>\max\{3,2e^{\gamma_{\mathrm E}}/\kappa\}`$, where $`\gamma_{\mathrm E}`$ is Euler's constant. At every sufficiently large prime and every $`q\ge\kappa Q`$ there is a width $`t\asymp Q(\ln Q)^\beta`$ such that
```math
 p\max_y\left|\Pr(X_{jt}=y)-p^{-1}\right|
 \le(1-e^{-cj})^{-t}-1\qquad(j\ge1).                                     \tag{7}
```
Here $`j`$ is an integer and $`c>0`$ depends only on $`\kappa,\beta`$. A sufficiently large multiple of $`\ln\ln Q`$ blocks gives maximum atom $`p^{-1+o(1)}`$. Relative pointwise error $`\xi`$ for $`0<\xi\le1/2`$ takes $`O_{\kappa,\beta}(\ln(t/\xi))`$ blocks. These estimates control a longer terminal window while (1) measures the information in one specified bit.

Use the filtration at a fixed large slope $`w`$, beginning at $`T=\lceil Q(\ln Q)^\beta\rceil`$. If its high codimension stays positive through $`T+\lfloor Q/w\rfloor+1`$, a plateau and (4) give a marked irreducible factor of degree $`d\le Q/w`$ with $`h_T(\alpha)\le(1+\delta_w)Q`$, where $`\delta_w=-w^{-1}\ln(1-\exp[-e^{2w}/(4\pi\mathrm e)])\to0`$. A nonunit gives $`T\ln2`$ and a nontorsion unit gives $`\gg T/F(Q)`$, both exceeding this bound for large $`Q`$. In the remaining case $`\alpha`$ has order $`r\ge q\ge\kappa Q`$. Since $`d=\varphi(r)\le Q/w`$, we have $`r\ll Q\ln\ln Q`$. More precisely $`\varphi(r)\ge(e^{-\gamma_{\mathrm E}}-o(1))r/\ln\ln r`$. Each of the first $`d`$ basis powers occurs at least $`\lfloor T/r\rfloor`$ times. The central binomial bound on each of these independent basis coordinates, conditional on the other bits, gives $`h_T(\alpha)\ge(d/2)(\ln(T/r)-O(1))\ge(\kappa e^{-\gamma_{\mathrm E}}\beta/2-o(1))Q`$. Choose $`w`$ so that this exceeds $`(1+\delta_w)Q`$. Thus the high codimension is zero at some $`t`$ in the test range. For the previously stated case $`\varphi(q)>Q`$, take $`w=1`$ so $`d\le Q`$ already excludes every cyclotomic label, since $`q\mid r`$. Taking $`T=\lceil C_4 QF(Q)\rceil`$ with a sufficiently large absolute $`C_4`$ excludes the other labels by the same native entropy bound.

Now every rank-$`i`$ sublattice of $`L_t^*`$ has determinant at least $`e^{-wi}`$. Take centered angle representatives $`v_h\in L_t^*`$ of the characters $`h\in\mathbb F_p`$. Their binary Fourier moduli are at most $`e^{-2\|v_h\|^2}`$ by the cosine bound. Each of the $`j`$ consecutive blocks permutes the nonprincipal frequencies by a power of $`x`$. Fourier inversion, Hölder and the Gaussian estimate give a relative error at most $`\sum_{h\ne0}e^{-2j\|v_h\|^2}\le(1-e^{-cj})^{-t}-1`$. This proves (7). As $`t/Q\asymp(\ln Q)^\beta`$, taking $`j`$ a sufficiently large multiple of $`\ln\ln Q`$ makes the logarithm of one plus this error $`o(Q)`$.

The dependence on $`\kappa`$ is necessary. Let $`q`$ tend to infinity through primorials and put $`X=e^{q/\kappa}/2`$. Siegel–Walfisz gives $`\gg X/(\varphi(q)\ln X)`$ primes $`X<p\le2X`$ with $`p\equiv1\bmod q`$. Each order-$`q`$ mark then has $`q\ge\kappa Q`$ and $`q/Q\to\kappa`$. Its endpoint is a function of the native endpoint at $`\zeta_q`$. In the Euclidean Minkowski embedding of degree $`d=\varphi(q)`$, scale the real and imaginary coordinate of each complex place by $`\sqrt2`$. The outer products of the $`q`$ vectors of one period sum to $`qI_d`$ by Fourier orthogonality. The centered native word has covariance at most $`q\lceil m/q\rceil I_d/4`$. Add independent uniform noise in the fundamental cell on the first $`d`$ powers. Its covariance is at most $`qI_d/12`$. The resulting differential entropy equals the native discrete entropy plus half the logarithm of the absolute discriminant, since distinct cells have disjoint interiors. Gaussian maximal entropy and the cyclotomic discriminant formula therefore give
```math
 h_m\le\frac{\varphi(q)}2\left[
       \ln\bigl(C(1+m/q)\bigr)+\sum_{\substack{\ell\mid q\\\ell\ \mathrm{prime}}}
                                    \frac{\ln\ell}{\ell-1}\right].         \tag{8}
```
For fixed $`a\ge0`$ at $`m=\lceil Q(\ln Q)^a\rceil`$, the prime number theorem and Mertens' product theorem give $`h_m/Q\le\kappa e^{-\gamma_{\mathrm E}}(1+a)/2+o(1)`$ on these dyads. Attaining $`(1-\varepsilon)Q`$ can thus require $`a\ge2e^{\gamma_{\mathrm E}}(1-\varepsilon)/\kappa-1`$. The original order threshold $`q\ge(\log_2p)^2`$ excludes this example. [One-period cyclotomic obstruction and prime count](near-full-binary-entropy-for-prefixes-of-high-order-roots-of-unity.md#a-linear-order-cutoff-can-lose-a-fixed-proportion)

## When the first bit is nearly unpredictable

Let $`A_n(x)`$ be the best probability of guessing $`B_0`$ from $`X_n`$, and put $`v=A_n(x)-1/2`$. Fix $`c,C,\varepsilon,\kappa>0`$ with $`0<\varepsilon<1`$. At every sufficiently large prime, suppose that $`cQ\le n\le CQ`$, $`h_n\le(1-\varepsilon)Q`$ and $`\varphi(q)\ge\kappa Q`$. The order condition holds in particular when $`q\ge Q^2`$ for large $`Q`$. For sufficiently small $`v`$ there is a monic irreducible nontorsion unit polynomial $`P`$ with $`P(x)=0\bmod p`$ such that
```math
 \ln M(P)\le\pi v^2+O(v^4),\qquad
 d=\deg P\ll nv^2.                                                         \tag{9}
```
The constants may depend on the four fixed parameters. For $`n\le(1-\varepsilon)Q/\ln2`$ the entropy condition is automatic. In particular, Lehmer's conjecture gives a fixed positive first-bit advantage throughout these windows at every eligible prime.

To prove (9), write $`I_n=h_n-h_{n-1}`$. The divergence of a Bernoulli posterior of mean $`(1+z)/2`$ from the fair bit is at most $`|z|\ln2`$ by convexity. Hence $`I_n\le 2v\ln2`$. Also $`v>0`$, since equality would make the law of the tail invariant under translation by one and therefore uniform on a group of odd prime order, whereas its masses have power-of-two denominators.

Apply the filtration above starting at $`N=2n`$, with $`w=\gamma/v`$ for a sufficiently small fixed $`\gamma>0`$ and $`b=\lfloor Q/w\rfloor`$. At all widths $`2n\le t\le2n+b+1\le3n`$, monotonicity gives $`h_t\le(1-\varepsilon)Q+O(nv)`$ and $`\Delta_t\le2t I_n`$. If any $`k_t=0`$, the covering estimate above with the least power of two $`s\ge C_{C,\varepsilon}e^w`$ gives $`h_s(t)\ge(1-\varepsilon/4)Q`$. Yet (3) gives $`h_s(t)\le(1-\varepsilon)Q+O_{C,\varepsilon}(nv(1+w))`$, a contradiction on choosing $`\gamma`$ and then $`v`$ small. Consequently $`b\ge1`$, and the positive plateau gives a marked factor $`P`$ of degree at most $`b`$. For the same word of length $`2n`$, denote its native endpoint at a root $`\alpha`$ of $`P`$ by $`V`$ and its modular endpoint by $`W`$. The latter is a function of the former. By (4),
```math
 H(V\mid W)\le\Lambda:=-b\ln(1-\exp[-e^{2w}/(4\pi\mathrm e)]).
```
In particular $`\Lambda/n\ll v\exp[-e^{2\gamma/v}/(4\pi\mathrm e)]`$. A nonunit would give $`H(V)=2n\ln2`$, whereas $`H(W)\le n\ln2+nI_n`$. A cyclotomic factor of order $`r`$ would give $`d=\varphi(r)\ge\varphi(q)\ge\kappa Q`$ because $`q\mid r`$, contradicting $`d\le Qv/\gamma`$. This leaves a nontorsion unit.

For $`0\le i<n`$ reveal the preceding bits $`E_i=(B_0,\ldots,B_{i-1})`$. The optimal accuracies for $`B_i`$ given $`(V,E_i)`$ and $`(W,E_i)`$ are exactly $`A_{2n-i}(\alpha)`$ and $`A_{2n-i}(x)`$, by subtraction and dilation. Their difference is at most $`\sqrt{I(B_i;V\mid W,E_i)/2}`$ by conditional Pinsker and Cauchy–Schwarz. The chain rule bounds the sum of the information terms by $`\Lambda`$. Accuracy decreases with word length, so
```math
 A_{2n}(\alpha)-\tfrac12
 \ \le\ \frac1n\sum_{i=0}^{n-1}\bigl(A_{2n-i}(\alpha)-\tfrac12\bigr)
 \ \le\ v+\sqrt{\Lambda/(2n)}.                                            \tag{10}
```
The native limiting advantage is at least $`(1-e^{-2H})/2`$ for $`H=\ln M(P)`$ and equals $`\sqrt{H/\pi}+O(H^{3/2})`$ as $`H\to0`$, uniformly in degree. The first bound forces $`H\to0`$, and inserting the expansion into (10) gives the height estimate in (9). At finite length the native advantage is also at least $`c_1\sqrt{d/(2n)}`$ for an absolute $`c_1>0`$ and $`d\le2n`$. This gives the degree estimate from the same comparison. The last section proves both native estimates.

At one prime and width, the number of eligible marks with the stated entropy deficit and advantage at most $`v_0`$ is at most $`\exp(O(1+nv_0^4))`$ for every sufficiently small $`v_0`$, including a threshold varying with the prime. To see this, take the common measure cutoff $`T=\exp(\pi v_0^2+C_3 v_0^4)`$ from (9). Dubickas and Konyagin bound the number of normalized degree-$`d`$ integer polynomials of measure at most $`T`$ by $`\exp(O(d\ln T+\sqrt d))`$ uniformly. Their Theorem (ii) gives the sharper leading coefficient $`1/2+o(1)`$ on $`d\ln T`$ at fixed $`1<T<\vartheta`$, where $`\vartheta`$ is the plastic number. For the uniform bound, at every degree actually contributing a nontorsion unit, Dobrowolski gives $`\ln T\gg1/F(d)`$ and hence $`\sqrt d\ll d\ln T`$. If $`D`$ is the largest contributing degree, summing over degrees and counting at most $`d`$ roots per polynomial costs at most a factor $`D^2`$, absorbed in $`\exp(O(D\ln T))`$. Now $`D\ll nv_0^2`$ by (9). At fixed $`v_0`$ this gives $`p^{O(v_0^4)}`$ at every sufficiently large prime. The earlier density-one counting theorem treated widths up to $`Q/(2\ln2)`$ without an entropy hypothesis. [Dubickas–Konyagin, Theorem (ii) and equation (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=3)

The coefficient $`\pi`$ is attained in the height-to-advantage ratio of the actual reduced sources if nontorsion units of arbitrarily small positive $`H`$ exist. Fix such a unit first and take $`n=\lceil C\ln p\rceil`$ with $`CH<1-\varepsilon`$. A nonzero signed word of width $`n`$ has absolute norm at most $`n^d e^{nH}<p`$ for all sufficiently large $`p`$, so the native and reduced binary partitions coincide. Counting native points in the embedding box gives $`h_n\le nH+O_\alpha(\ln n)`$. Completely split primes have positive density. For any fixed $`0<a<1/2`$, those in $`X<p\le2X`$ with any reduced root of order at most $`(2X)^a`$ divide the product of the nonzero norms of $`\alpha^j-1`$ up to that bound. Its log absolute value is $`O_\alpha(X^{2a})`$, giving $`o(X/\ln X)`$ excluded primes. Along the remaining primes $`v\to A_\infty(\alpha)-1/2`$. Taking the primes sufficiently large for each successive unit with $`H\downarrow0`$ gives $`H/v^2\to\pi`$ at marks of order greater than $`p^a`$.

## The two native prediction estimates

Replace the bits by fair signs $`\epsilon_j`$ and write $`m_l`$ for the conditional mean of $`\epsilon_0`$ given their native endpoint at width $`l`$. The prediction advantage is $`\mathbb E|m_l|/2`$. First use only the strictly contracting conjugates of the unit. Whiten their infinite Gram matrix to obtain the column vectors $`u_j=D^ju_0`$ with $`\sum_{j\ge0}u_ju_j^{\mathsf T}=I`$ and $`DD^{\mathsf T}=I-u_0u_0^{\mathsf T}`$. Taking determinants gives $`s^2:=\|u_0\|^2=1-e^{-2H}`$, and $`\|D\|\le1`$. For $`c_j=u_0^{\mathsf T}u_j`$ we therefore have $`c_0=s^2`$, $`\sum c_j^2=s^2`$ and $`|c_j|\le s^2`$. The native endpoint determines $`Z_l=\sum_{j<l}c_j\epsilon_j`$. In particular $`\mathbb E[m_l Z_l]=c_0`$, so $`\mathbb E|m_l|\ge\mathbb E m_l^2\ge s^2`$ by Cauchy–Schwarz. [Construction of the stable Gram matrix](binary-entropy-at-small-mahler-measure.md#stable-companion-and-entropy)

Let $`I_l`$ be the native first-bit mutual information. It decreases to the native entropy rate, at most $`H`$ by counting native points in the embedding box. The Bernoulli divergence gives $`2I_l\ge\mathbb E(m_l^2+m_l^4/6)`$. Let $`R=\limsup_l\|m_l-Z_l\|_2`$. Expanding the fourth and sixth moments of a sum of independent signs gives $`\lim_l\mathbb E Z_l^4=3s^4-2\sum c_j^4=3s^4+O(s^6)`$ and $`\mathbb E Z_l^6\le15s^6`$. The tangent inequality $`m_l^4\ge Z_l^4+4Z_l^3(m_l-Z_l)`$, Cauchy–Schwarz and $`\mathbb E(m_l Z_l)=s^2`$ imply
```math
 R^2\le2H-s^2-s^4/2+O(s^6+s^3 R)=O(s^6+s^3 R).
```
Here $`2H=-\ln(1-s^2)`$, so $`R=O(s^3)`$ as $`s\to0`$.

For completeness let $`Z=\sum_j w_j\epsilon_j`$ with $`w_j=c_j/s`$. The identity $`\mathbb E|Z|=(2/\pi)\int_0^\infty(1-\mathbb E\cos(tZ))\,dt/t^2`$ compares $`\prod_j\cos(w_jt)`$ to $`e^{-t^2/2}`$. Below $`1/s`$, Taylor expansion of the log cosine bounds the integrand difference in absolute value by $`O(e^{-t^2/2}t^2\sum w_j^4)`$. Above $`1/s`$, weighted arithmetic–geometric mean bounds the absolute product by $`\sum_{w_j\ne0} w_j^2|\cos(w_jt)|^{1/w_j^2}`$. For a single $`w=|w_j|`$, the lobe centered at $`k\pi/w`$ is bounded by $`e^{-(t-k\pi/w)^2/2}`$. The central lobe contributes a Gaussian tail, and integrating the other lobes against $`dt/t^2`$ costs $`O(w^2\sum_{k\ge1}k^{-2})`$. Since $`\sum w_j^4\le s^2`$, the comparison gives $`\mathbb E|Z|=\sqrt{2/\pi}+O(s^2)`$. Together with the bound on $`R`$, this proves $`A_\infty(\alpha)-1/2=s/\sqrt{2\pi}+O(s^3)=\sqrt{H/\pi}+O(H^{3/2})`$ with absolute constants.

For the finite-degree bound take power-basis coordinate vectors $`v_j=T^jv_0`$ in the full degree-$`d`$ field and $`G_l=\sum_{j<l}v_jv_j^{\mathsf T}`$ for $`l\ge d`$. The quantities $`a_l=v_0^{\mathsf T}G_l^{-1}v_0`$ decrease with $`l`$. Removing the first column gives $`1-a_l=\det G_{l-1}/\det G_l`$ because $`T`$ is unimodular. By the Minkowski determinant inequality applied to $`G_{2l}=G_l+T^l G_l(T^l)^{\mathsf T}`$, the determinant at least doubles in each dimension, so $`(1-a_l)^{-l}\ge\det G_{2l}/\det G_l\ge2^d`$ when $`a_l<1`$. The observable sign sum with coefficients $`b_j=v_0^{\mathsf T}G_l^{-1}v_j/\sqrt{a_l}`$ has $`\sum b_j^2=1`$ and $`b_0=\sqrt{a_l}`$. Its complex exponential has correlation with $`\epsilon_0`$ of modulus $`|\sin b_0|\prod_{0<j<l}\cos b_j\gg\sqrt{a_l}`$, since $`\cos z\ge e^{-Cz^2}`$ on $`[-1,1]`$. This correlation is at most $`\mathbb E|m_l|`$, giving $`A_l(\alpha)-1/2\gg\sqrt{1-2^{-d/l}}\gg\sqrt{d/l}`$.
