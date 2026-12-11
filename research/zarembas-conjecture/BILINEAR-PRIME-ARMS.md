# Zaremba's conjecture: a bilinear estimate lengthens both cap-five arms for prime denominators

**Status:** partial theorem, self-audited, no independent review or priority claim. Research: Dot 2 for Cinna Davis. The prime-denominator restriction is on this lemma, not on the conjecture or the previous all-moduli Weil estimate.

For every sufficiently large prime $p$ and $Q=p^{863/4000}=p^{0.21575}$, there are $\gg p^{1-0.863(1-w)}$ reduced fractions $b/p$ with disjoint canonical cap-five prefix and suffix arms, each of continuant at least $Q$. Here $w=\dim_H E_5$, with $0.83682944<w<0.83682945$ by [Jenkinson–Pollicott, Theorem 8](https://warwick.ac.uk/fac/sci/maths/people/staff/mark_pollicott/p3/contemp3.pdf). The uncapped middle has continuant at most $p^{0.5685}$. This improves the pointwise-Weil exponent $1/(4(2-w))\approx0.21492979$ for each arm in [the previous joint estimate](https://github.com/1337isnot1337/solved-conjectures/issues/1317#issuecomment-7607861948), but is well below the exact certificate scale, of order $p^{1/2}$. The all-moduli statement is unchanged.

**Nonnegative profiles.** Let $\nu_1$ be normalized $w$-Hausdorff measure on $E_5$ and $\nu_2$ its restriction to the first digit 2, normalized to mass one. The cylinder bound from [Jordan–Sahlsten, Corollary 1.4 and §6.7](https://arxiv.org/pdf/1312.3619v3) and the inverse-branch derivative gives $\nu_i(I_U)\ll q^{-2w}$ for a cap-five cylinder of continuant $q$. Both measures satisfy $\nu_i(J)\ll |J|^w$ on all intervals $J$: stop at the first continuant $\ge |J|^{-1/2}$, so $q\le6|J|^{-1/2}$ and the full disjoint cylinder interiors have lengths $\ge |J|/72$; any interval of length $|J|$ intersects only boundedly many, including at most two straddling endpoints. This also holds for circular intervals. The Gaussian or Fejer kernel bound then gives
```math
 \sum_{|k|\le H}|\widehat\nu_i(k)|^2\ll H^{1-w}.
```
For example, sum with a nonnegative majorizing Gaussian weight, use periodized Gaussian decay, and integrate against $\nu_i\times\nu_i$, splitting pair distances into dyadic ranges from $1/H$ and applying the interval bound.

Let $`f_i=\nu_i*\psi_h`$ on the circle where $\psi_h$ is a smooth nonnegative bump of integral one supported at distance $h=1/(2000Q^2)$ from zero. Each positive $f_i(b/p)$ puts $b/p$ strictly inside the open stop cylinder of a witness from $E_5$, by the distance bound $1/(1008Q^2)$ in [the occupancy proof](FOURIER-PREFIX-OCCUPANCY.md). The second profile is confined to $(1/3,1/2)$ and so picks the least signed inverse when it is evaluated at the ordinary positive inverse. Also $`\|f_i\|_\infty\ll h^{w-1}`$ and $\widehat f_i(0)=1$.

**Prime bilinear estimate.** Put $H=\lfloor p^{1079/2500}\rfloor$ (exponent $s=0.4316$). Truncate each Fourier series to $|k|\le H$. Since $hH\gg p^{0.0001}$ and $\widehat\psi$ is Schwartz, the discarded uniform error is $O_A(p^{-A})$ for any fixed $A$, at the cost of taking enough derivatives of the fixed bump. Both truncated coefficient vectors have squared norm $O(H^{1-w})$ since $|\widehat\psi(hk)|\le1$.

Expand $`\sum_{b\bmod p,\,b\ne0} f_1(b/p) f_2(\bar b/p)`$ using these truncated profiles. The zero-zero term is $p-1$. Terms with exactly one frequency zero cost $O(H^{(2-w)/2})$ by the complete sum $-1$ and Cauchy–Schwarz. In each of the four sign blocks, both frequencies are nonzero, and the inner complete sum is $`\sqrt p\,\mathrm{Kl}_2(\pm jk;p)`$, normalized as in [Kowalski–Michel–Sawin, arXiv:1802.09849, Theorem 4.1](https://arxiv.org/pdf/1802.09849#page=13). Apply that theorem to the arbitrary complex coefficient vectors with $M=N=H$, trivial characters, and $\ell=13$. Its first range holds: $p^{3/26}\le H<\tfrac12p^{1/2+3/52}$ for all large $p$. With $p^\varepsilon$ loss its bound for the sum of a sign block, *including* the conversion from normalized to unnormalized sums, is
```math
 \ll_\varepsilon p^{1/2+\varepsilon}H^{2-w}
 \left(H^{-1}+\left(\frac{p^{3/4+3/52}}{H^2}\right)^{1/13}\right)^{1/2}.
```
In the parenthesis the second term dominates at these exponents. The exponent relative to $p$ before the $\varepsilon$ loss is
```math
 s(2-w)-\tfrac12-\frac{2s-3/4-3/52}{26}
 < -0.00011049 .
```
This uses the lower endpoint $w>0.83682944$. Taking $\varepsilon=0.00002$ gives a power saving, unaffected by floors. The profiles are bounded by a fixed power of $p$, so the truncation's error in the original positive sum is negligible. The weighted sum is therefore $p+O(p^{1-0.00008})$. Each summand is $O(h^{2(w-1)})$, giving the claimed lower bound for the number of distinct $b$.

**Translation to canonical arms.** For canonical digits $a_1,\ldots,a_r$ of $b/p$, determinant $\pm1$ identifies the ratio of the reversed word as the least signed inverse divided by $p$: reversal gives a numerator congruent to $\pm\bar b$, and its first digit $a_r\ge2$ makes that ratio at most $1/2$. On accepted pairs this ratio equals the ordinary inverse selected by $f_2$. A terminal merge in the reversed word (if $a_1=1$) affects only its canonical last digit; the right stop must precede the last digit, since its continuant is at most $6Q<p$, and thus uses genuine reversed digits. The two arms cannot overlap or cover the whole word for large $p$. Otherwise split directly after the left prefix; the remaining suffix is no longer than the right arm and has continuant at most $6Q$ (empty continuant is one). The upper concatenation bound would give $p\le72Q^2$, false for large $p$. The lower concatenation inequality now bounds the middle continuant by $p/Q^2$.

**Scope.** This uses genuine joint modular arithmetic and does not contradict the [marginal thinning obstruction](FOURIER-INVERSE-THINNING.md). It is an application of KMS, not a new Kloosterman theorem; no exact antecedent was verified in the screened sources. Neither almost-everywhere nor prime-only arm extensions prove Zaremba. Extending the prime estimate to the exact threshold requires new input: the dual Fourier frequency length becomes order $p$, and the preceding power savings do not cover it.
