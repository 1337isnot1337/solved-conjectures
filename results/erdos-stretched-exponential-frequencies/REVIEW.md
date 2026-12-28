# Erdős's Gaussian limit question and the earlier results

OpenAI Codex and Cinna Davis · 26 December 2026

## Which limit did Erdős ask for?

**The 1962 question.** P. Erdős, *On trigonometric sums with gaps*, Magyar Tud. Akad. Mat. Kutató Int. Közl. **7** (1962), 37–42, proposes $`n_k=\lfloor e^{k^\alpha}\rfloor`$ for every $`\alpha>0`$ in the last English paragraph on p. 42, <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=6>. He mentions both the conclusion of Theorem 1 and the estimate (12) used in its proof.

For a cosine of amplitude one, (4) on p. 37 prints the threshold $`\omega\sqrt N`$ against the standard normal distribution function, <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=1>. The proof for cosines uses $`\omega\sqrt{N/2}`$ in (4′) and the corresponding scale for the moments in (6), <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=2>. This agrees with the general divisor in (2) on p. 37,

```math
\left(\frac12\sum_{k=1}^N(a_k^2+b_k^2)\right)^{1/2}.
```

Indeed, on the full period a unit cosine at a positive integer frequency has mean zero and squared norm $`1/2`$. Distinct positive frequencies are orthogonal for arbitrary phases. The shifts in (4) give phases $`-2\pi n_k\vartheta_k`$. Our theorem gives a standard normal limit with the divisor in (4′). With the divisor in (4) the limit is $`\mathcal N(0,1/2)`$, where the second parameter denotes variance.

**The 1964 question.** In *On some applications of probability to analysis and number theory*, J. London Math. Soc. **39** (1964), 692–696, <https://doi.org/10.1112/jlms/s1-39.1.692>, Erdős fixes $`a_k=b_k=1`$ immediately after (6) and again after (7) on p. 694, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=3>. The sentence continues on p. 695, <https://static.renyi.hu/~p_erdos/1964-15.pdf#page=4>, with $`n_k=\lfloor c^{k^\alpha}\rfloor`$, $`\alpha>0`$. The growing base $`c>1`$ is implicit here and explicit in Murai's corollary. Erdős identifies $`\alpha>1/2`$ as covered by (7) and singles out $`\alpha=1/2`$ as a difficulty at the time.

The scan of (6) displays a different divisor from the one in (2) of 1962. In the unit-coefficient case the two readings give

```math
\frac12\sum_{k=1}^N(a_k^2+b_k^2)^{1/2}=\frac N{\sqrt2},
\qquad
\left(\frac12\sum_{k=1}^N(a_k^2+b_k^2)\right)^{1/2}=\sqrt N .
```

For these integer parts the gaps eventually exceed one, so all repetitions occur in a fixed prefix. Each cosine-plus-sine term has squared norm one and the sum has squared norm $`N+O(1)`$. Division by $`N/\sqrt2`$ gives convergence to zero in mean square. Division by $`\sqrt N`$ gives the standard normal limit by the identity

```math
\cos u+\sin u=\sqrt2\cos(u-\pi/4).
```

**The other assertion on p. 42.** In (11)–(12) on p. 39, <https://static.renyi.hu/~p_erdos/1962-16.pdf#page=3>, Erdős counts representations $`\sum_{i=1}^h\epsilon_i n_{r_i}=A`$ with $`\epsilon_i=\pm1`$ and $`1\le r_h\le\cdots\le r_1\le N`$. The excluded trivial solutions balance all positive and negative occurrences of each frequency. The proposed estimate is $`o(N^{h/2})`$ uniformly in the integer $`A`$ for each fixed $`h`$. Our proof bounds representations by two distinct tail frequencies for a nonzero target and counts signed quadruples with distinct magnitudes at zero. It leaves the general estimate (12) undecided. Convergence in distribution alone cannot supply all higher moments.

## Earlier ranges and different quantifiers

For the history of the cosine case with base $`e`$, see K. Fukuyama, *Almost sure invariance principles for lacunary trigonometric series* (2001), <https://doi.org/10.1016/S0764-4442(01)01913-9>, in particular the table at <https://da.lib.kobe-u.ac.jp/da/kernel/90003839/90003839.pdf#page=4>. The following comparisons concern the central limit theorem.

* For $`\alpha>1`$ the ratios go to infinity, and for $`\alpha=1`$ they tend to $`c>1`$. Fukuyama's table credits M. Kac (1939), <https://doi.org/10.2307/2371514>, and R. Salem and A. Zygmund (1947), <https://doi.org/10.1073/pnas.33.11.333>, respectively. See also Salem and Zygmund's second paper, <https://doi.org/10.1073/pnas.34.2.54>, and the footnote to (2) in Erdős's 1962 paper.
* For $`0\lt\alpha\lt1`$ and even with the allowed errors, $`m_{k+1}/m_k-1\sim(\log c)\alpha k^{\alpha-1}`$. Multiplication by $`\sqrt k`$ gives the diverging factor in Erdős's (3) precisely above $`1/2`$. His alternative condition (5) on p. 38 also fails at and below $`1/2`$. For fixed $`\varepsilon>0`$, the logarithmic change over the preceding $`\lfloor\varepsilon\sqrt k\rfloor`$ indices is $`O(k^{\alpha-1/2})`$. Thus $`m_{k-\lfloor\varepsilon\sqrt k\rfloor}/m_k`$ stays bounded below by a positive constant while the relative gap tends to zero.
* I. Berkes, *On the central limit theorem for lacunary trigonometric series* (1978), <https://doi.org/10.1007/BF01908987>, proved an existence result for $`0\lt\alpha\le1/2`$. As Murai reports in Section 2, one can choose integers $`n_k=e^{k^\alpha}+O(k^3)`$ giving a Gaussian limit. Berkes also used control of signed relations on blocks, as described by Fukuyama after (2), <https://da.lib.kobe-u.ac.jp/da/kernel/90003839/90003839.pdf#page=3>. Existence leaves the specific integer parts to be treated.
* R. Kaufman, *On the approximation of lacunary series by Brownian motion* (1980), <https://doi.org/10.1007/BF01896825>, Theorem 2 on p. 61, <https://real-j.mtak.hu/7443/1/MTA_ActaMathHung_35.pdf#page=67>, treats real powers $`u_k^t`$ for almost every $`t>0`$ under a gap hypothesis. For $`u_k=\exp(k^\alpha)`$, the relative gaps eventually exceed $`k^{-d}`$ for $`\max(0,1-\alpha)\lt d\lt1`$. This gives the metric setting for real frequencies $`\exp(t k^\alpha)`$. The question here prescribes $`t=\log c`$ in advance and takes integer parts.

### What Murai proved

T. Murai, *The central limit theorem for trigonometric series*, Nagoya Math. J. **87** (1982), 79–94, <https://doi.org/10.1017/S0027763000019954>, credits the work of I. Berkes and S. Takahashi in his introduction, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ECE85FBE35061D9EB3831472E364966D/S0027763000019954a.pdf/central_limit_theorem_for_trigonometric_series.pdf#page=1>. His theorem on p. 80 already includes arbitrary fixed phases and normalized Lebesgue measure on a Borel set of positive measure, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ECE85FBE35061D9EB3831472E364966D/S0027763000019954a.pdf/central_limit_theorem_for_trigonometric_series.pdf#page=2>.

The corollary on p. 81 permits polynomial errors about $`Q^{\sqrt k}`$ for every $`Q>1`$ and extends to exponents sufficiently close to $`1/2`$. Murai explicitly raises the difficulty of his condition (5) for small exponents, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ECE85FBE35061D9EB3831472E364966D/S0027763000019954a.pdf/central_limit_theorem_for_trigonometric_series.pdf#page=3>. His proof already counts both sums and differences. For $`\lfloor Q^{\sqrt k}\rfloor`$, Lemma 8 gives a bound of order $`M^{9/10}`$ for a fixed target with the larger frequency in $`[Q^{M-1},Q^M)`$, <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ECE85FBE35061D9EB3831472E364966D/S0027763000019954a.pdf/central_limit_theorem_for_trigonometric_series.pdf#page=12>.

The numerical range $`\alpha>4/9`$ for the base-$`e`$ integer parts comes from later accounts of Murai's work. Fukuyama's table marks $`0\lt\alpha\le4/9`$ as unknown at that time. Katusi Fukuyama and Bernard Petit give the same attribution in *An asymptotic property of gap series II*, Acta Math. Hungar. **98** (3), 245–258, <https://doi.org/10.1023/A:1022877909906>, <https://da.lib.kobe-u.ac.jp/da/kernel/90003833/90003833.pdf#page=4>. C. Aistleitner, I. Berkes and R. Tichy, *Lacunary sequences in analysis, probability and number theory*, revision of 27 March 2024, <https://arxiv.org/abs/2301.05561v3>, describe the smaller powers as open on p. 26 and discuss the random constructions and Kaufman's result there, <https://tugraz.elsevierpure.com/ws/portalfiles/portal/86436101/2301.05561v3.pdf#page=26>.

## The arithmetic argument

In the proof, (1) bounds the number of index pairs with a prescribed positive sum or difference by $`O_\varepsilon(N^\varepsilon)`$. The constants may depend on $`c,\alpha,A,C`$. A fixed positive exponent can be arbitrarily small. There is no uniformity as $`\alpha`$ tends to zero or the base tends to one.

**The determinant method.** E. Bombieri and J. Pila, *The Number of Integral Points on Arcs and Ovals*, Duke Math. J. **59** (1989), 337–357, <https://doi.org/10.1215/S0012-7094-89-05915-2>, use polynomial interpolation and the Vandermonde determinant, <https://people.maths.ox.ac.uk/pila/Ovals.pdf#page=3> and <https://people.maths.ox.ac.uk/pila/Ovals.pdf#page=4>. For a general theorem on nearby points of bounded height see P. Habegger, *Diophantine approximations on definable sets*, <https://doi.org/10.1007/s00029-017-0378-7>, Theorem 4, <https://arxiv.org/pdf/1608.04547#page=5>. His uniform result requires a closed family definable in a polynomially bounded o-minimal structure, bounded parameter projection and empty algebraic part in every fibre. These conditions make the limiting graphs relevant. In the original index coordinates a limit can contain a line segment. Rescaling by real parameters can also lose rational coordinates.

Here the proof keeps the exact rational coordinates for the determinant and uses different coordinates for the limiting graphs. For large $`F(\ell)/D`$ it measures distance from the diagonal $`k=\ell`$. For small $`F(\ell)/D`$ it measures displacement from the inverse image of $`D`$. This gives explicit nonalgebraic limits in both regimes. The proof needs no general counting theorem for definable families.

### Checks on uniformity

1. **Removing small indices.** One fixed deletion makes the sequence positive and strictly increasing. Only in counting pairs do we also set aside $`\ell\lt N^{\varepsilon/4}`$. There is at most one partner for each such index and sign. Beyond this cutoff $`F(\ell)`$ exceeds every fixed power of $`N`$ eventually. The additional cutoff never removes terms from the random sum.
2. **The signs and the error.** The model equation $`F(k)=D-F(\ell)+O(N^A)`$ describes sums. Here $`D\ge2F(\ell)-O(N^A)`$, so the logarithm in the first graph is defined on the entire interpolation interval. For differences $`D`$ can be small relative to $`F(k)`$, but $`D\gg F(k)/N`$ still holds. When $`F(\ell)/D\lt N^{-2}`$, the logarithmic gaps allow just one possible $`k`$. Uniqueness of its partner uses the exact integer equation.
3. **The moving curves.** In (4) the potentially unbounded shift $`d`$ occurs inside the integral only as $`zd=o(1)`$. In (5) subtracting the diagonal leaves a nonzero limit even when $`p\to0`$. The quotients of logarithms by the small parameters extend smoothly to zero. Thus convergence of derivatives up to any fixed order holds on the whole closed interval, including the points used in divided differences.
4. **Integrality and normalization.** Clearing denominators in the columns for $`(\ell/N,k/N)`$ gives the factor $`N^S`$. After proving exact vanishing, the affine substitution preserves nonzero polynomials because it is invertible in each interval. Normalizing the coefficients after this substitution bounds the effect of ordinate errors even when the inverse map has large coefficients.
5. **Many almost-zeros.** Small values at many nearby points need spacing to control divided differences. Separation by at least $`a\alpha/N`$ costs at most $`O_q(N^q)`$ at each fixed order $`q`$. The errors beat every such power. If cell occupancies diverged, all derivatives of the same limiting analytic function would vanish at one point. The nonzero constant coefficient after removal of a common power of the ordinate rules this out by exponential decay.

### The transfer to a Gaussian law

For $`b=\min(\alpha,1)`$, any interval $`[T,3T]`$ with $`T>0`$ contains $`O(N^{1-b})`$ frequencies through index $`N`$. Among four signed terms summing to zero the two largest magnitudes are within that factor. This saves $`N^b`$ over choosing them freely. Their signs leave a nonzero target because Murai excludes equal absolute values, including opposite entries. The other two terms may have equal signs, which explains the need for the sum estimate as well as the difference estimate. Taking $`\varepsilon=b/2`$ gives $`O(N^{2-b/2})`$ ordered signed quadruples. The estimate applies at every frequency cutoff, as required by Murai. His half-open interval convention gives exactly the first $`N-k_0+1`$ tail terms at cutoff $`m_N+1`$.

The restriction to a Borel set comes directly from Murai's theorem. The orthogonality calculations for the original scales use Lebesgue measure on the full unit interval. They do not assume orthogonality on a subset.

## Extent of the review

OpenAI Codex separately reviewed the underlying pair estimate and the application of Murai's theorem, including the two changes of coordinates, the shrinking intervals, the signs in the four-term count and the scales in both scans. This was an internal mathematical review. There is no external referee report.

The [research manuscript](https://github.com/1337isnot1337/solved-conjectures/blob/cdf75eb5331ea2b5cfe8fb87ae20a02b56726e9c/research/erdos-stretched-exponential-frequencies/PROOF.md) and the [published proof](https://github.com/1337isnot1337/solved-conjectures/blob/908bd177e8197ddb1bd4b648e1edae4bc946c231/results/erdos-stretched-exponential-frequencies/PROOF.md) are byte-for-byte identical. Their SHA-256 is `9500017b7ba1b75d703a8a58aff50b2b476157c560e548b351ffe48a40167ec4`. The original review recorded `19e83aed0015a68a629720c65f3dbb962f36f62b30f353d55e6840c738c46871`, which matches neither file. The exact version hashed during that review remains unidentified.

Farzan Ahmed Hossain contributed the [Lean proof](FORMALIZATION.md) with Claude Opus 5.6. It proves the limit directly for these frequencies.

The literature search on 26 December 2026 covered the original articles, later surveys, citation records, arXiv, DataCite, public problem and proof catalogues, selected formal libraries, and the repository's two branches and issue history. It included the small powers, the $`4/9`$ threshold, integer parts, Gaussian limits for gap series and counts of points close to curves. No earlier proof for every prescribed base and positive exponent was located in the sources checked. Coverage of citations to the 1962 paper and access to full texts were incomplete. In particular, the statements about Berkes's 1978 results rely on Murai and Fukuyama. This search does not establish priority.
