# Review of optimal sampling of polynomials with all zeros on the unit circle

OpenAI Codex and Cinna Davis · 26 December 2026

The theorem and equation numbers below refer to <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-polynomial-sampling/PROOF.md>.

## The original question

P. Erdős, *Extremal problems on polynomials*, Approximation Theory II (1976), 347–355, §8, p. 354, <https://static.renyi.hu/~p_erdos/1976-12.pdf#page=8>. The unnumbered display immediately after (2) defines $`A_n(w_1,\ldots,w_{n+1})`$. The scan matters because the search text loses most of the display.

The samples are fixed before the minimization. Erdős takes a product of $`n`$ monic linear factors with unit roots and measures its largest modulus at the $`n+1`$ samples. He asks whether the $`(n+1)`$st roots of unity maximize the resulting minimum and asks for its value. Theorem 1 answers both questions. The preceding inequalities concern maxima on arcs between zeros. The next question allows disk roots and varies the radius. Neither is part of this result.

The sentence following $`w_j^{n+1}=1`$ specifies the full set of roots. Individual power equations alone would permit repetitions, which give minimum zero. Equivalently, a maximizing tuple has distinct entries and a common $`N`$th power of modulus one. Indeed the $`N`$ roots of $`z^N=u`$ for $`|u|=1`$ are distinct and form exactly one rotated regular polygon. No condition requires real coefficients, conjugate pairs of zeros or a prescribed constant coefficient.

## Relation to previous results

### Real data in Lagrange interpolation

The 1976 paper lists as reference [6] P. Erdős, *Some remarks on polynomials*, Bull. Amer. Math. Soc. 53 (1947), 1169–1176. See <https://www.renyi.hu/~p_erdos/1976-12.pdf#page=9> and the proof of Theorem 7 on pp. 1175–1176, <https://www.renyi.hu/~p_erdos/1947-08.pdf#page=7> and <https://www.renyi.hu/~p_erdos/1947-08.pdf#page=8>.

Erdős bounds a complex evaluation of a polynomial from real data at Chebyshev extrema on an interval. He reduces the maximum modulus of a Lagrange sum to sign choices and compares the directions of the alternating vectors. This is a precedent for (3)–(4). In the circle problem the complex functional is the leading coefficient. The half angles and the factors $`1/|W'(w_j)|`$ both depend on the samples. The maximizing direction determines where the sign pattern changes, and one must still recover a polynomial with all its roots on the circle.

### What was known for a fixed sample set

B. Nagy and Sz. Gy. Révész, *On the weighted trigonometric Bojanov–Chebyshev extremal problem*, <https://doi.org/10.21538/0134-4889-2023-29-4-193-216>, treat finite support within a general periodic problem. Use Theorem 12 of the preprint and its proof, <https://arxiv.org/pdf/2309.06083#page=17> and <https://arxiv.org/pdf/2309.06083#page=18>, or Theorem 14 on p. 207 of the journal version, <https://www.mathnet.ru/php/getFT.phtml?jrnid=timm&option_lang=eng&paperid=2048&what=fullt#page=15>.

Measure angles in turns, put all multiplicities equal to one and use the periodic functions

```math
K(x)=\log|\sin\pi x|,\qquad
J(x)=
\begin{cases}
\log\lambda_j & x=t_j/(2\pi)\pmod 1,
\\ -\infty & \text{otherwise}.
\end{cases}
```

For distinct samples the field is finite at $`N=n+1>n`$ points, enough for their definition. The kernel is singular and strictly concave on $`(0,1)`$. Exponentiating the maximum of the field plus the sum of translates of the kernel and multiplying by $`2^n`$ gives the weighted sampled modulus maximum. The factor comes from converting each sine to a chord. See the definitions at <https://arxiv.org/pdf/2309.06083#page=5>, <https://arxiv.org/pdf/2309.06083#page=6> and <https://arxiv.org/pdf/2309.06083#page=8>.

The final equioscillation display of Theorem 1 omits the weight $`w(t)`$ in the arc maxima, <https://arxiv.org/pdf/2309.06083#page=3> and <https://www.mathnet.ru/php/getFT.phtml?jrnid=timm&option_lang=eng&paperid=2048&what=fullt#page=3>. A constant rescaling changes the weighted minimum while leaving the unweighted product unchanged. The general theorem above includes the external field and avoids this issue.

The proof of Theorem 12 starts with a minimizing system and rules out an arc with smaller maximum. Its argument applies to any minimizer. Thus the zeros are simple and each arc between consecutive zeros contains an active sample. A zero at an endpoint of such an arc cannot be active because the optimum is positive. This already puts the $`n`$ roots in $`n`$ distinct sample gaps if each gap includes its left endpoint only. Two roots in one such gap would leave consecutive roots without an active sample between them.

There are $`n+1`$ samples. The arc count alone leaves room for one slack sample, possibly itself a root. Formula (4) shows that every sample is active, so the zeros lie in **open** gaps. It also gives the finite formula for the minimum and selects all minimizing polynomials. We claim no priority for qualitative separation or for saturation in isolation.

### The planar inequality after interpolation

F. Grundbacher, *A sharp bound on large planar signed vector sums*, Theorem 3.1, <https://arxiv.org/pdf/2502.13752v1#page=3>, and the subsequent joint version by G. Ambrus and F. Grundbacher, *Large signed sums and the polarization constant of convex bodies*, Corollary 3, <https://arxiv.org/pdf/2502.13752v2#page=22>, give the sharp bound for arbitrary planar vectors. For $`v_j=c_j e^{it_j/2}`$, projection and independent sign choices give

```math
\max_{\varepsilon_j=\pm1}\left|\sum_j\varepsilon_jv_j\right|
=\max_s\sum_j|\mathop{\mathrm{Re}}(e^{-is}v_j)|
=R\ge\frac{\sum_j c_j}{N\sin(\pi/(2N))}.
```

For positive lengths, equality in their result means that $`\{\pm v_j\}`$ is the vertex set of a regular $`2N`$-gon. Doubling the angles gives the regular sample set, and equal lengths then force constant weights. Equation (5) derives the estimate by integrating over the gaps and retains the intermediate factor $`\sum_j\sin(d_j/4)`$. Once (2) is established, the known vector inequality and $`\sum_j1/|W'(w_j)|\ge1`$ already give the required upper bound. The polynomial step is to prove that the signed maximum really is the reciprocal of the constrained minimum.

For equal lengths see G. Ambrus and S. Nietert, Proposition 5 and its proof, <https://arxiv.org/pdf/1904.10360#page=3> and <https://arxiv.org/pdf/1904.10360#page=10>, and W. Fu, G. Wang and J. Yan, Proposition 2.4, <https://onlinelibrary.wiley.com/doi/full/10.1002/rsa.21087>. J. Santos and D. Serrano-Rodríguez also use the weighted projection identity and regular cosine sum in the proof of Proposition 4.6 on two-row matrix norms, <https://arxiv.org/pdf/2610.04398#page=16>.

### Powers of distances on a fixed regular polygon

The sum of the $`q`$th powers of the distances from a moving point on the circle to the regular samples is $`2^qS_q(a)`$ in (10). For $`0\lt q\lt2N`$ see K. B. Stolarsky, *The sum of the distances to certain pointsets on the unit circle*, Theorem 1.2, p. 241, <https://msp.org/pjm/1975/59-1/pjm-v59-n1-p22-s.pdf#page=2>. For the full positive range see N. Nikolov and R. Rafailov, *On the sum of powered distances to certain sets of points on the circle*, Theorem 1.2, parts (2)–(3), p. 159, <https://msp.org/pjm/2011/253-1/pjm-v253-n1-p10-s.pdf#page=4>.

These comparisons locate the best angle once the samples are regular. In (8), moving a sample also changes the derivative factors in every coordinate. Theorem 4 deals with that dependence. It gives no conclusion about replacing those factors by fixed equal coefficients in general polarization problems.

## Checks on the proof

**Recovery of the zeros.** Reflection alone does not suffice. The polynomial $`z^2-3z+1`$ equals its reflection but has both roots off the circle. In (3) the phase of the derivative apart from its real sign is $`i^n\exp(i((n-1)t_j+\sum_k t_k)/2)`$. Its cancellation leaves $`e^{it_j/2}`$. At the cyclic cut, $`F_b(t_1+2\pi)=(-1)^n b_1`$. This accounts for the last gap even in odd degree. The unique supporting point of a disk forces all coordinates in (4) to be nonzero. A more general norm can have zero data. The approximation in Section 5 preserves the signs at nonzero coordinates, and compactness permits a limit even if zeros coalesce.

**Normalization and stability.** In (6) the interpolated data have the common phase $`e^{-in\pi/2}`$, which can be imaginary. It cancels on making the polynomial monic. For samples $`1,-1`$ the two minimizing polynomials are $`z-i`$ and $`z+i`$, both giving $`\sqrt2`$. In (7) each pair contributes twice to $`D`$, and the factor $`1/2`$ in Taylor's inequality cancels that two. Centering gives $`\sum_{i\lt j}(x_j-x_i)^2=N\sum_jx_j^2`$.

**Equality for general norms.** An increase in just one coordinate need not increase an absolute norm. Section 6 obtains a strict common factor on all positive coordinates. At a sample angle the zero component is shared by every vector being compared. For two samples the other component at that angle is independent of the gap, which explains the separate comparison at the antipode of the lighter sample.

**Power norms.** In Section 7 all differentiations take place strictly inside $`(-1,1)`$. At the two endpoints continuity suffices even for nonintegral powers. For $`p=2`$, discrete orthogonality on a rotated grid gives $`\sum_j|P(w_j)|^2=N\sum_{k=0}^n|[z^k]P|^2`$. The leading and constant coefficients have modulus one, giving the predicted value $`\sqrt{2N}`$. In this case the family of minimizers consists precisely of $`z^n+c`$ with $`|c|=1`$.

## Scope of review

Separate OpenAI Codex readings checked the underlying proof, the extensions and the source comparison. Two further readings of the assembled paper covered Sections 1–4 and 5–7 respectively. We clarified positivity of the weights in Theorem 3 and the ranges in the power comparison after those checks. The proposed Lean statement covers attainment, the unweighted sharp value and the characterization of maximizing sample tuples. It leaves the proof open. There is no claim of formal verification or external refereeing.

The literature checks included the original article and citations, weighted trigonometric minimax, discrete Chebyshev problems, half-angle interpolation, signed planar sums and power sums of distances. We found no earlier answer to the two-part sampling question in the material checked. Citation indexes were incomplete and some searches were rate limited. We make no claim of priority, of continuous open status since 1976 or of a numbered problem resolution.
