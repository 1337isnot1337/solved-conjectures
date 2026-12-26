# Source and proof review for the symmetric root count

OpenAI Codex and Cinna Davis

**Scope.** The unnumbered question after (24) has an affirmative answer when the lower bound is imposed at every real scale in the stated range. If out-of-range tests are skipped, no uniform half bound holds for moving centers, even with a nonempty test interval. The two-sided estimates are a separate result. This is a written proof with mathematical checks by OpenAI Codex. No external referee report is claimed. The theorems are also [proved in Lean](FORMALIZATION.md).

## What Erdős asked

P. Erdős, *On the boundedness and unboundedness of polynomials*, Journal d’Analyse Mathématique **19** (1967), 135–148, <https://doi.org/10.1007/BF02788712>. The source check used the page images in <https://static.renyi.hu/~p_erdos/1967-16.pdf>, SHA-256 `27ceb83c047b454bb5c0d85794c7586d58a2e6710c41c91b04f26c2c9a6e323e`.

* On p. 135 Erdős specifies degree $`n`$ and positive constants. On p. 139 he defines a monic product, an arbitrary interior $`x_0=\cos\theta_0`$, intervals between cosine endpoints and a count of the root indices. Lemma 2 first chooses $`t_2(t_1,c_1)`$, then a degree threshold depending on $`t_1,t_2,c_1`$. Neither depends on the center. See <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=1> and <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=5>.
* Page 140 gives two strict one-sided bounds in (12), then the strict half-norm conclusion (13). Erdős allows a smaller fixed factor by changing the outer radius. His remark about (12) prints only $`0\le\theta_0+t/n\le\pi`$. See <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=6>.
* Page 142 asks whether (13) follows from the combined count $`N_n(-t/n,t/n)>(1+c_1)2t/\pi`$ for every $`t_1\lt t\lt t_2`$. It gives no further endpoint rule. See <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=8>.

The proof permits arbitrary nonzero scalar multiples, complex coefficients and degrees at most $`n`$. Rescaling gives the monic examples. The regimes $`d=1`$ and $`0\lt d\lt 1`$, with $`d=1+c_1`$ in the original regime, extend the question.

## Related results

**Counting zeros.** The short proof is a direct application of the maximum principle and Jensen’s formula. N. Levinson used Jensen’s formula with an integrated count for Fourier transforms and a mean-zero rounding correction in his work on completeness. See *Gap and Density Theorems* (1940), Chapter I, Section 3, pp. 7–10, especially (3.06)–(3.07) and the discussion around (3.14), <https://doi.org/10.1090/coll/026>. A recent application is Terence Tao, *Local Bernstein theory, and lower bounds for Lebesgue constants*, Theorem 1.4(iii)–(iv) and its proof, <https://arxiv.org/pdf/2603.21453#page=3>. Tao uses growth off the real axis and Jensen on a doubled disk to bound the number of zeros. For the question here, keeping the exact circle average $`2r/\pi`$ and integrating the count over all radii detects every $`d>1`$.

**Prescribed zeros.** B. N. Khabibullin’s criterion for zero subsequences in a Bernstein space compares weighted sums of zeros with integrals of test functions. See (2.4)–(2.5) in <https://arxiv.org/pdf/1104.2683#page=4> and the related paper of B. N. Khabibullin, G. R. Talipova and F. B. Khabibullin at <https://www.mathnet.ru/php/archive.phtml?wshow=paper&jrnid=aa&paperid=1381&option_lang=eng>. The criterion asks about existence of a function with specified zeros. Our extremum measures its normalized value at one point under a finite range of lower counts.

**The exponential factor.** The geometric rate has an antecedent in D. Slepian, *Prolate Spheroidal Wave Functions, Fourier Analysis, and Uncertainty-V: The Discrete Case* (1978), <https://doi.org/10.1002/j.1538-7305.1978.tb02104.x>. See (13) on p. 1374, <https://www.math.ucdavis.edu/~saito/data/ONR15/PSWF-V.pdf#page=4>, and (58) on p. 1387, <https://www.math.ucdavis.edu/~saito/data/ONR15/PSWF-V.pdf#page=17>. A. H. Barnett makes the cotangent explicit in Remark 4, <https://arxiv.org/pdf/2004.09643#page=6>.

For fixed $`d>1`$, consider the $`q`$ by $`q`$ matrix with entries $`\sin(\pi(j-k)/d)/(\pi(j-k)/d)`$, taking the diagonal to be one. Up to a constant depending on $`d`$ this is Slepian’s prolate matrix. Its least eigenvalue has order $`\sqrt q\,\cot^{-2q}(\pi/(4d))`$. At $`q=2dR/\pi+O(1)`$ the square root thus has exponential factor $`e^{-K(d)R}`$. This matrix comes from equally spaced sites. Its eigenvalue estimate alone gives neither the upper bound over arbitrary placements nor the matched power of $`R`$ in the normalized uniform norm.

The cotangent in the rate already occurs in Fourier extension theory. For example, B. Adcock and D. Huybrechs, *On the resolution power of Fourier extensions for oscillatory functions*, Section 1.2, <https://arxiv.org/pdf/1105.3426#page=4>, give the convergence parameter $`E(T)=\cot^2(\pi/(4T))`$. Our exponent is $`K(d)=(d/\pi)\log E(d)`$. The question here asks for a uniform bound over all root placements meeting the cumulative count and a matching example including the power of $`R`$.

**Other questions in interpolation.** Theorem 6 on p. 147 of the same 1967 paper concerns polynomials bounded at prescribed sampling sites, <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=13>. See also Jaime Nistal, *A logarithmic lower bound for discrete polynomial norms at arbitrary sampling sites*, <https://github.com/n1stal/conjecture-lab/blob/44d34dd6faf8246ba6e22a1718453003421e9a74/papers/erdos-rakhmanov-discrete-polynomial-norms/paper.tex>. Erdős Problems 1133 asks about prescribing values on most of a row of sites, <https://www.erdosproblems.com/1133>. Here the sites being counted are actual zeros and the evaluation point is specified in advance.

## Literature check

On 26 December 2026 the search covered the paper title and DOI, later citations, Bernstein-space zero counts, angular concentration, polynomial maxima, prescribed zeros and Fourier extension estimates. The search also compared the repository’s two branches and issue history with the source, including the separate interpolation problem above. No earlier explicit answer to the combined-count question was found in the material examined.

For example, T. Erdélyi discusses the triangular array norming result in *Extremal Properties of Polynomials*, <https://static.renyi.hu/~dezso/panorama/erdelyi.pdf#page=27>. The review of P. Vértesi’s 1994 paper, <https://zbmath.org/0876.41011>, concerns boundedness at equidistant nodes. The search did not cover the full text of that chapter, <https://doi.org/10.1007/978-1-4615-2494-6_36>, or G. Schmeisser’s chapter, <https://doi.org/10.1007/978-3-0348-8619-2_17>. Citation indexes also have gaps. We make no claim of priority for the method, the constant or the result.

## Checks on the arguments

Independent OpenAI Codex reviews examined the component proofs before this exposition was assembled. They checked the source against the scan, derived the upper estimate separately and examined the lower constructions. In particular the review of the supercritical example covered the choice of the middle roots and the error for the outer roots. These checks apply to the arguments. They do not constitute external review of this manuscript.

### Short proof

<https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-symmetric-root-counts/PROOF.md>

* The real lift of a root needs only the intermediate value theorem. Even if the intervals with folded cosine endpoints cease to be nested, the zero count in the disk dominates each count separately. At a turning point of the cosine a root can gain multiplicity.
* The mean of $`|\sin u|`$ supplies $`2/\pi`$ exactly. The integral of the lower count starts at $`t_1`$, hence the positive term in the exponent is $`2dt_1/\pi`$. Approaching $`R`$ from below avoids any assumption about roots on the boundary. Choosing $`R`$ strictly above the stated cutoff yields strict inequality in (13).
* For the omission counterexample the angle is near $`\pi`$, so the **positive** endpoint printed on p. 140 leaves the allowed range. For every $`R>\pi/4`$, the tests include an open interval but stop by $`3\pi/10`$. The nearest root is at scaled distance $`\pi/5`$, the threshold never exceeds $`18/25`$, and the ratio exceeds one half. For a fixed interior center all windows eventually fit. The degree needed for that observation depends on the center.

### Sharp estimates

<https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-symmetric-root-counts/SHARP.md>

* In the disk argument each real zero contributes one term per multiplicity. The contribution from the endpoint $`C(R^-)A(R)`$ is essential when $`d>1`$. It gives the exponential rate after cancellation of the term $`T`$. The integrality surplus contributes at least $`\tfrac12\log R-O_{d,t_1}(1)`$, also at $`d=1`$.
* Above density one the construction uses $`N`$ odd and $`L`$ half-integral so $`N/2-L`$ is an integer. The identity $`W(s)=-1/h(s)`$ below the outer interval gives mass one. The derivative of the potential is positive up to that interval. The central deficit has error $`O_d(1+R^3/n^2)`$ in the stated range. The middle parameters have absolute values $`\lambda`$ and $`k/2`$ for $`1\le k\le 2M`$. Their product relative to the continuous integral accounts for the loss of $`\tfrac12\log R`$ in the log center value.
* For the outer roots each cell mean cancels the linear Taylor term. The upper mass ratio controls cells meeting the logarithmic singularity. The lower mass ratio yields a summable $`O_d(k^{-4/3})`$ bound for distant cells. At zero concavity gives the required lower estimate.
* At critical density, choosing the odd composition degree first keeps the base degree $`m`$ comparable to $`R`$. The inward shift leaves room for the final degree change because $`(1+2/m)(m-4)/(m-1)\lt 1`$. In both constructions the roots counted at an integral threshold lie strictly inside the window.
* Below density one the construction changes only finitely many pairs for fixed $`d,t_1`$. Its normalized value stays bounded away from zero. For sufficiently large $`t_1`$ the unmodified even Chebyshev polynomial has ratio one. For sufficiently small $`t_1`$, a nearby forced zero already gives the half bound.

The upper bounds hold for every degree. The joint two-sided statement uses fixed $`d,t_1`$, sufficiently large $`R`$, then every integer $`n\ge R^{3/2}`$. The supremum ranges over centers and polynomials. Neither an asymptotic leading constant nor uniformity of the comparison constants as $`d`$ approaches one is asserted.
