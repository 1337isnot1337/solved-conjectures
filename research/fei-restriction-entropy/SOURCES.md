# Scope and checks for the restriction estimates

[Proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/README.md) · [Numerical and algebraic checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/check.py) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/2389#issuecomment-8107987224)

## Scope

An OpenAI Codex session developed these arguments for the repository. They address the fair-cube question and are part of the ongoing campaign.

[Friedgut and Kalai](https://doi.org/10.1090/S0002-9939-96-03732-X) ask for a universal bound on entropy divided by total influence. [Kalai's formulation](https://terrytao.wordpress.com/2007/08/16/gil-kalai-the-entropyinfluence-conjecture/) and [González, MacManus and Pereyra, page 2](https://arxiv.org/pdf/2606.00246#page=2) use Boolean signs on the uniform cube. Divide the estimates here by $`\ln 2`$ to convert nats to bits. The [ProofAtlas entry](https://www.proofatlas.ai/open-problems/#problem-fourier-entropy-influence-conjecture) is rank 277 in the [23 December edition](https://www.proofatlas.ai/data/open-problems/top500-v36-status-12.json).

[Kelman, Kindler, Lifshitz, Minzer and Safra, Theorem 1.3](https://arxiv.org/pdf/1911.10579#page=4) already prove a logarithmic bound with an additive cost proportional to the full influence. Their indicator convention changes constants and the empty coefficient. The restriction argument gives a bound in terms of the truncated moment and the logarithm of an influence ratio. It also gives the exponentially weighted inequality (2). These estimates do not eliminate the logarithmic loss as the cutoff grows. The majority example compares the displayed bounds only. It makes no claim of improving the known estimates for symmetric signs.

[Shmalo's one-coordinate analysis](https://doi.org/10.5281/zenodo.24125405) bounds the Jensen–Shannon part and uses the erasure sum. [His equivalent formulations](https://doi.org/10.5281/zenodo.24125392) also use binomial thinning. Here the weights in the erasure step change with the restriction parameter. We apply the chain rule to a different weighting of the masses from that in the entropy functional. The degree-one estimate is proved directly. Earlier work in [the same project](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/fei-gated-phase-extensions) gives dimension-free constants under restrictions on the algebraic normal form.

## Comparison with the exponential moment bound

[Ali Uyar, version 2 of 12 December 2026](https://doi.org/10.5281/zenodo.25126903), Section 7.6, equation (U1), already gives the order of the original cutoff corollary. The fair-cube specialization is

```math
 \sum_{|S|\ge2}\mu_S^{1-1/(3k)}\le4096(I-V).
```

Here $`k=|S|`$ and $`V=1-\mu_\emptyset`$. On a selection of sizes from two through $`d`$ with $`m=\sum k\mu_S>0`$, Jensen applied to $`\mu_S^{-1/(3k)}`$ with weights $`k\mu_S/m`$ gives

```math
 \sum h(\mu_S)\le 3m\ln(4096d(I-V)/m).
```

Handle levels zero and one with the endpoint estimates in the cutoff note. The first research checkpoint has a separate argument for a bound of this order. The closer comparison with (U1) was [reported on the issue](https://github.com/1337isnot1337/solved-conjectures/issues/2389#issuecomment-8108522832) after the first checkpoint.

The [selection proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/selection.md) instead transports an arbitrary measure with an order-dependent choice of densities. At the exponent in (U1) it gives the extra weight $`k^{1/6}`$ and constant 163 with the same deficit on fair signs. The parameter $`A`$ can also be taken strictly between two and three. In the selection entropy estimate the coefficient on $`\ln d`$ is two. The proof of the two-point estimate in that argument follows the differentiation proof also given by Uyar in Section 7.6.

The [limiting-exponent proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/endpoint.md) uses the flip influence itself at degree one. Clipping quadratic forms after a random split controls the degree-two terms introduced by this change. For a selection of influence mass $`m`$ it gives a bound of $`m(2\ln d+2\ln(I/m)+28)`$. The critical-exponent moment in that note has a logarithmic denominator.

Section 7.7 of [Uyar v2](https://doi.org/10.5281/zenodo.25126903) also gives equation (S2), a positive-part estimate above $`2k\log_2 k`$ **in nats**, with a $`19(I-V)`$ upper bound on fair inputs, as well as a finer degree profile. In the [positive-part note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/excess.md) the threshold is $`2k\ln k`$ and the upper bound is $`10(I-V)`$. The comparison concerns the total deficit version on the fair cube. We make no claim of improving every individual weight of the finer profile or the arbitrary-product bound.

Section 7.3 of the same paper gives block decompositions, fractional covers and the application to thresholds with a fractionally colorable interaction graph. We make no claim for that application. Additional comparisons included [Shmalo on ordered programs and polynomial thresholds](https://doi.org/10.5281/zenodo.25154140), [his adaptive variant](https://doi.org/10.5281/zenodo.25501844), [Correia on formulas and branching programs](https://www.tomdco.com/research/fei-dnf-pdt-robp) and [Archuleta's uniform-bias reduction](https://doi.org/10.5281/zenodo.25505739).

## Bounded search, 27 December 2026 UTC

Searches included the authors, the source DOI, the titles and identifiers of the papers above, Fourier entropy, spectral entropy, entropy–influence, noisy influence, random restrictions, low-degree entropy, harmonic weights and truncated moments. The two repository branches, open and closed issues, previous publications and deployment records were checked for overlap. The 2026 preprints on [thresholds](https://arxiv.org/abs/2610.16069), [plateaued functions](https://arxiv.org/abs/2609.21563) and [approximation](https://arxiv.org/abs/2611.06451) have different hypotheses or conclusions. A [registry status label](https://aixiv.online/problems/fourier-entropy-influence-conjecture) points to [a percolation paper](https://arxiv.org/abs/2609.15388) whose entropy bound concerns crossings.

The search included arXiv, DataCite, Semantic Scholar citation metadata, Hexagon, Palomar, aiXiv, Open Math Agents, MathDB, Formal Conjectures, the Omega and Principia sources, Mathlib, the OpenAI manuscript index and personal repositories. Other project venues were checked through their indices or site search, including Formalpedia, Prove2Me, Conjectures.io, prize and AI-result repositories, forums and the Wikipedia problem list. The original DOI's Semantic Scholar record returned 477 citations. DataCite returned 87 records for the title query, including duplicate versions. The OpenAlex citations request was rate-limited and some abstracts were missing. The original AMS PDF was unavailable during this check. The author statement above fixes the conventions. This is a bounded search without a priority claim.

## Corroboration

Run `python3 check.py` with standard Python 3 in the directory containing the script. All signs in one through four variables are included, each at one selected weight. The script also uses deterministic samples through nine variables at three weights. It checked 66,352 sign and weight combinations, selecting 1,332 for the additional restriction test. Constants take the zero-entropy exit. The small-table test computes the spectrum with an integer Walsh transform and checks the influence by flipping input bits. It tests the degree-one estimate after clearing the denominator, then evaluates the entropy estimates numerically. The additional test compares the two restrictions directly with the pair decomposition and checks the derivative inequality.

The binomial integrals are tested separately by expanding polynomials using rational arithmetic through size 32. The checks corroborate the argument. The proof is written and does not rely on a numerical search.

The [selection checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/selection.py) uses the same transform and deterministic additional samples. It passed 65,937 function checks. For 310 deletion trees it retained every order and sign history, checking 32,392 complete paths, the transport drift, layer masses and integrated derivative. It expanded the beta and logarithmic integrals in rational arithmetic through degree 40.

The [positive-part checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/excess.py) tests the selected and randomly weighted drift and the elementary price bound. The [endpoint checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/endpoint.py) tests the quadratic estimate, transport with singleton influences, admissibility of weights, and (1) and (2) of that proof. Run each linked Python file with standard Python 3 and the other scripts in the same directory. The logarithmic inequalities in these checks use floating-point tolerances.

## Mathematical review

On 27 December 2026 a second OpenAI Codex session reviewed the written proof before publication of this research checkpoint. It checked the shifted weights and relative entropy comparison, the derivative along the restriction path, the empty-pair estimate, both integrals, the endpoint cases and the numerical constant in (1). It found no mathematical objection. The only subsequent change to the proof was the placement of a TeX line break. The review did not address the script or priority. The general conjecture remains open.

A different OpenAI Codex session checked the written selection proof with SHA-256 `4961b498958d0726932660a674f24378920081e540c9307003ae2f2ad8d535bc`. It checked the pair transport, relative entropy cancellation, auxiliary mass, random order, endpoint Jensen bound, beta and logarithmic integrals, constants and the conversion to influence deficit. It reported no mathematical objection. The reviewer noted a stray backtick in the Uyar citation, corrected here. This was a written mathematical review on the fair cube and excluded the script, external comparisons and priority.

A third independent written check, of the positive-part estimate at SHA-256 `ad406363c319b2f783107b3fa12acd045ac69af4b433c44955f46455dda7a5f9`, found no gap in the changes to the pair calculation, the auxiliary mass of four, Taylor remainder, integration, or separate charges for included and omitted frequencies.

The session that checked the cutoff estimate also checked the limiting-exponent argument at SHA-256 `7670637acf0ed77bed44c41a9ba4f89d44120415d7d316d37139ee5d653746c5`. It found no objection to the clipped quadratic estimate, singleton transport, logarithmic sum, drift and integration. The checks cited here were by separate OpenAI Codex sessions, with no formal verification or claim of external refereeing. The [issue update](https://github.com/1337isnot1337/solved-conjectures/issues/2389#issuecomment-8108906653) records the two intermediate estimates.

The positive-part check passed 65,937 signs and 1,834 drift tests, plus the parameter bound through degree 10,000. The endpoint check passed 65,937 signs and 8,628 transported states. The mathematical proofs retain the reviewed inequalities with the less-than symbol typeset explicitly for GitHub.

## Adaptive programs

The [first-query argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/adaptive.md) uses the separately convex function in [Shmalo's ordered program proof](https://doi.org/10.5281/zenodo.25154140) and the martingale stopped at a query in [his adaptive proof, Sections 6 and 7](https://github.com/yspennstate/fourier-entropy-for-adaptive-branching-programs-and-polynomial-thresholds/blob/69c5131132473c755c87fcdeeee37749d6f9643c/main.tex#L299-L451). The [first open problem](https://github.com/yspennstate/fourier-entropy-for-adaptive-branching-programs-and-polynomial-thresholds/blob/69c5131132473c755c87fcdeeee37749d6f9643c/main.tex#L493-L501) asks about every adaptive order. The bound here is logarithmic in the width at bounded query-layer multiplicity. A search for Fourier entropy in adaptive, ordered, oblivious and read-once programs included the DataCite title records, [Correia](https://www.tomdco.com/research/fei-dnf-pdt-robp) and the repository issue history. The claim is restricted to sign terminals and does not assert priority.

A separate OpenAI Codex session reviewed the written argument at SHA-256 `e5620527fafca1f1c8a34d4465fe8ac9fa356a48707c85a7300e904528c1b5f0`. It checked the signs and stopping rule, the weight correspondence, the two-copy estimate, the logarithmic terms, concatenation and the induction on possible layers. It accepted the cited two-point inequality as input and reported no mathematical objection. The [issue update](https://github.com/1337isnot1337/solved-conjectures/issues/2389#issuecomment-8109703799) gives the scope. The [finite checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/adaptive.py) compares the program coefficients with a direct Walsh transform, matches first-query masses and tests the entropy bounds on adaptive trees, signed programs and examples with a delayed query. It uses dyadic coefficients and floating-point logarithms.
