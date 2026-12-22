# Lehmer’s Mahler measure problem for reciprocal perturbations

**Research handoff, 20 December 2026.** This is a partial estimate for separated reciprocal perturbations. The unrestricted uniform gap remains open. The proof is already in the [research notes](README.md#the-target-and-earlier-work). No publication PR was opened for this review.

Before any promotion, obtain independent mathematical review and reassess whether the location estimate and complex multipliers merit publication after the comparison with Yu below. The temporary review exception expired on 18 December. A future publication would also require validation against current main and all applicable checks. No Lean verification was performed.

For a monic integer polynomial, multiply the absolute values of all the roots outside the unit circle, counting repetitions. Can this product approach one from above? This is [Lehmer’s question](https://doi.org/10.2307/1968172). The unrestricted problem is open.

## A bound uniform in the degree of the seed

Take a monic polynomial $`f`$ of degree $`d`$. The [proof](README.md#a-uniform-estimate-for-the-separated-form) estimates the loss in logarithmic Mahler measure when passing to

```math
 P_N(z)=z^N f(z)+\varepsilon f^\#(z),\qquad
 f^\#(z)=z^d\overline{f(1/\bar z)},\qquad |\varepsilon|\le1.
```

The estimate applies to complex coefficients. Only the roots of $`f`$ outside the unit circle enter the loss bound. The [refinement](README.md#a-refinement-using-the-exterior-root-locations) uses their individual distances in logarithmic coordinates. It can discount many roots very close to the circle. The argument averages over radii to find one circle on which the reciprocal term is small at **every** point.

For an integer seed of positive degree with nonzero constant term, take either sign $`\varepsilon=\pm1`$. Write $k$ for the exterior-root count. If $`P_N`$ is irreducible and noncyclotomic and $`N\ge257k^2`$, its Mahler measure exceeds $`1.188`$. The condition need not hold for general reciprocal polynomials.

The [November 24 proof](https://github.com/1337isnot1337/solved-conjectures/commit/9da7e8fe806673903aafde491a5dfd7fd90d9279) predates two related deposits by Yi Yu. For integer seeds and either sign, [Yu’s December 3 theorem](https://doi.org/10.5281/zenodo.24775828) gives a stronger two-sided estimate in terms of $k$ alone. See the [comparison](#which-comparisons-are-uniform) for the scope of both results.

[Issue #359](https://github.com/1337isnot1337/solved-conjectures/issues/359) · [ProofAtlas rank 153](https://www.proofatlas.ai/open-problems/#problem-lehmer-s-mahler-measure-problem)

## Statement, chronology and sources

The [1933 question](https://doi.org/10.2307/1968172) concerns the possibility of Mahler measures greater than one approaching one. We checked the original formulation as quoted by [Boyd, first page](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/7F5A99F8FB4372A27E6D93D8C3908097/S000843950006570Xa.pdf/div-class-title-speculations-concerning-the-range-of-mahler-s-measure-div.pdf) and restated by [Smyth, Section 2](https://arxiv.org/abs/math/0701397). Boyd’s quotation allows integer polynomials. A nonzero leading coefficient with absolute value greater than one already gives a lower bound of two. The monic formulation is [ProofAtlas 153](https://www.proofatlas.ai/open-problems/#problem-lehmer-s-mahler-measure-problem).

The project’s [research proof](https://github.com/1337isnot1337/solved-conjectures/blob/9da7e8fe806673903aafde491a5dfd7fd90d9279/research/lehmer-mahler-measure/README.md) and [tracking comment](https://github.com/1337isnot1337/solved-conjectures/issues/359#issuecomment-7125989109) were recorded on 24 November 2026 at 08:18 and 08:19 UTC respectively. The original text includes both estimates and the integer-polynomial application. This package covers that contribution to Cinna Davis’s project. The subsequent work of [@sashakolpakov](https://github.com/sashakolpakov) on binary sums and related criteria is indexed [separately on research](https://github.com/1337isnot1337/solved-conjectures/issues/359#issuecomment-7678026027).

### Which comparisons are uniform?

* [Hironaka, Section 3, Theorem 12](https://www.math.fsu.edu/~hironaka/papers/SalemBoyd.pdf) gives convergence of the measures of the Salem–Boyd sequence for a fixed monic integer seed. A shift threshold depending only on the number of exterior roots allows the seed and its degree to vary.
* Yi Yu’s [November 30 deposit](https://doi.org/10.5281/zenodo.24700553) gives a two-sided estimate for integer seeds, with constant $`\pi^2/2`$. [Theorem 1 in the December 3 deposit](https://doi.org/10.5281/zenodo.24775828) replaces this by $`\pi`$. For $`N>k`$ and either sign the latter bound is
```math
 \left|\log M(z^N f\pm f^*)-\log M(f)\right|
 \le \frac{\pi k^2}{N-k}.
```
  For this setting it gives a better estimate in terms of the count alone. In particular the numerical lower bound in the [integer application](README.md#consequence-for-irreducible-reciprocal-polynomials) follows as well using Smyth’s theorem. The dates above are the GitHub and DataCite records. They do not establish priority over other work.
* The [location estimate](README.md#a-refinement-using-the-exterior-root-locations) instead depends on two sums over the exterior log radii. A radius $`v_j`$ below $t$ costs only $`v_j/t`$ in $`C(t)`$ and $`v_j`$ in $`L(t)`$. Its use does not require $`N>k`$. The proof also allows nonreal seeds and arbitrary complex multipliers of modulus at most one. The statements in Yu's deposits concern integer coefficients and signs. We make no claim that those methods cannot be adapted.
* [Timothy Alec Salem’s December record](https://doi.org/10.5281/zenodo.25095028) treats the specific case of a minimal polynomial of a Pisot number. Its threshold and conclusion concern that class. [Jha and Thangadurai](https://arxiv.org/abs/2610.33631) obtain gaps using congruence restrictions on coefficients. [Chervonyi, Gukov and Luong](https://arxiv.org/abs/2610.30277) construct small measures at high degrees. The latter two works still treat the unrestricted gap as open. The earlier [2017](https://arxiv.org/abs/1709.03771) and [2019](https://arxiv.org/abs/1911.10590) claims by Verger-Gaugry were not used as established results.

The bounded search used both repository branches, issues and PRs, arXiv, OpenAlex, DataCite, Hexagon, Palomar, GitHub repositories and formal and AI proof indexes. Searches included the authors, reciprocal perturbations, Salem–Boyd sequences, exterior roots, Lehmer and Mahler measure. Some large repository listings were truncated and some records had only metadata. The original journal scan was unavailable in this review. No earlier equivalent to the November location estimate or established general resolution was identified.

## Check of the proof

1. Each factor for an interior or boundary root is at most one on an exterior circle. For an exterior root of modulus $a$, the squared ratio is one plus a positive constant divided by $`|z-\alpha|^2`$. The aligned point maximizes the ratio for that root. Separate maxima suffice for an upper bound on the product.
2. The derivative estimate gives the factor $`\exp(\min(u,v))`$ by integration over an interval of length $`\min(u,v)`$. The singularity of the remaining logarithm is integrable. Summing the averages first yields one radius that works for every root in the product estimate. Only finitely many radii are excluded by the root moduli.
3. Jensen’s formula on the chosen circle subtracts the full degree times the log radius. The reciprocal term has lower degree since $`N>0`$. Both leading coefficients are one. A root at zero contributes zero after this subtraction. Each exterior root costs at most $`\min(v_j,u)`$.
4. For the refinement, the middle range $`1/2\le h\le4`$ has $`\min(h,1/h)\ge1/4`$ and $`\log 6+2<4`$. On the two remaining ranges the bounds $`4h`$ and $`8/h`$ follow from the lower bounds on the denominator. Both the hyperbolic correction and the Jensen loss are bounded by $`L(t)`$, entering at different steps.
5. A seed reciprocal up to sign would divide $`P_N`$ with a second factor of positive degree. Thus irreducibility supplies a nonreciprocal factor of the seed. The nonzero constant excludes the factor $z$. The arithmetic input is [Smyth, equation (15), p. 328](https://arxiv.org/pdf/math/0701397#page=7), with the [original 1971 theorem](https://doi.org/10.1112/blms/3.2.169). The required shift is $`128k^2+129k\le257k^2`$ for $`k\ge1`$. The series for $`e^4`$ through degree four exceeds 32. The logarithmic loss is below $`1/16+1/31<1/10`$, and substituting $`33/25`$ in $`x^3-x-1`$ gives a negative value.

This internal Codex reading on 15 December 2026 covered the written estimates and exact inequalities. No computational input, external refereeing, Lean verification or priority claim. An arbitrary irreducible integer polynomial of small measure need not have the required presentation and shift.
