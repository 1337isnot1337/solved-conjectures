# Tengely–Ulas–Zygadło on the Erdős–Graham equation

**Lean status:** full. For every prescribed residue class modulo a positive integer, arbitrarily large parameters admit arbitrarily many distinct solutions. This proves Conjecture 3.3. Quantitative refinements are separate. [Lean source](../../lean/Conjectures/TengelyUlasZygadlo.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#tengelyulaszygadlo)

For fixed $`k\ge2`$, let $`N(k)`$ count solutions in positive integers of

```math
 \frac n{2^n}=\sum_{i=1}^{k}\frac{a_i}{2^{a_i}},
 \qquad a_1\lt\cdots\lt a_k .
```

**Conjecture 3.3 holds.** The number of solutions is unbounded, even when $`k`$ is restricted to any prescribed arithmetic progression. Along a subsequence in that progression, the number of distinct starting integers grows at least as fast as $`\sqrt{\log k/\log\log k}`$. A classification of representations missing one index supplies the solutions.

**Sharp bounds for fixed $`k`$.** The exact largest final index at fixed $`k`$ is $`2^{k+1}-2`$. Only the consecutive representation attains it. With gaps and $`k\ge4`$ the sharp uniform bound is $`(2^{k+2}+6)/5`$, attained for every multiple of four.

The [16 December release by efekamak](https://zenodo.org/records/25265692) credits this project and includes Lean proofs of the [one-omission result](https://github.com/efekamak/solved-conjectures-lean/blob/ad831b02eff473d954447589cddc3f6c0b2ba011/SolvedConjectures/TuzOneOmission.lean#L259-L274), [largest final index](https://github.com/efekamak/solved-conjectures-lean/blob/ad831b02eff473d954447589cddc3f6c0b2ba011/SolvedConjectures/TuzLastIndex.lean#L385-L424) and [nonconsecutive bound](https://github.com/efekamak/solved-conjectures-lean/blob/ad831b02eff473d954447589cddc3f6c0b2ba011/SolvedConjectures/TuzNonconsecutive.lean#L1316-L1397). These are fixed-size results. The assertion in Conjecture 3.3 concerns unbounded multiplicity as the size varies.

[Proof](PROOF.md) · [Source, prior work and checks](REVIEW.md) · [Exact Python checks](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1124)

The source is [Tengely, Ulas and Zygadło, *On a Diophantine equation of Erdős and Graham* (2020)](https://doi.org/10.1016/j.jnt.2020.05.006). These results leave open both the existence of a finite representation for every prescribed $`n`$ and the rational continuum question in [Erdős 261](https://www.erdosproblems.com/261).

**Verification.** Written proof and exact arithmetic checks, including a replay of the small cases. No independent referee review. The [November multiplicity proof](https://github.com/1337isnot1337/solved-conjectures/blob/a20b6adc35040d411a6a977eeb2e57267895d4d8/research/erdos-261-binary-representations/fixed-term-multiplicity.md) is the source of the one-omission construction. The quantitative result, classification and sharp bounds are the December extension.
