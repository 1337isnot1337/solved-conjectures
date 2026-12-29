# Lean formalization of pointwise normality in arbitrary real bases

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3885) with Claude Opus 5.6.

The target is the collection of [five written proofs](README.md) on greedy orbits in an arbitrary real base. The Lean development, in the namespace `NormalityBeyondPisot`, proves all three main theorems and the three common steps. No published theorem is assumed as a hypothesis. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

The model is literal. `greedy b x` is $`bx-\lfloor bx\rfloor`$. `parry b` is the probability on the unit interval with density proportional to

```math
\sum_{l\ge0}b^{-l}\mathbf 1_{[0,T_b^l(1))}.
```

`Equidistributes x P` says that the averages over $`1\le k\le N`$ of every bounded continuous function along the sequence converge to its integral for $`P`$. In the equidistribution theorems below, $`b>1`$ is real, $`f`$ is a bijection of the line such that $`f`$ and $`f^{-1}`$ are $`C^1`$, and the conclusion is that $`T_b^k f(x)`$ equidistributes for `parry b` at $`\mu`$-almost every $`x`$. The theorem `frequency_of_equidistributes` restates this as frequencies in half-open intervals, `frequency_of_null_frontier` does so for every measurable set with Lebesgue-null boundary, and `parry_natCast` identifies `parry b` with Lebesgue measure when $`b`$ is an integer.

## Main theorems

**Positive entropy.** `host_equidistribution` takes $`a>1`$ with $`\log a/\log b`$ irrational and a $`T_a`$-ergodic probability $`\mu`$ on $`[0,1)`$ with positive entropy. Here `ksEntropy` is the Kolmogorov–Sinai entropy, the supremum over finite measurable partitions. `host_equidistribution_of_components` replaces ergodicity by invariance and asks for positive entropy of almost every ergodic component. A component is the regular conditional law given the invariant σ-algebra, and `ae_ergodic_component` proves that almost all components are invariant and ergodic. `host_equidistribution_mixture` treats any given mixture of ergodic sources. If the measure is also $`T_b`$-invariant, `joint_invariant_of_components` proves that it equals both `parry b` and `parry a`.

**Scenery.** `scenery_equidistribution` takes a locally finite $`\mu`$ and a probability $`Q`$ on the space of probabilities on $`[-1,1]`$ with the weak topology. `Generates μ Q` says that the continuous time averages of the normalized magnifications converge weakly to $`Q`$ at almost every point. The other hypotheses are that $`Q`$ is invariant under the magnifications, that it is not the point mass at the point mass at zero, and that magnification by the factor $`b`$ is ergodic for $`Q`$. `ergodic_zoom_iff` proves, for an ergodic flow, that this last condition holds exactly when no nonzero integer multiple of $`1/\log b`$ is an eigenvalue. Here $`\alpha`$ is an eigenvalue if some measurable function that is not almost everywhere zero is multiplied by $`e^{2\pi i\alpha u}`$ under magnification by $`e^u`$. For each $`u\ge0`$, this identity holds almost everywhere with respect to $`Q`$. `scenery_equidistribution_of_spectrum` is the theorem with that spectral hypothesis.

**Self-similar measures.** `self_similar_equidistribution` takes an atomless probability that is self-similar for finitely many maps $`x\mapsto r_i x+t_i`$ with $`0\lt|r_i|\lt1`$ and positive weights, such that $`\log|r_i|/\log b`$ is irrational for at least one $`i`$. Overlaps and negative ratios are allowed.

## Common steps

**Greedy cylinders.** `return_full` and `existsUnique_return` show that the return words are full and partition $`[0,1)`$, and `At.image` finds the image of a cylinder. `card_cylinders_le` bounds by $`3(m+1)`$ the number of closed depth-$`m`$ cylinders that meet an interval of length $`b^{-m}`$. `joint_law` and `joint_law_tendsto` give the joint law of the remainder and the image length and its limit in total variation, using the renewal recursion `boundary_succ` and the renewal limit `tendsto_boundary`. `jointLimit_ae` proves $`0\lt v\lt s\le1`$ almost surely in the limit. `parryDensity_branch` is the identity for the reverse branches, and `eq_parry_of_entropy` identifies an invariant probability whose dyadic cells have full entropy.

**Branch lemma.** `Sampling.branch_lemma` proves the conditional absolute continuity of every weak limit of the averaged laws. The structure `Sampling` lists the assumptions of the written lemma, including the qualitative control of concentration. `Sampling.atomless_of_ac` gives the atomless marginals.

**Resampling.** `resampling_criterion_const` and `resampling_criterion_cond` are the two cases of the criterion, for constant conditioning and for conditioning on the random law. The structure `Resampling` lists the common assumptions. Entropies are in nats, so full entropy is $`n\log2+o(n)`$.

## Proof outline

The proofs of the first two main theorems follow the written argument. Conditional laws of the digit tails are computed along an orbit or for a randomly placed grid. Every weak limit of the time averages satisfies the branch lemma, the slope parameter carries only $`o(n)`$ information about the observed cells, and the resampling criterion then gives full entropy. The ergodic theorems, conditional entropy, stationary extensions, information estimates and weak limits that are needed are proved in the submodules or taken from Mathlib and the existing modules of this repository.

The self-similar case uses a different disintegration from the written text, which cites results of Algom, Baker and Shmerkin. The Lean proof iterates the system to find two words with the same ratio and weight and different translations. Exchanging these words by independent fair coins disintegrates the measure into fibre measures. Their common scenery distribution is a factor of a suspension flow over a shift with a sign coordinate. A martingale argument shows that magnification by $`b`$ is ergodic. The scenery theorem then applies to the fibres.

## Examples and scope

`cantor_three_halves` is the opening example, the middle-third Cantor probability in base $`3/2`$. It is deduced from the self-similar theorem. `cantor_three_halves_of_entropy` deduces it again from the entropy theorem, using `cantorLaw_ergodic` and `cantorLaw_entropy`. `cantor_equidistribution` is the same statement for every base $`b>1`$ with $`\log3/\log b`$ irrational. `greedy_ne_fract` checks the orbit of $`4/5`$ in base $`3/2`$. `dirac_zero_counterexample` shows with the point mass at zero that positive entropy cannot be omitted.

The uniqueness of the absolutely continuous invariant probability is the existing theorem `BugeaudCantorSelfNormal.existsUnique_parry`. The statements about earlier literature in the written texts are not formalized. As in the written texts, no rate of convergence is claimed.

[Lean source](../../lean/Conjectures/NormalityBeyondPisot.lean)
