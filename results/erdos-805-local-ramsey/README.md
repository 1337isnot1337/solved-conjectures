# The Alon–Bucić–Sudakov fixed-power question for locally Ramsey graphs

**Written solution, 11 December 2026.** Cinna Davis with OpenAI Codex. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1370) · [Lower bound](LOWER.md) · [Upper bound](PROOF.md) · [Source checks and self-review](REVIEW.md) · [Finite checks](check.py)

Let $`r=\lceil\log_2 n\rceil`$. How large must $`m`$ be for some graph on $`n`$ vertices to have both a clique and an independent set of size $`r`$ in **every** set of $`m`$ vertices? Denote the least possible $`m`$ by $`m(n)`$.

**It grows faster than every fixed power of the logarithm.** This proves the assertion in the [concluding remarks of Alon, Bucić and Sudakov](https://arxiv.org/pdf/2004.04718#page=10). It also answers the [power-100 question of Alon and Sudakov](https://arxiv.org/pdf/0706.4099#page=7) negatively. The cubic case of [Erdős 805](https://www.erdosproblems.com/805) had already been settled by [Balogh, Bucić, Luo and Methuku](https://github.com/methuku-git-hub/locally-ramsey-lean).

**External Lean proof.** The December revision by Balogh, Bucić, Luo and Methuku proves a stronger lower bound. [Methuku’s formalization](https://github.com/methuku-git-hub/locally-ramsey-lean/blob/8b73c26e8647dc9347a6f5165e4deb59e7c8128d/Consequences.lean#L38-L54) includes the fixed-power conclusion. [Palomar version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000030&version=2) records the December estimates. The upper coefficient $`65/24`$ below comes from the argument here, which is [verified in Lean](../../lean/Conjectures/LocRamUpper.lean).

## The bounds

With natural logarithms in the first inequality, we obtain

```math
\log m(n)\ge\frac{(\log r)^{3/2}}{32\sqrt{\log\log r}},
\qquad
\log_2 m(n)\le(65/24+o(1))(\log_2 r)^2 .
```

The [lower bound](LOWER.md) builds a large set missing one of the required cliques in an arbitrary graph. It uses a finite minimax argument, a relative entropy bound for vertices drawn from different branches of a tree, and a pruning argument. It applies also when the target order is any fixed positive constant times $`\log n`$, rounded up.

The [upper bound](PROOF.md) improves the earlier coefficient $`9/2`$ by merging four cliques at a time in a construction based on the tree of Balogh, Bucić, Luo and Methuku. Fix $`\varepsilon>0`$. Throughout the range

```math
2^{(65/24+\varepsilon)(\log_2 r)^2}\le m\le n ,
```

the smallest possible maximum of the two global orders is $`\Theta_\varepsilon(r^2/\log_2 m)`$. Here the upper bound proof denotes $`r`$ by $`T`$. The exact growth of $`m(n)`$ between the two bounds is still open.

## Verification

Lean proves both theorems of the [upper bound](PROOF.md) as `exists_locallyRamsey` and `homogeneous_order` in [this module](../../lean/Conjectures/LocRamUpper.lean). The second covers the clique number and the independence number separately. Every locally Ramsey graph in the stated range has both at least a constant times $`r^2/\log_2 m`$, and some graph has both at most a larger constant times it.

The lower bound on $`m(n)`$ is `threshold_bounds` in [a second module](../../lean/Conjectures/LocRamLower.lean), and `lower_bound` covers every target order $`\lceil a\log n\rceil`$ with fixed $`a>0`$. `fixed_power` and `power_hundred` give the negative answers to the two questions. These follow from a stronger estimate of Balogh, Bucić, Luo and Methuku. Its Lean proof is by Abhishek Methuku and is [ported here](../../lean/Conjectures/LocallyRamseyShortLemmaTwo.lean) under the [Apache 2.0 license](../../lean/LICENSE-locally-ramsey). The [argument written here](LOWER.md) for the lower bound is different and is not formalized.

The formal proof of the upper bound follows the written one with these changes.

- Small fixed powers of $`T`$ replace the powers of $`L`$ in the parameters.
- Orders up to a small power of $`T`$ use two-way merges.
- The global lower bound counts choices of one vertex from each of $`m`$ disjoint blocks. It does not use binomial coefficients.

There has been no independent review or peer review of the written proofs. Run `python3 check.py` here for supplementary finite checks on the entropy argument, the minimax estimates and the upper-bound calculations.
