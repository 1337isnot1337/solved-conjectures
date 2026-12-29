# Lean formalization of the self-normality theorems

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3844) contributed the Lean formalization with Claude Opus 5.6. The written proofs are by OpenAI Codex and Cinna Davis.

[Main module](../../lean/Conjectures/BugeaudCantorSelfNormal.lean) · [Written parameter theorem](PROOF.md) · [Written fixed-base theorem](RIGIDITY.md)

The Lean development proves the parameter theorem, the fixed-base theorem and the answer to Bugeaud's Problem 10.60 from one explicit hypothesis, `ShmerkinConvolution`. This is Theorem 7.2 of Shmerkin's paper on Furstenberg's intersection conjecture ([Ann. of Math. 189 (2019)](https://annals.math.princeton.edu/wp-content/uploads/annals-v189-n2-p01-s.pdf#page=58)), which is not proved in Lean here. Lean proves the remaining implications, using the changes to the written arguments described below. The formalization is partial. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

All names below are in the namespace `BugeaudCantorSelfNormal`, except those from the library module `PisotRajchmanNormality`, which are marked.

## Definitions

- `greedy b` (from `PisotRajchmanNormality`) is the map $`x\mapsto bx-\lfloor bx\rfloor`$ on the real line, and `parry b` is the Rényi–Parry probability $`P_b`$, given by its density.
- `Equidistributes x P` (from `PisotRajchmanNormality`) says that $`N^{-1}\sum_{n=1}^N f(x_n)\to\int f\,dP`$ for every bounded continuous $`f`$.
- `Weights p` says that the $`p_i`$ are positive with sum 1. `ssLaw p r u` is the law of $`\sum_{j\ge0}r^j u_{i_j}`$ for independent letters with these probabilities. `tendsto_psum` shows that this series is the limit of the images of 0 under the compositions of the maps $`t\mapsto rt+u_i`$.
- `ExpSep r u` is exponential separation. For some $`c\in(0,1)`$ and infinitely many $`n`$, distinct words of length $`n`$ give images of 0 at distance at least $`c^n`$.
- `digs b n x` is the list of the first $`n`$ greedy digits, and `cyl b w` is the set of points of $`[0,1)`$ whose first digits are $`w`$.
- `affineMix Pi μ` is the mixture of the images of $`\mu`$ under $`y\mapsto ay+t`$ for the mixing measure `Pi` on pairs $`(a,t)`$.
- `cantorLaw` is `ssLaw` for the ratio $`1/3`$, the translations 0 and $`2/3`$ and equal probabilities. `cantorLaw_cantorSet` shows that it is a probability carried by Mathlib's `cantorSet`.

## The hypothesis

`ShmerkinConvolution` concerns two homogeneous self-similar probabilities with ratios $`0\lt l_2\lt l_1\lt1`$ and $`\log l_2/\log l_1`$ irrational, for finite alphabets with distinct letters and positive probabilities. It assumes a constant $`R\gt0`$ and infinitely many common degrees $`n`$ at which every nonzero polynomial of degree at most $`n`$ with coefficients in the difference set of an alphabet has absolute value at least $`l_1^{Rn}`$ at the corresponding ratio. It asserts, for all finite $`q\gt1`$,

```math
 D_q(\eta_1*\eta_2)=\min(D_q(\eta_1)+D_q(\eta_2),1),
```

where $`D_q`$ is the lower dimension `lqDim`, defined with dyadic half-open intervals as in the written proof.

## Main theorems

**The invariant probability.** `existsUnique_parry`: for $`b\gt1`$ the measure `parry b` is a probability on $`[0,1]`$, absolutely continuous and invariant under `greedy b`, and it is the only one. This does not use the hypothesis.

**The parameter theorem.** Let $`0\lt r\lt1`$, let at least two maps $`t\mapsto rt+u_i`$ with distinct $`u_i`$ send $`[0,1]`$ into itself, and assume `ExpSep r u`. Here “almost every” refers to `ssLaw p r u` with `Weights p`. Let $`I`$ be an open interval. It need not lie in $`(0,1)`$.

- `parameter_theorem_variable_base`: let $`b`$ be continuously differentiable on $`I`$ with values above 1 and nowhere zero derivative, and let $`f`$ be continuously differentiable and nondecreasing on $`b(I)`$ with values in $`(0,1]`$. For almost every $`t\in I`$ the sequence $`T_{b(t)}^n(f(b(t)))`$ is equidistributed for $`P_{b(t)}`$.
- `parameter_theorem_fixed_base`: let $`b\gt1`$ be constant with $`\log b/\log r`$ irrational, and let $`x_0`$ be continuously differentiable on $`I`$ with nowhere zero derivative and values in $`[0,1]`$. For almost every $`t\in I`$ the sequence $`T_b^n(x_0(t))`$ is equidistributed for $`P_b`$.

**The Cantor case.** `cantor_self_normal`: for almost every $`t`$ for the Cantor probability, the base $`b=1+t`$ is above 1, the orbit of 1 is equidistributed for $`P_b`$, and every finite digit word $`w`$ occurs in the greedy expansion of 1 with limiting frequency $`P_b(I_w)`$. One null set serves all words. `ae_selfNormal` states the same result with `SelfNormal`, which has the wording of the definition in Bugeaud's book (Definitions 9.18 and 9.19).

**Lean excerpt**

```lean
theorem cantor_self_normal (hSh : ShmerkinConvolution) : ∀ᵐ t ∂cantorLaw, 1 < 1 + t ∧
    Equidistributes (fun n => (greedy (1 + t))^[n] 1) (parry (1 + t)) ∧
    ∀ w : List ℕ, Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter fun j =>
      (List.ofFn fun i : Fin w.length => ⌊(1 + t) * (greedy (1 + t))^[j - 1 + i] 1⌋₊) = w).card : ℝ)
        / N) atTop (𝓝 ((parry (1 + t)).real (cyl (1 + t) w)))
```

`tendsto_freq` is the passage from equidistribution to word frequencies for any base and starting point, and `parry_frontier_cyl` shows that the boundary of a cylinder is null. Neither uses the hypothesis.

**The fixed-base theorem.** `rigidity`, in [the rigidity module](../../lean/Conjectures/BugeaudCantorSelfNormal/Rigidity.lean): let $`\log b/\log r`$ be irrational, and let $`\nu`$ be a `greedy b`-invariant probability on $`[0,1]`$ that is absolutely continuous with respect to a mixture of the images of the self-similar probability under $`y\mapsto ay+t`$ whose mixing measure gives no mass to $`a=0`$. Then $`\nu=P_b`$. The Lean theorem does not need the similarities to preserve $`[0,1]`$.

## Intermediate statements

| Written statement | Lean | Uses the hypothesis |
| --- | --- | --- |
| Power bound for masses of intervals, (2) in both files | `exists_frostman` | no |
| Separation from disjoint first-level interiors | `expSep_of_disjoint` | no |
| Counting lemma for biased words | `counting_lemma` | no |
| Uniform bound (6) for neighbourhoods of translates | `hit_bound` | yes |
| Null exceptional set for all affine images | `avoid` | yes |
| Slope bounds (4) and the common modulus within branches | `Family.slope_mem`, `Family.affine_approx` | no |
| Gap property replacing the separation of the phase cuts, near each base where no finite word has value 1, and for a single base | `gap_nhds`, `gap_singleton` | no |
| Stopping rule (6) and length bounds (7) | `stop_spec`, `length_le`, `length_ge` | no |
| Survival probability of a given point | `hit_prob` | no |
| Moment recursion (9) and bounds (8) | `Setup.cond_moments`, `Setup.second_moment`, `Setup.ae_bounded_cnt` | no |
| Replacement by conditional laws (10) | `Setup.ae_forall_tendsto_obs` | no |
| Affine domination (11) | `Setup.cavg_le_branch` | no |
| Identification of the limits | `equidistributes_of_domination` | yes |

## Differences from the written argument

- The number of branches is the number of digit words realized on the parameter interval. The separation of the phase cuts is replaced by a gap property: points with three successively larger digit words of length $`L`$, for bases near the given one, span at least a fixed length.
- Decreasing families are reduced to nondecreasing ones by the reflection $`t\mapsto1-t`$.
- The averages of the martingale differences are controlled by second moments along the squares, in place of Kronecker's lemma.
- The delay $`L`$ is chosen with $`16p_L\le1`$, and `Setup.cond_moments` states (9) with the numerical bounds $`2+K_n/4`$ and $`8+K_n^2/2`$.
- The affine map on a branch is based at some point of the branch, not at its midpoint.
