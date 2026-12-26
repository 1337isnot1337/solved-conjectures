# Lean formalization: complete

The [theorem of this result](README.md) is formalized and kernel-checked in Lean 4 with Mathlib. The statement is `CillerueloQuasiSidon.Goal`, the restatement of the mission statement `Prove2MeQuasiSumSidon.quadratic_growth`, and the theorem is `CillerueloQuasiSidon.goal_proved : Goal`.

* [Lean entry module](../../lean/Conjectures/CillerueloQuasiSidon.lean), which imports every file of the development.
* [Folder of the development](../../lean/Conjectures/CillerueloQuasiSidon/).
* [Written proof](README.md), with the parts [roles.md](roles.md), [planes.md](planes.md), [joins.md](joins.md) and [positions.md](positions.md), and the [review notes](REVIEW.md).

## The statement

The sums of the first $`N`$ terms are defined in [PrefixCount](../../lean/Conjectures/CillerueloQuasiSidon/PrefixCount.lean).

**Lean excerpt**

```lean
def prefixSums (a : ℕ → ℕ) (N : ℕ) : Finset ℕ :=
  ((Finset.range N) ×ˢ (Finset.range N)).image fun p => a p.1 + a p.2

def Goal : Prop :=
  ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
    (∃ C : ℕ, ∀ i, a i ≤ C * (i + 1) ^ 2) ∧
    Tendsto (fun N : ℕ => ((prefixSums a N).card : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ))
```

The final theorem is in [StageCycleData](../../lean/Conjectures/CillerueloQuasiSidon/StageCycleData.lean).

**Lean excerpt**

```lean
theorem goal_proved : Goal := cycleData.goal
```

In words: there is a strictly increasing sequence $`a_0\lt a_1\lt\cdots`$ of positive integers and a natural number $`C`$ with $`a_i\le C(i+1)^2`$ for all $`i`$, such that, writing $`A_N=\{a_i:i\lt N\}`$,

```math
\frac{\lvert A_N+A_N\rvert}{N^2}\longrightarrow\frac12\qquad(N\to\infty).
```

**Indexing.** Lean indices start at $`0`$. The $`N`$-th set of the written proof, with $`N`$ terms, is `Finset.range N`, so `prefixSums a N` is the set of the sums $`a_i+a_j`$ with $`i,j\lt N`$, and the bound $`a_i\le C(i+1)^2`$ is the bound $`a_N=O(N^2)`$ for the term of position $`N=i+1`$ in 1-based counting.

**Axioms and hypotheses.** The file ends with `#print axioms CillerueloQuasiSidon.goal_proved`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no custom axiom and no native-computation axiom. The theorem has no hypotheses: no external theorem is assumed, no published result is taken as an unproved hypothesis, and the development does not use the prime number theorem (see `many_primes` below), any assumed theorem, or the standing assumption of the repository on $`\mathrm{VP}\ne\mathrm{VNP}`$. The last full rebuild of the package was green (4163 jobs).

## Architecture of the development

The files are listed in the order of the argument. Every name below is a declaration of the folder above.

1. **Counting reduction** ([PrefixCount](../../lean/Conjectures/CillerueloQuasiSidon/PrefixCount.lean)). `card_prefixSums_le` gives at most $`\binom{N+1}2`$ sums, and `card_prefixSums_ge` gives at least $`\binom{\lvert S\rvert+1}2-\lvert B\rvert`$ sums when the pair sum is injective on the unordered pairs from a set $`S`$ of indices outside a set $`B`$ of exceptional pairs. `tendsto_of_good_pairs` and its level form `tendsto_of_window` conclude the limit $`1/2`$ from a window condition on the levels, and `growth_of_levels` converts the level sizes into the bound $`a_i\le C(i+1)^2`$. This part does not depend on the construction.

2. **Levels and stages** ([Levels](../../lean/Conjectures/CillerueloQuasiSidon/Levels.lean), [Stages](../../lean/Conjectures/CillerueloQuasiSidon/Stages.lean)). A `LevelFamily` is a family of finite sets $`B_l\subset[\kappa4^l,\kappa4^{l+1})`$ of size comparable to $`2^l`$, with a relation `Good` on which the sum is injective and which fails for at most $`\varepsilon4^l`$ pairs between levels within a fixed window. `goal_of_levels` gives the goal from a `LevelFamily`. A `StageFamily` keeps only the pairs inside one stage or between two consecutive stages, using the residue modulo $`4`$ of the sum (`StageFamily.toLevelFamily`), and `goal_of_stages` gives the goal from a `StageFamily`. This is the passage "All prefixes" of the written proof.

3. **Role-separating code and algebra** ([RolesAlgebra](../../lean/Conjectures/CillerueloQuasiSidon/RolesAlgebra.lean), [RolesRank](../../lean/Conjectures/CillerueloQuasiSidon/RolesRank.lean), [RolesOrbits](../../lean/Conjectures/CillerueloQuasiSidon/RolesOrbits.lean), [RolesFinal](../../lean/Conjectures/CillerueloQuasiSidon/RolesFinal.lean), [WordDecoding](../../lean/Conjectures/CillerueloQuasiSidon/WordDecoding.lean)). The finite coding lemma of [roles.md](roles.md) is `roles_coding_lemma`, with the balancing step `balance` and the assembly `assemble`. The decoding of a pair of words from their sum is in `WordDecoding`.

4. **Planes and simultaneous approximation** ([PlaneProjection](../../lean/Conjectures/CillerueloQuasiSidon/PlaneProjection.lean), [PlaneStage](../../lean/Conjectures/CillerueloQuasiSidon/PlaneStage.lean), [LabelPositions](../../lean/Conjectures/CillerueloQuasiSidon/LabelPositions.lean), [PlaneBoundary](../../lean/Conjectures/CillerueloQuasiSidon/PlaneBoundary.lean)). The simultaneous projections of [planes.md](planes.md) are `simultaneous_projection`, and the decoding of a pair of marks at a change of plane is `plane_boundary_decode`.

5. **Joins and transitions** ([Transition](../../lean/Conjectures/CillerueloQuasiSidon/Transition.lean), [Kloosterman](../../lean/Conjectures/CillerueloQuasiSidon/Kloosterman.lean), [RandomShifts](../../lean/Conjectures/CillerueloQuasiSidon/RandomShifts.lean), [TauChoice](../../lean/Conjectures/CillerueloQuasiSidon/TauChoice.lean), [TransitionTau](../../lean/Conjectures/CillerueloQuasiSidon/TransitionTau.lean), [InsertionSteps](../../lean/Conjectures/CillerueloQuasiSidon/InsertionSteps.lean), [SeparatedPrimes](../../lean/Conjectures/CillerueloQuasiSidon/SeparatedPrimes.lean), [ManyPrimes](../../lean/Conjectures/CillerueloQuasiSidon/ManyPrimes.lean)). The deterministic part of the transition argument of [joins.md](joins.md) is `transition_same_word` and `transition_one_conflict`. The Kloosterman bound is `kloosterman_bound`, the random shifts are `exists_shifts`, the numbers $`\tau`$ are `exists_tau_of_neighbors`, and the choice of steps at an insertion is `exists_insertion_steps` (equidistribution) or `exists_separated_primes` (counting prime divisors). The written proof uses many primes in $`[N,2N]`$ from the prime number theorem, which the pinned Mathlib does not provide. `many_primes` gives them in $`(N,4N]`$ from Chebyshev-type bounds, at the cost of changing only constants.

6. **Positions and radices** ([Packing](../../lean/Conjectures/CillerueloQuasiSidon/Packing.lean), [StageUpper](../../lean/Conjectures/CillerueloQuasiSidon/StageUpper.lean), [CrossDecode](../../lean/Conjectures/CillerueloQuasiSidon/CrossDecode.lean), [CrossInject](../../lean/Conjectures/CillerueloQuasiSidon/CrossInject.lean), [LowerLayout](../../lean/Conjectures/CillerueloQuasiSidon/LowerLayout.lean), [StageMarks](../../lean/Conjectures/CillerueloQuasiSidon/StageMarks.lean), [StageInject](../../lean/Conjectures/CillerueloQuasiSidon/StageInject.lean)). `pack_inj` and `pack_add_digits` formalize the mixed-radix packing of [positions.md](positions.md), `word_sum_decode` and `index_decode` the decoding inside one stage, `cross_decode` and `cross_inj` the decoding and the injectivity of the sum at a change of stage, and `lower_decode` the decoding of the lower positions. A `Stage` is the structure of marks of one stage and `Stage.Crs` the relation of retained pairs between consecutive stages.

7. **Stage chains and insertions** ([StageSeq](../../lean/Conjectures/CillerueloQuasiSidon/StageSeq.lean), [StageInsertion](../../lean/Conjectures/CillerueloQuasiSidon/StageInsertion.lean), [StageInsertionChain](../../lean/Conjectures/CillerueloQuasiSidon/StageInsertionChain.lean), [Approx](../../lean/Conjectures/CillerueloQuasiSidon/Approx.lean)). A `StageSeq` is a chain of stages with the retained pairs of the written proof, and `goal_of_stageSeq` gives the goal from it. `exists_insertion_line_chain` builds an ordinary boundary, an insertion boundary and a chain of line stages. `approx_goal` is the weaker statement with density $`1/2-\delta`$, a different sequence for each $`\delta\gt0`$, used as a check of the assembly.

8. **Consolidation and the mirror layout `swap02`** ([Options](../../lean/Conjectures/CillerueloQuasiSidon/Options.lean), [CompatibleSublists](../../lean/Conjectures/CillerueloQuasiSidon/CompatibleSublists.lean), [ConsolidationLists](../../lean/Conjectures/CillerueloQuasiSidon/ConsolidationLists.lean), [ConsolidationDecode](../../lean/Conjectures/CillerueloQuasiSidon/ConsolidationDecode.lean), [ConsolidationBoundary](../../lean/Conjectures/CillerueloQuasiSidon/ConsolidationBoundary.lean), [ConsolidationRadix](../../lean/Conjectures/CillerueloQuasiSidon/ConsolidationRadix.lean), [StageKeyBoundaryC](../../lean/Conjectures/CillerueloQuasiSidon/StageKeyBoundaryC.lean)). The options position, the compatible sublists (`exists_biclique`, `exists_compatible_sublists`) and the consolidation of three positions into one (`exists_consolidation_lists`, `consolidation_dec`, `exists_consolidation_boundary`) formalize the consolidation step of [positions.md](positions.md). The consolidated position carries a radix incompatible with that of a stage with a fresh label, so the next generation is entered through the exchange of positions $`0`$ and $`2`$, written `swap02` (`Stage.Path0 C e u.swap02 w.swap02` in [StageGenLast](../../lean/Conjectures/CillerueloQuasiSidon/StageGenLast.lean)).

9. **The generation step and its stages** (files with the suffix `Opt` and `StageGen*`). Each generation is a path of stages with an options position from its first stage: `exists_optify_core`, `exists_plane_insertion_opt`, `exists_line_insertion_opt`, `exists_plane_generation_opt`, `exists_leave_path_opt`, `exists_same_path_opt` and `exists_last_path`. The theorem `generation_step` ([StageGenStep](../../lean/Conjectures/CillerueloQuasiSidon/StageGenStep.lean)) assembles them into one step from a state `GenCur` ([StageCycle](../../lean/Conjectures/CillerueloQuasiSidon/StageCycle.lean)) to a next state, with `GenCur.exists_next`.

10. **The cycle of generations** ([StageSchedule](../../lean/Conjectures/CillerueloQuasiSidon/StageSchedule.lean), [StageCycleSched](../../lean/Conjectures/CillerueloQuasiSidon/StageCycleSched.lean)). A `GenerationSchedule` (`goal_of_schedule`) is a statement about one generation at a time, built from composable paths by `GenerationSchedule.ofPaths`. `CycleData` packages a predicate `Valid` on states, a choice of parameters for the step and the proof that the step preserves `Valid`. `CycleData.goal` gives the goal by iterating the step, with `CycleData.schedule` as the schedule.

11. **Parameters of the cycle** ([StageCycleData](../../lean/Conjectures/CillerueloQuasiSidon/StageCycleData.lean), [StageCycleNum](../../lean/Conjectures/CillerueloQuasiSidon/StageCycleNum.lean), [StageBdNumerics](../../lean/Conjectures/CillerueloQuasiSidon/StageBdNumerics.lean)). The sequences of the generation $`e`$ are `epsSeq e = 1 / (16 (e + 1))`, `kk e = 64 (e + 1)` (option steps) and `totalP e = 13 * kk e + 8 * kk (e + 1)` (primes used). The state of generation $`e`$ satisfies `GenCur.Valid e`. The definition `cycleData : CycleData (1000000000 : ℝ) 0` has `start := exists_start`, `free` from `GenCur.exists_free` and `next` from `GenCur.valid_next`. The theorem `goal_proved` is `cycleData.goal`.

## Corrections found by the formalization

Making the intermediate statements precise in Lean showed two internal parameter inconsistencies between the formal interface of successive steps, which are not in the written proof and were repaired in the Lean statements:

* **Two size conditions on the labels that could not hold together.** In the interface of one generation, the conditions on the label positions, the plane and the number of labels (`ha'`, `hDD`, `hKS` and the bound `hK₃S`) together forced $`46L\le32L`$, so the interface was unsatisfiable. The condition `hK₃S` was relaxed to $`K_3n_3\le11(K'S)`$ in `GenFree` and in the generation, leave and same-path stages ([StageGenFree](../../lean/Conjectures/CillerueloQuasiSidon/StageGenFree.lean), [StageLeavePathOpt](../../lean/Conjectures/CillerueloQuasiSidon/StageLeavePathOpt.lean), [StageSamePathOpt](../../lean/Conjectures/CillerueloQuasiSidon/StageSamePathOpt.lean)). Only the proof of the bound `hVB` in `StageLeavePathOpt` used it, and it was rewritten.
* **The size of the next plane.** The condition of the consolidation on the plane prime of the next generation depends on the number of option steps of that generation, so `generation_step` could not give only $`P\lt P'`$. It now gives $`\max(P,B_d)\lt P'`$ for an extra free parameter `Bd` (`GenFree.Bd`, with `f.Bd < c'.P` in `GenCur.IsNext`), with `bd_numerics` as the numerical lemma.

Neither repair changes the written theorem or the claim of the written proof. They change only the parameters passed between the formal steps.

## Scope and limits

* The Lean development formalizes the theorem stated in [README.md](README.md) exactly as written above, in the form `Goal`. It does not formalize any statement beyond it.
* The written proof itself has had no independent human review. The Lean statement `Goal` was reviewed adversarially by an automated agent, which checked that it states the intended theorem (strict monotonicity, positivity, the quadratic bound with a natural-number constant for every $`i`$, and the limit of the ratio with the correct definition of the sums). This is not independent human review of either the statement or the proof. The kernel check removes the need to trust the written proof for the correctness of the theorem, not the need to read the statement.

## How to check

From the repository root, `scripts/verify_lean.sh` rebuilds the package, audits the project axioms and replays the kernel. To build only this development, run

```
cd lean && lake build Conjectures.CillerueloQuasiSidon
```

and read the output of `#print axioms CillerueloQuasiSidon.goal_proved`, which must list only `propext`, `Classical.choice` and `Quot.sound`. The summary row of this result is in [docs/lean-status.md](../../docs/lean-status.md).
