import Conjectures.CillerueloQuasiSidon.PrefixCount
import Conjectures.CillerueloQuasiSidon.RolesAlgebra
import Conjectures.CillerueloQuasiSidon.RolesRank
import Conjectures.CillerueloQuasiSidon.RolesOrbits
import Conjectures.CillerueloQuasiSidon.WordDecoding
import Conjectures.CillerueloQuasiSidon.RolesFinal
import Conjectures.CillerueloQuasiSidon.PlaneProjection
import Conjectures.CillerueloQuasiSidon.PlaneStage
import Conjectures.CillerueloQuasiSidon.LabelPositions
import Conjectures.CillerueloQuasiSidon.PlaneBoundary
import Conjectures.CillerueloQuasiSidon.TauAvoid
import Conjectures.CillerueloQuasiSidon.CompatibleSublists
import Conjectures.CillerueloQuasiSidon.Options
import Conjectures.CillerueloQuasiSidon.Transition
import Conjectures.CillerueloQuasiSidon.Kloosterman
import Conjectures.CillerueloQuasiSidon.RandomShifts
import Conjectures.CillerueloQuasiSidon.TauChoice
import Conjectures.CillerueloQuasiSidon.ManyPrimes
import Conjectures.CillerueloQuasiSidon.PackedTriples
import Conjectures.CillerueloQuasiSidon.Levels
import Conjectures.CillerueloQuasiSidon.Stages
import Conjectures.CillerueloQuasiSidon.SeparatedPrimes
import Conjectures.CillerueloQuasiSidon.TransitionTau
import Conjectures.CillerueloQuasiSidon.CrossDecode
import Conjectures.CillerueloQuasiSidon.Packing
import Conjectures.CillerueloQuasiSidon.StageUpper
import Conjectures.CillerueloQuasiSidon.PairCount
import Conjectures.CillerueloQuasiSidon.StageInject
import Conjectures.CillerueloQuasiSidon.Equidistribution
import Conjectures.CillerueloQuasiSidon.PlaneOffsets
import Conjectures.CillerueloQuasiSidon.InsertionSteps
import Conjectures.CillerueloQuasiSidon.CrossArith
import Conjectures.CillerueloQuasiSidon.CrossInject
import Conjectures.CillerueloQuasiSidon.LowerLayout
import Conjectures.CillerueloQuasiSidon.StageMarks
import Conjectures.CillerueloQuasiSidon.CrossLayout
import Conjectures.CillerueloQuasiSidon.CrossBelow
import Conjectures.CillerueloQuasiSidon.StageCrs
import Conjectures.CillerueloQuasiSidon.StageInj
import Conjectures.CillerueloQuasiSidon.StageGeneration
import Conjectures.CillerueloQuasiSidon.StageLine
import Conjectures.CillerueloQuasiSidon.StageInsertion
import Conjectures.CillerueloQuasiSidon.StageLines
import Conjectures.CillerueloQuasiSidon.StageLineGeneration
import Conjectures.CillerueloQuasiSidon.CrossSwitch
import Conjectures.CillerueloQuasiSidon.StageInsertionChain
import Conjectures.CillerueloQuasiSidon.StageExists
import Conjectures.CillerueloQuasiSidon.BoundaryArith
import Conjectures.CillerueloQuasiSidon.StageCross
import Conjectures.CillerueloQuasiSidon.StageSeq
import Conjectures.CillerueloQuasiSidon.Approx
import Conjectures.CillerueloQuasiSidon.StageSwitch
import Conjectures.CillerueloQuasiSidon.StagePlaneChange
import Conjectures.CillerueloQuasiSidon.StagePlaneInsertion
import Conjectures.CillerueloQuasiSidon.StageOptions
import Conjectures.CillerueloQuasiSidon.ConsolidationLists
import Conjectures.CillerueloQuasiSidon.StageOptPos
import Conjectures.CillerueloQuasiSidon.OptionPairs
import Conjectures.CillerueloQuasiSidon.StageOptions2
import Conjectures.CillerueloQuasiSidon.ConsolidationParams
import Conjectures.CillerueloQuasiSidon.OptionAssignment
import Conjectures.CillerueloQuasiSidon.StageAppend
import Conjectures.CillerueloQuasiSidon.StageAppendAuto
import Conjectures.CillerueloQuasiSidon.PackedLayout
import Conjectures.CillerueloQuasiSidon.OldStageArith
import Conjectures.CillerueloQuasiSidon.OldStage
import Conjectures.CillerueloQuasiSidon.StageKeyBoundary
import Conjectures.CillerueloQuasiSidon.ConsolidationDecode
import Conjectures.CillerueloQuasiSidon.ConsolidationBoundary
import Conjectures.CillerueloQuasiSidon.ConsolidationRadix
import Conjectures.CillerueloQuasiSidon.ConsolidationNumerics
import Conjectures.CillerueloQuasiSidon.ConsolidationLeaveDecode
import Conjectures.CillerueloQuasiSidon.StageSwapLabel
import Conjectures.CillerueloQuasiSidon.StageTwoLeave
import Conjectures.CillerueloQuasiSidon.StageTwoLabel
import Conjectures.CillerueloQuasiSidon.StageSwap
import Conjectures.CillerueloQuasiSidon.StagePlaneLine
import Conjectures.CillerueloQuasiSidon.StageSchedule
import Conjectures.CillerueloQuasiSidon.StageLineReady
import Conjectures.CillerueloQuasiSidon.StagePlaneBoundaryData
import Conjectures.CillerueloQuasiSidon.StageTwoLines
import Conjectures.CillerueloQuasiSidon.StageLineInsLayout
import Conjectures.CillerueloQuasiSidon.StageLineInsBase
import Conjectures.CillerueloQuasiSidon.StageLineInsertion
import Conjectures.CillerueloQuasiSidon.StageLineInsData
import Conjectures.CillerueloQuasiSidon.StageTwoLineLayout
import Conjectures.CillerueloQuasiSidon.StageTwoLineStage
import Conjectures.CillerueloQuasiSidon.StageLineTargetBoundary
import Conjectures.CillerueloQuasiSidon.StageSecPlane
import Conjectures.CillerueloQuasiSidon.StageSwapGen
import Conjectures.CillerueloQuasiSidon.StageSwap02Layout
import Conjectures.CillerueloQuasiSidon.StageSwapSec
import Conjectures.CillerueloQuasiSidon.StageTwoLabelStage
import Conjectures.CillerueloQuasiSidon.StageTwoLabelExists
import Conjectures.CillerueloQuasiSidon.StageLineTwoLabel
import Conjectures.CillerueloQuasiSidon.StageLineTwoLabelPath
import Conjectures.CillerueloQuasiSidon.StageTwoLeaveFive
import Conjectures.CillerueloQuasiSidon.StageSwapLab
import Conjectures.CillerueloQuasiSidon.StageLeaveStage
import Conjectures.CillerueloQuasiSidon.StageLeaveExists
import Conjectures.CillerueloQuasiSidon.StageLeaveArith
import Conjectures.CillerueloQuasiSidon.StageLeavePath
import Conjectures.CillerueloQuasiSidon.StageSame
import Conjectures.CillerueloQuasiSidon.StageSameArith
import Conjectures.CillerueloQuasiSidon.StageSameLink
import Conjectures.CillerueloQuasiSidon.StageSamePath
import Conjectures.CillerueloQuasiSidon.StageFill
import Conjectures.CillerueloQuasiSidon.StageSameOpt
import Conjectures.CillerueloQuasiSidon.StageSameLinkOpt
import Conjectures.CillerueloQuasiSidon.StageOptify
import Conjectures.CillerueloQuasiSidon.StageLeaveOpt
import Conjectures.CillerueloQuasiSidon.StageSecOpt
import Conjectures.CillerueloQuasiSidon.StageKeyBoundaryC
import Conjectures.CillerueloQuasiSidon.StageSameKey
import Conjectures.CillerueloQuasiSidon.StageSwitchOpt
import Conjectures.CillerueloQuasiSidon.StagePlaneBoundaryOpt
import Conjectures.CillerueloQuasiSidon.StagePlaneLineOpt
import Conjectures.CillerueloQuasiSidon.StageOptLayout
import Conjectures.CillerueloQuasiSidon.StagePlaneInsertionOpt
import Conjectures.CillerueloQuasiSidon.StageLineOpt
import Conjectures.CillerueloQuasiSidon.StageSwapOpt
import Conjectures.CillerueloQuasiSidon.StageSwapFive
import Conjectures.CillerueloQuasiSidon.StageSwitchFive
import Conjectures.CillerueloQuasiSidon.StageSecOptBase
import Conjectures.CillerueloQuasiSidon.StageLineReadyOpt
import Conjectures.CillerueloQuasiSidon.StageChangeOptAux
import Conjectures.CillerueloQuasiSidon.StageGenNumericsOpt
import Conjectures.CillerueloQuasiSidon.StagePlaneChangeOpt
import Conjectures.CillerueloQuasiSidon.StageTwoLeaveFiveOpt
import Conjectures.CillerueloQuasiSidon.StageTwoLinesOpt
import Conjectures.CillerueloQuasiSidon.StageTwoLabelOpt
import Conjectures.CillerueloQuasiSidon.StageLineInsOptLayout
import Conjectures.CillerueloQuasiSidon.StageLineInsOpt
import Conjectures.CillerueloQuasiSidon.StageLineBaseOpt
import Conjectures.CillerueloQuasiSidon.StageTwoLineOptStage
import Conjectures.CillerueloQuasiSidon.StageLineInsPairOpt
import Conjectures.CillerueloQuasiSidon.StageLineTargetOpt
import Conjectures.CillerueloQuasiSidon.StageLineOlderOpt
import Conjectures.CillerueloQuasiSidon.StageLinePathOpt
import Conjectures.CillerueloQuasiSidon.StageLineTwoLabelOpt
import Conjectures.CillerueloQuasiSidon.StageLineTwoLabelPathOpt
import Conjectures.CillerueloQuasiSidon.StageLeaveExistsOpt
import Conjectures.CillerueloQuasiSidon.StageLeaveArithOpt
import Conjectures.CillerueloQuasiSidon.StageLeavePathOpt
import Conjectures.CillerueloQuasiSidon.StageSamePathOpt
import Conjectures.CillerueloQuasiSidon.StageCoreOpt
import Conjectures.CillerueloQuasiSidon.StageReadyOpt
import Conjectures.CillerueloQuasiSidon.StageOlderOpt
import Conjectures.CillerueloQuasiSidon.StageReadyOptInj
import Conjectures.CillerueloQuasiSidon.StageTargetOpt
import Conjectures.CillerueloQuasiSidon.StageReadyPathOpt
import Conjectures.CillerueloQuasiSidon.StageBridgeOpt
import Conjectures.CillerueloQuasiSidon.StagePlanePathOpt
import Conjectures.CillerueloQuasiSidon.StageLinePath
import Conjectures.CillerueloQuasiSidon.StageRedig
import Conjectures.CillerueloQuasiSidon.StageLeavePer
import Conjectures.CillerueloQuasiSidon.StageSameLinkPer
import Conjectures.CillerueloQuasiSidon.StageSamePathPer
import Conjectures.CillerueloQuasiSidon.StageConsolidationInj
import Conjectures.CillerueloQuasiSidon.StageSecPlaneEps
import Conjectures.CillerueloQuasiSidon.StageBdNumerics
import Conjectures.CillerueloQuasiSidon.StageBoundaryFuns
import Conjectures.CillerueloQuasiSidon.StageJunction
import Conjectures.CillerueloQuasiSidon.StageFiber
import Conjectures.CillerueloQuasiSidon.StageGenLast
import Conjectures.CillerueloQuasiSidon.StagePlanePathWait
import Conjectures.CillerueloQuasiSidon.StageGenStep
import Conjectures.CillerueloQuasiSidon.StageGenFree
import Conjectures.CillerueloQuasiSidon.StageCycle
import Conjectures.CillerueloQuasiSidon.StageCycleSched
import Conjectures.CillerueloQuasiSidon.StageCycleNum
import Conjectures.CillerueloQuasiSidon.StageCycleFam
import Conjectures.CillerueloQuasiSidon.StageCycleData

/-!
# Cilleruelo's infinite quasi-sum-Sidon question: partial formalization

The goal (`CillerueloQuasiSidon.Goal`, the restated mission
`Prove2MeQuasiSumSidon.quadratic_growth`) asks for a strictly increasing sequence of positive
integers with `a i ≤ C (i+1)^2` and `|A_N + A_N| / N^2 → 1/2`.

This module proves the goal: `goal_proved` (in `StageCycleData`) is `CycleData.goal` for the data
`cycleData` of explicit parameter sequences (`GenCur.Valid`, `GenCur.exists_free`,
`GenCur.valid_next`, `exists_start`). The earlier parts of the module are:

* the reduction of the goal to the window property of a level structure (`goal_of_window`,
  from `PrefixCount`), which does not depend on the construction;
* the two top layers of the assembly: the goal for the increasing enumeration of any
  `LevelFamily` (`goal_of_levels`, in `Levels`), and a `LevelFamily` from any `StageFamily`, the
  stage structure of the README with marks `4 y + (s mod 2)` and retained pairs from one stage
  or two consecutive stages (`goal_of_stages`, in `Stages`). What remains is to construct a
  `StageFamily`;
* the finite coding lemma of roles.md (`roles_coding_lemma`, in `RolesFinal`), assembled from
  the field identities, orbit counts and rank step (`RolesAlgebra`, `RolesOrbits`, `RolesRank`),
  the binary codes (`RolesBinary`), the plane components (`RolesPlane`), the tags
  (`RolesTags`), the guard-digit packing (`RolesPack`) and the code group (`RolesCode`);
* the decoding of two words from their sum and the two masked binary fractions in planes.md
  (`WordDecoding`);
* the simultaneous-projection property of the plane in planes.md, with explicit directions
  (`simultaneous_projection`, in `PlaneProjection`);
* the decoding of a pair of marks inside one stage from the coordinates of their sum in the
  plane (`stage_pair_decode`, in `PlaneStage`), with the offsets (`stage_offset`) and the
  recovery of the travel parameters (`travel_recover`);
* the algebraic decoding rules of the lower positions in positions.md: label pairs, lines with
  label points, two lines, and progression families (`LabelPositions`);
* the decoding in the plane at a change of stage, with a common active plane
  (`plane_boundary_decode`) and at a change of active plane (`plane_switch_decode`), in
  `PlaneBoundary`;
* from joins.md: the greedy choice of the numbers `τ` and the budget of avoided lengths
  (`exists_tau`, `avoid_budget`, in `TauAvoid`), the decoding of the old summand from the
  separation condition (`transition_same_word`, `transition_one_conflict`) and the pairwise
  coprime steps (`steps_coprime`), in `Transition`, and the elementary Kloosterman bound with
  exponent `3/4` (`kloosterman_fourth_moment`, `kloosterman_bound`, in `Kloosterman`);
* from joins.md: the random shifts with the bound `100 (4^m / 2^W + W)` on the number of
  neighbouring words (`exists_shifts`, in `RandomShifts`, from the exponential moment
  `sum_two_pow_card_le` and the union bound `exists_good_assignment`), and the choice of
  `τ` with such a bound as a hypothesis (`exists_tau_of_word_bound`, in `TauChoice`);
* from positions.md: the difference counts of options and lines (`card_option_diff`,
  `card_line_diff`, `card_line_diff_diff`), the count of bad multipliers and the consolidation
  step with compatible sublists (`card_bad_multipliers`, `exists_consolidation`, in `Options`,
  using `exists_biclique` and `exists_compatible_sublists` from `CompatibleSublists`), and the
  bound for the differences of packed triples (`card_triple_diff`, in `PackedTriples`);
* in place of the prime number theorem used in joins.md and positions.md: at least `k` primes in
  `(N, 4N]` for all large `N`, and at least `N / log (4N)` of them for `N ≥ 10^8`, from
  Chebyshev's bounds (`many_primes`, `primes_mul_log_ge`, in `ManyPrimes`);
* a replacement for the equidistribution step of joins.md: at an insertion, new prime steps
  satisfying the separation condition for all old steps, by counting prime divisors
  (`card_not_separated_le`, `exists_separated_primes`, in `SeparatedPrimes`);
* the numbers `τ` of one pair of labels at a transition, with the two hypotheses of
  `exists_tau_of_word_bound` derived from `transition_same_word`, `transition_one_conflict` and
  the neighbour bound of `exists_shifts` (`exists_tau_of_neighbors`, in `TransitionTau`);
* the decoding of the upper part of a pair at a change of stage: the new word by division, then
  the old input and the line parameter from the observation modulo `Q` and the plane reading of
  `τ`, then the new index (`cross_input_decode`, `cross_decode`, in `CrossDecode`);
* the mixed-radix packing of positions without carries (`pack_inj`, `pack_add_digits`, in
  `Packing`), and inside one stage the word sum by division and the progression indices from
  coprime steps (`word_sum_decode`, `index_decode`, in `StageUpper`);
* the count of discarded pairs through uniformly distributed coordinates, used in "All prefixes"
  of the README (`card_bad_le_of_uniform`, in `PairCount`);
* the injectivity of the sum on the retained pairs of one stage, for marks
  `U₂ (A_q w + a_i x + c_{i,w}) + lower` with abstract lower parts whose decoding is a hypothesis:
  `split_sum`, then the word sum, the coding lemma through `stage_pair_decode`, the indices and
  the travel parameters (`instage_inj`, in `StageInject`);
* the equidistribution of `μ (α k + β)⁻¹` in intervals of `𝔽_b` with error
  `3 (2 + log b)² b^{3/4}`, by completing the sums and the Kloosterman bound
  (`card_inv_interval_le`, in `Equidistribution`);
* the offsets of a mark in the coordinates of a pair of labels, from the simultaneous projection
  (`exists_plane_offsets`, in `PlaneOffsets`);
* the choice of steps at an insertion: for every large `A`, steps `1 + L (z + i)` in `[A, 2A]`,
  pairwise coprime, invertible and separated modulo `F² b_j` for given primes `b_j` and difference
  sets `E_j` (`exists_insertion_steps`, from `exists_steps_insertion`, in `InsertionSteps`);
* the arithmetic at a change of stage: the listing of the new inputs, the random shifts of the old
  labels and the numbers `τ` with their separation (`exists_input_enum`, `exists_shifts_tau`, in
  `CrossArith`);
* the injectivity of the sum of an older and a younger mark at a change of stage, for a common
  active plane and abstract lower parts (`cross_inj`, in `CrossInject`);
* the decoding of the lower positions of a mark from the lower value, with the packing of the
  label points and the lower digits (`lower_decode`, in `LowerLayout`).
* the concrete marks of one stage (`Stage`, `Stage.marks`, `Stage.val`, in `StageMarks`): for every
  `Stage` (a record of the parameters with their arithmetic properties) the marks lie in
  `[4^{h+a}, 4^{h+a+1})` (`val_range`), have distinct values (`val_inj`), are about `2^{h+a}` many
  (`card_marks_ge`, `card_marks_le`), the sum of the values is injective on the retained pairs
  (`val_sum_inj`, by `instage_inj` with the lower hypotheses `hHL`, `hHR` proved from the packed
  layout), and a proportion at most `frac = 1/n + [S ≠ 1]/S + η + 2ε` of the pairs of two levels
  is discarded (`card_nonRet_le`);
* the goal from a sequence of such stages with a relation `Crs` for consecutive stages
  (`StageSeq`, `goal_of_stageSeq`, in `StageSeq`): the `StageFamily` of a `StageSeq`
  (`StageSeq.toStageFamily`) is constructed, with all its fields proved;
* concrete stages of one generation (three lower positions, a class of `n` labels in `[0, p)`,
  one secondary label): for a width, an accuracy and an odd prime `p` there are a plane prime `P`,
  a code and directions such that for every class of labels, bound on the shifts and every large
  first level a `Stage` with all arithmetic fields exists, with the offsets towards the labels of
  the younger and the older neighbouring class (`exists_stage`, in `StageExists`), with canonical
  prime steps (`stepFun`) so that a stage does not depend on its successor;
* the arithmetic of an ordinary boundary between two such stages: shifts bounded as `exists_stage`
  requires, the enumeration of the old inputs and the numbers `τ` with their separation, from
  `exists_shifts_tau`, and the side conditions for all large `h` (`exists_boundary_data`,
  `boundary_hyps_large`, in `BoundaryArith`);
* the bridge from the marks of such a stage to `cross_inj`: the lower part of a mark as
  `lowerOf` and its value in the forms `oldVal` and `newVal` (`Stage.lower_eq`,
  `Stage.val_eq_oldVal`, `Stage.val_eq_newVal`, in `StageCross`);
* the injectivity of the sum at a change of stage for the concrete two-position lower layout, with
  the labels of the older and the younger marks in disjoint classes and an arbitrary upper part
  (`F₂`, inserted digit `r`): `cross_inj_layout`, in `CrossLayout`, which discharges `hCL` and
  `hCR` of `cross_inj` by `lower_decode` and `classes_of_unordered`;
* the word-scale bound `hbelow` of an ordinary boundary (`below_arith`, in `CrossBelow`) and the
  retained pairs `Stage.Crs` of two consecutive stages with `crs_valid` and a zero count of discarded
  pairs in the range of `crs_bad` (`StageCrs`); `exists_stage` now also exports the independence of
  the directions of all labels below `p`.

* the injectivity of the sum on `Stage.Crs` for two consecutive stages (`Stage.crs_inj`, in
  `StageInj`) and an infinite chain of such stages with fixed `W`, `n`, `ε`
  (`exists_generation`, in `StageGeneration`).

* injectivity at a change of stage with factor `F₂` and an inserted digit for `Stage` records
  (`Stage.crs_inj_of`), and the appending of an inactive line position to a stage (`Stage.addLine`,
  `YoungerStage.addLine`, in `StageLine`).

* the insertion boundary with its arithmetic, unconditionally (`exists_insertion_boundary`, in
  `StageInsertion`): steps from `exists_insertion_steps`, shifts and `τ` from `exists_shifts_tau`
  with `S i = lineSet L i`, the word-scale bound with `F₂ = 4 L²`, and injectivity of the sum on
  `Stage.Crs`.

* the general lower layout in `cross_inj_layout` (`T` positions, further digits `oth` decoded by
  `hdec`), `OlderStage`/`YoungerStage` for it, `Stage.crs_inj_prime`, and the ordinary boundary
  between two stages that both carry a line position (`Stage.crs_inj_lines`, `LineLayout`,
  `addLine_lineLayout`, in `StageLines`; the slopes are the global labels, so the line digits of
  two stages of disjoint classes are decoded by `lineDigit_add_decode`).

* a chain of line stages of one generation (`exists_line_generation`, in `StageLineGeneration`).
* the insertion boundary joined to the chain of line stages: an older stage followed by an infinite
  chain of line stages with injectivity on `Stage.Crs` of every consecutive pair
  (`exists_insertion_line_chain`, in `StageInsertionChain`).
* injectivity at a change of active plane, for abstract lower parts and for the packed layout with
  two plane positions (`cross_inj_switch`, `cross_inj_switch_layout`, in `CrossSwitch`).
* the same for `Stage` records (`Stage.crs_inj_switch`, in `StageSwitch`), and builders of stages
  satisfying its two stage hypotheses (`SwitchOld.addPlaneLine`, `SwitchNew.swapPlane`, in
  `StagePlaneLine`).
* injectivity is unchanged by exchanging the positions `1` and `3` (`Stage.crs_inj_swapPlane`, in
  `StageSwap`), so a boundary between stages with the active plane at position `3` is proved on the
  stages before the exchange.
* a concrete change of generation plane, unconditionally (`exists_plane_generation`, in
  `StagePlaneChange`): stages `r`, `s`, `t`, `u` with `r`, `s` in one plane and `t`, `u` in a plane
  of a larger prime, with steps, shifts and `τ`, and injectivity on the retained pairs of the
  insertion of the line of the new plane `(r, s)` (`exists_plane_insertion`, in
  `StagePlaneInsertion`), of the change of plane `(s, t)` and of `(t, u)`.
* stages with two label positions (`exists_sec_stage`, in `StageExists`) and the boundary from a
  line stage into such a stage, and the boundary out of it into a stage of the second label prime
  (`exists_two_label_boundaries`, in `StageTwoLabel`, with `Stage.crs_inj_leave` in `StageTwoLeave`
  and `Stage.swapLabel` in `StageSwapLabel`), and the first of these two boundaries for stages
  with a further line of the old plane below the secondary position (`crs_inj_two_label`, in
  `StageTwoLines`, for given stages of the layouts `TwoLineLayout` and `TwoLabelLayout`).

**Proved partial result** (`approx_goal`, in `Approx`): for every `δ > 0` there is a strictly
increasing sequence of positive integers with `a_i ≤ C (i+1)²` and `|A_N+A_N| ≥ (1/2 - δ) N²` for
all large `N`; the sequence and `C` depend on `δ`. It comes from the chain of `exists_generation`
with fixed large parameters. It is not the goal, where one sequence has density tending to `1/2`.

What remains is to construct a `StageSeq`. The chain of `exists_generation` is not one: `wide` needs
widths tending to infinity and `small` needs `frac = 1 / n + 2 ε` tending to zero. Missing are the
consolidation as concrete stages, stages with options, the joining of the line, change of
plane, two-label and consolidation steps into one generation, and the schedule. The four stages of
`exists_plane_generation` and the three stages of `exists_two_label_boundaries` are not connected to each other
or to the chains above. The boundary from an ordinary
stage into the older stage of the insertion of a line of labels is proved in
`exists_insertion_line_chain`.
-/

open Filter Topology Finset

namespace CillerueloQuasiSidon

/-- **Reduction of the goal.** Suppose `a` is strictly increasing and positive, has quadratic
growth, and has a level function `lev` such that
* (`hdens`) for all `N ≥ 1` and `J`, at most `C N / 2^J` of the first `N` indices have level
  more than `J` below `lev (N - 1)`, and
* (`hwin`) for each fixed `J` and `ε > 0`, for all large `N`, the unordered pairs of indices
  below `N` with level at least `lev (N - 1) - J`, outside at most `ε N^2` exceptional pairs,
  have distinct sums.

Then the goal holds. -/
theorem goal_of_window (a : ℕ → ℕ) (lev : ℕ → ℕ) (C : ℝ)
    (hmono : StrictMono a) (hpos : ∀ i, 0 < a i)
    (hgrowth : ∃ K : ℕ, ∀ i, a i ≤ K * (i + 1) ^ 2)
    (hdens : ∀ J N : ℕ, 1 ≤ N →
      (((range N).filter fun i => lev i + J < lev (N - 1)).card : ℝ) ≤ C * N / 2 ^ J)
    (hwin : ∀ J : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∃ B : Finset (Sym2 ℕ),
      (B.card : ℝ) ≤ ε * (N : ℝ) ^ 2 ∧
      Set.InjOn (pairSum a)
        ↑(((range N).filter fun i => lev (N - 1) ≤ lev i + J).sym2 \ B)) :
    Goal :=
  ⟨a, hmono, hpos, hgrowth, tendsto_of_window a lev C hdens hwin⟩

end CillerueloQuasiSidon
