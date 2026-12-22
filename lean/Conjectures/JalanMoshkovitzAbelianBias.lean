import Conjectures.JalanMoshkovitzConstantBias
import Conjectures.JalanMoshkovitzEnumeration
import Conjectures.JalanMoshkovitzLayers
import Conjectures.JalanMoshkovitzRegisters
import Conjectures.JalanMoshkovitzAmplification

/-!
# Jalan–Moshkovitz: Logarithmic-Size Abelian Epsilon-Biased Spaces & Amplification

Umbrella entry point importing the complete modular Lean 4 formalization of
`results/jalan-moshkovitz-abelian-bias/`:

- **Part I — Complete Unconditional Constant-Bias Main Theorem (`construction.md`, `encoder.md`,
  `lossless.md`, `README.md`)**:
  - `Conjectures.JalanMoshkovitzCore`
  - `Conjectures.JalanMoshkovitzScalar`
  - `Conjectures.JalanMoshkovitzMargulis`
  - `Conjectures.JalanMoshkovitzLossless`
  - `Conjectures.JalanMoshkovitzEncoder`
  - `Conjectures.JalanMoshkovitzGroups`
  - `Conjectures.JalanMoshkovitzConstantBias`
    (`jalan_moshkovitz_constant_bias`, `jalan_moshkovitz_constant_bias_product`,
     `generates_of_bias_lt_one`, `log_lower_bound`)

- **Part II — Variable-Error Amplification Components (`enumeration.md`, `layers.md`,
  `registers.md`, `amplification.md`)**:
  - `Conjectures.JalanMoshkovitzEnumeration` (`exists_small_group_symmetric_subset`)
  - `Conjectures.JalanMoshkovitzLayers`
    (`exists_independent_block_partition`, `layers_block_translation_bias`)
  - `Conjectures.JalanMoshkovitzRegisters`
    (`spectral_bound_of_trace_asymptotic`, `two_step_nonbacktracking_eigenvalue_le`,
     `subgroup_eq_top_of_surj_simple_distinct_card`,
     `IntQuat.eq_or_neg_of_proportional_toMat`)
  - `Conjectures.JalanMoshkovitzAmplification`
    (`regSchedule_sublist_hasUniqueAdjPair`, `projExponent_ge`,
     `amplification_word_count_ineqs`, `exists_collision_free_assignment`,
     `amplification_symmetrize_bias`)
-/
