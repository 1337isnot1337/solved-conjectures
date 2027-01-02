import Conjectures.RelayInitialSlope.Concave
import Conjectures.RelayInitialSlope.Examples
import Conjectures.RelayInitialSlope.TwoAuxMax
import Conjectures.RelayInitialSlope.Extra

/-!
# Relay channels: initial slope and exponential converse

The source is `results/relay-initial-slope` (`PROOF.md`, `EXPONENT.md`, `TWO-AUXILIARIES.md`).

Alphabets are finite and entropies are in bits. `RelayCode` is a block code with a strictly causal
relay and a pipe index computed after the block, `RelayCode.success` is its average probability of
correct decoding, and `capacity W V R` is the average-error capacity when the destination sees `W`, the
relay sees `V` independently given the input, and the pipe carries `R` bits per use.

* `unit_slope_iff`: if `V` is a stochastic degradation of `W`, the capacity has right derivative one at
  zero exactly when `UnitSlopeTest` holds. `unitSlopeTest_iff_edges` is its linear form.
* `strict_converse`: otherwise `capacity W V R ≤ C + s R` for some `s < 1` and every `R ≥ 0`, and codes
  above this line have exponentially small success probability.
* `capacity_concaveOn`, `exists_initial_slope`, `initial_slope_lt_one`: the capacity is concave in `R`,
  its right derivative at zero exists, and it is less than one when the test fails.
* `block_loss`, `block_gain`, `exists_compare`, `exists_six`, `block_converse`, `bias_inequality`,
  `dv_mix_le_alt`, `reportCost_mix_ge_pos`: the numbered inequalities (3) to (10) of `PROOF.md`.
  `reportCost_mix_ge` is a one-level form of (10).
* `bsc_capacity_le`, `bsc_decay`, `bsc_example`, `bsc_unit_slope_iff`: binary symmetric channels.
* `identical_positive_unit_slope`, `bec_unit_slope`, `noiseless_capacity`, `two_not_unit_slope`,
  `two_coin_unit_slope`, `unit_slope_of_lt`: the other examples.
* `success_le`, `exponent_isLeast`, `threshold_isGreatest`, `exponent_pos_iff`: the one-auxiliary
  exponent for every finite relay channel.
* `RelayCode.rate_le_twoAux`, `exists_success_le_two_rpow`: the converse at the two-auxiliary bound.
  `twoAux_isGreatest` shows that this bound is an attained maximum, and
  `exists_uniform_success_le_two_rpow` chooses the exponent from the output alphabet sizes and the gap.
* `capacity_eq_zero`, `coinRow_unit_slope`, `exists_H_eq_fmax`: the edge cases of the audit and attainment of `fmax`.
-/
