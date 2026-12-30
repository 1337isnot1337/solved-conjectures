import Conjectures.ErdosPurdyStrausAreas.Classes
import Conjectures.ErdosPurdyStrausAreas.Local
import Conjectures.ErdosPurdyStrausAreas.Reduction

/-!
# The triangle area ratio of Erdős, Purdy and Straus (partial formalization)

For `n` points of the plane, not all on a line, the written proofs in
`results/erdos-purdy-straus-areas` show that the least ratio between the largest and the least
positive triangle area is `⌊(n-1)/2⌋` for `n ≥ 6`, and list the sets attaining it.

Proved here without further hypotheses:

* the attaining families, hence the upper bound, for every `n ≥ 6`
  (`IsExtremalShape.hasAreaRatio`, `exists_card_hasAreaRatio`);
* both theorems for sets with `⌊(n-1)/2⌋ + 1` points on a line
  (`classification_of_long_line`);
* both theorems for `n = 6` (`sharp_ratio_six`, `equality_cases_six`);
* Blaschke's triangle theorem (`area_le_of_triangle_le`);
* the affine classes of the two-row sets, the pentagon example, and several local estimates.

Both theorems for all `n ≥ 6` are proved only **conditionally** on `OddGeneralPosition`
(`sharp_ratio_of_oddGeneralPosition`, `equality_cases_of_oddGeneralPosition`). That
proposition is the main case analysis of the written proofs; it is not proved here.
-/
