import Conjectures.Erdos467TwoPrimeCovers.SmoothSplit
import Conjectures.Erdos467TwoPrimeCovers.Middle
import Conjectures.Erdos467TwoPrimeCovers.Cutoff
import Conjectures.Erdos467TwoPrimeCovers.Balanced

/-!
# Erdős 467: two-colour prime covers

Formalization of `results/erdos-467-two-prime-covers`.

* `Erdos467TwoPrimeCovers.smooth_split_H`: `H(x) ≫ x / U(x)`, assuming the smooth-number bound
  `SmoothNumberBound`.
* `Erdos467TwoPrimeCovers.middle_upper`, `middle_cutoff_upper`: the upper halves of the
  middle-prime obstruction (same hypothesis); `middle_cutoff_lower` derives the lower cutoff
  from the lower bound for misses, `MiddleLowerBound`, which is not proved here.
* `Erdos467TwoPrimeCovers.K_ge_of_covers`, `diam_of_K_ge`, `K_le_one_of_diam`,
  `misses_of_K_le_one`: the consequences of the tradeoff theorem (3), which is the hypothesis
  `TradeoffInequality`; `adiam_le_iff` and `intersection_bound` are proved outright.
-/
