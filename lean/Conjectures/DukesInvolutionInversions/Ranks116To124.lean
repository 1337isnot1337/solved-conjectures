import Conjectures.DukesInvolutionInversions.Checker

/-!
# Kernel evaluation of the checker for the ranks 116 to 124

Kept in its own module to bound the memory used by the kernel.
-/

namespace DukesInvolutionInversions

lemma total_124 : (totalPair 124).1 < 2^360 := by decide +kernel

lemma scan_116_124 : scan 360 128 (124 + 1 - 116) 116 (rowPair 360 116).1 (rowPair 360 116).2 = true := by
  decide +kernel

/-- The certified comparisons for the ranks 116 to 124. -/
theorem okC_116_124 (n c : ℕ) (hn : 4 ≤ n) (ha : 116 ≤ n) (hb : n ≤ 124) (hc : 2 ≤ c)
    (hc' : c + 2 ≤ n.choose 2) :
    okC n c (count n (c-2)) (count n c) (count n (c+2)) = true :=
  okC_of_scan 360 128 116 124 (by norm_num) total_124 scan_116_124 n c hn ha hb hc hc'

end DukesInvolutionInversions
