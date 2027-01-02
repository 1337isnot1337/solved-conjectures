import Conjectures.DukesInvolutionInversions.Checker

/-!
# Kernel evaluation of the checker for the ranks 0 to 80

Kept in its own module to bound the memory used by the kernel.
-/

namespace DukesInvolutionInversions

lemma total_80 : (totalPair 80).1 < 2^210 := by decide +kernel

lemma scan_0_80 : scan 210 128 (80 + 1 - 0) 0 (rowPair 210 0).1 (rowPair 210 0).2 = true := by
  decide +kernel

/-- The certified comparisons for the ranks 0 to 80. -/
theorem okC_0_80 (n c : ℕ) (hn : 4 ≤ n) (ha : 0 ≤ n) (hb : n ≤ 80) (hc : 2 ≤ c)
    (hc' : c + 2 ≤ n.choose 2) :
    okC n c (count n (c-2)) (count n c) (count n (c+2)) = true :=
  okC_of_scan 210 128 0 80 (by norm_num) total_80 scan_0_80 n c hn ha hb hc hc'

end DukesInvolutionInversions
