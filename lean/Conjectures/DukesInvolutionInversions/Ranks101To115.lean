import Conjectures.DukesInvolutionInversions.Checker

/-!
# Kernel evaluation of the checker for the ranks 101 to 115

Kept in its own module to bound the memory used by the kernel.
-/

namespace DukesInvolutionInversions

lemma total_115 : (totalPair 115).1 < 2^328 := by decide +kernel

lemma scan_101_115 : scan 328 128 (115 + 1 - 101) 101 (rowPair 328 101).1 (rowPair 328 101).2 = true := by
  decide +kernel

/-- The certified comparisons for the ranks 101 to 115. -/
theorem okC_101_115 (n c : ℕ) (hn : 4 ≤ n) (ha : 101 ≤ n) (hb : n ≤ 115) (hc : 2 ≤ c)
    (hc' : c + 2 ≤ n.choose 2) :
    okC n c (count n (c-2)) (count n c) (count n (c+2)) = true :=
  okC_of_scan 328 128 101 115 (by norm_num) total_115 scan_101_115 n c hn ha hb hc hc'

end DukesInvolutionInversions
