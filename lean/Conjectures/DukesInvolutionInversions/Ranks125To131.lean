import Conjectures.DukesInvolutionInversions.Checker

/-!
# Kernel evaluation of the checker for the ranks 125 to 131

Kept in its own module to bound the memory used by the kernel.
-/

namespace DukesInvolutionInversions

lemma total_131 : (totalPair 131).1 < 2^384 := by decide +kernel

lemma scan_125_131 : scan 384 128 (131 + 1 - 125) 125 (rowPair 384 125).1 (rowPair 384 125).2 = true := by
  decide +kernel

/-- The certified comparisons for the ranks 125 to 131. -/
theorem okC_125_131 (n c : ℕ) (hn : 4 ≤ n) (ha : 125 ≤ n) (hb : n ≤ 131) (hc : 2 ≤ c)
    (hc' : c + 2 ≤ n.choose 2) :
    okC n c (count n (c-2)) (count n c) (count n (c+2)) = true :=
  okC_of_scan 384 128 125 131 (by norm_num) total_131 scan_125_131 n c hn ha hb hc hc'

end DukesInvolutionInversions
