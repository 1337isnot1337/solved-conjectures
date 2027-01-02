import Conjectures.DukesInvolutionInversions.Checker

/-!
# Kernel evaluation of the checker for the ranks 81 to 100

Kept in its own module to bound the memory used by the kernel.
-/

namespace DukesInvolutionInversions

lemma total_100 : (totalPair 100).1 < 2^276 := by decide +kernel

lemma scan_81_100 : scan 276 128 (100 + 1 - 81) 81 (rowPair 276 81).1 (rowPair 276 81).2 = true := by
  decide +kernel

/-- The certified comparisons for the ranks 81 to 100. -/
theorem okC_81_100 (n c : ℕ) (hn : 4 ≤ n) (ha : 81 ≤ n) (hb : n ≤ 100) (hc : 2 ≤ c)
    (hc' : c + 2 ≤ n.choose 2) :
    okC n c (count n (c-2)) (count n c) (count n (c+2)) = true :=
  okC_of_scan 276 128 81 100 (by norm_num) total_100 scan_81_100 n c hn ha hb hc hc'

end DukesInvolutionInversions
