import Conjectures.JinNebel.KernelCert.K5to8
import Conjectures.JinNebel.KernelCert.K9Header
import Conjectures.JinNebel.KernelCert.K9s0
import Conjectures.JinNebel.KernelCert.K9s1
import Conjectures.JinNebel.KernelCert.K9s2
import Conjectures.JinNebel.KernelCert.K9s3
import Conjectures.JinNebel.KernelCert.K9s4
import Conjectures.JinNebel.KernelCert.K9s5
import Conjectures.JinNebel.KernelCert.K10Header
import Conjectures.JinNebel.KernelCert.K10s0
import Conjectures.JinNebel.KernelCert.K10s1
import Conjectures.JinNebel.KernelCert.K10s2
import Conjectures.JinNebel.KernelCert.K10s3
import Conjectures.JinNebel.KernelCert.K10s4
import Conjectures.JinNebel.KernelCert.K10s5
import Conjectures.JinNebel.KernelCert.K10s6
import Conjectures.JinNebel.KernelCert.K10s7

/-!
# §4, (B3) run: the bound (3) for `5 ≤ b ≤ 10`, checked by the kernel (`decide +kernel`)

The `b = 9` and `b = 10` column checks (`ℓ = 2520`) are split across independent slice modules
(`KernelCert/K9s*.lean` and `KernelCert/K10s*.lean`) so every module stays within the
repository's per-module memory cap (`-M8192`).
-/

namespace JinNebel.KB

private theorem join_slice {b ℓ W : ℕ} {Ebd : List ℤ} {start len1 start2 len2 len : ℕ}
    (h1 : ebCheckSlice b ℓ W Ebd start len1 = true)
    (h2 : ebCheckSlice b ℓ W Ebd start2 len2 = true)
    (hs : start + len1 = start2 := by rfl)
    (hl : len1 + len2 = len := by rfl) :
    ebCheckSlice b ℓ W Ebd start len = true := by
  subst hs; subst hl
  exact ebCheckSlice_join h1 h2

theorem ebCheck9 : ebCheck 9 2520 110 Ebd9 = true := by
  refine ebCheck_of_slice_all ebCheckHeader9 ?_
  have h01 : ebCheckSlice 9 2520 110 Ebd9 0 840 = true := join_slice ebCheck9_s0 ebCheck9_s1
  have h02 : ebCheckSlice 9 2520 110 Ebd9 0 1260 = true := join_slice h01 ebCheck9_s2
  have h03 : ebCheckSlice 9 2520 110 Ebd9 0 1680 = true := join_slice h02 ebCheck9_s3
  have h04 : ebCheckSlice 9 2520 110 Ebd9 0 2100 = true := join_slice h03 ebCheck9_s4
  exact join_slice h04 ebCheck9_s5

theorem ebCheck10 : ebCheck 10 2520 123 Ebd10 = true := by
  refine ebCheck_of_slice_all ebCheckHeader10 ?_
  have h01 : ebCheckSlice 10 2520 123 Ebd10 0 630 = true := join_slice ebCheck10_s0 ebCheck10_s1
  have h02 : ebCheckSlice 10 2520 123 Ebd10 0 945 = true := join_slice h01 ebCheck10_s2
  have h03 : ebCheckSlice 10 2520 123 Ebd10 0 1260 = true := join_slice h02 ebCheck10_s3
  have h04 : ebCheckSlice 10 2520 123 Ebd10 0 1575 = true := join_slice h03 ebCheck10_s4
  have h05 : ebCheckSlice 10 2520 123 Ebd10 0 1890 = true := join_slice h04 ebCheck10_s5
  have h06 : ebCheckSlice 10 2520 123 Ebd10 0 2205 = true := join_slice h05 ebCheck10_s6
  exact join_slice h06 ebCheck10_s7

end JinNebel.KB
