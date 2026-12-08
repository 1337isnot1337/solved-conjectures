import Conjectures.JinNebel.KernelBound

/-!
# §4, (B3) run: the bound (3) for `5 ≤ b ≤ 8`, checked by the kernel (`decide +kernel`)
-/

namespace JinNebel.KB

/-- Bounds `L·e_j` of (3) for `b = 5` (`ℓ = 60`). -/
def Ebd5 : List ℤ := [21168000, 864000]

theorem ebCheck5 : ebCheck 5 60 32 Ebd5 = true := by decide +kernel

/-- Bounds `L·e_j` of (3) for `b = 6` (`ℓ = 60`). -/
def Ebd6 : List ℤ := [141388416000, 7558272000, 466560000]

theorem ebCheck6 : ebCheck 6 60 40 Ebd6 = true := by decide +kernel

/-- Bounds `L·e_j` of (3) for `b = 7` (`ℓ = 420`). -/
def Ebd7 : List ℤ := [11671124318945280000, 214124514508800000, 18353529815040000, 0]

theorem ebCheck7 : ebCheck 7 420 66 Ebd7 = true := by decide +kernel

/-- Bounds `L·e_j` of (3) for `b = 8` (`ℓ = 840`). -/
def Ebd8 : List ℤ := [99508355501597392896000000, 3091615390283857920000000, 0, 4453789901783040000000, 0]

theorem ebCheck8 : ebCheck 8 840 85 Ebd8 = true := by decide +kernel

end JinNebel.KB
