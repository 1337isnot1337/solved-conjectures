import Conjectures.JinNebel.KernelBound

/-!
# §4, (B3) run: header and negative-index check for `b = 9` (`ℓ = 2520`)
-/

namespace JinNebel.KB

/-- Bounds `L·e_j` of (3) for `b = 9` (`ℓ = 2520`). -/
def Ebd9 : List ℤ := [66017761409584979400720384000000000, 1369564734742968083152896000000000, 28748128601536513871708160000000, 1338223862313237086208000000000, 16698295989181926604800000000, 0]

theorem ebCheckHeader9 : ebCheckHeader 9 2520 110 Ebd9 = true := by decide +kernel

end JinNebel.KB
