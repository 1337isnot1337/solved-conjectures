import Conjectures.QuadraticTriplicateRadicalTest.Elim
import Mathlib.Tactic.TFAE

/-!
# The four-way equivalence of the radical test

The theorem of `results/quadratic-triplicate-functions/RADICALS.md`: for `m ≥ 3` the triple
summation condition, the existence of an order-three symmetry, the nonvanishing of every sign
sum `S_{a,b,c}` and the existence of one nonzero input with `4 E_x < Q` are equivalent.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

namespace RadTest

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

/-- **Condition 4 implies condition 2** (RADICALS.md): for `m ≥ 3`, one nonzero input `x`
with `4 E_x < Q` forces a linear `J` with `J^2 + J + I = 0` and `F ∘ J = F`. -/
theorem cond4_imp_cond2 (hm : 3 ≤ m) (h : Cond4 m F) : Cond2 F := by
  obtain ⟨x, hx, hE⟩ := h
  obtain ⟨J, ε, P, α, β, a', b', hP, hαx, hβx, hnd, hrep⟩ := exists_rep hF hm hx hE
  exact cond2_of_rep hF hm hx hP hαx hβx hnd hrep

/-- **The radical test** (RADICALS.md): for `m ≥ 3` conditions 1–4 are equivalent. -/
theorem radical_test_tfae (hm : 3 ≤ m) : [Cond1 F, Cond2 F, Cond3 F, Cond4 m F].TFAE := by
  tfae_have 1 → 2 := hF.cond1_imp_cond2 hm
  tfae_have 2 → 1 := hF.cond2_imp_cond1
  tfae_have 2 → 3 := hF.cond2_imp_cond3
  tfae_have 3 → 4 := hF.cond3_imp_cond4 (by omega)
  tfae_have 4 → 2 := cond4_imp_cond2 hF hm
  tfae_finish

/-- Without the symmetry, at each nonzero input at least a quarter of all partners fail. -/
theorem quarter_of_not_cond2 (hm : 3 ≤ m) (h : ¬ Cond2 F) {x : V} (hx : x ≠ 0) :
    4 ^ m ≤ 4 * Ex F x := by
  by_contra hlt
  exact h (cond4_imp_cond2 hF hm ⟨x, hx, not_le.1 hlt⟩)

end RadTest

end QuadraticTriplicateRadicalTest
