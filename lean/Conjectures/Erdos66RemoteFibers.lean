module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteFibers.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteDraw
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Bounds for the masses of the rows in the projection table. They hold
for every translation and use the same selected linear map. -/

@[expose] public section
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Erdos66.Remote

theorem height_le {p : ℝ} (hp : 0 < p) : height p ≤ p := by
  unfold height
  linarith only [log_le_sub_one_of_pos hp]

theorem triple_scalar {p C : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ C) {l k : ℕ}
    (hk : 1 ≤ k) (he : 48 ≤ 4*l + 3*k) :
    2*C*p ≤ 4*C*height p^2*p^k ∧
    4*tripleLimit C p l ≤ (4*C*height p^2*p^k)^3 := by
  have hp' := zero_lt_one.trans_le hp
  have hh := height_one hp
  constructor
  · have h1 := pow_le_pow_right₀ hp hk
    rw [pow_one] at h1
    have h2 : 2*C ≤ 4*C*height p^2 :=
      (show 2*C ≤ 4*C by linarith only [hc]).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh))
    exact mul_le_mul h2 h1 hp'.le (by positivity)
  · unfold tripleLimit multiplier
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc
      _ = 64 * C^3 * height p^6 * p^48 := by ring
      _ ≤ 64 * C^3 * height p^6 * p^(4*l+3*k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp he) (by positivity)
      _ = _ := by rw [pow_add,pow_mul p 3 k,← pow_mul, Nat.mul_comm 3 k,pow_mul]; ring

theorem triple_final {p C : ℝ} (hp : 0 < p) (h : 16*C^3*(height p)^6 ≤ p^4) :
    tripleLimit C p 13 ≤ 1 := by
  unfold tripleLimit multiplier
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ = (16*C^3*(height p)^6)*p^48 := by ring
    _ ≤ p^4*p^48 := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

theorem eventually_triple_final {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ p : ℝ in atTop, tripleLimit C p 13 ≤ 1 := by
  have hc' := zero_lt_one.trans_le hc
  have hl := (isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) (s := (4 : ℕ))
    (by norm_num)).def (show (0 : ℝ) < 1/(1024*C^3) by positivity)
  filter_upwards [hl, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with p h h1 hp
  have h2 : height p ≤ 2*log p := by unfold height; linarith
  have h3 : 0 ≤ height p := by unfold height; linarith
  rw [Real.rpow_natCast,Real.rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  apply triple_final hp
  calc
    _ ≤ 16*C^3*(2*log p)^6 := by gcongr
    _ = 1024*C^3*(log p)^6 := by ring
    _ ≤ 1024*C^3*(1/(1024*C^3)*p^4) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp

variable {F : Type*} [Field F] [Fintype F] {w : Planes F → ℝ}
    {U : Endo F} {C : ℝ} {l : ℕ}

def cell (hl : l ≤ 16) (U : Endo F) (v : Planes F) (a : Row F l) : Finset (Planes F) :=
  fiber (fun x ↦ project hl U (v-x)) a

theorem cell_eq (hl : l ≤ 16) (U : Endo F) (v : Planes F) (a : Row F l) :
    cell hl U v a = fiber (project hl U) (project hl U v - a) := by
  ext x
  simp only [cell,mem_fiber,project,map_sub]
  constructor
  · intro he
    rw [← he,sub_sub_cancel]
  · intro he
    rw [he,sub_sub_cancel]

theorem mem_cell {hl : l ≤ 16} {v x : Planes F} {a : Row F l} :
    x ∈ cell hl U v a ↔ trunc hl (U (v-x)) = a := mem_fiber

theorem GoodMap.four (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    (v : Planes F) (a : Row F 4) :
    mass w (cell (by decide) U v a) ≤
      5*C*height (Fintype.card F)^3 * (Fintype.card F : ℝ)^8 := by
  let p := (Fintype.card F : ℝ)
  have hp : 1 ≤ p := by unfold p; exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  have hp' := zero_lt_one.trans_le hp
  have hH := height_one hp
  have hB : varianceLimit C p = (4*C*height p^3*p^8)^2 := by
    unfold varianceLimit multiplier
    ring
  have h' := h.1
  rw [← show p = (Fintype.card F : ℝ) by rfl,hB] at h'
  rw [cell_eq]
  refine (mass_le_of_variance _ _ (by positivity) h' _).trans ?_
  rw [row_card,Nat.cast_pow]
  have hm : (∑ x, w x) / p^(2*4) ≤ C*p^8 := by
    rw [div_le_iff₀ (by positivity)]
    exact hw.total.trans_eq (by change C*p^16 = C*p^8*p^(2*4); ring)
  have hb := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right
    (zero_le_one.trans hc) (one_le_pow₀ hH (n := 3))) (pow_nonneg hp'.le 8)
  change _ + 4*C*height p^3*p^8 ≤ 5*C*height p^3*p^8
  linarith only [hm,hb]

theorem GoodMap.local_le (h : GoodMap w C U) (hw : WeightBound w C)
    {i : Fin 17} (hi : i ∈ depths) (v : Planes F) (a : Row F i.val) :
    localTriples w (cell (Nat.le_of_lt_succ i.isLt) U v a) ≤
      tripleLimit C (Fintype.card F) i.val := by
  rw [cell_eq]
  refine le_trans (localTriples_le hw.nonneg _ _ ?_) (h.2 i hi)
  exact fun _ hx _ hy ↦ (mem_fiber.mp hx).trans (mem_fiber.mp hy).symm

theorem GoodMap.middle (h : GoodMap w C U) (hc : 1 ≤ C) (hw : WeightBound w C)
    {i : Fin 17} (hi : i ∈ depths) {k : ℕ} (hk : 1 ≤ k)
    (he : 48 ≤ 4*i.val+3*k) (v : Planes F) (a : Row F i.val) :
    mass w (cell (Nat.le_of_lt_succ i.isLt) U v a) ≤
      4*C*height (Fintype.card F)^2 * (Fintype.card F : ℝ)^k := by
  have hp : (1 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F))
  obtain ⟨h1,h2⟩ := triple_scalar hp (zero_le_one.trans hc) hk he
  exact mass_of_localTriples (zero_le_one.trans hc) hw.nonneg hw.point h1
    ((mul_le_mul_of_nonneg_left (h.local_le hw hi v a) (by norm_num)).trans h2)

end Erdos66.Remote
