module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteIncidence.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteTriples

/-! Recover a mass bound from the number of noncollinear triples. At
depth thirteen the sharper alternative retains a single affine line. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {F : Type*} [Field F] [Fintype F] {w : Planes F → ℝ}
    {S : Finset (Planes F)} {C b : ℝ}

theorem mass_split {X : Type*} [DecidableEq X] (w : X → ℝ) (S T : Finset X) :
    mass w (S ∩ T) + mass w (S \ T) = mass w S :=
  sum_inter_add_sum_sdiff S T w

theorem off_line (hc : 0 ≤ C) (hw : ∀ x, w x ≤ C) (S : Finset (Planes F)) (x y : Planes F) :
    mass w S - C*Fintype.card F ≤ mass w (S \ line x y) := by
  have hc' : (S ∩ line x y).card ≤ Fintype.card F :=
    (card_le_card inter_subset_right).trans (card_image_le.trans_eq card_univ)
  have h := (mass_le_card hw (S ∩ line x y)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') hc)
  linarith only [mass_split w S (line x y),h]

theorem localTriples_lower (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C) (hb : 0 ≤ b)
    (hoff : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → b ≤ mass w (S \ line x y)) :
    mass w S * (mass w S-C) * b ≤ localTriples w S := by
  rw [mul_assoc]
  calc
    _ = ∑ x ∈ S, w x * ((mass w S-C)*b) := sum_mul S w _
    _ ≤ _ := by
      refine sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left ?_ (h0 x)
      have h : mass w S - C ≤ mass w (S.erase x) := by
        unfold mass
        linarith only [sum_erase_add S w hx, hw x]
      apply (mul_le_mul_of_nonneg_right h hb).trans
      rw [mass,sum_mul]
      exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left
        (hoff x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1) (h0 y)

theorem localTriples_cubic (hc : 0 ≤ C) (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C)
    (h : 2*C*Fintype.card F ≤ mass w S) :
    (mass w S)^3 ≤ 4*localTriples w S := by
  have h1 : C ≤ C * Fintype.card F :=
    le_mul_of_one_le_right hc (by exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := F)))
  have hm := mass_nonneg h0 S
  have h2 : mass w S / 2 ≤ mass w S - C := by linarith
  have h3 : mass w S / 2 ≤ mass w S - C * Fintype.card F := by linarith
  have ht := localTriples_lower h0 hw (div_nonneg hm (show (0 : ℝ) ≤ 2 by norm_num))
    (fun x _ y _ _ ↦ h3.trans (off_line hc hw S x y))
  have ht' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hm)
    (div_nonneg hm (by norm_num))).trans ht
  linarith only [ht']

theorem mass_of_localTriples (hc : 0 ≤ C) (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C)
    (hb : 2*C*Fintype.card F ≤ b) (ht : 4*localTriples w S ≤ b^3) : mass w S ≤ b := by
  by_contra! h
  have hb' : 0 ≤ b := (by positivity : (0 : ℝ) ≤ 2*C*Fintype.card F).trans hb
  exact not_lt_of_ge ((localTriples_cubic hc h0 hw (hb.trans h.le)).trans ht)
    (pow_lt_pow_left₀ h hb' (by decide))

/-- In the second alternative the two points are distinct and belong to the
same fiber. This ensures that the varying coordinate is a remaining one. -/
theorem line_alternative (hc : 0 ≤ C) (h0 : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ C)
    (ht : localTriples w S ≤ 1) :
    mass w S ≤ 2*C+2 ∨ ∃ x ∈ S, ∃ y ∈ S, y ≠ x ∧ mass w (S \ line x y) ≤ 1 := by
  by_contra! h
  have ht' := (localTriples_lower h0 hw zero_le_one
    (fun x hx y hy hne ↦ (h.2 x hx y hy hne).le)).trans ht
  have h1 : 1 < mass w S := by linarith only [h.1,hc]
  have h2 : 1 < mass w S - C := by linarith only [h.1,hc]
  have h3 := mul_lt_mul_of_pos_right h1 (zero_lt_one.trans h2)
  linarith only [ht',h2,h3]

end Erdos66.Remote
