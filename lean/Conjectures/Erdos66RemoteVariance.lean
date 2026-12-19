module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteVariance.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteLinear

/-! Weighted collisions and variance of the depth-four projection. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

section
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def fiber (f : X → Y) (a : Y) : Finset X := univ.filter fun x ↦ f x = a

omit [Fintype Y] in
theorem mem_fiber {x : X} {a : Y} {f : X → Y} : x ∈ fiber f a ↔ f x = a := by
  simp [fiber]

def mass (w : X → ℝ) (S : Finset X) := ∑ x ∈ S, w x

def variance (w : X → ℝ) (f : X → Y) :=
  ∑ a, (mass w (fiber f a) - (∑ x, w x) / Fintype.card Y)^2

def pairs (w : X → ℝ) (f : X → Y) :=
  ∑ x, ∑ y, if f y = f x then w x * w y else 0

omit [Fintype X] in
theorem mass_nonneg {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (S : Finset X) :
    0 ≤ mass w S := sum_nonneg fun x _ ↦ hw x

theorem mass_fibers (w : X → ℝ) (f : X → Y) :
    (∑ a, mass w (fiber f a)) = ∑ x, w x :=
  sum_fiberwise univ f w

omit [Fintype X] in
theorem mass_mono {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {S T : Finset X} (hs : S ⊆ T) :
    mass w S ≤ mass w T := sum_le_sum_of_subset_of_nonneg hs fun x _ _ ↦ hw x

omit [Fintype X] in
theorem mass_le_card {w : X → ℝ} {C : ℝ} (hw : ∀ x, w x ≤ C) (S : Finset X) :
    mass w S ≤ S.card * C := by
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ ↦ hw x

theorem pairs_eq (w : X → ℝ) (f : X → Y) :
    pairs w f = ∑ a, (mass w (fiber f a))^2 := by
  calc
    _ = ∑ x, w x * mass w (fiber f (f x)) := by
      simp only [pairs,mass,fiber,mul_sum,sum_filter,mul_ite,mul_zero]
    _ = _ := by
      rw [← sum_fiberwise univ f]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sq]
      conv_rhs => lhs; unfold mass
      rw [sum_mul]
      exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]

theorem variance_nonneg (w : X → ℝ) (f : X → Y) : 0 ≤ variance w f :=
  sum_nonneg fun _ _ ↦ sq_nonneg _

theorem variance_eq [Nonempty Y] (w : X → ℝ) (f : X → Y) :
    variance w f = pairs w f - (∑ x, w x)^2 / Fintype.card Y := by
  have hy : (0 : ℝ) < Fintype.card Y := by positivity
  simp only [variance, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_univ, nsmul_eq_mul,mass_fibers, pairs_eq]
  field_simp
  ring

theorem mass_le_of_variance (w : X → ℝ) (f : X → Y) {B : ℝ}
    (hb : 0 ≤ B) (h : variance w f ≤ B^2) (a : Y) :
    mass w (fiber f a) ≤ (∑ x, w x) / Fintype.card Y + B := by
  have ha : (mass w (fiber f a) - (∑ x, w x) / Fintype.card Y)^2 ≤ B^2 :=
    (single_le_sum (f := fun a ↦ (mass w (fiber f a) - (∑ x, w x) / Fintype.card Y)^2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ a)).trans h
  have ht := le_of_sq_le_sq ha hb
  linarith only [ht]

end

variable {F : Type*} [Field F] [Fintype F] [Fintype (Endo F)] {l : ℕ}

def project (hl : l ≤ 16) (U : Endo F) (x : Planes F) : Row F l := trunc hl (U x)

theorem project_collision (hl : l ≤ 16) {x y : Planes F} (h : y ≠ x) :
    (∑ U : Endo F, if project hl U y = project hl U x then uniform (Endo F) U else 0) =
      1 / (Fintype.card (Row F l) : ℝ) := by
  rw [row_card,Nat.cast_pow,← uniform_row hl (sub_ne_zero.mpr h) 0]
  refine sum_congr rfl fun U _ ↦ ?_
  by_cases he : trunc hl (U y) = trunc hl (U x) <;> simp [project,map_sub,sub_eq_zero,he]

theorem collision_mean (hl : l ≤ 16) (w : Planes F → ℝ) (x y : Planes F) :
    (∑ U : Endo F, uniform (Endo F) U *
      (if project hl U y = project hl U x then w x * w y else 0)) ≤
      (if y = x then w x ^ 2 else 0) + w x * w y / Fintype.card (Row F l) := by
  by_cases h : y = x
  · subst y
    simp only [↓reduceIte, ← sum_mul, uniform_sum, one_mul, ← sq]
    exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right h,zero_add]
    calc
      _ = (∑ U : Endo F, if project hl U y = project hl U x then uniform (Endo F) U else 0)
          * (w x * w y) := by simp only [sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
      _ ≤ _ := by rw [project_collision hl h]; exact le_of_eq (by ring)

theorem pairs_mean (hl : l ≤ 16) (w : Planes F → ℝ) :
    (∑ U : Endo F, uniform (Endo F) U * pairs w (project hl U)) ≤
      (∑ x, w x ^ 2) + (∑ x, w x)^2 / Fintype.card (Row F l) := by
  simp only [pairs,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ x, ∑ y, ((if y = x then w x ^ 2 else 0) + w x * w y / Fintype.card (Row F l)) := by
      refine sum_le_sum fun x _ ↦ ?_
      rw [sum_comm]
      exact sum_le_sum fun y _ ↦ collision_mean hl w x y
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,← sum_div,← mul_sum,← sum_mul]
      rw [sq]

theorem variance_mean (hl : l ≤ 16) (w : Planes F → ℝ) :
    (∑ U : Endo F, uniform (Endo F) U * variance w (project hl U)) ≤ ∑ x, w x ^ 2 := by
  simp only [variance_eq, mul_sub, sum_sub_distrib, ← sum_mul, uniform_sum, one_mul]
  exact sub_le_iff_le_add.mpr (pairs_mean hl w)

end Erdos66.Remote
