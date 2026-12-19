import Conjectures.NonpowerWordTests

/-! Two finite union bounds. First sum over arrays of a single type, then over
histograms. The resulting event is simultaneous over every admissible array. -/

namespace FerayNonpower

open Finset
open scoped Classical
noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

def fraction (E : Y → Prop) : ℝ := (Fintype.card {y // E y} : ℝ) / Fintype.card Y

theorem fraction_nonneg (E : Y → Prop) : 0 ≤ fraction E :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem fraction_cover {E : Y → Prop} (R : X → Y → Prop)
    (cover : ∀ y, E y → ∃ x, R x y) {c : ℝ} (bound : ∀ x, fraction (R x) ≤ c) :
    fraction E ≤ Fintype.card X * c := by
  choose f hf using fun y : {y // E y} => cover y y.property
  let pack : {y // E y} → Σ x : X, {y // R x y} := fun y => ⟨f y, y.val, hf y⟩
  have inj : Function.Injective pack := by
    intro y z he
    exact Subtype.ext (congrArg (fun t : Σ x : X, {y // R x y} => t.2.val) he)
  have h := Fintype.card_le_of_injective pack inj
  unfold fraction
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)).trans ?_
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [div_eq_mul_inv, sum_mul]
  have hs := sum_le_sum (s := univ) (fun x _ => bound x)
  rw [sum_const, card_univ, nsmul_eq_mul] at hs
  simpa only [fraction, div_eq_mul_inv] using hs

variable {I C V : Type*} [Fintype I] [Fintype C] [Fintype V] [Nonempty V]

theorem one_type (a : V → I → C) (w : I → Bool) (step : Equiv.Perm I) (B : ℕ) (δ : ℝ)
    (hd : δ ≤ deficit (empirical a) (w ∘ step.symm)) :
    fraction (fun g => ∃ b : V → I → C, empirical b = empirical a ∧ Admissible b w step g B) ≤
      Real.exp (2 * testCost (Fintype.card V) (Fintype.card (I → C)) B - Fintype.card V * δ) := by
  let S := {b : V → I → C // empirical b = empirical a}
  let R := fun (b : S) g => Admissible b.val w step g B
  let N : ℝ := Fintype.card V
  let K := 2 * testCost (Fintype.card V) (Fintype.card (I → C)) B
  let H := projectedEntropy (empirical a) univ
  have hb (b : S) : fraction (R b) ≤ Real.exp (K - N * (δ + H)) := by
    have h := admissible_ratio b.val w step B
    rw [b.property] at h
    refine h.trans (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _))
    exact mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) (Nat.cast_nonneg _)
  refine (fraction_cover R ?_ hb).trans ?_
  · rintro g ⟨b,e,h⟩
    exact ⟨⟨b,e⟩,h⟩
  · refine (mul_le_mul_of_nonneg_right (type_class_card a) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    change Real.exp (N * H + (K - N * (δ + H))) = Real.exp (K - N * δ)
    congr 1
    ring

theorem fraction_mono {E F : Y → Prop} (h : ∀ y, E y → F y) : fraction E ≤ fraction F := by
  have hh := fraction_cover (E := E) (fun (_ : Unit) => F)
    (fun y hy => ⟨(),h y hy⟩) (c := fraction F) (fun _ => le_rfl)
  simpa using hh

theorem fraction_zero {E : Y → Prop} (h : ∀ y, ¬ E y) : fraction E = 0 := by
  have : IsEmpty {y // E y} := ⟨fun y => h y y.property⟩
  simp [fraction]

/-- Simultaneous control for arrays that may depend on both generators. -/
def BadArray (C : Type*) [Fintype C] (w : I → Bool) (step : Equiv.Perm I) (B : ℕ) (δ : ℝ)
    (g : Bool → Equiv.Perm V) : Prop :=
  ∃ a : V → I → C, δ ≤ deficit (empirical a) (w ∘ step.symm) ∧ Admissible a w step g B

def typeBound (N m B : ℕ) (δ : ℝ) : ℝ :=
  ((N : ℝ) + 1) ^ m * Real.exp (2 * testCost N m B - N * δ)

theorem badArray_bound (w : I → Bool) (step : Equiv.Perm I) (B : ℕ) (δ : ℝ) :
    fraction (BadArray (V := V) C w step B δ) ≤
      typeBound (Fintype.card V) (Fintype.card (I → C)) B δ := by
  let T := (I → C) → Fin (Fintype.card V + 1)
  let R := fun (t : T) (g : Bool → Equiv.Perm V) =>
    ∃ a : V → I → C, histogram a = t ∧ δ ≤ deficit (empirical a) (w ∘ step.symm) ∧
      Admissible a w step g B
  have cover (g : Bool → Equiv.Perm V) (h : BadArray C w step B δ g) : ∃ t, R t g := by
    obtain ⟨a,hd,ha⟩ := h
    exact ⟨histogram a,a,rfl,hd,ha⟩
  have bound (t : T) : fraction (R t) ≤
      Real.exp (2 * testCost (Fintype.card V) (Fintype.card (I → C)) B - Fintype.card V * δ) := by
    by_cases h : ∃ g, R t g
    · obtain ⟨_, a, e, hd, _⟩ := h
      refine le_trans (fraction_mono ?_) (one_type a w step B δ hd)
      rintro g ⟨b,e',_,hb⟩
      exact ⟨b,empirical_of_histogram (e'.trans e.symm),hb⟩
    rw [fraction_zero (not_exists.mp h)]
    exact (Real.exp_pos _).le
  have ht := fraction_cover R cover bound
  simpa only [typeBound, T, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one] using ht

end
end FerayNonpower
