import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Entropy of finite weighted maps

Elementary Shannon inequalities for a finite set with nonnegative weights. The total weight is not
required to be one. `ent p X` is the sum of `-p ω log P(X = X ω)`, and `ent p X - ent p Y` plays the
role of a conditional entropy when `X` determines `Y`.
-/

set_option linter.style.header false

open Finset

open scoped Classical

namespace Erdos84CycleSets

variable {Ω Ω' α β γ δ : Type*} [Fintype Ω] [Fintype Ω']

/-- The weight of the class of `ω` under the map `X`. -/
noncomputable def mass (p : Ω → ℝ) (X : Ω → α) (ω : Ω) : ℝ :=
  ∑ ω', if X ω' = X ω then p ω' else 0

/-- The unnormalized Shannon entropy of a map on a weighted finite set. -/
noncomputable def ent (p : Ω → ℝ) (X : Ω → α) : ℝ := -∑ ω, p ω * Real.log (mass p X ω)

/-- The entropy of `X` relative to the total weight. It is homogeneous in the weights. -/
noncomputable def entropy (p : Ω → ℝ) (X : Ω → α) : ℝ := ent p X - ent p fun _ => ()

/-- `X` determines `Y` on the points of nonzero weight. -/
def Det (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ ω ω', p ω ≠ 0 → p ω' ≠ 0 → X ω = X ω' → Y ω = Y ω'

section

variable {p : Ω → ℝ} {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}

lemma mass_nonneg (hp : ∀ ω, 0 ≤ p ω) (ω : Ω) : 0 ≤ mass p X ω :=
  sum_nonneg fun ω' _ => by split_ifs <;> simp [hp]

lemma le_mass (hp : ∀ ω, 0 ≤ p ω) (ω : Ω) : p ω ≤ mass p X ω := by
  have := single_le_sum (f := fun ω' => if X ω' = X ω then p ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [hp]) (mem_univ ω)
  simpa [mass] using this

lemma mass_pos (hp : ∀ ω, 0 ≤ p ω) {ω : Ω} (h : 0 < p ω) : 0 < mass p X ω :=
  h.trans_le (le_mass hp ω)

lemma mass_congr {ω ω' : Ω} (h : X ω = X ω') : mass p X ω = mass p X ω' := by
  simp [mass, h]

lemma mass_mono (hp : ∀ ω, 0 ≤ p ω) (h : Det p X Y) {ω : Ω} (h0 : p ω ≠ 0) :
    mass p X ω ≤ mass p Y ω := by
  refine sum_le_sum fun ω' _ => ?_
  by_cases h2 : p ω' = 0
  · simp [h2]
  by_cases h1 : X ω' = X ω
  · simp [h1, h _ _ h2 h0 h1]
  · simp only [h1, ite_false]; split_ifs <;> simp [hp]

lemma ent_mono (hp : ∀ ω, 0 ≤ p ω) (h : Det p X Y) : ent p Y ≤ ent p X := by
  refine neg_le_neg (sum_le_sum fun ω _ => ?_)
  rcases (hp ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (mass_pos hp h0) (mass_mono hp h h0.ne')) (hp ω)

lemma entropy_nonneg (hp : ∀ ω, 0 ≤ p ω) : 0 ≤ entropy p X :=
  sub_nonneg.2 (ent_mono hp fun _ _ _ _ _ => rfl)

/-- The sum of `p ω / mass ω` over one class is at most one. -/
lemma sum_class_le (x : α) :
    ∑ ω, (if X ω = x then p ω / mass p X ω else 0) ≤ 1 := by
  by_cases h : ∃ ω₀, X ω₀ = x
  · obtain ⟨ω₀, rfl⟩ := h
    have : ∑ ω, (if X ω = X ω₀ then p ω / mass p X ω else 0) = mass p X ω₀ / mass p X ω₀ := by
      rw [mass, sum_div]
      refine sum_congr rfl fun ω _ => ?_
      split_ifs with h1
      · rw [mass_congr h1, mass]
      · simp
    rw [this]; exact div_self_le_one _
  · push Not at h
    simp [h]

/-- Submodularity of entropy. -/
lemma ent_submod (hp : ∀ ω, 0 ≤ p ω) (hX : Det p X Z) (hY : Det p Y Z) :
    ent p (fun ω => (X ω, Y ω)) + ent p Z ≤ ent p X + ent p Y := by
  set W : Ω → α × β := fun ω => (X ω, Y ω) with hW
  have key : ∑ ω, p ω * (mass p X ω * mass p Y ω / (mass p Z ω * mass p W ω)) ≤ ∑ ω, p ω := by
    calc ∑ ω, p ω * (mass p X ω * mass p Y ω / (mass p Z ω * mass p W ω))
        = ∑ ω, ∑ ω₁, ∑ ω₂, p ω₁ * p ω₂ *
            (if X ω₁ = X ω ∧ Y ω₂ = Y ω then p ω / (mass p Z ω * mass p W ω) else 0) := by
          refine sum_congr rfl fun ω _ => ?_
          rw [show mass p X ω * mass p Y ω = ∑ ω₁, ∑ ω₂,
              (if X ω₁ = X ω then p ω₁ else 0) * (if Y ω₂ = Y ω then p ω₂ else 0) by
            simp only [mass, sum_mul_sum]]
          rw [← mul_div_assoc, mul_comm, mul_div_assoc, sum_mul]
          refine sum_congr rfl fun ω₁ _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun ω₂ _ => ?_
          by_cases h1 : X ω₁ = X ω <;> by_cases h2 : Y ω₂ = Y ω <;> simp [h1, h2]
      _ = ∑ ω₁, ∑ ω₂, p ω₁ * p ω₂ * ∑ ω,
            (if X ω₁ = X ω ∧ Y ω₂ = Y ω then p ω / (mass p Z ω * mass p W ω) else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun ω₁ _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun ω₂ _ => ?_
          rw [mul_sum]
      _ ≤ ∑ ω₁, ∑ ω₂, p ω₁ * p ω₂ * (if Z ω₂ = Z ω₁ then (mass p Z ω₁)⁻¹ else 0) := by
          refine sum_le_sum fun ω₁ _ => sum_le_sum fun ω₂ _ => ?_
          rcases eq_or_ne (p ω₁) 0 with h01 | h01
          · simp [h01]
          rcases eq_or_ne (p ω₂) 0 with h02 | h02
          · simp [h02]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp _) (hp _))
          by_cases hz : Z ω₂ = Z ω₁
          · rw [ite_eq_left hz]
            calc _ = (mass p Z ω₁)⁻¹ * ∑ ω, (if W ω = (X ω₁, Y ω₂) then p ω / mass p W ω else 0) := by
                  rw [mul_sum]
                  refine sum_congr rfl fun ω _ => ?_
                  rcases eq_or_ne (p ω) 0 with h0 | h0
                  · simp [h0]
                  by_cases h : X ω₁ = X ω ∧ Y ω₂ = Y ω
                  · have h' : W ω = (X ω₁, Y ω₂) := by simp [hW, h.1, h.2]
                    rw [ite_eq_left h, ite_eq_left h', mass_congr (hX _ _ h01 h0 h.1)]
                    rw [div_mul_eq_div_div, div_right_comm, div_eq_mul_inv, mul_comm]
                  · have h' : ¬ W ω = (X ω₁, Y ω₂) := by
                      simp only [hW, Prod.mk.injEq]
                      exact fun h1 => h ⟨h1.1.symm, h1.2.symm⟩
                    rw [ite_eq_right h, ite_eq_right h', mul_zero]
              _ ≤ _ := by
                  refine mul_le_of_le_one_right (inv_nonneg.2 (mass_nonneg hp _)) ?_
                  convert sum_class_le (p := p) (X := W) (X ω₁, Y ω₂)
          · rw [ite_eq_right hz]
            refine le_of_eq (sum_eq_zero fun ω _ => ?_)
            rcases eq_or_ne (p ω) 0 with h0 | h0
            · simp [h0]
            refine ite_eq_right ?_
            rintro ⟨h1, h2⟩
            exact hz ((hY _ _ h02 h0 h2).trans (hX _ _ h01 h0 h1).symm)
      _ = ∑ ω₁, p ω₁ * (mass p Z ω₁ * (mass p Z ω₁)⁻¹) := by
          refine sum_congr rfl fun ω₁ _ => ?_
          rw [mass, sum_mul, mul_sum]
          refine sum_congr rfl fun ω₂ _ => ?_
          split_ifs <;> simp [mul_assoc]
      _ ≤ ∑ ω, p ω := sum_le_sum fun ω _ =>
          mul_le_of_le_one_right (hp ω) (by rw [← div_eq_mul_inv]; exact div_self_le_one _)
  have h2 : ∑ ω, p ω * (Real.log (mass p X ω) + Real.log (mass p Y ω) -
      Real.log (mass p Z ω) - Real.log (mass p W ω)) ≤
      ∑ ω, (p ω * (mass p X ω * mass p Y ω / (mass p Z ω * mass p W ω)) - p ω) := by
    refine sum_le_sum fun ω _ => ?_
    rcases (hp ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · have hx := mass_pos (X := X) hp h0
      have hy := mass_pos (X := Y) hp h0
      have hz := mass_pos (X := Z) hp h0
      have hw := mass_pos (X := W) hp h0
      have h3 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hx hy) (mul_pos hz hw))
      rw [Real.log_div (mul_pos hx hy).ne' (mul_pos hz hw).ne', Real.log_mul hx.ne' hy.ne',
        Real.log_mul hz.ne' hw.ne'] at h3
      nlinarith [mul_le_mul_of_nonneg_left h3 h0.le]
  rw [sum_sub_distrib] at h2
  have h4 : ∑ ω, p ω * (Real.log (mass p X ω) + Real.log (mass p Y ω) -
      Real.log (mass p Z ω) - Real.log (mass p W ω)) =
      -ent p X - ent p Y + ent p Z + ent p W := by
    simp only [ent, neg_neg, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    ring
  linarith

/-- Submodularity, where `V` is any map determined by the pair `(X, Y)`. -/
lemma ent_submod' {V : Ω → δ} (hp : ∀ ω, 0 ≤ p ω) (hX : Det p X Z) (hY : Det p Y Z)
    (hV : Det p (fun ω => (X ω, Y ω)) V) : ent p V + ent p Z ≤ ent p X + ent p Y :=
  (add_le_add_left (ent_mono hp hV) _).trans (ent_submod hp hX hY)

/-- Submodularity for the relative entropy. -/
lemma entropy_submod {V : Ω → δ} (hp : ∀ ω, 0 ≤ p ω) (hX : Det p X Z) (hY : Det p Y Z)
    (hV : Det p (fun ω => (X ω, Y ω)) V) : entropy p V + entropy p Z ≤ entropy p X + entropy p Y := by
  have := ent_submod' hp hX hY hV
  simp only [entropy]; linarith

lemma entropy_mono (hp : ∀ ω, 0 ≤ p ω) (h : Det p X Y) : entropy p Y ≤ entropy p X :=
  sub_le_sub_right (ent_mono hp h) _

/-- Subadditivity. -/
lemma entropy_pair_le (hp : ∀ ω, 0 ≤ p ω) :
    entropy p (fun ω => (X ω, Y ω)) ≤ entropy p X + entropy p Y := by
  have := ent_submod (Z := fun _ : Ω => ()) (X := X) (Y := Y) hp (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl)
  simp only [entropy]; linarith

/-- The entropy of a map depends only on the pushed-forward weights. -/
lemma ent_comp {q : Ω' → ℝ} (π : Ω → Ω') (hq : ∀ ω', q ω' = ∑ ω, if π ω = ω' then p ω else 0)
    (X : Ω' → α) : ent p (fun ω => X (π ω)) = ent q X := by
  have h1 : ∀ g : Ω' → ℝ, ∑ ω', q ω' * g ω' = ∑ ω, p ω * g (π ω) := by
    intro g
    simp only [hq, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    simp [ite_mul]
  have h2 : ∀ ω, mass p (fun ω => X (π ω)) ω = mass q X (π ω) := by
    intro ω
    have := h1 fun ω' => if X ω' = X (π ω) then 1 else 0
    simpa [mass] using this.symm
  simp only [ent, h2]
  rw [h1 fun ω' => Real.log (mass q X ω')]

lemma entropy_comp {q : Ω' → ℝ} (π : Ω → Ω') (hq : ∀ ω', q ω' = ∑ ω, if π ω = ω' then p ω else 0)
    (X : Ω' → α) : entropy p (fun ω => X (π ω)) = entropy q X := by
  rw [entropy, entropy, ent_comp π hq X, ← ent_comp π hq fun _ => ()]

/-- Entropy relative to `Z` is the sum of the entropies over the classes of `Z`. -/
lemma sum_entropy_class :
    ∑ z ∈ univ.image Z, entropy (fun ω => if Z ω = z then p ω else 0) X =
      ent p (fun ω => (X ω, Z ω)) - ent p Z := by
  have h1 : ∀ z, entropy (fun ω => if Z ω = z then p ω else 0) X =
      ∑ ω, if Z ω = z then p ω * (Real.log (mass p Z ω) -
        Real.log (mass p (fun ω => (X ω, Z ω)) ω)) else 0 := by
    intro z
    simp only [entropy, ent, neg_sub_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun ω _ => ?_
    split_ifs with h
    · rw [← mul_sub]
      congr 3
      · simp [mass, h]
      · simp only [mass, Prod.mk.injEq, h]
        refine sum_congr rfl fun ω' _ => ?_
        by_cases h1 : X ω' = X ω <;> by_cases h2 : Z ω' = z <;> simp [h1, h2]
    · simp
  simp only [h1]
  rw [sum_comm]
  simp only [ent, neg_sub_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_image_of_mem _ (mem_univ ω)), mul_sub]

/-- With weight one on a finite type, an injective map has entropy `n log n`. -/
lemma entropy_one_of_injective {X : Ω → α} (h : Function.Injective X) :
    entropy (fun _ => 1) X = Fintype.card Ω * Real.log (Fintype.card Ω) := by
  simp [entropy, ent, mass, h.eq_iff]

end

/-- A map with at most `N` values has entropy at most the total weight times `log N`. -/
lemma entropy_le_card {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) [DecidableEq α] {X : Ω → α} {N : ℕ} (hN : 0 < N)
    (h : (univ.image X).card ≤ N) : entropy p X ≤ (∑ ω, p ω) * Real.log N := by
  set T := ∑ ω, p ω with hT
  have hT0 : 0 ≤ T := sum_nonneg fun ω _ => hp ω
  have hunit : ∀ ω, mass p (fun _ : Ω => ()) ω = T := fun ω => by simp [mass, hT]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ ω, p ω * (T / (N * mass p X ω)) ≤ T := by
    calc ∑ ω, p ω * (T / (N * mass p X ω))
        = T / N * ∑ x ∈ univ.image X, ∑ ω, (if X ω = x then p ω / mass p X ω else 0) := by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          rw [sum_ite_eq, ite_eq_left (mem_image_of_mem _ (mem_univ ω)), div_mul_eq_div_div]
          ring
      _ ≤ T / N * ∑ x ∈ univ.image X, 1 := by
          gcongr with x _
          convert sum_class_le (p := p) (X := X) x
      _ ≤ T / N * N := by
          gcongr
          simpa using h
      _ = T := by field_simp
  have h2 : entropy p X - T * Real.log N ≤ ∑ ω, p ω * (T / (N * mass p X ω)) - T := by
    simp only [entropy, ent, hunit, neg_sub_neg]
    rw [← sum_mul, ← hT]
    have : T * Real.log T - ∑ ω, p ω * Real.log (mass p X ω) - T * Real.log N =
        ∑ ω, p ω * (Real.log T - Real.log (mass p X ω) - Real.log N) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← hT]
    rw [this, hT, ← sum_sub_distrib]
    refine sum_le_sum fun ω _ => ?_
    rcases (hp ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · have hx := mass_pos (X := X) hp h0
      have hTp : 0 < T := h0.trans_le (single_le_sum (f := p) (fun ω _ => hp ω) (mem_univ ω))
      have h3 := Real.log_le_sub_one_of_pos (div_pos hTp (mul_pos hN' hx))
      rw [Real.log_div hTp.ne' (mul_pos hN' hx).ne', Real.log_mul hN'.ne' hx.ne'] at h3
      rw [← hT]
      nlinarith [mul_le_mul_of_nonneg_left h3 h0.le]
  linarith

end Erdos84CycleSets
