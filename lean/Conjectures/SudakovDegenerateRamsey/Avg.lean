import Conjectures.SudakovDegenerateRamsey.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

/-!
# Uniform averages over products of finite sets

`pavg S f` is the mean of `f` over independent uniform choices `y i ∈ S i`. The score of a partial
assignment is the mean of a function over uniform choices of the missing values.
-/

namespace SudakovDegenerateRamsey

open Finset

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The mean of `f` over the product of the finite sets `S i`. -/
def pavg (S : ι → Finset V) (f : (ι → V) → ℝ) : ℝ :=
  (∑ y ∈ Fintype.piFinset S, f y) / ∏ i, (#(S i) : ℝ)

lemma pavg_nonneg {S : ι → Finset V} {f : (ι → V) → ℝ}
    (h : ∀ y, (∀ i, y i ∈ S i) → 0 ≤ f y) : 0 ≤ pavg S f :=
  div_nonneg (sum_nonneg fun y hy => h y (Fintype.mem_piFinset.mp hy))
    (prod_nonneg fun _ _ => by positivity)

lemma pavg_mono {S : ι → Finset V} {f g : (ι → V) → ℝ}
    (h : ∀ y, (∀ i, y i ∈ S i) → f y ≤ g y) : pavg S f ≤ pavg S g :=
  div_le_div_of_nonneg_right (sum_le_sum fun y hy => h y (Fintype.mem_piFinset.mp hy))
    (prod_nonneg fun _ _ => by positivity)

lemma pavg_congr {S : ι → Finset V} {f g : (ι → V) → ℝ}
    (h : ∀ y, (∀ i, y i ∈ S i) → f y = g y) : pavg S f = pavg S g :=
  le_antisymm (pavg_mono fun y hy => (h y hy).le) (pavg_mono fun y hy => (h y hy).ge)

lemma pavg_add (S : ι → Finset V) (f g : (ι → V) → ℝ) :
    pavg S (fun y => f y + g y) = pavg S f + pavg S g := by
  simp only [pavg, sum_add_distrib, add_div]

lemma pavg_mul_left (S : ι → Finset V) (c : ℝ) (f : (ι → V) → ℝ) :
    pavg S (fun y => c * f y) = c * pavg S f := by
  simp only [pavg, ← mul_sum, mul_div_assoc]

lemma prod_card_pos {S : ι → Finset V} (hS : ∀ i, (S i).Nonempty) :
    (0 : ℝ) < ∏ i, (#(S i) : ℝ) :=
  prod_pos fun i _ => by exact_mod_cast card_pos.mpr (hS i)

lemma pavg_const {S : ι → Finset V} (hS : ∀ i, (S i).Nonempty) (c : ℝ) :
    pavg S (fun _ => c) = c := by
  have := prod_card_pos hS
  rw [pavg, sum_const, Fintype.card_piFinset, nsmul_eq_mul]
  push_cast
  field_simp

/-- Resampling one coordinate. -/
lemma sum_resample [DecidableEq ι] (S : ι → Finset V) (u : ι) (g : (ι → V) → ℝ) :
    ∑ a ∈ S u, ∑ y ∈ Fintype.piFinset S, g (Function.update y u a) =
      #(S u) * ∑ y ∈ Fintype.piFinset S, g y := by
  rw [← nsmul_eq_mul, ← sum_const, ← sum_product', ← sum_product']
  refine sum_nbij' (fun p => (p.2 u, Function.update p.2 u p.1))
    (fun p => (p.2 u, Function.update p.2 u p.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, y⟩ h
    simp only [mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨h.2 u, fun i => ?_⟩
    by_cases hi : i = u
    · subst hi; simpa using h.1
    · simpa [Function.update_of_ne hi] using h.2 i
  · rintro ⟨a, y⟩ h
    simp only [mem_product, Fintype.mem_piFinset] at h ⊢
    refine ⟨h.2 u, fun i => ?_⟩
    by_cases hi : i = u
    · subst hi; simpa using h.1
    · simpa [Function.update_of_ne hi] using h.2 i
  · rintro ⟨a, y⟩ _; simp
  · rintro ⟨a, y⟩ _; simp
  · rintro ⟨a, y⟩ _; simp

/-- The mean of `f` when the values on `s` are those of `φ` and the others are uniform. -/
def score (S : ι → Finset V) (f : (ι → V) → ℝ) (s : Finset ι) (φ : ι → V) : ℝ :=
  pavg S (fun y => f (s.piecewise φ y))

lemma piecewise_insert_update (s : Finset ι) {u : ι} (hu : u ∉ s) (φ y : ι → V) (a : V) :
    (insert u s).piecewise (Function.update φ u a) y = s.piecewise φ (Function.update y u a) := by
  ext i
  by_cases hi : i = u
  · subst hi; simp [hu]
  · by_cases his : i ∈ s <;> simp [hi, his]

lemma sum_score (S : ι → Finset V) (f : (ι → V) → ℝ) {s : Finset ι} {u : ι} (hu : u ∉ s)
    (φ : ι → V) :
    ∑ a ∈ S u, score S f (insert u s) (Function.update φ u a) = #(S u) * score S f s φ := by
  simp only [score, pavg, piecewise_insert_update s hu, ← sum_div]
  rw [sum_resample S u (fun y => f (s.piecewise φ y)), mul_div_assoc]

lemma score_nonneg {S : ι → Finset V} {f : (ι → V) → ℝ} (hf : ∀ y, 0 ≤ f y) (s : Finset ι)
    (φ : ι → V) : 0 ≤ score S f s φ := pavg_nonneg fun _ _ => hf _

lemma score_empty (S : ι → Finset V) (f : (ι → V) → ℝ) (φ : ι → V) :
    score S f ∅ φ = pavg S f := by simp [score]

lemma score_univ {S : ι → Finset V} (hS : ∀ i, (S i).Nonempty) (f : (ι → V) → ℝ) (φ : ι → V) :
    score S f univ φ = f φ := by simp [score, pavg_const hS]

/-- If `f` only depends on the values on `s`, the score is the value of `f`. -/
lemma score_eq {S : ι → Finset V} (hS : ∀ i, (S i).Nonempty) {f : (ι → V) → ℝ} {s : Finset ι}
    (hf : ∀ y z, (∀ i ∈ s, y i = z i) → f y = f z) (φ : ι → V) : score S f s φ = f φ := by
  rw [← pavg_const hS (f φ)]
  exact pavg_congr fun y _ => hf _ _ fun i hi => by simp [hi]

/-- Few values of one coordinate raise the score by more than a factor `γ`. -/
lemma card_score_gt {S : ι → Finset V} {f : (ι → V) → ℝ} (hf : ∀ y, 0 ≤ f y) {s : Finset ι} {u : ι}
    (hu : u ∉ s) (φ : ι → V) {γ : ℝ} (hγ : 0 < γ) :
    (#{a ∈ S u | γ * score S f s φ < score S f (insert u s) (Function.update φ u a)} : ℝ)
      ≤ #(S u) / γ := by
  set B := {a ∈ S u | γ * score S f s φ < score S f (insert u s) (Function.update φ u a)}
  have h0 := score_nonneg (S := S) hf s φ
  have hsum := sum_score S f hu φ
  have hle : ∑ a ∈ B, score S f (insert u s) (Function.update φ u a) ≤ #(S u) * score S f s φ := by
    rw [← hsum]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => score_nonneg hf _ _
  rcases B.eq_empty_or_nonempty with hB | hB
  · rw [hB]; simp; positivity
  have hlt : #B * (γ * score S f s φ) < #(S u) * score S f s φ := by
    refine lt_of_lt_of_le ?_ hle
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty hB fun a ha => (mem_filter.mp ha).2
  have hpos : 0 < score S f s φ := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hlt; simp at hlt
  rw [le_div_iff₀ hγ]
  have : #B * γ * score S f s φ < #(S u) * score S f s φ := by rw [mul_assoc]; exact hlt
  exact (lt_of_mul_lt_mul_right this h0).le

/-- The mean of a function of some of the coordinates. -/
lemma pavg_comp {S : ι → Finset V} (hS : ∀ i, (S i).Nonempty) (e : κ ↪ ι) (f : (κ → V) → ℝ) :
    pavg S (fun y => f (y ∘ e)) = pavg (fun k => S (e k)) f := by
  set D : ℝ := ∏ i ∈ (univ.image e)ᶜ, (#(S i) : ℝ)
  have hD : 0 < D := prod_pos fun i _ => by exact_mod_cast card_pos.mpr (hS i)
  have hsplit : ∏ i, (#(S i) : ℝ) = (∏ k, (#(S (e k)) : ℝ)) * D := by
    rw [← prod_mul_prod_compl (univ.image e), prod_image (fun a _ b _ h => e.injective h)]
  have hfib : ∀ y ∈ Fintype.piFinset (fun k => S (e k)),
      (#{z ∈ Fintype.piFinset S | z ∘ e = y} : ℝ) = D := by
    intro y hy
    rw [Fintype.mem_piFinset] at hy
    let T : ι → Finset V := fun i => if h : ∃ k, e k = i then {y h.choose} else S i
    have hT : {z ∈ Fintype.piFinset S | z ∘ e = y} = Fintype.piFinset T := by
      ext z
      simp only [mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases h : ∃ k, e k = i
        · have : z i = y h.choose := by rw [← h2]; simp [h.choose_spec]
          simp only [T, dite_eq_left h, this, mem_singleton]
        · simpa only [T, dite_eq_right h] using h1 i
      · intro hz
        have h2 : z ∘ e = y := by
          ext k
          have h : ∃ k', e k' = e k := ⟨k, rfl⟩
          have h3 := hz (e k)
          simp only [T, dite_eq_left h, mem_singleton] at h3
          rw [Function.comp_apply, h3, e.injective h.choose_spec]
        refine ⟨fun i => ?_, h2⟩
        by_cases h : ∃ k, e k = i
        · obtain ⟨k, rfl⟩ := h
          have := hy k; rw [← h2] at this; exact this
        · have := hz i; simpa only [T, dite_eq_right h] using this
    rw [hT, Fintype.card_piFinset]
    push_cast
    rw [← prod_mul_prod_compl (univ.image e), prod_eq_one, one_mul]
    · refine prod_congr rfl fun i hi => ?_
      have h : ¬ ∃ k, e k = i := by simpa using hi
      simp only [T, dite_eq_right h]
    · intro i hi
      have h : ∃ k, e k = i := by simpa using hi
      simp only [T, dite_eq_left h, card_singleton, Nat.cast_one]
  have hnum : ∑ z ∈ Fintype.piFinset S, f (z ∘ e) =
      (∑ y ∈ Fintype.piFinset (fun k => S (e k)), f y) * D := by
    rw [← sum_fiberwise_of_maps_to (s := Fintype.piFinset S)
      (t := Fintype.piFinset fun k => S (e k)) (g := fun z => z ∘ e), sum_mul]
    · refine sum_congr rfl fun y hy => ?_
      rw [← hfib y hy, sum_congr rfl (g := fun _ => f y) fun z hz => by rw [(mem_filter.mp hz).2],
        sum_const, nsmul_eq_mul, mul_comm]
    · intro z hz
      rw [Fintype.mem_piFinset] at hz ⊢; exact fun k => hz (e k)
  rw [pavg, pavg, hnum, hsplit, mul_div_mul_right _ _ hD.ne']

/-- Cauchy–Schwarz for uniform averages. -/
lemma pavg_sq_le {S : ι → Finset V} (hS : ∀ i, (S i).Nonempty) (f : (ι → V) → ℝ) :
    pavg S f ^ 2 ≤ pavg S (fun y => f y ^ 2) := by
  have h := pavg_nonneg (S := S) (f := fun y => (f y - pavg S f) ^ 2) fun _ _ => sq_nonneg _
  have h2 : pavg S (fun y => (f y - pavg S f) ^ 2) =
      pavg S (fun y => f y ^ 2) + (-2 * pavg S f * pavg S f + pavg S f ^ 2) := by
    rw [← pavg_mul_left, ← pavg_const hS (pavg S f ^ 2), ← pavg_add, ← pavg_add]
    exact pavg_congr fun y _ => by ring
  rw [h2] at h; linarith

end

end SudakovDegenerateRamsey
