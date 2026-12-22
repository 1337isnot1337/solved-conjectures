import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Erdős 301 density: basic objects

Admissibility conditions closed under subsets and division by a common divisor,
the maximal admissible sizes `G P S t`, the splitting comparison lemma, and the
discrete Abel sums `Psi`.
-/

namespace Erdos301Density

open Finset

/-- The hypotheses of the written theorem: the empty set is admissible, admissibility
passes to subsets, and dividing every member of an admissible set of positive integers
by a common positive divisor keeps it admissible. -/
structure Hereditary (P : Finset ℕ → Prop) : Prop where
  empty : P ∅
  subset : ∀ ⦃A B : Finset ℕ⦄, P A → B ⊆ A → P B
  div : ∀ ⦃A : Finset ℕ⦄ ⦃d : ℕ⦄, (∀ a ∈ A, 0 < a) → P A → 0 < d →
    (∀ a ∈ A, d ∣ a) → P (A.image (· / d))

open Classical in
/-- Largest size of an admissible subset of `S ∩ [1,t]`. -/
noncomputable def G (P : Finset ℕ → Prop) (S : ℕ → Prop) (t : ℕ) : ℕ :=
  ((((Finset.Icc 1 t).filter S).powerset).filter P).sup Finset.card

section G

variable {P : Finset ℕ → Prop} (hP : Hereditary P)

open Classical in
theorem card_le_G {S : ℕ → Prop} {t : ℕ} {A : Finset ℕ}
    (hA : A ⊆ (Finset.Icc 1 t).filter S) (hPA : P A) : A.card ≤ G P S t := by
  unfold G
  exact Finset.le_sup (f := Finset.card) (by simp [hA, hPA])

include hP in
open Classical in
theorem exists_G (S : ℕ → Prop) (t : ℕ) :
    ∃ A ⊆ (Finset.Icc 1 t).filter S, P A ∧ A.card = G P S t := by
  unfold G
  have hne : ((((Finset.Icc 1 t).filter S).powerset).filter P).Nonempty :=
    ⟨∅, by simp [hP.empty]⟩
  obtain ⟨A, hA, hc⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA
  exact ⟨A, hA.1, hA.2, hc.symm⟩

theorem G_zero (S : ℕ → Prop) : G P S 0 = 0 := by
  classical
  unfold G
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro A hA
  simp only [Finset.mem_filter, Finset.mem_powerset] at hA
  have : A = ∅ := Finset.subset_empty.1 (fun x hx => by
    have := hA.1 hx
    simp at this)
  rw [this, Finset.card_empty]

theorem G_congr {S S' : ℕ → Prop} {t : ℕ} (h : ∀ n, 1 ≤ n → n ≤ t → (S n ↔ S' n)) :
    G P S t = G P S' t := by
  classical
  unfold G
  have : (Finset.Icc 1 t).filter S = (Finset.Icc 1 t).filter S' := by
    apply Finset.filter_congr
    intro n hn
    simp only [Finset.mem_Icc] at hn
    exact h n hn.1 hn.2
  rw [this]

include hP in
theorem G_mono (S : ℕ → Prop) {t t' : ℕ} (h : t ≤ t') : G P S t ≤ G P S t' := by
  classical
  obtain ⟨A, hA, hPA, hc⟩ := exists_G hP S t
  rw [← hc]
  apply card_le_G _ hPA
  intro n hn
  have := hA hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at this ⊢
  exact ⟨⟨this.1.1, this.1.2.trans h⟩, this.2⟩

include hP in
theorem G_le (S : ℕ → Prop) (t : ℕ) : G P S t ≤ t := by
  classical
  obtain ⟨A, hA, -, hc⟩ := exists_G hP S t
  rw [← hc]
  calc A.card ≤ ((Finset.Icc 1 t).filter S).card := Finset.card_le_card hA
    _ ≤ (Finset.Icc 1 t).card := Finset.card_filter_le _ _
    _ = t := by simp

include hP in
theorem G_succ_le (S : ℕ → Prop) (t : ℕ) : G P S (t + 1) ≤ G P S t + 1 := by
  classical
  obtain ⟨A, hA, hPA, hc⟩ := exists_G hP S (t + 1)
  rw [← hc]
  have h1 : (A.erase (t + 1)).card ≤ G P S t := by
    apply card_le_G _ (hP.subset hPA (Finset.erase_subset _ _))
    intro n hn
    have hn' := Finset.mem_erase.1 hn
    have := hA hn'.2
    simp only [Finset.mem_filter, Finset.mem_Icc] at this ⊢
    refine ⟨⟨this.1.1, ?_⟩, this.2⟩
    have := this.1.2
    have := hn'.1
    omega
  have h2 := Finset.pred_card_le_card_erase (s := A) (a := t + 1)
  omega

include hP in
theorem G_succ_of_not (S : ℕ → Prop) (t : ℕ) (h : ¬ S (t + 1)) :
    G P S (t + 1) = G P S t := by
  classical
  apply le_antisymm _ (G_mono hP S (Nat.le_succ t))
  obtain ⟨A, hA, hPA, hc⟩ := exists_G hP S (t + 1)
  rw [← hc]
  apply card_le_G _ hPA
  intro n hn
  have := hA hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at this ⊢
  refine ⟨⟨this.1.1, ?_⟩, this.2⟩
  rcases Nat.lt_or_ge n (t + 1) with h' | h'
  · omega
  · exfalso
    have : n = t + 1 := le_antisymm this.1.2 h'
    subst this
    exact h this.2

include hP in
/-- The splitting comparison: if every member of `S'` is `b * a` with `b ∈ T` and
`a ∈ S`, then `G S' t ≤ ∑_{b ∈ T} G S (t / b)`. -/
theorem G_le_sum (S S' : ℕ → Prop) (T : Finset ℕ) (hT : ∀ b ∈ T, 0 < b)
    (hcov : ∀ n, 1 ≤ n → S' n → ∃ b ∈ T, b ∣ n ∧ S (n / b)) (t : ℕ) :
    G P S' t ≤ ∑ b ∈ T, G P S (t / b) := by
  classical
  obtain ⟨A, hA, hPA, hc⟩ := exists_G hP S' t
  rw [← hc]
  have hAmem : ∀ n ∈ A, 1 ≤ n ∧ n ≤ t ∧ S' n := by
    intro n hn
    have := hA hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  let rep : ℕ → ℕ := fun n =>
    if h : 1 ≤ n ∧ S' n then Classical.choose (hcov n h.1 h.2) else 0
  have hrep : ∀ n ∈ A, rep n ∈ T ∧ rep n ∣ n ∧ S (n / rep n) := by
    intro n hn
    obtain ⟨h1, -, h3⟩ := hAmem n hn
    have hh : 1 ≤ n ∧ S' n := ⟨h1, h3⟩
    simp only [rep, dite_eq_left hh]
    exact Classical.choose_spec (hcov n h1 h3)
  rw [Finset.card_eq_sum_card_fiberwise (f := rep) (t := T) (fun n hn => (hrep n hn).1)]
  apply Finset.sum_le_sum
  intro b hb
  have hb0 := hT b hb
  set Ab := A.filter (fun n => rep n = b) with hAb
  have hsub : Ab ⊆ A := Finset.filter_subset _ _
  have hdvd : ∀ n ∈ Ab, b ∣ n := by
    intro n hn
    have hn' := Finset.mem_filter.1 hn
    have := (hrep n hn'.1).2.1
    rwa [hn'.2] at this
  have hpos : ∀ n ∈ Ab, 0 < n := fun n hn => (hAmem n (hsub hn)).1
  have hPimg : P (Ab.image (· / b)) :=
    hP.div hpos (hP.subset hPA hsub) hb0 hdvd
  have hinj : Set.InjOn (· / b) (Ab : Set ℕ) := by
    intro x hx y hy hxy
    simp only at hxy
    have hx' := hdvd x hx
    have hy' := hdvd y hy
    rw [← Nat.div_mul_cancel hx', ← Nat.div_mul_cancel hy', hxy]
  rw [← Finset.card_image_of_injOn hinj]
  apply card_le_G _ hPimg
  intro m hm
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
  obtain ⟨h1, h2, -⟩ := hAmem n (hsub hn)
  have hn' := Finset.mem_filter.1 hn
  have hS := (hrep n hn'.1).2.2
  rw [hn'.2] at hS
  simp only [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨?_, Nat.div_le_div_right h2⟩, hS⟩
  obtain ⟨k, hk⟩ := hdvd n hn
  rw [hk, Nat.mul_div_cancel_left _ hb0]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp at hk; omega
  · exact h

end G

/-! ## Discrete Abel sums -/

/-- `Psi X g = ∑_{a=1}^{X} (g a - g (a-1)) / a`. -/
noncomputable def Psi (X : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 X, (g a - g (a - 1)) / a

theorem Psi_zero (g : ℕ → ℝ) : Psi 0 g = 0 := by simp [Psi]

theorem Psi_succ (X : ℕ) (g : ℕ → ℝ) :
    Psi (X + 1) g = Psi X g + (g (X + 1) - g X) / (X + 1 : ℕ) := by
  unfold Psi
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp

theorem Psi_abel (g : ℕ → ℝ) (hg : g 0 = 0) (X : ℕ) :
    Psi X g = g X / X + ∑ t ∈ Finset.Ico 1 X, g t / ((t : ℝ) * (t + 1)) := by
  induction X with
  | zero => simp [Psi, hg]
  | succ X ih =>
    rw [Psi_succ, ih]
    rcases Nat.eq_zero_or_pos X with h | h
    · subst h; simp [hg]
    · rw [Finset.sum_Ico_succ_top (by omega)]
      have hX : (0 : ℝ) < X := by exact_mod_cast h
      push_cast
      field_simp
      ring

theorem Psi_sub (X : ℕ) (g h : ℕ → ℝ) : Psi X (fun a => g a - h a) = Psi X g - Psi X h := by
  unfold Psi
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem Psi_sum {ι : Type*} (s : Finset ι) (X : ℕ) (g : ι → ℕ → ℝ) :
    Psi X (fun a => ∑ i ∈ s, g i a) = ∑ i ∈ s, Psi X (g i) := by
  unfold Psi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_sub_distrib, Finset.sum_div]

theorem Psi_div (g : ℕ → ℝ) {b : ℕ} (hb : 0 < b) (X : ℕ) :
    Psi X (fun a => g (a / b)) = Psi (X / b) g / b := by
  induction X with
  | zero => simp [Psi_zero]
  | succ X ih =>
    rw [Psi_succ, ih, Nat.succ_div]
    by_cases hd : b ∣ X + 1
    · rw [ite_eq_left hd, Psi_succ]
      have hbX : ((X / b + 1 : ℕ) : ℝ) * b = ((X + 1 : ℕ) : ℝ) := by
        have : (X / b + 1) * b = X + 1 := by
          rw [← Nat.succ_div_of_dvd hd]; exact Nat.div_mul_cancel hd
        exact_mod_cast this
      have hb' : (0 : ℝ) < b := by exact_mod_cast hb
      have h1 : (0 : ℝ) < ((X / b + 1 : ℕ) : ℝ) := by positivity
      rw [← hbX]
      field_simp
    · rw [ite_eq_right hd]
      simp

theorem sum_le_Psi (g : ℕ → ℝ) (hg : g 0 = 0) (hpos : ∀ t, 0 ≤ g t) {Z X : ℕ} (hZX : Z < X) :
    ∑ t ∈ Finset.Icc 1 Z, g t / ((t : ℝ) * (t + 1)) ≤ Psi X g := by
  rw [Psi_abel g hg]
  have h1 : 0 ≤ g X / X := div_nonneg (hpos X) (Nat.cast_nonneg _)
  have h2 : ∑ t ∈ Finset.Icc 1 Z, g t / ((t : ℝ) * (t + 1)) ≤
      ∑ t ∈ Finset.Ico 1 X, g t / ((t : ℝ) * (t + 1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      simp only [Finset.mem_Icc, Finset.mem_Ico] at ht ⊢
      omega
    · intro t _ _
      apply div_nonneg (hpos t)
      positivity
  linarith

end Erdos301Density
