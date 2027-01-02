import Conjectures.RelayInitialSlope.ExponentMin
import Conjectures.RelayInitialSlope.TwoAux

/-!
# The two-auxiliary bound is attained

Each auxiliary is reduced to at most `|X||A||Y||Z| + 3` values, the two reduced auxiliaries are coupled
independently given the base variables, and compactness gives a maximizer.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X A Y Z : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype Z]
  {K : X → A → Y × Z → ℝ}

/-- `Admissible` for a law on the base variables and two auxiliaries. -/
abbrev LawAdm {σ τ : Type*} [Fintype σ] [Fintype τ] (K : X → A → Y × Z → ℝ)
    (Q : (X × A × Y × Z) × σ × τ → ℝ) : Prop :=
  Admissible K Q (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2)
    (fun w => w.2.1) (fun w => w.2.2)

/-- `twoRate` for a law on the base variables and two auxiliaries. -/
noncomputable abbrev lawRate {σ τ : Type*} [Fintype σ] [Fintype τ]
    (Q : (X × A × Y × Z) × σ × τ → ℝ) : ℝ :=
  twoRate Q (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2)
    (fun w => w.2.1) (fun w => w.2.2)

lemma push_pair {α β : Type*} [Fintype α] [Fintype β] (r : α × β → ℝ) :
    push r (Prod.fst ⋈ Prod.snd) = r := by funext v; simp [push, pr]

/-- Reduce an auxiliary while keeping the base law and the averages of three functionals. -/
lemma reduce_avg {𝔅 𝒰 : Type*} [Fintype 𝔅] [Fintype 𝒰] {p : 𝔅 × 𝒰 → ℝ} (hp : IsLaw p)
    (φ : Fin 3 → (𝔅 → ℝ) → ℝ) {N : ℕ} (hN : N = Fintype.card 𝔅 + 3) :
    ∃ (q : 𝒰 → 𝔅 → ℝ) (w : Fin N → ℝ) (s : Fin N → 𝒰),
      (∀ i, IsLaw (q i)) ∧ IsLaw w ∧ p = mixLaw (push p Prod.snd) q ∧
      push (mixLaw w fun i => q (s i)) Prod.fst = push p Prod.fst ∧
      ∀ k, ∑ j, w j * φ k (q (s j)) = ∑ i, push p Prod.snd i * φ k (q i) := by
  subst hN
  obtain ⟨q, hq, hd⟩ := disintegrate hp Prod.fst Prod.snd
  rw [push_pair] at hd
  obtain ⟨w, s, hw, -, h1, h2⟩ := caratheodory (push_isLaw hp Prod.snd) hq φ
  refine ⟨q, w, s, hq, hw, hd, ?_, h2⟩
  funext b
  rw [push_mixLaw, h1, ← push_mixLaw, ← hd]

section names
variable {Ω α β β₁ β₂ γ : Type*} [Fintype Ω] (p : Ω → ℝ) (f : Ω → α) (g : Ω → β) (g₁ : Ω → β₁)
  (g₂ : Ω → β₂) (t : Ω → γ)

lemma Hc_split : Hc p f ((fun v => (g v, g₁ v)) ⋈ t) = Hc p f (g ⋈ g₁ ⋈ t) :=
  Hc_name (fun _ _ => by simp only [pr_apply, Prod.mk.injEq]; tauto) f

lemma Hc_rot₀ : Hc p f ((fun _ => ()) ⋈ t) = Hc p f t :=
  Hc_name (fun _ _ => by simp only [pr_apply, Prod.mk.injEq, true_and]) f

lemma Hc_rot₂ : Hc p f ((fun v => (g v, g₁ v)) ⋈ t) = Hc p f (t ⋈ g ⋈ g₁) :=
  Hc_name (fun _ _ => by simp only [pr_apply, Prod.mk.injEq]; tauto) f

lemma Hc_rot₃ : Hc p f ((fun v => (g v, g₁ v, g₂ v)) ⋈ t) = Hc p f (t ⋈ g ⋈ g₁ ⋈ g₂) :=
  Hc_name (fun _ _ => by simp only [pr_apply, Prod.mk.injEq]; tauto) f

end names

section
variable {σ : Type*} [Fintype σ]

lemma Hc_base {κ α β : Type*} [Fintype κ] {p : (X × A × Y × Z) × σ → ℝ}
    {p₁ : (X × A × Y × Z) × κ → ℝ} (h : push p₁ Prod.fst = push p Prod.fst) (f : X × A × Y × Z → α)
    (g : X × A × Y × Z → β) :
    Hc p₁ (fun w => f w.1) (fun w => g w.1) = Hc p (fun w => f w.1) (fun w => g w.1) :=
  congrArg₂ (· - ·) (H_base h fun c => (f c, g c)) (H_base h g)

/-- The reduction of the first auxiliary. -/
lemma reduce_U {p : (X × A × Y × Z) × σ → ℝ} (hp : IsLaw p) :
    ∃ p₁ : (X × A × Y × Z) × Fin (auxCard X A Y Z) → ℝ, IsLaw p₁ ∧
      push p₁ Prod.fst = push p Prod.fst ∧
      Gq p₁ (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd =
        Gq p (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
      dq p₁ (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd =
        dq p (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
      (¬ NoSelfInterference K → MIc p₁ Prod.snd (fun w => w.1.2.2.1)
          ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2) =
        MIc p Prod.snd (fun w => w.1.2.2.1)
          ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2)) ∧
      (NoSelfInterference K → MIc p₁ Prod.snd ((fun w => w.1.2.2.1) ⋈ fun w => w.1.2.2.2)
          ((fun w => w.1.1) ⋈ fun w => w.1.2.1) =
        MIc p Prod.snd ((fun w => w.1.2.2.1) ⋈ fun w => w.1.2.2.2)
          ((fun w => w.1.1) ⋈ fun w => w.1.2.1)) := by
  obtain ⟨q, w, s, hq, hw, hd, hb, hφ⟩ := reduce_avg hp ![
    fun q => Hc q (fun c => c.2.2.1) (fun c => (c.2.1, c.2.2.2)),
    fun q => Hc q (fun c => c.2.2.2) (fun _ => ()) - Hc q (fun c => c.2.2.1) (fun _ => ()),
    fun q => if NoSelfInterference K then Hc q (fun c => (c.2.2.1, c.2.2.2)) (fun c => (c.1, c.2.1))
      else Hc q (fun c => c.2.2.1) (fun c => (c.1, c.2.1, c.2.2.2))]
    (N := auxCard X A Y Z) rfl
  have hw₀ := push_isLaw hp Prod.snd
  have hq' : ∀ i, IsLaw (q (s i)) := fun i => hq _
  have f0 := hφ 0
  have f1 := hφ 1
  have f2 := hφ 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_sub, sum_sub_distrib] at f0 f1 f2
  simp only [← Hc_mixLaw hw hq', ← Hc_mixLaw hw₀ hq, ← hd] at f0 f1
  refine ⟨mixLaw w fun i => q (s i), mixLaw_isLaw hw hq', hb, ?_, ?_, fun hs => ?_, fun hs => ?_⟩
  · rw [Gq_eq, Gq_eq]
    have e1 := Hc_base hb (fun c => c.2.2.2) (fun c => c.2.1)
    have e2 := Hc_base hb (fun c => (c.2.2.1, c.2.2.2)) (fun c => (c.1, c.2.1))
    rw [Hc_split, Hc_split] at f0
    change _ = Hc p (fun w => w.1.2.2.2) (fun w => w.1.2.1) + _ -
      Hc p (fun w => (w.1.2.2.1, w.1.2.2.2)) (fun w => (w.1.1, w.1.2.1))
    rw [← e1, ← e2, ← f0]; rfl
  · rw [dq_eq, dq_eq]
    have e1 := H_base hb fun c => c.2.2.2
    have e2 := H_base hb fun c => c.2.2.1
    rw [Hc_rot₀, Hc_rot₀, Hc_rot₀, Hc_rot₀] at f1
    simp only [Function.comp_def] at e1 e2
    rw [e1, e2]; linarith
  · rw [MIc_comm, MIc_comm p]
    unfold MIc
    simp only [hs, ite_false, ← Hc_mixLaw hw hq', ← Hc_mixLaw hw₀ hq, ← hd] at f2
    have e1 := Hc_base hb (fun c => c.2.2.1) (fun c => (c.1, c.2.1, c.2.2.2))
    rw [Hc_rot₃, Hc_rot₃] at f2
    exact congrArg₂ (· - ·) e1 f2
  · rw [MIc_comm, MIc_comm p]
    unfold MIc
    simp only [hs, ite_true, ← Hc_mixLaw hw hq', ← Hc_mixLaw hw₀ hq, ← hd] at f2
    have e1 := Hc_base hb (fun c => (c.2.2.1, c.2.2.2)) (fun c => (c.1, c.2.1))
    rw [Hc_rot₂, Hc_rot₂] at f2
    exact congrArg₂ (· - ·) e1 f2

/-- The reduction of the second auxiliary. -/
lemma reduce_V {p : (X × A × Y × Z) × σ → ℝ} (hp : IsLaw p) :
    ∃ p₁ : (X × A × Y × Z) × Fin (auxCard X A Y Z) → ℝ, IsLaw p₁ ∧
      push p₁ Prod.fst = push p Prod.fst ∧
      Lq p₁ (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd =
        Lq p (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
      Fq p₁ (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd =
        Fq p (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
      Bq p₁ (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd =
        Bq p (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
      dq p₁ (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) (Prod.snd ⋈ fun w => w.1.2.1) =
        dq p (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) (Prod.snd ⋈ fun w => w.1.2.1) := by
  obtain ⟨q, w, s, hq, hw, hd, hb, hφ⟩ := reduce_avg hp φ₃ (N := auxCard X A Y Z) rfl
  have hq' : ∀ i, IsLaw (q (s i)) := fun i => hq _
  have hsnd : push (mixLaw w fun i => q (s i)) Prod.snd = w := push_mixLaw_snd w hq'
  have hp₁ := mixLaw_isLaw hw hq'
  obtain ⟨k1, k2, k3⟩ := LFB_of_avg (p := mixLaw w fun i => q (s i)) (p₁ := p) (u := Prod.snd)
    (u₁ := Prod.snd) (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2)
    hp₁ hp (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2) hb hq' hq
    (by rw [hsnd]; exact push_pair _) ((push_pair p).trans hd) (fun j => by rw [hsnd]; exact hφ j)
  refine ⟨_, hp₁, hb, k1, k2, k3, ?_⟩
  have g1 := Fq_eq_Bq (mixLaw w fun i => q (s i)) (fun w => w.1.1) (fun w => w.1.2.1)
    (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd
  have g2 := Fq_eq_Bq p (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1)
    (fun w => w.1.2.2.2) Prod.snd
  have g3 : MI (mixLaw w fun i => q (s i)) (fun w => w.1.2.1) (fun w => w.1.2.2.2) =
      MI p (fun w => w.1.2.1) (fun w => w.1.2.2.2) := by
    unfold MI
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (H_base hb fun c => c.2.1) (H_base hb fun c => c.2.2.2))
      (H_base hb fun c => (c.2.1, c.2.2.2))
  rw [k2, k3, g3] at g1
  linarith

end

/-- The coupling of two auxiliaries which is independent given the base variable. -/
lemma exists_coupling {𝔅 κ κ' : Type*} [Fintype 𝔅] [Fintype κ] [Fintype κ'] {p : 𝔅 × κ → ℝ}
    {p' : 𝔅 × κ' → ℝ} (hp : IsLaw p) (hp' : IsLaw p') (h : push p Prod.fst = push p' Prod.fst) :
    ∃ Q : 𝔅 × κ × κ' → ℝ, IsLaw Q ∧ push Q (fun w => (w.1, w.2.1)) = p ∧
      push Q (fun w => (w.1, w.2.2)) = p' := by
  have m : ∀ b, push p Prod.fst b = ∑ i, p (b, i) := fun b => by
    unfold push; rw [Fintype.sum_prod_type, sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]; simp
  have m' : ∀ b, push p Prod.fst b = ∑ i, p' (b, i) := fun b => by
    rw [h]
    unfold push; rw [Fintype.sum_prod_type, sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]; simp
  have z : ∀ b i, push p Prod.fst b = 0 → p (b, i) = 0 := fun b i h0 => by
    rw [m] at h0; exact (sum_eq_zero_iff_of_nonneg fun _ _ => hp.nonneg _).1 h0 i (mem_univ _)
  have z' : ∀ b i, push p Prod.fst b = 0 → p' (b, i) = 0 := fun b i h0 => by
    rw [m'] at h0; exact (sum_eq_zero_iff_of_nonneg fun _ _ => hp'.nonneg _).1 h0 i (mem_univ _)
  let Q : 𝔅 × κ × κ' → ℝ := fun w => p (w.1, w.2.1) * p' (w.1, w.2.2) / push p Prod.fst w.1
  have e1 : ∀ b i, ∑ j, Q (b, i, j) = p (b, i) := fun b i => by
    simp only [Q, ← sum_div, ← mul_sum, ← m']
    by_cases h0 : push p Prod.fst b = 0
    · rw [z b i h0]; simp
    · rw [mul_div_cancel_right₀ _ h0]
  have e2 : ∀ b j, ∑ i, Q (b, i, j) = p' (b, j) := fun b j => by
    simp only [Q, ← sum_div, ← sum_mul, ← m]
    by_cases h0 : push p Prod.fst b = 0
    · rw [z' b j h0]; simp
    · rw [mul_div_cancel_left₀ _ h0]
  refine ⟨Q, ⟨fun w => div_nonneg (mul_nonneg (hp.nonneg _) (hp'.nonneg _))
    ((push_isLaw hp _).nonneg _), ?_⟩, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, e1]
    rw [← hp.sum_one, Fintype.sum_prod_type]
  · funext ⟨b, i⟩
    rw [← e1]
    unfold push
    rw [Fintype.sum_prod_type, sum_eq_single b (fun c _ hc => by simp [hc]) (by simp),
      Fintype.sum_prod_type, sum_eq_single i (fun c _ hc => by simp [hc]) (by simp)]
    simp
  · funext ⟨b, j⟩
    rw [← e2]
    unfold push
    rw [Fintype.sum_prod_type, sum_eq_single b (fun c _ hc => by simp [hc]) (by simp),
      Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => by simp

lemma HasChannel.congr {Ω Ω₁ : Type*} [Fintype Ω] [Fintype Ω₁] {p : Ω → ℝ} {p₁ : Ω₁ → ℝ}
    {b : Ω → X × A × Y × Z} {b₁ : Ω₁ → X × A × Y × Z} (h : push p₁ b₁ = push p b)
    (hK : HasChannel K p (fun w => (b w).1) (fun w => (b w).2.1) (fun w => (b w).2.2.1)
      fun w => (b w).2.2.2) :
    HasChannel K p₁ (fun w => (b₁ w).1) (fun w => (b₁ w).2.1) (fun w => (b₁ w).2.2.1)
      fun w => (b₁ w).2.2.2 := by
  intro x₀ a₀ y₀ z₀
  have h1 := hK x₀ a₀ y₀ z₀
  have e1 := push_comp p b id
  have e2 := push_comp p₁ b₁ id
  have e3 := push_comp p b fun c => (c.1, c.2.1)
  have e4 := push_comp p₁ b₁ fun c => (c.1, c.2.1)
  rw [h] at e2 e4
  exact ((congrFun (e2.symm.trans e1) _).trans h1).trans
    (congrArg (· * _) (congrFun (e3.symm.trans e4) (x₀, a₀)))

section lifts
variable {σ τ : Type*} [Fintype σ] [Fintype τ] {Q : (X × A × Y × Z) × σ × τ → ℝ}

lemma lift_U {p : (X × A × Y × Z) × σ → ℝ} (e : push Q (fun w => (w.1, w.2.1)) = p) :
    Gq Q (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2)
        (fun w => w.2.1) =
      Gq p (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
    dq Q (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) (fun w => w.2.1) =
      dq p (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
    MIc Q (fun w => w.2.1) (fun w => w.1.2.2.1)
        ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2) =
      MIc p Prod.snd (fun w => w.1.2.2.1)
        ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2) ∧
    MIc Q (fun w => w.2.1) ((fun w => w.1.2.2.1) ⋈ fun w => w.1.2.2.2)
        ((fun w => w.1.1) ⋈ fun w => w.1.2.1) =
      MIc p Prod.snd ((fun w => w.1.2.2.1) ⋈ fun w => w.1.2.2.2)
        ((fun w => w.1.1) ⋈ fun w => w.1.2.1) := by
  subst e
  unfold Gq dq MI MIc Hc
  simp only [H_push]
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma lift_V {p : (X × A × Y × Z) × τ → ℝ} (e : push Q (fun w => (w.1, w.2.2)) = p) :
    Lq Q (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2)
        (fun w => w.2.2) =
      Lq p (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
    Fq Q (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2)
        (fun w => w.2.2) =
      Fq p (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
    Bq Q (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2)
        (fun w => w.2.2) =
      Bq p (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd ∧
    dq Q (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) ((fun w => w.2.2) ⋈ fun w => w.1.2.1) =
      dq p (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) (Prod.snd ⋈ fun w => w.1.2.1) := by
  subst e
  unfold Lq Fq Bq dq MI MIc Hc
  simp only [H_push]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Without self-interference the condition on the first auxiliary contains the weaker one. -/
lemma markov_of_strong (hQ : IsLaw Q)
    (h : MIc Q (fun w => w.2.1) ((fun w => w.1.2.2.1) ⋈ fun w => w.1.2.2.2)
      ((fun w => w.1.1) ⋈ fun w => w.1.2.1) = 0) :
    MIc Q (fun w => w.2.1) (fun w => w.1.2.2.1)
      ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2) = 0 := by
  have h1 := MIc_nonneg hQ (fun w => w.2.1) (fun w => w.1.2.2.1)
    ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2)
  have h2 := MIc_nonneg hQ (fun w => w.2.1) (fun w => w.1.2.2.2)
    ((fun w => w.1.1) ⋈ fun w => w.1.2.1)
  unfold MIc at h h1 h2 ⊢
  have n1 : Hc Q (fun w => w.2.1) (((fun w => w.1.2.2.1) ⋈ fun w => w.1.2.2.2) ⋈
      (fun w => w.1.1) ⋈ fun w => w.1.2.1) = Hc Q (fun w => w.2.1) ((fun w => w.1.2.2.1) ⋈
      (fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2) :=
    Hc_name (fun _ _ => by simp only [pr_apply, Prod.mk.injEq]; tauto) _
  have n2 : Hc Q (fun w => w.2.1) ((fun w => w.1.2.2.2) ⋈ (fun w => w.1.1) ⋈ fun w => w.1.2.1) =
      Hc Q (fun w => w.2.1) ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2) :=
    Hc_name (fun _ _ => by simp only [pr_apply, Prod.mk.injEq]; tauto) _
  rw [n1] at h
  rw [n2] at h2
  linarith

/-- Every admissible pair may be replaced by one with at most `|X||A||Y||Z| + 3` values for each
auxiliary, without changing its rate. -/
theorem LawAdm.reduce (h : LawAdm K Q) :
    ∃ Q' : (X × A × Y × Z) × Fin (auxCard X A Y Z) × Fin (auxCard X A Y Z) → ℝ,
      LawAdm K Q' ∧ lawRate Q' = lawRate Q := by
  obtain ⟨gU₀, dU₀, mU₀, sU₀⟩ := lift_U (Q := Q) rfl
  obtain ⟨mV₀, fV₀, bV₀, dV₀⟩ := lift_V (Q := Q) rfl
  obtain ⟨pU, lU, bU, gU, dU, mU, sU⟩ :=
    reduce_U (K := K) (push_isLaw h.law fun w => (w.1, w.2.1))
  obtain ⟨pV, lV, bV, mV, fV, gV, dV⟩ := reduce_V (push_isLaw h.law fun w => (w.1, w.2.2))
  rw [push_comp] at bU bV
  obtain ⟨Q', lQ, eU, eV⟩ := exists_coupling lU lV (bU.trans bV.symm)
  have base : push Q' Prod.fst = push Q Prod.fst := by
    have := push_comp Q' (fun w => (w.1, w.2.1)) Prod.fst
    rw [eU, bU] at this; exact this.symm
  obtain ⟨gU₁, dU₁, mU₁, sU₁⟩ := lift_U eU
  obtain ⟨mV₁, fV₁, bV₁, dV₁⟩ := lift_V eV
  have st := fun hs => sU₁.trans ((sU hs).trans (sU₀.symm.trans (h.strong hs)))
  refine ⟨Q', ⟨lQ, h.channel.congr (b := Prod.fst) (b₁ := Prod.fst) base,
    mV₁.trans (mV.trans (mV₀.symm.trans h.markovV)), ?_, st,
    dU₁.trans (dU.trans (dU₀.symm.trans (h.matched.trans (dV₀.trans (dV.symm.trans dV₁.symm)))))⟩,
    congrArg₂ min (gU₁.trans (gU.trans gU₀.symm)) (congrArg₂ min (fV₁.trans (fV.trans fV₀.symm))
      (bV₁.trans (gV.trans bV₀.symm)))⟩
  by_cases hs : NoSelfInterference K
  · exact markov_of_strong lQ (st hs)
  · exact mU₁.trans ((mU hs).trans (mU₀.symm.trans h.markovU))

end lifts

lemma continuous_push {Ω α : Type*} [Fintype Ω] (f : Ω → α) (c : α) :
    Continuous fun p : Ω → ℝ => push p f c := by
  unfold push
  refine continuous_finsetSum _ fun ω _ => ?_
  split_ifs
  exacts [continuous_apply ω, continuous_const]

lemma continuous_MIc {Ω α β γ : Type*} [Fintype Ω] (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    Continuous fun p : Ω → ℝ => MIc p f g h := (continuous_Hc _ _).sub (continuous_Hc _ _)

lemma continuous_MI {Ω α β : Type*} [Fintype Ω] (f : Ω → α) (g : Ω → β) :
    Continuous fun p : Ω → ℝ => MI p f g :=
  ((continuous_H _).add (continuous_H _)).sub (continuous_H _)

lemma isCompact_lawAdm {σ τ : Type*} [Fintype σ] [Fintype τ] :
    IsCompact {Q : (X × A × Y × Z) × σ × τ → ℝ | LawAdm K Q} := by
  refine isCompact_laws.of_isClosed_subset ?_ fun Q hQ => hQ.law
  have e : {Q : (X × A × Y × Z) × σ × τ → ℝ | LawAdm K Q} = {Q | IsLaw Q} ∩
      ({Q | HasChannel K Q (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1)
        (fun w => w.1.2.2.2)} ∩
      ({Q | MIc Q (fun w => w.2.2) (fun w => w.1.2.2.1)
        ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2) = 0} ∩
      ({Q | MIc Q (fun w => w.2.1) (fun w => w.1.2.2.1)
        ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2) = 0} ∩
      ({Q | NoSelfInterference K → MIc Q (fun w => w.2.1) ((fun w => w.1.2.2.1) ⋈ fun w => w.1.2.2.2)
        ((fun w => w.1.1) ⋈ fun w => w.1.2.1) = 0} ∩
      {Q | dq Q (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) (fun w => w.2.1) =
        dq Q (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) ((fun w => w.2.2) ⋈ fun w => w.1.2.1)})))) := by
    ext Q
    exact ⟨fun h => ⟨h.law, h.channel, h.markovV, h.markovU, h.strong, h.matched⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
  rw [e]
  refine isCompact_laws.isClosed.inter (.inter ?_ (.inter (isClosed_eq (continuous_MIc _ _ _)
    continuous_const) (.inter (isClosed_eq (continuous_MIc _ _ _) continuous_const) (.inter ?_
    (isClosed_eq ((continuous_MI _ _).sub (continuous_MI _ _))
      ((continuous_MI _ _).sub (continuous_MI _ _)))))))
  · simp only [HasChannel, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (continuous_push _ _) ((continuous_push _ _).mul continuous_const)
  · by_cases hs : NoSelfInterference K
    · simp only [hs, true_imp_iff]
      exact isClosed_eq (continuous_MIc _ _ _) continuous_const
    · simp [hs]

lemma MIc_unit {Ω β γ : Type*} [Fintype Ω] (p : Ω → ℝ) (g : Ω → β) (h : Ω → γ) :
    MIc p (fun _ => ()) g h = 0 := by
  unfold MIc Hc
  have e1 : H p ((fun _ => ()) ⋈ h) = H p h := H_congr _ fun _ _ => by simp
  have e2 : H p ((fun _ => ()) ⋈ g ⋈ h) = H p (g ⋈ h) := H_congr _ fun _ _ => by simp
  rw [e1, e2]; ring

/-- Constant auxiliaries are admissible. -/
lemma twoAuxValues_nonempty [Nonempty X] [Nonempty A] (hK : IsRelayChannel K) :
    (twoAuxValues K).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have n : ∀ w w' : Y × Z, ((fun _ : Y × Z => ()) : Y × Z → Unit) w = (fun _ => ()) w' ↔
      ((fun _ => ()) ⋈ fun _ => a₀) w = ((fun _ : Y × Z => ()) ⋈ fun _ => a₀) w' := fun _ _ => by simp
  refine ⟨_, Admissible.values (K := K) (p := K x₀ a₀) (x := fun _ => x₀) (a := fun _ => a₀)
    (y := Prod.fst) (z := Prod.snd) (u := fun _ => ()) (v := fun _ => ())
    ⟨hK x₀ a₀, fun x a y z => ?_, MIc_unit _ _ _, MIc_unit _ _ _,
      fun _ => MIc_unit _ _ _, ?_⟩⟩
  · by_cases h : x₀ = x ∧ a₀ = a
    · obtain ⟨rfl, rfl⟩ := h
      have e1 : push (K x₀ a₀) ((fun _ => x₀) ⋈ (fun _ => a₀) ⋈ Prod.fst ⋈ Prod.snd) (x₀, a₀, y, z) =
          K x₀ a₀ (y, z) := by
        unfold push
        rw [sum_eq_single (y, z)]
        · simp
        · exact fun b _ hb => ite_eq_right fun h => hb (by simpa [Prod.ext_iff] using h)
        · simp
      have e2 : push (K x₀ a₀) ((fun _ => x₀) ⋈ fun _ => a₀) (x₀, a₀) = 1 := by
        simp [push, (hK x₀ a₀).sum_one]
      rw [e1, e2, one_mul]
    · have e1 : push (K x₀ a₀) ((fun _ => x₀) ⋈ (fun _ => a₀) ⋈ Prod.fst ⋈ Prod.snd) (x, a, y, z) = 0 :=
        sum_eq_zero fun b _ => ite_eq_right fun h' => h (by
          simp only [pr_apply, Prod.mk.injEq] at h'; exact ⟨h'.1, h'.2.1⟩)
      have e2 : push (K x₀ a₀) ((fun _ => x₀) ⋈ fun _ => a₀) (x, a) = 0 :=
        sum_eq_zero fun b _ => ite_eq_right fun h' => h (by simpa using h')
      rw [e1, e2, zero_mul]
  · rw [dq_eq, dq_eq]
    exact congrArg₂ (fun s t => H (K x₀ a₀) Prod.snd - s - (H (K x₀ a₀) Prod.fst - t))
      (Hc_name n _) (Hc_name n _)

/-- **The two-auxiliary bound is a maximum**, attained with at most `|X||A||Y||Z| + 3` values for each
auxiliary. -/
theorem twoAux_isGreatest [Nonempty X] [Nonempty A] (hK : IsRelayChannel K) :
    IsGreatest (twoAuxValues K) (twoAux K) ∧
      ∃ Q : (X × A × Y × Z) × Fin (auxCard X A Y Z) × Fin (auxCard X A Y Z) → ℝ,
        LawAdm K Q ∧ lawRate Q = twoAux K := by
  have hne : {Q : (X × A × Y × Z) × Fin (auxCard X A Y Z) × Fin (auxCard X A Y Z) → ℝ |
      LawAdm K Q}.Nonempty := by
    obtain ⟨-, k, k', Q, hQ, -⟩ := twoAuxValues_nonempty hK
    obtain ⟨Q', h, -⟩ := LawAdm.reduce hQ
    exact ⟨Q', h⟩
  have hc : Continuous (lawRate (X := X) (A := A) (Y := Y) (Z := Z)
      (σ := Fin (auxCard X A Y Z)) (τ := Fin (auxCard X A Y Z))) := by
    unfold lawRate twoRate Gq Fq Bq
    refine Continuous.min ?_ (Continuous.min ?_ ?_)
    · exact (continuous_MIc _ _ _).sub (continuous_MIc _ _ _)
    · exact ((continuous_MIc _ _ _).sub (continuous_MIc _ _ _)).sub (continuous_MIc _ _ _)
    · exact (continuous_MI _ _).sub (continuous_MIc _ _ _)
  obtain ⟨Q, hQ, hmax⟩ := isCompact_lawAdm.exists_isMaxOn hne hc.continuousOn
  have hg : IsGreatest (twoAuxValues K) (lawRate Q) := by
    refine ⟨⟨_, _, Q, hQ, rfl⟩, ?_⟩
    rintro r ⟨k, k', Q₁, h₁, rfl⟩
    obtain ⟨Q₂, h₂, e⟩ := LawAdm.reduce h₁
    exact e.symm.trans_le (isMaxOn_iff.1 hmax Q₂ h₂)
  have he : twoAux K = lawRate Q := hg.csSup_eq
  exact ⟨he ▸ hg, Q, hQ, he.symm⟩

end RelayInitialSlope
