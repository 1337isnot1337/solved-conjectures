import Conjectures.Erdos1192QuadraticEnergy.LowerBound
import Conjectures.Erdos1192QuadraticEnergy.Iso
import Mathlib.Tactic

/-!
# Section 2 of the proof: pairs of tuples with equal first two moments

`V ≪ p^(rd + δ)`.
-/

namespace Erdos1192QuadraticEnergy

open Finset Module

section Forms

variable {F : Type*} [Field F]

/-- The centred dot product `φ(α, γ) = ∑ αᵢγᵢ - (∑ α)(∑ γ)/r` on `F^n`. -/
noncomputable def phiForm (r n : ℕ) : LinearMap.BilinForm F (Fin n → F) :=
  LinearMap.mk₂ F (fun α γ => ∑ i, α i * γ i - (∑ i, α i) * (∑ i, γ i) / r)
    (by intros; simp only [Pi.add_apply, add_mul, sum_add_distrib]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]; ring)
    (by intros; simp only [Pi.add_apply, mul_add, sum_add_distrib]; ring)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (_ : F), ← mul_sum]; ring)

lemma phiForm_apply (r n : ℕ) (α γ : Fin n → F) :
    phiForm r n α γ = ∑ i, α i * γ i - (∑ i, α i) * (∑ i, γ i) / r := rfl

/-- The form `β((α, α'), (γ, γ')) = φ(α, γ) - φ(α', γ')` on `F^n × F^n`. -/
noncomputable def betaForm (r n : ℕ) : LinearMap.BilinForm F ((Fin n → F) × (Fin n → F)) :=
  (phiForm r n).compl₁₂ (LinearMap.fst F _ _) (LinearMap.fst F _ _) -
    (phiForm r n).compl₁₂ (LinearMap.snd F _ _) (LinearMap.snd F _ _)

lemma betaForm_apply (r n : ℕ) (v w : (Fin n → F) × (Fin n → F)) :
    betaForm r n v w = phiForm r n v.1 w.1 - phiForm r n v.2 w.2 := rfl

lemma phiForm_symm (r n : ℕ) (α γ : Fin n → F) : phiForm r n α γ = phiForm r n γ α := by
  simp only [phiForm_apply, mul_comm]

lemma betaForm_symm (r n : ℕ) (v w : (Fin n → F) × (Fin n → F)) :
    betaForm r n v w = betaForm r n w v := by
  simp only [betaForm_apply, phiForm_symm r n v.1, phiForm_symm r n v.2]

lemma phiForm_sep {n : ℕ} (hr : ((n + 1 : ℕ) : F) ≠ 0) (α : Fin n → F)
    (h : ∀ γ, phiForm (n + 1) n α γ = 0) : α = 0 := by
  classical
  set σ := ∑ i, α i with hσ
  have hα : ∀ i, α i = σ / ((n + 1 : ℕ) : F) := by
    intro i
    have := h (Pi.single i 1)
    simp only [phiForm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
      mem_univ, ite_true] at this
    rw [← hσ] at this
    linear_combination this
  have hσ0 : σ = 0 := by
    have h1 : σ = ∑ i : Fin n, σ / ((n + 1 : ℕ) : F) := by
      conv_lhs => rw [hσ]
      exact sum_congr rfl fun i _ => hα i
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : σ * ((n + 1 : ℕ) : F) = n * σ := by
      conv_lhs => rw [h1]
      field_simp
    push_cast at h2
    linear_combination h2
  funext i
  rw [hα i, hσ0, zero_div, Pi.zero_apply]

lemma betaForm_nondegenerate {n : ℕ} (hr : ((n + 1 : ℕ) : F) ≠ 0) :
    (betaForm (n + 1) n : LinearMap.BilinForm F ((Fin n → F) × (Fin n → F))).Nondegenerate := by
  have hleft : ∀ v : (Fin n → F) × (Fin n → F), (∀ w, betaForm (n + 1) n v w = 0) → v = 0 := by
    intro v hv
    have h1 : v.1 = 0 := phiForm_sep hr v.1 fun γ => by
      have := hv (γ, 0)
      simpa [betaForm_apply] using this
    have h2 : v.2 = 0 := phiForm_sep hr v.2 fun γ => by
      have := hv (0, γ)
      simpa [betaForm_apply] using this
    exact Prod.ext h1 h2
  refine ⟨hleft, fun w hw => hleft w fun v => ?_⟩
  rw [betaForm_symm]
  exact hw v

lemma finrank_pair (n : ℕ) : finrank F ((Fin n → F) × (Fin n → F)) = 2 * n := by
  rw [Module.finrank_prod, Module.finrank_fin_fun]
  ring

end Forms

section VBound

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [Fintype F] [DecidableEq F] in
lemma cMat_translate {r : ℕ} (hr : (r : F) ≠ 0) (x : Fin r → Fin d → F) (c : Fin d → F) :
    cMat (fun i a => x i a - c a) = cMat x := by
  funext a b
  simp only [cMat, mSum]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

omit [Fintype F] [DecidableEq F] in
lemma cMat_eq_phi {n : ℕ} (hr : ((n + 1 : ℕ) : F) ≠ 0) (x : Fin (n + 1) → Fin d → F)
    (a b : Fin d) :
    cMat x a b = phiForm (n + 1) n (fun i => x i.succ a - x 0 a) (fun i => x i.succ b - x 0 b) := by
  rw [← cMat_translate hr x (x 0)]
  set z : Fin (n + 1) → Fin d → F := fun i a => x i a - x 0 a
  have h := mSecond_eq hr z a b
  have hM : mSecond z a b = ∑ i : Fin n, (x i.succ a - x 0 a) * (x i.succ b - x 0 b) := by
    simp only [mSecond, Fin.sum_univ_succ, z, sub_self, zero_mul, zero_add]
  have hs : ∀ a, mSum z a = ∑ i : Fin n, (x i.succ a - x 0 a) := by
    intro a
    simp only [mSum, Fin.sum_univ_succ, z, sub_self, zero_add]
  rw [phiForm_apply, ← hM, ← hs a, ← hs b, h]
  ring

open scoped Classical in
/-- Reduction of `V` to isotropic tuples. -/
lemma card_V2_le_iso {n : ℕ} (hr : ((n + 1 : ℕ) : F) ≠ 0) :
    #(univ.filter fun xy : (Fin (n + 1) → Fin d → F) × (Fin (n + 1) → Fin d → F) =>
        mSum xy.1 = mSum xy.2 ∧ mSecond xy.1 = mSecond xy.2) ≤
      Fintype.card F ^ d * #(univ.filter fun w : Fin d → (Fin n → F) × (Fin n → F) =>
        ∀ a b, betaForm (n + 1) n (w a) (w b) = 0) := by
  have hcard : Fintype.card F ^ d = #(univ : Finset (Fin d → F)) := by simp
  rw [hcard, ← card_product]
  refine card_le_card_of_injOn (fun xy => (xy.1 0, fun a =>
      ((fun i => xy.1 i.succ a - xy.1 0 a), (fun i => xy.2 i.succ a - xy.2 0 a)))) ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hxy
    obtain ⟨hs, hM⟩ := hxy
    simp only [coe_product, coe_univ, coe_filter, Set.mem_prod, Set.mem_univ, mem_univ, true_and,
      Set.mem_ofPred_eq]
    intro a b
    have hc : cMat x = cMat y := by
      funext a b
      have h1 := mSecond_eq hr x a b
      have h2 := mSecond_eq hr y a b
      rw [hM, hs] at h1
      rw [h1] at h2
      linear_combination h2
    rw [betaForm_apply]
    simp only
    rw [← cMat_eq_phi hr, ← cMat_eq_phi hr, hc, sub_self]
  · rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hxy hxy'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h0, hw⟩ := heq
    have hw1 : ∀ a (i : Fin n), x i.succ a - x 0 a = x' i.succ a - x' 0 a := fun a i =>
      congrFun (congrArg Prod.fst (congrFun hw a)) i
    have hw2 : ∀ a (i : Fin n), y i.succ a - y 0 a = y' i.succ a - y' 0 a := fun a i =>
      congrFun (congrArg Prod.snd (congrFun hw a)) i
    have hx : x = x' := by
      funext i a
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [h0]
      · have := hw1 a j
        rw [h0] at this
        linear_combination this
    subst hx
    have hy0 : y 0 = y' 0 := by
      funext a
      have e1 := congrFun hxy.1 a
      have e2 := congrFun hxy'.1 a
      rw [e1] at e2
      simp only [mSum, Fin.sum_univ_succ] at e2
      have e3 : ∑ i : Fin n, y i.succ a = ∑ i : Fin n, y' i.succ a +
          n * (y 0 a - y' 0 a) := by
        rw [show ∑ i : Fin n, y i.succ a = ∑ i : Fin n, ((y' i.succ a - y' 0 a) + y 0 a) from
          sum_congr rfl fun i _ => by rw [← hw2 a i]; ring]
        rw [sum_add_distrib, sum_sub_distrib]
        simp
        ring
      rw [e3] at e2
      have e4 : ((n + 1 : ℕ) : F) * (y 0 a - y' 0 a) = 0 := by
        push_cast
        linear_combination e2
      rcases mul_eq_zero.1 e4 with h | h
      · exact absurd h hr
      · linear_combination h
    have hy : y = y' := by
      funext i a
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [hy0]
      · have := hw2 a j
        rw [hy0] at this
        linear_combination this
    rw [hy]

lemma two_mul_Texp (k : ℕ) : 2 * Texp k = k * (3 * k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Texp]; nlinarith

lemma V_exponent_identity (n d : ℕ) :
    Texp (min d n) + ((n + 1) * d + delta (n + 1) d) = d + d * min d n + 2 * n * min d n := by
  unfold delta kk
  simp only [Nat.add_sub_cancel]
  have hT := two_mul_Texp (min d n)
  have h3 := two_mul_half (min d n)
  rcases le_total d n with hdn | hnd
  · rw [min_eq_left hdn] at hT h3 ⊢
    have hle : d * (d + 1) / 2 ≤ d * n := by nlinarith
    have : Texp d + ((n + 1) * d + (d * n - d * (d + 1) / 2)) =
        Texp d + (n + 1) * d + d * n - d * (d + 1) / 2 := by omega
    rw [this]
    have h4 : 2 * (Texp d + (n + 1) * d + d * n) = 2 * (d + d * d + 2 * n * d) +
        2 * (d * (d + 1) / 2) := by nlinarith
    omega
  · rw [min_eq_right hnd] at hT h3 ⊢
    have hle : n * (n + 1) / 2 ≤ n * n := by nlinarith
    have : Texp n + ((n + 1) * d + (n * n - n * (n + 1) / 2)) =
        Texp n + (n + 1) * d + n * n - n * (n + 1) / 2 := by omega
    rw [this]
    have h4 : 2 * (Texp n + (n + 1) * d + n * n) = 2 * (d + d * n + 2 * n * n) +
        2 * (n * (n + 1) / 2) := by nlinarith
    omega

open scoped Classical in
/-- **Section 2: `V ≪ p^(rd+δ)`.** The number of pairs of `r`-tuples (`r = n+1`) in `F^d` with the
same first and second moments is at most `(d+1) 4^d q^(rd+δ)`. -/
theorem card_V2_le {n : ℕ} (hr : ((n + 1 : ℕ) : F) ≠ 0) (h2 : (2 : F) ≠ 0) :
    #(univ.filter fun xy : (Fin (n + 1) → Fin d → F) × (Fin (n + 1) → Fin d → F) =>
        mSum xy.1 = mSum xy.2 ∧ mSecond xy.1 = mSecond xy.2) ≤
      (d + 1) * 4 ^ d * Fintype.card F ^ ((n + 1) * d + delta (n + 1) d) := by
  set X := Fintype.card F
  have hX0 : 0 < X := Fintype.card_pos
  have h1 := card_V2_le_iso (F := F) (d := d) hr
  have h3 := card_iso_tuples_le (betaForm (n + 1) n) (betaForm_symm _ _)
    (betaForm_nondegenerate hr) h2 (finrank_pair n) d
  have hid := V_exponent_identity n d
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos hX0 (Texp (min d n)))
  calc _ ≤ X ^ d * #(univ.filter fun w : Fin d → (Fin n → F) × (Fin n → F) =>
        ∀ a b, betaForm (n + 1) n (w a) (w b) = 0) * X ^ Texp (min d n) :=
        Nat.mul_le_mul_right _ h1
    _ ≤ X ^ d * ((d + 1) * 4 ^ d * X ^ (d * min d n + 2 * n * min d n)) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (by convert h3)
    _ = (d + 1) * 4 ^ d * X ^ (d + (d * min d n + 2 * n * min d n)) := by
        rw [pow_add]; ring
    _ = (d + 1) * 4 ^ d * X ^ ((n + 1) * d + delta (n + 1) d) * X ^ Texp (min d n) := by
        rw [show d + (d * min d n + 2 * n * min d n) =
          ((n + 1) * d + delta (n + 1) d) + Texp (min d n) by omega, pow_add]
        ring

end VBound

end Erdos1192QuadraticEnergy
