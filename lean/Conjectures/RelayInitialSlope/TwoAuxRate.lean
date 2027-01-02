import Conjectures.RelayInitialSlope.TwoAux

/-!
# The rate bound for a repaired block experiment
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X A Y Z : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype Z] {n : ℕ}
  {K : X → A → Y × Z → ℝ} {Ω μ ℰ : Type*} [Fintype Ω] [Fintype ℰ] {p : Ω → ℝ} {msg : Ω → μ}
  {Xs : Fin n → Ω → X} {As : Fin n → Ω → A} {Zs Zb : Fin n → Ω → Z} {Yb : Fin n → Ω → Y} {E : Ω → ℰ}

namespace Repaired

variable (r : Repaired K p msg Xs As Zs Zb Yb E) (hc : IsRelayChannel K) (hn : 0 < n)
include r hc hn

lemma cross_eq : -∑ ω, timed n p ω * Real.logb 2 (K (at_ Xs ω) (at_ As ω) (at_ Yb ω, at_ Zb ω)) =
    (∑ i, cZ K p Xs As Zb i) / n + (∑ i, cY K p Xs As Zb Yb i) / n := by
  rw [sum_timed, ← add_div, ← sum_add_distrib, ← neg_div, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  unfold cZ cY
  rw [← neg_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  rcases (r.law.nonneg ω).eq_or_lt with h0 | h0
  · simp [← h0]
  · simp only [at_]
    rw [K_eq_mul hc, Real.logb_mul (r.posZ i ω h0).ne' (r.posY i ω h0).ne']; ring

lemma tYZ : Hc (timed n p) (at_ Yb ⋈ at_ Zb) (at_ Xs ⋈ at_ As) =
    (∑ i, cZ K p Xs As Zb i) / n + (∑ i, cY K p Xs As Zb Yb i) / n := by
  rw [← r.tZ hc hn, ← r.tY hc hn]
  unfold Hc
  have e1 : H (timed n p) ((at_ Yb ⋈ at_ Zb) ⋈ at_ Xs ⋈ at_ As) =
    H (timed n p) (at_ Yb ⋈ at_ Xs ⋈ at_ As ⋈ at_ Zb) := by hc
  have e2 : H (timed n p) (at_ Zb ⋈ at_ Xs ⋈ at_ As) =
    H (timed n p) (at_ Xs ⋈ at_ As ⋈ at_ Zb) := by hc
  rw [e1, e2]; ring

lemma channel : HasChannel K (timed n p) (at_ Xs) (at_ As) (at_ Yb) (at_ Zb) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine hasChannel_of_cross (timed_isLaw r.law hn) hc (fun ω h => ?_)
    ((r.cross_eq hc hn).trans (r.tYZ hc hn).symm).le
  have h' := (div_pos_iff_of_pos_right hn').1 h
  rw [K_eq_mul hc]
  exact mul_pos (r.posZ _ _ h') (r.posY _ _ h')

lemma markovV : MIc (timed n p) (taux E Yb Zb) (at_ Yb) (at_ Xs ⋈ at_ As ⋈ at_ Zb) = 0 := by
  refine le_antisymm ?_ (MIc_nonneg (timed_isLaw r.law hn) _ _ _)
  rw [MIc_comm]
  have h1 := r.tYV hc hn
  have h2 := r.tY hc hn
  have e : Hc (timed n p) (at_ Yb) ((at_ Xs ⋈ at_ As ⋈ at_ Zb) ⋈ taux E Yb Zb) =
      Hc (timed n p) (at_ Yb) (taux E Yb Zb ⋈ at_ Xs ⋈ at_ As ⋈ at_ Zb) := by
    unfold Hc; congr 1 <;> hc
  unfold MIc; linarith

lemma markovU : MIc (timed n p) (Uaux Zb Yb) (at_ Yb) (at_ Xs ⋈ at_ As ⋈ at_ Zb) = 0 := by
  refine le_antisymm ?_ (MIc_nonneg (timed_isLaw r.law hn) _ _ _)
  rw [MIc_comm]
  have h1 := r.tYU hc hn
  have h2 := r.tY hc hn
  have e : Hc (timed n p) (at_ Yb) ((at_ Xs ⋈ at_ As ⋈ at_ Zb) ⋈ Uaux Zb Yb) =
      Hc (timed n p) (at_ Yb) (Uaux Zb Yb ⋈ at_ Xs ⋈ at_ As ⋈ at_ Zb) := by
    unfold Hc; congr 1 <;> hc
  unfold MIc; linarith

lemma strong (hs : NoSelfInterference K) :
    MIc (timed n p) (Uaux Zb Yb) (at_ Yb ⋈ at_ Zb) (at_ Xs ⋈ at_ As) = 0 := by
  refine le_antisymm ?_ (MIc_nonneg (timed_isLaw r.law hn) _ _ _)
  rw [MIc_comm]
  have h1 := r.tYU hc hn
  have h2 := r.tYZ hc hn
  have h3 := r.tZU hc hn hs
  have e : Hc (timed n p) (at_ Yb ⋈ at_ Zb) (Uaux Zb Yb ⋈ at_ Xs ⋈ at_ As) =
      Hc (timed n p) (at_ Zb) ((at_ Xs ⋈ at_ As) ⋈ Uaux Zb Yb) +
      Hc (timed n p) (at_ Yb) ((at_ Xs ⋈ at_ As ⋈ at_ Zb) ⋈ Uaux Zb Yb) := by
    unfold Hc
    have e1 : H (timed n p) ((at_ Yb ⋈ at_ Zb) ⋈ Uaux Zb Yb ⋈ at_ Xs ⋈ at_ As) =
      H (timed n p) (at_ Yb ⋈ (at_ Xs ⋈ at_ As ⋈ at_ Zb) ⋈ Uaux Zb Yb) := by hc
    have e2 : H (timed n p) (Uaux Zb Yb ⋈ at_ Xs ⋈ at_ As) =
      H (timed n p) ((at_ Xs ⋈ at_ As) ⋈ Uaux Zb Yb) := by hc
    have e3 : H (timed n p) (at_ Zb ⋈ (at_ Xs ⋈ at_ As) ⋈ Uaux Zb Yb) =
      H (timed n p) ((at_ Xs ⋈ at_ As ⋈ at_ Zb) ⋈ Uaux Zb Yb) := by hc
    rw [e1, e2, e3]; ring
  unfold MIc; linarith

lemma q1 : ∑ i, cZ K p Xs As Zb i ≤ Hc p (all Zb) msg := by
  rw [chain_pre]
  refine sum_le_sum fun i _ => (r.lawZ i).trans (Hc_anti r.law _ fun ω ω' h => ?_)
  exact (Prod.ext_iff.1 h).2

lemma q2 : ∑ i, cY K p Xs As Zb Yb i ≤ Hc p (all Yb) (all Zb ⋈ msg) := by
  rw [chain_pre]
  refine sum_le_sum fun i _ => (r.lawY i).trans (Hc_anti r.law _ fun ω ω' h => ?_)
  simp only [pr_apply, Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.2⟩

lemma q3 : Hc p (all Zb) E ≤ n * Hc (timed n p) (at_ Zb) (at_ As) := by
  rw [chain_pre]
  refine (sum_le_sum fun i _ => Hc_anti r.law _ fun ω ω' h => ?_).trans (avg_le r.law hn Zb As)
  simp only [pr_apply, Prod.mk.injEq] at h
  exact r.relay _ _ _ (r.recover _ _ _ h.2 h.1)

lemma q4 : Hc p (all Yb) (all Zb ⋈ E) ≤
    n * Hc (timed n p) (at_ Yb) (at_ As ⋈ at_ Zb ⋈ Uaux Zb Yb) := by
  rw [chain_pre]
  refine (sum_le_sum fun i _ => Hc_anti r.law _ fun ω ω' h => ?_).trans
    (avg_le r.law hn Yb fun i => As i ⋈ Zb i ⋈ (fun _ => i) ⋈ aux (fun _ => ()) Zb Yb i)
  simp only [pr_apply, Prod.mk.injEq, aux] at h ⊢
  exact ⟨r.relay _ _ _ (r.recover _ _ _ h.2.2 (pre_eq.2 fun j _ => all_eq.1 h.2.1 j)),
    all_eq.1 h.2.1 i, trivial, trivial, h.1, suf_eq.2 fun j _ => all_eq.1 h.2.1 j⟩

lemma q5 : Hc p (all Zb) (msg ⋈ all Yb ⋈ E) ≤
    n * Hc (timed n p) (at_ Zb) (at_ Xs ⋈ at_ As ⋈ at_ Yb ⋈ taux E Yb Zb) := by
  rw [chain_pre]
  refine (sum_le_sum fun i _ => Hc_anti r.law _ fun ω ω' h => ?_).trans
    (avg_le r.law hn Zb fun i => Xs i ⋈ As i ⋈ Yb i ⋈ (fun _ => i) ⋈ aux E Yb Zb i)
  simp only [pr_apply, Prod.mk.injEq, aux] at h ⊢
  exact ⟨r.input _ _ _ h.2.1, r.relay _ _ _ (r.recover _ _ _ h.2.2.2 h.1), all_eq.1 h.2.2.1 i,
    trivial, h.2.2.2, h.1, suf_eq.2 fun j _ => all_eq.1 h.2.2.1 j⟩

lemma tele1 : H p (all Zb ⋈ E) - H p (all Yb ⋈ E) =
    n * (Hc (timed n p) (at_ Zb) (taux E Yb Zb ⋈ at_ As) -
      Hc (timed n p) (at_ Yb) (taux E Yb Zb ⋈ at_ As)) :=
  exp_tele r.law hn fun i _ _ h h' => r.relay i _ _ (r.recover i _ _ h h')

lemma tele2 : H p (all Yb) - H p (all Zb) =
    n * (Hc (timed n p) (at_ Yb) (Uaux Zb Yb) - Hc (timed n p) (at_ Zb) (Uaux Zb Yb)) := by
  have h := exp_tele (Js := fun _ : Ω => ()) (Ys := Zb) (Zs := Yb) (As := fun _ _ => ()) r.law hn
    fun _ _ _ _ _ => rfl
  have e1 : H p (all Yb ⋈ fun _ => ()) = H p (all Yb) := by hc
  have e2 : H p (all Zb ⋈ fun _ => ()) = H p (all Zb) := by hc
  have e3 : ∀ ω ω', (taux (fun _ : Ω => ()) Zb Yb ⋈ at_ fun _ _ => ()) ω =
      (taux (fun _ : Ω => ()) Zb Yb ⋈ at_ fun _ _ => ()) ω' ↔ Uaux Zb Yb ω = Uaux Zb Yb ω' :=
    fun _ _ => by simp [pr, Uaux]
  rw [e1, e2, Hc_name e3, Hc_name e3] at h
  exact h

/-- **The rate bound.** -/
theorem rate_le {s : ℝ} (hs : n * s ≤ MI p msg (all Yb)) : s ≤ twoAux K + 2 * (H p E / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have l := r.law
  have hE := H_nonneg l E
  have t1 := r.tele1 hc hn
  have t2 := r.tele2 hc hn
  have b1 := r.q1 hc hn
  have b2 := r.q2 hc hn
  have b3 := r.q3 hc hn
  have b4 := r.q4 hc hn
  have b5 := r.q5 hc hn
  have b6 := block_le_H l hn Yb
  have yz := r.tYZ hc hn
  rw [← add_div, eq_div_iff hn'.ne'] at yz
  -- entropies of the block
  have i1 : H p (all Yb ⋈ all Zb ⋈ msg) =
      H p msg + Hc p (all Zb) msg + Hc p (all Yb) (all Zb ⋈ msg) := by unfold Hc; ring
  have i2 : H p (all Yb ⋈ all Zb ⋈ E) =
      H p E + Hc p (all Zb) E + Hc p (all Yb) (all Zb ⋈ E) := by unfold Hc; ring
  have i3 : H p (all Yb ⋈ all Zb) ≤ H p (all Yb ⋈ all Zb ⋈ E) := H_mono l fun _ _ h => by
    simp only [pr_apply, Prod.mk.injEq] at h ⊢; tauto
  have i4 : Hc p msg (all Yb ⋈ all Zb) ≤ Hc p msg (all Yb) := Hc_anti l _ fun _ _ h =>
    (Prod.ext_iff.1 h).1
  have i5 : H p (msg ⋈ all Yb ⋈ all Zb) = H p (all Yb ⋈ all Zb ⋈ msg) := by hc
  have i6 : Hc p E (all Zb ⋈ msg ⋈ all Yb) ≥ 0 := Hc_nonneg l _ _
  have i7 : Hc p E (msg ⋈ all Yb) ≤ Hc p E (all Yb) := Hc_anti l _ fun _ _ h =>
    (Prod.ext_iff.1 h).2
  have i8 : H p (all Zb ⋈ msg ⋈ all Yb) = H p (all Yb ⋈ all Zb ⋈ msg) := by hc
  have i9 : H p (E ⋈ all Zb ⋈ msg ⋈ all Yb) = H p (all Zb ⋈ msg ⋈ all Yb ⋈ E) := by hc
  have i10 : H p (E ⋈ msg ⋈ all Yb) = H p (msg ⋈ all Yb ⋈ E) := by hc
  have i11 : H p (E ⋈ all Yb) = H p (all Yb ⋈ E) := by hc
  have i12 : Hc p E (all Yb) ≤ H p E := Hc_le_H l _ _
  have i13 : H p (all Zb) ≤ H p (all Zb ⋈ E) := H_mono l fun _ _ h => (Prod.ext_iff.1 h).1
  have i14 : H p (all Zb ⋈ E) = H p E + Hc p (all Zb) E := by unfold Hc; ring
  have hk : n * (H p E / n) = H p E := mul_div_cancel₀ _ hn'.ne'
  have mid : n * s + Hc (timed n p) (at_ Yb ⋈ at_ Zb) (at_ Xs ⋈ at_ As) * n ≤
      H p (all Yb ⋈ E) + Hc p (all Zb) (msg ⋈ all Yb ⋈ E) := by
    rw [yz]
    unfold MI at hs
    unfold Hc at *
    rw [i8, i9] at i6
    linarith
  refine le_twoAux_of_near (timed_isLaw l hn) (r.channel hc hn) (Uaux Zb Yb) (taux E Yb Zb)
    (r.markovV hc hn) (r.markovU hc hn) (r.strong hc hn) (div_nonneg hE hn'.le) ?_ ?_ ?_ ?_
  · rw [dq_eq, dq_eq]
    refine le_of_mul_le_mul_left ?_ hn'
    rw [hk]
    unfold Hc at i12 t1 t2 ⊢
    rw [i11] at i12
    linarith
  · rw [Gq_eq]
    refine le_of_mul_le_mul_left ?_ hn'
    rw [mul_add, hk, mul_sub, mul_add]
    have : n * Hc (timed n p) (at_ Yb ⋈ at_ Zb) (at_ Xs ⋈ at_ As) =
      ∑ i, cZ K p Xs As Zb i + ∑ i, cY K p Xs As Zb Yb i := by rw [← yz]; ring
    rw [this]
    unfold MI at hs
    have i4' : H p (msg ⋈ all Yb ⋈ all Zb) - H p (all Yb ⋈ all Zb) ≤
      H p (msg ⋈ all Yb) - H p (all Yb) := i4
    rw [i5] at i4'
    linarith
  · rw [Fq_eq]
    refine le_of_mul_le_mul_left ?_ hn'
    rw [mul_add, hk]
    linarith
  · rw [Bq_eq]
    refine le_of_mul_le_mul_left ?_ hn'
    rw [mul_add, hk]
    have i12' : H p (E ⋈ all Yb) - H p (all Yb) ≤ H p E := i12
    rw [i11] at i12'
    linarith

end Repaired

end RelayInitialSlope
