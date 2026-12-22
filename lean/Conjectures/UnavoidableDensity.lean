import Conjectures.UnavoidableConditional
import Conjectures.UnavoidableOrdering
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Pointwise conditional bounds along good orders

The density error E measures the excess of log(n^r/M) over λ log n.
The bound also absorbs the quadratic correction to the log-density.
Neither error is divided by the branching exponent.
-/

namespace UnavoidableDensity
open Finset UnavoidableGreedy UnavoidableConditional
open scoped Classical
noncomputable section

variable {I Ω : Type*} [Fintype I] [Fintype Ω]
  {S : Finset (I → Ω)} {x : I → Ω} {β γ E : ℝ}

/-- Branching exponents from (1), using positions numbered from one. -/
def branch (r : ℕ) (β γ : ℝ) (p : ℕ) : ℝ :=
  if p = 1 then min (β / r) γ else if p = r then γ else β

theorem scale {r : ℕ} (hr : 2 ≤ r) (hb : 0 < β) (γ : ℝ) (p : ℕ) :
    β * weight r (γ/β) p = branch r β γ p := by
  have hs (a : ℝ) : 1 + (a-1) = a := by ring
  by_cases hp : p = 1
  · subst p
    rw [weight,branch,ite_eq_left rfl,ite_eq_right (show 1 ≠ r by omega),
      ite_eq_left rfl,add_zero,hs, mul_min_of_nonneg _ _ hb.le,
      ← mul_div_assoc,mul_one,mul_div_cancel₀ _ hb.ne']
  rw [weight,branch,ite_eq_right hp,ite_eq_right hp,add_zero]
  by_cases he : p = r
  · rw [ite_eq_left he,ite_eq_left he,hs,mul_div_cancel₀ _ hb.ne']
  rw [ite_eq_right he,ite_eq_right he,add_zero,mul_one]

private theorem rescale {d f w l R T : ℝ}
    (hr : 0 < R) (he : 0 ≤ E) (hw : 0 ≤ w) (hu : w ≤ R)
    (hd : d ≤ f) (hf : T*w = R*f) (ht : T ≤ β*R*l + E) :
    d ≤ β*l*w + E := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [mul_le_mul_of_nonneg_left hd hr.le,hf,mul_le_mul_of_nonneg_right ht hw,
    mul_le_mul_of_nonneg_left hu he]

private theorem compare (hr : 2 ≤ Fintype.card I) (hx : x ∈ S) (hg : Good S x)
    (he : 0 ≤ E) (ht : F S x univ ≤ β*((Fintype.card I:ℝ)-1)*Real.log (Fintype.card Ω) + E)
    {A : Finset I} {y : I} (hy : y ∉ A) :
    inc (D S x) A y ≤ β*Real.log (Fintype.card Ω) * inc (W S x) A y + E := by
  have hw := weights hr hx hg
  have hr' : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hr
  have h₁ := hw.mono (subset_insert y A) (subset_univ _)
  have h₂ := hw.mono (empty_subset A) (subset_univ _)
  have h₃ := hw.mono (subset_univ (insert y A)) Subset.rfl
  rw [hw.empty] at h₂
  rw [hw.total,card_univ] at h₃
  have h₄ : inc (D S x) A y ≤ inc (F S x) A y := by
    rw [F_inc hy]
    have hp := C_pos hr
    exact le_add_of_nonneg_right (by positivity)
  refine rescale (by linarith only [hr']) he (sub_nonneg.mpr h₁) ?_ h₄ ?_ ht
  · exact (sub_le_self _ h₂).trans h₃
  rw [inc,inc,W,W,← mul_sub,← mul_assoc,mul_div_cancel₀ _ (F_pos hr hx).ne']

private theorem probability {n q w t : ℝ} {r : ℕ}
    (hn : 1 ≤ n) (hq : 0 < q) (hb : 0 < β)
    (hbal : β*((r:ℝ)-1)+γ = 1)
    (hc : Real.log n + Real.log q ≤ β * Real.log n * w + E)
    (ht : w + t ≤ (r:ℝ)-1+γ/β) :
    q ≤ Real.exp E * n^(-(β*t)) := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hn),← Real.exp_add,
    ← Real.log_le_iff_le_exp hq]
  have ha := mul_le_mul_of_nonneg_left ht hb.le
  rw [mul_add,mul_add,mul_div_cancel₀ _ hb.ne',hbal] at ha
  linarith only [hc,mul_le_mul_of_nonneg_left ha (Real.log_nonneg hn)]

def errorFactor (r : ℕ) (E : ℝ) := Real.exp (E + C r * (r:ℝ)^2)

private theorem ordered (hr : 2 ≤ Fintype.card I) (hn : 0 < Fintype.card Ω)
    (hx : x ∈ S) (hg : Good S x) (hb : 0 < β) (hγ : 0 ≤ γ)
    (hbal : β*((Fintype.card I:ℝ)-1) + γ = 1) (he : 0 ≤ E)
    (ht : Real.log ((Fintype.card Ω:ℝ)^Fintype.card I / S.card) ≤
      β*((Fintype.card I:ℝ)-1)*Real.log (Fintype.card Ω) + E) :
    ∃ P : Order (univ : Finset I), ∀ i j : ℕ, i < j → j ≤ Fintype.card I →
      point S x (P.S i) (P.x j) ≤ errorFactor (Fintype.card I) E *
        (Fintype.card Ω:ℝ)^(-(∑ p ∈ Ioc i j, branch (Fintype.card I) β γ p)) := by
  obtain ⟨P,hp⟩ := ordering (by simpa using hr) (weights hr hx hg) (div_nonneg hγ hb.le)
  refine ⟨P,fun i j hij hj => ?_⟩
  have hj' : j ≤ (univ : Finset I).card := by simpa using hj
  have ho := hp i j hij hj'
  rw [card_univ] at ho
  have hy := (mem_sdiff.mp (P.available hij hj')).2
  have ht' : F S x univ ≤ β*((Fintype.card I:ℝ)-1)*Real.log (Fintype.card Ω) +
      (E + C (Fintype.card I) * (Fintype.card I:ℝ)^2) := by
    rw [F,D_full hx,card_univ]
    linarith only [ht]
  have hE : 0 ≤ E + C (Fintype.card I) * (Fintype.card I:ℝ)^2 :=
    add_nonneg he (mul_nonneg (C_pos hr).le (sq_nonneg _))
  have hc := compare hr hx hg hE ht' hy
  rw [D_increment hx hy] at hc
  have h := probability (by exact_mod_cast hn) (point_pos hx _ _) hb hbal hc ho
  rw [mul_sum] at h
  simpa only [scale hr hb,errorFactor] using h

/-- Equation (3) on at least half the family. The parameter d is λ,
with 0 < λ ≤ 1, and the error E bounds log(n^r/M) − λ log n. -/
theorem point_estimate (hr : 2 ≤ Fintype.card I) (hn : 0 < Fintype.card Ω)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (he : 0 ≤ E)
    (ht : Real.log ((Fintype.card Ω:ℝ)^Fintype.card I / S.card) ≤
      d * Real.log (Fintype.card Ω) + E) :
    ∃ G ⊆ S, S.card ≤ 2*G.card ∧ ∀ x ∈ G,
      ∃ P : Order (univ : Finset I), ∀ i j : ℕ, i < j → j ≤ Fintype.card I →
        point S x (P.S i) (P.x j) ≤ errorFactor (Fintype.card I) E *
          (Fintype.card Ω:ℝ)^(-(∑ p ∈ Ioc i j,
            branch (Fintype.card I) (d/((Fintype.card I:ℝ)-1)) (1-d) p)) := by
  have hr' : (2:ℝ) ≤ Fintype.card I := by exact_mod_cast hr
  have hp : 0 < (Fintype.card I:ℝ)-1 := by linarith
  obtain ⟨G,hs,hg,h⟩ := half_good hr hn S
  refine ⟨G,hs,hg,fun x hx => ordered hr hn (hs hx) (h x hx)
    (div_pos hd hp) (sub_nonneg.mpr hd') ?_ he ?_⟩
  · rw [div_mul_cancel₀ _ hp.ne']
    ring
  rwa [div_mul_cancel₀ _ hp.ne']

end
end UnavoidableDensity
