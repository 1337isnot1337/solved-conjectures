import Conjectures.OddEquationModel

namespace OddEquation
open Finset
noncomputable section

open Filter

theorem models {B : Type} [Fintype B] (E : B → Law) {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 1) :
    ∃ H : Steps, (∑ u, |H.h u|) ≤ τ ∧ ∀ b, Nonempty (Model (E b) H (∀ c, (E b).d ≤ (E c).d)) := by
  obtain ⟨P⟩ := design_exists E
  obtain ⟨θ,hq,hθ,hb,hg⟩ := P.small ht hu
  exact ⟨P.steps θ hq (hb.trans hu),hb,fun b => P.model hq hθ (hb.trans hu) b (hg b)⟩

theorem single (e : Law) : ∃ H : Steps, Nonempty (Model e H True) := by
  obtain ⟨H,_,h⟩ := models (fun _ : Unit => e) zero_lt_one le_rfl
  have hh := h ()
  simp only [le_refl,implies_true] at hh
  exact ⟨H,hh⟩

namespace Model
variable {e : Law} {H : Steps} {A : Prop} (M : Model e H A)

theorem large : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ M.mass/2 ≤ e.density n ∧ 0 < e.sizeCount n := by
  apply ((eventually_ge_atTop 1).and (Err.large M.pos M.base)).mono
  intro n hn
  refine ⟨hn.1,hn.2,?_⟩
  have hh := (half_pos M.pos).trans_le hn.2
  rw [Law.density,lt_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn.1) _),zero_mul] at hh
  exact hh

theorem drop {t : ℝ} (h : |t| ≤ 1) : 0 ≤ M.κ*t^e.d ∧ M.κ*t^e.d ≤ 1 := by
  have hn := e.even.pow_nonneg t
  have ht : t^e.d ≤ 1 := by
    rw [← abs_of_nonneg hn,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) h
  exact ⟨mul_nonneg M.good.le hn,(mul_le_of_le_one_left hn M.le).trans ht⟩

def R := (M.C+M.C+2*M.C)/(M.mass/2)

theorem R_nonneg : 0 ≤ M.R := by
  have := M.pos
  have := M.nonneg
  unfold R
  positivity

theorem relative {n : ℕ} (hn : 1 ≤ n) (hy : M.mass/2 ≤ e.density n) {t : ℝ} (ht : |t| ≤ 1)
    (ha : t = 1 ∨ A) : Err n M.R (e.freq (H.plus t n) + e.freq (H.plus (-t) n))
      (2*(1-M.κ*t^e.d)) := by
  rw [e.freq_eq hn,e.freq_eq hn,← add_div]
  apply (M.improvement n hn t ht ha).ratio (M.base n hn) M.pos hy rfl
  rcases M.drop ht with ⟨hl,hu⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Model

end
end OddEquation
