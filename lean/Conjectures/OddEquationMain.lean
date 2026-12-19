import Conjectures.OddEquationFamily

namespace OddEquation
open Finset
noncomputable section

open Filter

/-- The conjectured uncommonness for each odd, mixed-sign equation,
with both color classes as close in size as parity allows. -/
theorem uncommon (e : Law) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∃ χ : Fin n → Fin 2, Balanced χ ∧
      0 < e.sizeCount n ∧ e.colorFreq (indicate χ) ≤ (1-δ) * (2:ℝ)⁻¹^e.d := by
  obtain ⟨δ,hδ,h⟩ := simultaneous (fun _ : Unit => e) (le_refl 2)
  refine ⟨δ,hδ,h.mono ?_⟩
  rintro n ⟨χ,hχ,hc⟩
  exact ⟨χ,hχ,by simpa using hc ()⟩

theorem two_probs (e : Law) (H : Steps) (t : ℝ) {n : ℕ} (hn : 0 < e.sizeCount n) :
    e.colorFreq (probs (le_refl 2) H t n) = e.two H t n := by
  rw [e.probs_eq _ _ _ hn,e.two_eq,Nat.cast_ofNat]
  ring

theorem sqrt_le_cast {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n ≤ n := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith⟩

/-- The same rational profile and coefficient work for the weighted
identity and the uniform balanced two-color upper bound. -/
theorem balanced_formula (e : Law) :
    ∃ (H : Steps) (κ C K : ℝ), Q κ ∧ 0 < κ ∧ 0 ≤ C ∧ 0 ≤ K ∧
      ∀ᶠ n : ℕ in atTop, 0 < e.sizeCount n ∧ ∀ t : ℝ, |t| ≤ 1 →
        |e.two H t n - (2:ℝ)⁻¹^e.d*(1-κ*t^e.d)| ≤ C/n ∧
        ∃ χ : Fin n → Fin 2, Balanced χ ∧ e.colorFreq (indicate χ) ≤
          (2:ℝ)⁻¹^e.d*(1-κ*t^e.d) + K / Real.sqrt n := by
  obtain ⟨H,⟨M⟩⟩ := single e
  let E := fun _ : Unit => e
  let m := M.mass/2
  have hm : 0 < m := half_pos M.pos
  have hk := div_nonneg (budget_nonneg E 2 ()) hm.le
  refine ⟨H,M.κ,M.R,M.R+budget E 2 () / m,M.rational,M.good,M.R_nonneg,
    add_nonneg M.R_nonneg hk,?_⟩
  apply (M.large.and M.two_rate).mono
  rintro n ⟨⟨hn,hd,hp⟩,_,ht⟩
  refine ⟨hp,fun t h => ?_⟩
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs := Real.sqrt_pos.mpr hn'
  obtain ⟨χ,hχ,hc⟩ := round_colors E (by decide : 0 < 2) hn
    (distribution (le_refl 2) H h n) (balanced_probs (le_refl 2) H h n) hm (fun _ => hd)
  refine ⟨(le_div_iff₀ hn').mpr (ht t h),χ,hχ,(hc ()).trans ?_⟩
  rw [two_probs _ _ _ hp,add_div]
  have h1 := div_le_div₀ M.R_nonneg le_rfl hs (sqrt_le_cast hn)
  linarith [((ht t h).bounds hn).2]

end
end OddEquation
