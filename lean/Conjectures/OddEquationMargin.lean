import Conjectures.OddEquationWeighted

namespace OddEquation
open Finset
noncomputable section

open Filter
variable {r : ℕ} {e : Law} {H : Steps} {A : Prop}

def Law.baseline (e : Law) (r : ℕ) : ℝ := (r:ℝ)⁻¹^e.d

theorem Law.baseline_le (e : Law) (hr : 2 ≤ r) : e.baseline r ≤ 1 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr')

theorem Model.margin (M : Model e H A) (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ e.density n ∧
      e.colorFreq (probs hr H 1 n) ≤ e.baseline r - δ := by
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hk := M.good
  let x := (r:ℝ)⁻¹^(e.d+1)
  have hx : 0 < x := by unfold x;positivity
  have he : x*r = e.baseline r := by
    rw [show x = _ from pow_succ (r:ℝ)⁻¹ e.d,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one];rfl
  refine ⟨min (M.mass/2) (x*M.κ),lt_min (half_pos M.pos) (mul_pos hx hk),?_⟩
  apply (M.large.and (eventually_mul (show 0 < (2-M.κ)-2*(1-M.κ*1^e.d) by
    rw [one_pow];linarith) M.R)).mono
  rintro n ⟨⟨hn,hd,hd'⟩,h⟩
  have h' := (M.relative hn hd (by simp : |(1:ℝ)| ≤ 1) (.inl rfl)).below hn h
  refine ⟨(min_le_left _ _).trans hd,?_⟩
  rw [e.probs_eq hr H _ hd',← he]
  change x * _ ≤ _
  linarith [mul_lt_mul_of_pos_left h' hx,min_le_right (M.mass/2) (x*M.κ)]

theorem margins {B : Type} [Fintype B] [Nonempty B] (E : B → Law) (hr : 2 ≤ r)
    {ε : ℝ} (hε : 0 < ε) : ∃ (G : Steps) (δ : ℝ), (∑ u, |G.h u|) < ε ∧
    0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ b, δ ≤ (E b).density n ∧
      (E b).colorFreq (probs hr G 1 n) ≤ (E b).baseline r - δ := by
  obtain ⟨G,hG,h⟩ := models E (lt_min (half_pos hε) zero_lt_one) (min_le_right _ _)
  choose d hd hg using fun b => (Classical.choice (h b)).margin hr
  obtain ⟨b,_,hb⟩ := exists_min_image univ d univ_nonempty
  refine ⟨G,d b,hG.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)),hd b,?_⟩
  apply eventually_all.mpr
  intro c
  exact (hg c).mono fun _ hn => ⟨(hb c (mem_univ _)).trans hn.1,
    hn.2.trans (sub_le_sub_left (hb c (mem_univ _)) _)⟩

end
end OddEquation
