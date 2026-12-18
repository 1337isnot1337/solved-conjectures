import Conjectures.CostelloCube
import Mathlib.Analysis.SpecificLimits.Normed

namespace Costello
open Finset
noncomputable section

open Filter
variable {q : ℕ} {h : ℕ} {ε : ℝ}

theorem cutoff (h : ℕ) (he : 0 < ε) : ∃ M : ℕ, ((M:ℝ)+1)^h < (1+ε)^M := by
  have hp : 0 < 1 + ε := by positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt h (show 1 < 1+ε by linarith)
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ht.eventually (gt_mem_nhds (inv_pos.mpr hp)))).exists
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨m,?_⟩
  rw [div_lt_iff₀ (pow_pos hp _),pow_succ',inv_mul_cancel_left₀ hp.ne',Nat.cast_succ] at hs
  exact hs

theorem slow_cube (α : Fin h → ZMod q) (he : 0 < ε) {M : ℕ}
    (hm : ((M:ℝ)+1)^h < (1+ε)^M) :
    ∃ m ≤ M, ((cube α (m+1)).card:ℝ) ≤ (1+ε)*(cube α m).card := by
  by_contra! hh
  have hl (m : ℕ) (hM : m ≤ M) : (1+ε)^m ≤ ((cube α m).card:ℝ) := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact_mod_cast card_pos.mpr (cube_nonempty α 0)
    | succ m ih =>
      rw [pow_succ']
      have h := (Nat.le_succ m).trans hM
      exact (mul_le_mul_of_nonneg_left (ih h) (by positivity)).trans (hh m h).le
  exact hm.not_ge ((hl M le_rfl).trans (by exact_mod_cast cube_card α M))

def corr (s : Finset (ZMod q)) (z : ZMod q) := ((pairs s z).card : ℝ) / s.card

theorem corr_bounds (s : Finset (ZMod q)) (hs : s.Nonempty) (z : ZMod q) :
    0 ≤ corr s z ∧ corr s z ≤ 1 :=
  ⟨by unfold corr;positivity,(div_le_one (Nat.cast_pos.mpr (card_pos.mpr hs))).mpr
    (by exact_mod_cast pairs_le s z)⟩

theorem dense_cube (α : Fin h → ZMod q) (he : 0 < ε) {M : ℕ}
    (hm : ((M:ℝ)+1)^h < (1+ε)^M) :
    ∃ s : Finset (ZMod q), s.Nonempty ∧ s ⊆ cube α M ∧ ∀ j, 1-ε ≤ corr s (α j) := by
  obtain ⟨m,hle,h⟩ := slow_cube α he hm
  refine ⟨cube α m,cube_nonempty _ _,cube_mono α hle,fun j => ?_⟩
  rw [corr,le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (cube_nonempty α m)))]
  have h' : 2*((cube α m).card:ℝ) ≤
      ((cube α (m+1)).card:ℝ) + (pairs (cube α m) (α j)).card := by
    exact_mod_cast overlap α m j
  linarith

end
end Costello
