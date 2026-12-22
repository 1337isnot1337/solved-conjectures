import Conjectures.TenCycleRetain
import Conjectures.TenCycleJoint
import Conjectures.TenCycleThree
import Conjectures.TenCycleFour
import Conjectures.TenCycleExp

/-! The sum of the failure probabilities is less than one. All four
sampling conclusions therefore hold on a single family of lines. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

variable {Λ P : Type} [Fintype Λ] [Fintype P] [DecidableEq P]
  {pts : Λ → Finset P} {r s Q D C : ℕ}

theorem keep (lh : LineHyp pts r) (size : Fintype.card Λ = Q*s)
    (deg : ∀ a, (univ.filter fun ℓ => a ∈ pts ℓ).card ≤ s)
    (hr : cutoff C ≤ r) (hq : 1 ≤ Q) (hd : r^60 ≤ D) (hs : s = D*r^20)
    (hc : 1 ≤ C) (x : Fintype.card P ≤ r^C) (y : Fintype.card Λ ≤ r^C) :
    ∃ T : Finset Λ, Q*D ≤ 2*T.card ∧ T.card ≤ 2*(Q*D) ∧
      Sparse (fun i : ↥T => pts i.val) r D C := by
  have h2 : 2 ≤ r := by unfold cutoff at hr; omega
  have hp : 0 ≤ 1/(r:ℝ)^20 := by positivity
  have hp' : 1/(r:ℝ)^20 ≤ 1 :=
    one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (one_le_pow₀
      (by exact_mod_cast (show 1 ≤ r by omega))) |>.trans (by norm_num)
  have a := fail lh size deg h2 hq hd hs
  have b := Pr_three lh hp hp' C
  have d := Pr_four lh h2 hp hp'
  have ab := (Pr_or hp hp' _ _).trans (add_le_add a b)
  have all := (Pr_or hp hp' _ _).trans (add_le_add ab d)
  obtain ⟨ω,h⟩ := exists_not hp hp' (all.trans_lt (small hc hr x y))
  rw [not_or,not_or,not_not,not_not,not_not] at h
  exact ⟨_,h.1.1.lower,h.1.1.upper,retained lh h.1.1 h.1.2 h.2⟩

end
end DukeErdosRodlTenCycles.Sample
