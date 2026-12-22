import Conjectures.YanPengBalanceCount

namespace YanPengSparsePerfection.Turan
open Finset
noncomputable section

variable {V : Type} {q : ℕ} {W : Finset V}

def proportions (c : V → Fin q) (W : Finset V) (i : Fin q) : ℝ :=
  ((part c W i).card : ℝ)/W.card

theorem proportions_mem (c : V → Fin q) (hn : 0 < W.card) :
    proportions c W ∈ simplex (Fin q) := by
  refine ⟨fun i => by unfold proportions; positivity,?_⟩
  unfold proportions
  rw [← sum_div,← Nat.cast_sum,sum_parts,div_self (by positivity : (W.card : ℝ) ≠ 0)]

theorem proportions_poly (r : ℕ) (c : V → Fin q) (W : Finset V) :
    lagPoly r (complete r q) (proportions c W) =
      (r.factorial : ℝ) * ((completeParts r c W).card/(W.card : ℝ)^r) := by
  classical
  rw [lagPoly,complete,completeParts_card,Nat.cast_sum,sum_div]
  refine congrArg _ (sum_congr rfl fun s hs => ?_)
  rw [Nat.cast_prod]
  unfold proportions
  rw [prod_div_distrib,prod_const,(mem_powersetCard.mp hs).2]

end
end YanPengSparsePerfection.Turan
