import Conjectures.YanPengBalanceMax
import Conjectures.YanPengBalanceExist

namespace YanPengSparsePerfection.Turan
open Finset

variable {V V' : Type} {q : ℕ} {c : V → Fin q} {U : Finset V}
  {d : V' → Fin q} {W : Finset V'}

theorem Balanced.maximal (hc : Balanced c U) (d : V' → Fin q) (size : U.card = W.card)
    (r : ℕ) : (completeParts r d W).card ≤ (completeParts r c U).card := by
  have h : ((completeParts r d W).card : ℝ) ≤ (completeParts r c U).card := by
    rw [completeParts_poly,completeParts_poly]
    exact profileCount_le _ (by rw [sum_parts,sum_parts,size]) hc
  exact_mod_cast h

theorem Balanced.same (hc : Balanced c U) (hd : Balanced d W) (size : U.card = W.card)
    (r : ℕ) : (completeParts r c U).card = (completeParts r d W).card :=
  le_antisymm (hd.maximal c size.symm r) (hc.maximal d size r)

theorem Balanced.of_count_eq {r : ℕ} (hc : Balanced c U) (hr : 2 ≤ r) (hq : r ≤ q)
    (hs : q ≤ U.card) (size : U.card = W.card)
    (eq : (completeParts r d W).card = (completeParts r c U).card) : Balanced d W := by
  have h : profileCount r (fun i => (part d W i).card) =
      profileCount r (fun i => (part c U i).card) := by
    rw [← completeParts_poly,← completeParts_poly,eq]
  have hp : 0 < profileCount r (fun i => (part d W i).card) :=
    h.symm ▸ profileCount_pos hq (hc.positive hs)
  intro i j
  by_contra! hbad
  exact h.not_lt (profileCount_strict hr (by rw [sum_parts,sum_parts,size]) hc hp i j hbad)

end YanPengSparsePerfection.Turan
