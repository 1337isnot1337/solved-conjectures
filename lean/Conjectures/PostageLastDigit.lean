import Conjectures.PostageCoordinates

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


theorem total_score (u v : S) (x : Fin h → G.Digit) (he : G.total u x = G.total v x) :
    G.P.score u = G.P.score v :=
  Nat.eq_of_mul_eq_mul_right G.neV (Nat.add_right_cancel he)

theorem total_bound (k : ℕ) (z : Fin h → G.Digit) :
    num (fun u => G.total u z = k) ≤ G.P.K := by
  by_cases hv : ∃ v, G.total v z = k
  · obtain ⟨v,hv⟩ := hv
    exact (num_mono fun u hu => G.total_score u v z (hu.trans hv.symm)).trans (G.P.fiber _)
  rw [num_none (not_exists.mp hv)]
  exact Nat.zero_le _

theorem last_forced {u v : S} {x y : Fin h → G.Digit} (i : Fin h)
    (he : G.total u x = G.total v y) (hxy : ∀ j, j ≠ i → x j = y j) :
    x = y := by
  have hm : (∑ j ∈ univ.erase i, G.fine (x j)) = ∑ j ∈ univ.erase i, G.fine (y j) :=
    sum_congr rfl fun j hj => by rw [hxy j (mem_erase.mp hj).1]
  unfold total at he
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => G.fine (y j))
    (mem_univ i),hm,← add_assoc,← add_assoc] at he
  have hz := congrArg (· % G.V) (Nat.add_right_cancel he)
  rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (G.fine_lt _),
    Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (G.fine_lt _)] at hz
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ G.fine_inj hz
  exact hxy j hj

theorem full_bound (hh : 0 < h) (k : ℕ) :
    (∑ u, num (fun z => G.total u z = k)) ≤ G.V^(h-1) * G.P.K := by
  rw [num_comm (fun u z => G.total u z = k)]
  let p := fun z => ∃ u, G.total u z = k
  have hp : num p ≤ G.V^(h-1) := by
    rw [← G.cardDigit]
    refine restrict_num ⟨0,hh⟩ ?_
    rintro x ⟨u,hu⟩ y ⟨v,hv⟩ he
    exact G.last_forced _ (hu.trans hv.symm) he
  exact (num_on _ p _ (G.total_bound k)
    (fun _ hn => num_none (not_exists.mp hn))).trans (Nat.mul_le_mul_right _ hp)

end
end Postage.Place.Stage
