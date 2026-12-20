import Conjectures.UlamEmbedQualityMass

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Embed
variable [Fintype V] [DecidableEq V] {Q : System V} {N t L z W b a A : ℝ}

/-- Trim the neighborhood of each row and discard rows attaining too
few entries. If too few entries survived, every edge would meet a
small-degree row or be contained in the small set of large rows. -/
theorem quality (s : Scale V N t L z W b) (q : Pairs Q)
    (size : a*t^2 ≤ Q.card) (supp : ((Q.biUnion id).card:ℝ) ≤ A*t*L)
    (_ha : 0 < a) (hA : 0 < A) (ab : b ≤ a/100) (ab' : b ≤ a/(100*A)) (ba : b ≤ 1/(100*A)) :
    ∃ T Y : Finset V, ∃ B : V → Finset V, (T.card:ℝ) ≤ N^336 ∧ Y ⊆ T ∧
      (∀ y ∈ Y, B y ⊆ T ∧ b*t/L ≤ (B y).card ∧ ((B y).card:ℝ) ≤ t ∧
        ∀ x ∈ B y, ({y,x}:Finset V) ∈ Q) ∧ b*t^2 ≤ ∑ y ∈ Y, ((B y).card:ℝ) := by
  obtain ⟨B,h⟩ := Q_trim q t
  refine ⟨Q.biUnion id,_,B,Q_sup s supp hA ba,filter_subset _ _,?_,
    Q_mass s q size supp hA ab ab' B (fun x => (h x).2)⟩
  intro y hy
  have row (x) (hx : x ∈ B y) := (mem_nbr.mp ((h y).1 hx)).2
  refine ⟨fun x hx => mem_biUnion.mpr ⟨_,row x hx,mem_insert_of_mem (mem_singleton_self _)⟩,
    (mem_filter.mp hy).2,?_,row⟩
  rw [(h y).2]
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le s.tpos.le)

end Embed

end
end Ulam
