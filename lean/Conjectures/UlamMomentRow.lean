import Conjectures.UlamMomentRaw

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {n r K k : ℕ}

def row (S : Finset (Fin 3 → Fin n)) (y : Fin n) : Link n :=
  univ.filter fun a => ![a.1, y, a.2] ∈ S

theorem mem_row {S : Finset (Fin 3 → Fin n)} {y : Fin n} {a : Fin n × Fin n} :
    a ∈ row S y ↔ ![a.1, y, a.2] ∈ S := by
  exact mem_filter.trans ⟨And.right, fun h => ⟨mem_univ _, h⟩⟩

theorem row_size (S : Finset (Fin 3 → Fin n)) (y : Fin n) :
    (row S y).card = (S.filter (fun e => e 1 = y)).card := by
  refine card_bij (fun a _ => ![a.1, y, a.2]) (fun _ ha =>
    mem_filter.mpr ⟨mem_row.mp ha,rfl⟩) ?_ ?_
  · intro a _ b _ eq
    exact Prod.ext (congrFun eq 0) (congrFun eq 2)
  intro e he
  obtain ⟨h,g⟩ := mem_filter.mp he
  have q : ![e 0, y, e 2] = e := by
    funext i
    fin_cases i
    · rfl
    · exact g.symm
    · rfl
  exact ⟨(e 0,e 2),mem_row.mpr (show ![e 0, y, e 2] ∈ S by rw [q]; exact h),q⟩

theorem row_card (S : Finset (Fin 3 → Fin n)) :
    ∑ y, (row S y).card = S.card := by
  simp only [row_size]
  exact (card_eq_sum_card_fiberwise (s := S) (t := univ)
    (f := fun e => e 1) (fun _ _ => mem_univ _)).symm

end
end Ulam.Moment
