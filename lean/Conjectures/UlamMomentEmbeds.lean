import Conjectures.UlamMomentJoin

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {n r K k : ℕ}

open UnavoidablePartite UnavoidableBranching

variable {D : Finset (Fin n)} {m : Fin n → ℕ}

theorem map_rows {S T : Finset (Fin 3 → Fin n)} (ps : Partite S) (pt : Partite T)
    (a : ∀ y : ↥D, Sample n (m y.val)) (src : ∀ e, source (m:=m) a e ∈ S)
    (σ : Move n) (v : Fin n → Fin n) (inj : Set.InjOn v ↑D)
    (match_row : ∀ y : ↥D, ∀ j, (σ.1 (a y j).1, σ.2 (a y j).2) ∈ row T (v y.val)) :
    ∃ p : Equiv.Perm (Fin n), ∀ e, (edge (source (m:=m) a e)).map p.toEmbedding ∈
      T.image edge := by
  let b (e : Slot D m) := ![σ.1 (a e.1 e.2).1, v e.1.val, σ.2 (a e.1 e.2).2]
  have hb (e : Slot D m) : b e ∈ T := mem_row.mp (match_row e.1 e.2)
  have eq (e f : Slot D m) (i : Fin 3) : source (m:=m) a e i = source (m:=m) a f i ↔
      b e i = b f i := by
    fin_cases i
    · exact σ.1.injective.eq_iff.symm
    · exact ⟨fun h => congrArg v h,fun h => inj e.1.property f.1.property h⟩
    · exact σ.2.injective.eq_iff.symm
  obtain ⟨p,hp⟩ := map_coordinates ps pt _ b src hb eq
  refine ⟨p,fun e => ?_⟩
  rw [hp]
  exact mem_image_of_mem _ (hb e)

end
end Ulam.Moment
