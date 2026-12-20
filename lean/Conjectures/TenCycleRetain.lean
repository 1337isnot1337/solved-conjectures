import Conjectures.TenCycleSubfamily
import Conjectures.TenCycleOne
import Conjectures.TenCycleDefs

/-! The retained lines form a sparse family. A connector in the
restricted system is always a retained line. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

variable {Λ P : Type}

theorem count_selected (T : Finset Λ) (A : Λ → Prop) [DecidablePred A] :
    (univ.filter fun i : ↥T => A i.val).card ≤ (T.filter A).card := by
  let e : ↥T ↪ Λ := Function.Embedding.subtype _
  rw [← card_map e]
  apply card_le_card
  intro _ hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩

theorem retained [Fintype Λ] [Fintype P] [DecidableEq P] {r D C Q : ℕ} {pts : Λ → Finset P} (lh : LineHyp pts r) {ω : Λ → Bool}
    (h : Good pts r Q D (selected ω)) (p : P3 pts C ω) (q : P4 pts (r^3) ω) :
    Sparse (fun i : ↥(selected ω) => pts i.1) r D C := by
  let e : ↥(selected ω) ↪ Λ := Function.Embedding.subtype _
  refine ⟨restrict_lines lh e,fun a => (count_selected _ _).trans (h.degree a),
    h.routes,fun L L' ne => (count_selected _ _).trans (p _ _ ne),?_⟩
  intro F size disj
  have d : ∀ L ∈ F.map e, ∀ L' ∈ F.map e, L ≠ L' → ¬ Meets pts L L' := by
    intro _ hx _ hy ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    exact disj i hi j hj (ne ∘ congrArg e)
  obtain ⟨_,hx,_,hy,ne,g⟩ := q _ ((card_map _).trans size) d
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
  exact ⟨i,hi,j,hj,ne ∘ congrArg e,fun ⟨R,hR⟩ => g ⟨R.val,R.property,hR⟩⟩

end
end DukeErdosRodlTenCycles.Sample
