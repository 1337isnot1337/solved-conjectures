import Conjectures.UlamOddPackData

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

def bloom (M : System V) (U : Finset V) := M.image fun e => e ∪ U

theorem bloom_thin (mat : Matching M) (U : Finset V) : Thin (bloom M U) U := by
  intro x hx
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨e',he',rfl⟩ := mem_image.mp (mem_filter.mp he).1
  obtain ⟨f',hf',rfl⟩ := mem_image.mp (mem_filter.mp hf).1
  have j : x ∈ e' := (mem_union.mp (mem_filter.mp he).2).resolve_right hx
  have k : x ∈ f' := (mem_union.mp (mem_filter.mp hf).2).resolve_right hx
  by_cases eq : e' = f'
  · rw [eq]
  exact (disjoint_left.mp (mat.disjoint he' hf' eq) j k).elim

theorem bloom_avoid (sub : M ⊆ avoid (around B U) (supp F)) :
    bloom M U ⊆ avoid B (supp (avoid F U)) := by
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  obtain ⟨inside,sep⟩ := mem_avoid.mp (sub hf)
  refine mem_avoid.mpr ⟨(mem_around.mp inside).2,disjoint_union_left.mpr
    ⟨sep.mono_right (support_sub (avoid_sub _ _)),?_⟩⟩
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨g,hg,b⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (mem_avoid.mp hg).2 b hx

theorem bloom_hit (a : Uniform r A) (b : Uniform r B)
    (lt : U.card < r) (av : Available A U.card p)
    (sub : M ⊆ avoid (around B U) T) (mat : Matching M) (many : p ≤ M.card) :
    Hit (bloom M U) A p := by
  obtain ⟨X,e,Y,y,mat',many'⟩ := av
  have aa := a.around X
  rw [e] at aa
  have ms : M ⊆ around (bloom M U) U := by
    intro f hf
    exact mem_around.mpr ⟨(mem_around.mp (mem_avoid.mp (sub hf)).1).1,
      mem_image.mpr ⟨f,hf,rfl⟩⟩
  exact restore e.symm (hit_match (by omega : 0 < r-U.card)
    (fun f hf => b.around U f (mem_avoid.mp (sub hf)).1)
    (fun f hf => aa _ (y hf)) ms y mat mat' many many')

end Low

end
end Ulam.Odd
