import Conjectures.MooreGapUnique

namespace MooreGap.EvenWalk
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem no_loop (unique : ∀ j < m, ∀ u v, (row G j u v).card ≤ 1)
    {u : V} {j : ℕ} (hj : j ≤ m) (ev : Even j) {p : G.Walk u u}
    (hp : p ∈ row G j u u) : p = .nil := by
  cases p with
  | nil => rfl
  | @cons _ v _ e p =>
    obtain ⟨len,red,par⟩ := mem_row.mp hp
    rw [SimpleGraph.Walk.length_cons] at len par
    rw [reduced_cons] at red
    exfalso
    have odd := par.mpr ev
    have eq : p = e.symm.toWalk := by
      apply card_le_one.mp (unique p.length (by omega) v u)
      · exact mem_row.mpr ⟨le_rfl,red.2,Iff.rfl⟩
      · apply mem_row.mpr
        simp only [SimpleGraph.Adj.length_toWalk]
        exact ⟨by simp only [Nat.even_iff] at odd; omega,reduced_path e.symm.isPath_toWalk,
          by simp only [Nat.even_iff] at odd ⊢; omega⟩
    apply red.1
    simp [eq,SimpleGraph.Adj.toWalk]

theorem diagonal (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (c : G.Coloring (Fin 2)) (unique : ∀ j < m, ∀ u v, (row G j u v).card ≤ 1)
    (j : ℕ) (hj : j ≤ m) (u : V) :
    P ((d:ℝ)-1) (G.adjMatrix ℝ) j u u = if Even j then 1 else 0 := by
  rw [row_poly hd reg]
  split
  next e =>
    have eq : row G j u u = {.nil} := by
      ext p
      rw [mem_singleton]
      refine ⟨fun hp => no_loop unique hj e hp,?_⟩
      rintro rfl
      exact mem_row.mpr ⟨Nat.zero_le _,trivial,by simp [e]⟩
    simp [eq]
  next e =>
    have eq : (row G j u u).card = 0 :=
      Nat.eq_zero_of_not_pos fun pos => e ((row_color c pos).mpr rfl)
    simp [eq]

theorem binary (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (unique : ∀ j < m, ∀ u v, (row G j u v).card ≤ 1)
    (j : ℕ) (hj : j < m) (u v : V) :
    P ((d:ℝ)-1) (G.adjMatrix ℝ) j u v = 0 ∨ P ((d:ℝ)-1) (G.adjMatrix ℝ) j u v = 1 := by
  rw [row_poly hd reg]
  have le := unique j hj u v
  exact_mod_cast (show (row G j u v).card = 0 ∨ (row G j u v).card = 1 by omega)

end
end MooreGap.EvenWalk
