import Conjectures.EightCycleVolume

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

def cut (G : SimpleGraph α) (A B : Finset α) : SimpleGraph α where
  Adj u v := G.Adj u v ∧ (u ∈ A ∧ v ∈ B ∨ v ∈ A ∧ u ∈ B)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def Bipartite (G : SimpleGraph α) :=
  ∃ A B : Finset α, Disjoint A B ∧ ∀ ⦃u v⦄, G.Adj u v →
    u ∈ A ∧ v ∈ B ∨ v ∈ A ∧ u ∈ B

theorem cut_le (G : SimpleGraph α) (A B : Finset α) : cut G A B ≤ G :=
  fun _ _ h => h.1

theorem cut_bipartite (G : SimpleGraph α) (hd : Disjoint A B) : Bipartite (cut G A B) :=
  ⟨A,B,hd,fun _ _ h => h.2⟩

theorem cut_edge (hx : x ∈ A) (hy : y ∈ B) (he : G.Adj x y) : (cut G A B).Adj x y :=
  ⟨he,Or.inl ⟨hx,hy⟩⟩

theorem cut_swap (G : SimpleGraph α) (A B : Finset α) : cut G A B = cut G B A := by
  ext x y
  simp only [cut]
  tauto

theorem cut_lower [Fintype α] (G : SimpleGraph α) (A B : Finset α) :
    vol G A B ≤ vol (cut G A B) A univ := by
  apply sum_le_sum
  intro x hx
  apply size_mono
  intro y hy
  exact mem_nbr.mpr ⟨mem_univ _,cut_edge hx (mem_nbr.mp hy).1 (mem_nbr.mp hy).2⟩

theorem cut_edges [Fintype α] (G : SimpleGraph α) (h : Disjoint A B) :
    vol G A B ≤ edges (cut G A B) := by
  have hl := cut_lower G A B
  have hr := cut_lower G B A
  rw [vol_swap G B,cut_swap G B] at hr
  have hv := vol_mono (cut G A B) (subset_univ (A ∪ B)) univ
  have hu : vol (cut G A B) (A ∪ B) univ =
      vol (cut G A B) A univ + vol (cut G A B) B univ := sum_union h
  unfold edges
  linarith only [hl,hr,hv,hu]

end
end EightCycle
