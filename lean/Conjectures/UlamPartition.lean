import Conjectures.UlamDefs

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

def copy (p : Equiv.Perm V) (F : System V) : System V :=
  F.map (Finset.mapEmbedding p.toEmbedding).toEmbedding

@[simp] theorem copy_card (p : Equiv.Perm V) (F : System V) :
    (copy p F).card = F.card := card_map _

theorem copy_sub {p : Equiv.Perm V} {A : System V} :
    copy p F ⊆ A ↔ ∀ e ∈ F, e.map p.toEmbedding ∈ A := by
  constructor
  · exact fun h _ he => h (mem_map_of_mem _ he)
  intro h e he
  obtain ⟨u,hu,rfl⟩ := mem_map.mp he
  exact h _ hu

theorem Piece.images (g : Piece H F) :
    ∃ p : Fin k → Equiv.Perm V, ∀ i, copy (p i) F ⊆ H i := by
  choose p hp using g
  exact ⟨p,fun i => copy_sub.mpr (hp i)⟩

/-- A partition into r nonempty common pieces. Different pieces and
different systems can use different permutations of the vertex set. -/
def Split (H : Fin k → System V) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → System V) (p : I → Fin k → Equiv.Perm V),
    Fintype.card I = r ∧ (∀ t, (P t).Nonempty) ∧
      (∀ t i, copy (p t i) (P t) ⊆ H i) ∧
      (∀ i, Pairwise fun s t => Disjoint (copy (p s i) (P s)) (copy (p t i) (P t))) ∧
      ∀ i, ∀ e ∈ H i, ∃ t, e ∈ copy (p t i) (P t)

theorem empty_split (h : Inputs H 0) : Split H 0 := by
  refine ⟨Fin 0,inferInstance,fun t => t.elim0,fun t => t.elim0,Fintype.card_fin _,
    fun t => t.elim0,fun t => t.elim0,fun _ t => t.elim0,?_⟩
  intro i e he
  rw [card_eq_zero.mp (h i).2] at he
  exact absurd he (notMem_empty _)

theorem Split.cost (s : Split H r) (h : Inputs H m) (hk : 0 < k)
    {z : ℝ} (pos : 0 ≤ z) (limit : ∀ F, Piece H F → z * F.card ≤ m) (hm : 0 < m) :
    z ≤ r := by
  obtain ⟨I,_,P,p,card,_,sub,_,all⟩ := s
  let i : Fin k := ⟨0,hk⟩
  have b : H i ⊆ univ.biUnion (fun t => copy (p t i) (P t)) := by
    intro e he
    obtain ⟨t,ht⟩ := all i e he
    exact mem_biUnion.mpr ⟨t,mem_univ _,ht⟩
  have total := (card_le_card b).trans card_biUnion_le
  simp only [copy_card,(h i).2] at total
  have ok (t) : z * (P t).card ≤ (m:ℝ) :=
    limit _ (fun j => ⟨p t j,copy_sub.mp (sub t j)⟩)
  have c := sum_le_sum (s:=univ) (fun t _ => ok t)
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ,card] at c
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast total) pos) c

end
end Ulam
