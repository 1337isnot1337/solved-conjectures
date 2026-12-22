import Conjectures.UlamOddCombine

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {W : Finset V} {g : Equiv.Perm V} {L : Finset V → Finset V}

/-- Extend the prescribed relabelling on all the chosen cores. Only old
vertices and the current label set are constrained at each insertion. -/
theorem extend_all (b : Uniform (arity d) B) (pd : 0 < d)
    (uniform : Uniform (d+1) F) (inside : ∀ e ∈ F, e ⊆ T)
    (image : ∀ e ∈ F, e.map g.toEmbedding ⊆ W)
    (off : ∀ e ∈ F, Disjoint (L e) W)
    (apart : (↑F : Set (Finset V)).PairwiseDisjoint L)
    (step : ∀ e ∈ F, ∀ D : Finset V, D.card ≤ arity d*h →
      Hit (avoid (outside B T e) D)
        ((around A (e.map g.toEmbedding)).filter (fun f => f ⊆ L e)) p)
    (goal : h ≤ F.card*p) : Hit B A h := by
  by_contra no
  have base (x) (hx : x ∈ supp F) : g x ∈ W := by
    obtain ⟨e,he,j⟩ := mem_biUnion.mp hx
    exact image e he (mem_map.mpr ⟨x,j,rfl⟩)
  have go (P : System V) (s : P ⊆ F) :
      ∃ G ⊆ B, ∃ u, Carries u G A ∧
        (∀ e ∈ G, e.map u.toEmbedding ⊆ W ∪ P.biUnion L) ∧
        (∀ x ∈ supp F, u x = g x) ∧ P.card*p ≤ G.card := by
    induction P using Finset.induction_on with
    | empty => exact ⟨∅,empty_subset _,g,by simp [Carries],by simp,fun _ _ => rfl,by simp⟩
    | @insert e P out ih =>
      obtain ⟨i,k⟩ := insert_subset_iff.mp s
      obtain ⟨G,sub,u,into,old,eq,cnt⟩ := ih k
      have small : G.card < h := lt_of_not_ge (fun l =>
        no ⟨G,sub,u,into,by exact_mod_cast l⟩)
      have cap : (supp G).card ≤ arity d*h :=
        (support_bound (F := G) (fun f hf => b _ (sub hf))).trans
          ((Nat.mul_le_mul_right _ small.le).trans (mul_comm _ _).le)
      obtain ⟨M,m,v,next,size⟩ := step e i (supp G) cap
      have many : p ≤ M.card := by exact_mod_cast size
      have dis : Disjoint (W ∪ P.biUnion L) (L e) := by
        refine disjoint_union_left.mpr ⟨(off _ i).symm,disjoint_left.mpr ?_⟩
        intro x hx xe
        obtain ⟨f,hf,z⟩ := mem_biUnion.mp hx
        exact disjoint_left.mp (apart (k hf) i (fun j => out (j ▸ hf))) z xe
      have fresh (f) (hf : f ∈ M) : Disjoint f (supp G ∪ supp F) := by
        obtain ⟨mem,j⟩ := mem_avoid.mp (m hf)
        refine disjoint_union_right.mpr ⟨j,(out_mem.mp mem).2.mono_right ?_⟩
        intro x hx
        obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
        exact inside _ he xe
      obtain ⟨w,c,used,id⟩ := attach into old eq
        (fun x hx => mem_union_left _ (base x hx)) (cover i) dis fresh
        (v := v) (fun f hf => mem_filter.mp (next f hf))
      have inb : M ⊆ around B e := fun _ hf => (mem_avoid.mp (mem_avoid.mp (m hf)).1).1
      have uni : Uniform d M := by
        intro f hf
        have j := b.around e f (inb hf)
        rwa [uniform e i,show arity d-(d+1) = d by unfold arity; omega] at j
      have distinct : Disjoint G (bloom M e) := bloom_separate pd uni
        (fun _ hf => (fresh _ hf).mono_right subset_union_left)
      refine ⟨G ∪ bloom M e,union_subset sub ?_,w,c,?_,id,?_⟩
      · intro y hy
        obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
        exact (mem_around.mp (inb hf)).2
      · rw [biUnion_insert,union_comm (L e),← union_assoc]
        exact used
      rw [card_union_of_disjoint distinct,bloom_count inb,card_insert_of_notMem out,add_mul,one_mul]
      exact Nat.add_le_add cnt many
  obtain ⟨G,sub,u,into,_,_,cnt⟩ := go F (Subset.refl _)
  exact no ⟨G,sub,u,into,by exact_mod_cast goal.trans cnt⟩

end Low

end
end Ulam.Odd
