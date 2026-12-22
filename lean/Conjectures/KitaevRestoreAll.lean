import Conjectures.KitaevRestoreTwo

/-!
# Restoring all deferred even groups

Each step keeps the earlier groups separate. Their balanced tours
remain available for omission until their own turn to be restored.
-/

namespace KitaevTours.Surplus
open Finset Exposure Obstruction
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V] {G H : SimpleGraph V}
    {D : SemiTransitive G} {X Y A B W : Finset V}

/-- The original marked set X is fixed. The first index is the union
of the deferred groups. The second restricts matching edges in all
previously entered suffixes. -/
inductive Pending (D : SemiTransitive G) (X : Finset V) : Finset V → SimpleGraph V → Prop
  | empty : Pending D X ∅ G
  | step {W A B M : Finset V} {H : SimpleGraph V} (earlier : Pending D X W H) (sep : Disjoint W (A ∪ B))
      (zone : Region G (H ⊓ available G M) M (univ \ W)) (sub : M ⊆ X)
      (marked : A ⊆ M) (drop : Drop D A B)
      (even : A.card = B.card + 2 ∨ A.card = B.card + 4) :
      Pending D X (W ∪ (A ∪ B)) (H ⊓ available G M)

omit [Fintype V] in
theorem EvenCovered.even_cover (h : EvenCovered D Y) : D.EvenCover Y := by
  obtain ⟨P,py,tour,_,m⟩ := h
  have e := SemiTransitive.EvenCover.join
    (show Disjoint P (Y \ P) from disjoint_left.mpr fun _ hp hy => (mem_sdiff.mp hy).2 hp)
    (.balanced tour) (.matching D m)
  rwa [union_sdiff_of_subset py] at e

theorem Pending.even (pending : Pending D X W H) : D.EvenCover W := by
  induction pending with
  | empty => exact .empty
  | step _ sep _ _ _ drop even ih =>
    refine .join sep ih ?_
    cases drop with
    | two _ _ _ cover => exact cover.even_cover
    | three size => omega
    | four empty _ balanced =>
      rw [empty,union_empty]
      exact .balanced balanced

theorem Drop.restore (zone : Region G H X Y)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (earlier : D.EvenCover (univ \ Y))
    (marked : A ⊆ X) (inside : A ∪ B ⊆ Y) (drop : Drop D A B)
    (even : A.card = B.card + 2 ∨ A.card = B.card + 4)
    (done : Covered H D.costs (Y \ (A ∪ B))) :
    Covered H D.costs Y ∨ WithinBound G := by
  cases drop with
  | three size => omega
  | four empty letters _ =>
    obtain ⟨a,b,c,d,pattern,eq⟩ := letters
    rw [empty,union_empty] at inside done
    rcases pattern.restore eq.symm marked inside zone done with cover|double
    · exact .inl cover
    exact double.restore zone degree twins earlier
  | two _ fail trees _ =>
    obtain ⟨R,two,tree⟩ := trees
    obtain ⟨T,p,good,sub,m,rest⟩ := done
    have active : Active G H X Y T.nodes.toFinset R A B := by
      refine ⟨tree,marked,inside,disjoint_left.mpr fun _ hx => (mem_sdiff.mp (sub hx)).2,m,?_⟩
      have eq : Y \ (T.nodes.toFinset ∪ (A ∪ B)) = (Y \ (A ∪ B)) \ T.nodes.toFinset := by
        ext x
        simp only [mem_sdiff,mem_union]
        tauto
      rwa [eq]
    exact active.restore_two zone degree twins earlier two fail good (sub.trans sdiff_subset)

/-- An odd tour and a compatible matching on the undeferred vertices
suffice for the bound on the original graph. -/
theorem Pending.restore_all (pending : Pending D X W H) (hn : 4 ≤ Fintype.card V)
    (degree : ∀ a ∈ X, 2 ≤ (neighbors G {a}).card)
    (twins : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → neighbors G {a} ≠ neighbors G {b})
    (done : Covered H D.costs (univ \ W)) : WithinBound G := by
  induction pending with
  | empty =>
    rw [sdiff_empty] at done
    obtain ⟨T,p,good,_,m,rest⟩ := done
    have cand : Candidate G m D.costs T p := by
      refine ⟨?_,good,rest⟩
      intro x y ne
      rw [Link,add_comm]
      exact D.pair_iff _ _ ne
    exact cand.word D hn
  | @step W A B M H earlier sep zone sub marked drop even ih =>
    have old : D.EvenCover (univ \ (univ \ W)) := by
      rw [sdiff_sdiff_self_left,univ_inter]
      exact earlier.even
    have inside : A ∪ B ⊆ univ \ W := fun _ hx =>
      mem_sdiff.mpr ⟨mem_univ _,disjoint_right.mp sep hx⟩
    have eq : univ \ (W ∪ (A ∪ B)) = (univ \ W) \ (A ∪ B) := by
      ext x
      simp only [mem_sdiff,mem_union]
      tauto
    rw [eq] at done
    rcases drop.restore zone (fun a ha => degree a (sub ha))
        (fun a ha b hb => twins a (sub ha) b (sub hb)) old marked inside even done with ok|bound
    · exact ih (ok.mono inf_le_left)
    exact bound

end
end KitaevTours.Surplus
