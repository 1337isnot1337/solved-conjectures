import Conjectures.UlamOddHighLinks

/-! Combining fresh pieces. Keep all unused petals untouched on the target side. Only the images of already used vertices must be preserved. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

theorem pack {M : System V} {H u : ℕ} (a : Uniform u A) (pos : 0 < u) (le : u ≤ r)
    (mat : Matching M) (cap : ∀ s ∈ M, s.card ≤ r) (height : h ≤ H)
    (few : M.card ≤ H) (goal : (h:ℝ) ≤ (M.card:ℝ)*z)
    (step : ∀ s ∈ M, ∀ W T : Finset V, W.card ≤ 2*(r*H) → T.card ≤ 2*(r*H) →
      Disjoint s T → Hit (avoid A W) (avoid B T) z) :
    Hit A B h := by
  by_contra no
  have go (P : System V) (sub : P ⊆ M) : Hit A (avoid B (supp (M \ P))) (P.card*z) := by
    induction P using Finset.induction_on with
    | empty => exact ⟨∅,empty_subset _,Equiv.refl _,by simp [Carries],by simp⟩
    | @insert s P out ih =>
      obtain ⟨sm,pm⟩ := insert_subset_iff.mp sub
      obtain ⟨F,f,p,old,count⟩ := ih pm
      have small : F.card ≤ h := by
        by_contra! large
        exact no ⟨F,f,p,fun e he => (mem_avoid.mp (old e he)).1,by exact_mod_cast large.le⟩
      let Y := (supp F).map p.toEmbedding
      let R := M \ insert s P
      have fs : (supp F).card ≤ r*H := by
        rw [mul_comm]
        exact (support_bound (fun e he => a e (f he))).trans (Nat.mul_le_mul (small.trans height) le)
      have rs : (supp R).card ≤ r*H := by
        have l : R ⊆ M := sdiff_subset
        refine card_biUnion_le.trans ((sum_le_sum
          (fun e he => cap e (l he))).trans ?_)
        rw [sum_const,smul_eq_mul,mul_comm r]
        exact Nat.mul_le_mul_right _ ((card_le_card l).trans few)
      have total : (Y ∪ supp R).card ≤ 2*(r*H) := by
        have len : Y.card = (supp F).card := card_map _
        exact (card_union_le _ _).trans (by omega)
      have sep : Disjoint s (Y ∪ supp R) := by
        apply disjoint_union_right.mpr
        constructor
        · refine disjoint_left.mpr fun y sy ym => ?_
          obtain ⟨x,hx,rfl⟩ := mem_map.mp ym
          obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
          exact disjoint_left.mp (mem_avoid.mp (old _ he)).2
            (mem_map_of_mem _ xe) (mem_biUnion.mpr ⟨s,mem_sdiff.mpr ⟨sm,out⟩,sy⟩)
        refine disjoint_left.mpr fun y sy yi => ?_
        obtain ⟨e,he,ye⟩ := mem_biUnion.mp yi
        obtain ⟨em,ex⟩ := mem_sdiff.mp he
        have ne : s ≠ e := fun eq => ex (eq ▸ mem_insert_self _ _)
        exact disjoint_left.mp (mat.disjoint sm em ne) sy ye
      obtain ⟨G,g,q,new,lim⟩ := step s sm (supp F) (Y ∪ supp R) (by omega) total sep
      have cp : Carries p F (avoid B (supp R)) := by
        intro e he
        obtain ⟨l,sep⟩ := mem_avoid.mp (old _ he)
        refine mem_avoid.mpr ⟨l,Disjoint.mono_right ?_ sep⟩
        intro y my
        obtain ⟨D,hD,m⟩ := mem_biUnion.mp my
        obtain ⟨dm,v⟩ := mem_sdiff.mp hD
        exact mem_biUnion.mpr ⟨D,mem_sdiff.mpr ⟨dm,fun a => v (mem_insert_of_mem a)⟩,m⟩
      have cq : Carries q G (avoid (avoid B (supp R)) Y) := by
        intro e he
        obtain ⟨l,dis⟩ := mem_avoid.mp (new _ he)
        obtain ⟨yw,sr⟩ := disjoint_union_right.mp dis
        exact mem_avoid.mpr ⟨mem_avoid.mpr ⟨l,sr⟩,yw⟩
      obtain ⟨w,into⟩ := merge cp g cq
      have dis : Disjoint F G := by
        refine disjoint_left.mpr fun e he ge => ?_
        obtain ⟨x,hx⟩ := card_pos.mp (pos.trans_eq (a _ (f he)).symm)
        exact disjoint_left.mp (mem_avoid.mp (g ge)).2 hx (cover he hx)
      refine ⟨F ∪ G,union_subset f (g.trans (avoid_sub _ _)),w,into,?_⟩
      rw [card_insert_of_notMem out,card_union_of_disjoint dis]
      push_cast
      linarith only [count,lim]
  obtain ⟨F,f,p,into,c⟩ := go M (Subset.refl _)
  exact no ⟨F,f,p,fun _ he => (mem_avoid.mp (into _ he)).1,goal.trans c⟩

end
end Ulam.Odd.High
