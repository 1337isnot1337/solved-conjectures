import Conjectures.UlamPairCarry
import Conjectures.UlamCodegree

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

def used (R : System V) (g : Finset V → Finset V) := supp R ∪ R.biUnion g

structure Fans (B R : System V) (g : Finset V → Finset V) (s : ℕ) : Prop where
  fan : Fan B R g s
  mat : Matching R
  separate : (↑R : Set _).PairwiseDisjoint g
  size : ∀ e ∈ R, (g e).card ≤ s

theorem Fans.cost (a : Fans B R g s) : (used R g).card ≤ R.card*(2+s) := by
  rw [used,mul_add]
  refine (card_union_le _ _).trans (Nat.add_le_add
    (support_bound (fun e h => (a.fan e h).1)) (card_biUnion_le.trans ?_))
  exact (sum_le_sum a.size).trans_eq (by rw [sum_const,smul_eq_mul])

theorem Fans.add (a : Fans B R g s) {e : Finset V} (he : e.card = 2)
    (fresh : Disjoint e (used R g)) (len : U.card = s)
    (data : ∀ x ∈ U, x ∉ e ∧ x ∉ used R g ∧ insert x e ∈ B) :
    (insert e R).card = R.card+1 ∧ Fans B (insert e R) (update g e U) s := by
  have side (b) (hb : b ∈ R) : Disjoint e b :=
    fresh.mono_right ((cover hb).trans subset_union_left)
  have ne : e ∉ R := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [he]; decide)
    exact disjoint_left.mp (side e h) hx hx
  have old (b) (hb : b ∈ R) : update g e U b = g b :=
    update_of_ne (fun eq : b = e => ne (eq ▸ hb)) _ _
  refine ⟨card_insert_of_notMem ne,?_,a.mat.add side,?_,?_⟩
  · intro b hb
    have eq : supp (insert e R) = e ∪ supp R := by simp [supp]
    rcases mem_insert.mp hb with rfl|h
    · rw [update_self]
      refine ⟨he,len.ge,fun x hx => ⟨?_,(data x hx).2.2⟩⟩
      rw [eq]
      exact fun h => (mem_union.mp h).elim (data x hx).1
        (fun w => (data x hx).2.1 (mem_union_left _ w))
    rw [old b h]
    refine ⟨(a.fan b h).1,(a.fan b h).2.1,?_⟩
    intro x hx
    obtain ⟨o,i⟩ := (a.fan b h).2.2 x hx
    rw [eq]
    exact ⟨fun l => (mem_union.mp l).elim (fun z => disjoint_left.mp fresh z
      (mem_union_right _ (mem_biUnion.mpr ⟨b,h,hx⟩))) o,i⟩
  · rw [coe_insert]
    apply Set.PairwiseDisjoint.insert
    · intro b hb c hc diff
      change Disjoint (update g e U b) (update g e U c)
      rw [old b hb,old c hc]
      exact a.separate hb hc diff
    intro b hb _
    rw [update_self,old b hb]
    exact disjoint_left.mpr fun x hx hx' => (data x hx).2.1
      (mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hx'⟩))
  intro b hb
  rcases mem_insert.mp hb with rfl|h
  · rw [update_self,len]
  rw [old b h]
  exact a.size b h

end Pairs

end
end Ulam
