import Conjectures.PCFRoundValid

/-! Regrouping the trial, time and permutation by vertex.
The mask is sampled independently at each vertex before running the stages. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

abbrev Bundle (V C W : Type) (R : ℕ) := W × Fin R × Equiv.Perm (C ⊕ V)

def assemble (V C W : Type) (R : ℕ) :
    (((V → W) × (V → Fin R)) × Tape V C) ≃ (V → Bundle V C W R) where
  toFun z x := (z.1.1 x,z.1.2 x,z.2 x)
  invFun z := ((fun x => (z x).1,fun x => (z x).2.1),fun x => (z x).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq C]
  {A : V → Finset C} {draw : V → W → Option C} {R J : ℕ}

def uniformMask (A : V → Finset C) (draw : V → W → Option C) (R J : ℕ)
    (x : V) (z : Bundle V C W R) : Finset C :=
  (draw x z.1).toFinset ∪
    (A x).filter fun c => Sum.inl c ∈ early (liftSet V (A x)) J z.2.2

theorem mem_uniformMask {x : V} {c : C} {z : Bundle V C W R} :
    c ∈ uniformMask A draw R J x z ↔ draw x z.1 = some c ∨
      Sum.inl c ∈ early (liftSet V (A x)) J z.2.2 := by
  rw [uniformMask,mem_union,Option.mem_toFinset,mem_filter]
  exact or_congr Iff.rfl ⟨And.right,fun h => ⟨mem_liftSet.mp (mem_filter.mp h).1,h⟩⟩

theorem uniformMask_size (A : V → Finset C) (draw : V → W → Option C) (R J : ℕ)
    (x : V) (z : Bundle V C W R) : (uniformMask A draw R J x z).card ≤ J+1 := by
  have one : (draw x z.1).toFinset.card ≤ 1 := by cases draw x z.1 <;> simp
  have rest : ((A x).filter fun c => Sum.inl c ∈ early (liftSet V (A x)) J z.2.2).card ≤ J := by
    apply le_trans _ (early_size (liftSet V (A x)) J z.2.2)
    apply card_le_card_of_injOn Sum.inl _ Sum.inl_injective.injOn
    intro c hi
    exact (mem_filter.mp hi).2
  exact (card_union_le _ _).trans ((Nat.add_le_add one rest).trans_eq (Nat.add_comm _ _))

end
end PCF
