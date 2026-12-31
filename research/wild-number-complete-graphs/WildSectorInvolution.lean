import WildSectorShape

/-!
# One word on the six sectors gives a matching

Every ordinary map is an involution preserving the sector. This
persists when different sectors use different maps.
-/

namespace WildExchange.Sectors
open Cyclic Pairs
open Fin.CommRing

private theorem home_formula : ∀ a i : Block, i ≠ a →
    reflect a i ≠ i ∧ reflect a i ≠ a ∧ reflect a (reflect a i) = i ∧
    min (reflect a i-a).val (11-(reflect a i-a).val) =
      min (i-a).val (11-(i-a).val) := by
  decide +kernel

private theorem ordinary (v : Vector3) (j : Layer) (x : Point) :
    basic j v x ≠ x ∧ basic j v (basic j v x) = x ∧
      radius v (basic j v x) = radius v x := by
  rcases x with _|⟨i,k⟩
  · simp [basic,radius]
  by_cases h : k = j
  · subst k
    by_cases e : i = get v j
    · subst i
      simp [basic,radius]
    obtain ⟨ne,diff,back,len⟩ := home_formula _ _ e
    simp only [basic,ite_true,ite_eq_right e,ite_eq_right diff]
    refine ⟨fun eq => ne (congrArg Prod.fst (Option.some.inj eq)),?_,Fin.ext len⟩
    rw [back]
  have away : ∀ a b : Layer, b ≠ a → 2*a-b ≠ b ∧ 2*a-b ≠ a ∧ 2*a-(2*a-b) = b :=
    by decide
  obtain ⟨ne,diff,cancel⟩ := away j k h
  simp only [basic,ite_eq_right h,ite_eq_right diff,cancel]
  refine ⟨fun eq => ne (congrArg Prod.snd (Option.some.inj eq)),?_,?_⟩
  · rw [add_sub_cancel_right,sub_add_cancel]
  simp only [radius,add_sub_cancel_right]

theorem matched (v : Vector3) (f : Choices) (x : Point) :
    column v f x ≠ x ∧ column v f (column v f x) = x := by
  obtain ⟨a,b,c⟩ := ordinary v (f (radius v x)) x
  refine ⟨a,?_⟩
  unfold column
  rw [c,b]

private theorem layer_of (v : Vector3) (j : Layer) (i : Block) (k : Layer) :
    ((basic j v (some (i,k))).getD (0,k)).2 = 2*j-k := by
  by_cases e : k = j
  · subst k
    have h : 2*j-j = j := by ring
    rw [basic,h]
    simp
    split <;> rfl
  simp [basic,e]

theorem same_layer (v w : Vector3) (j l : Layer) (x : Point)
    (h : basic j v x = basic l w x) : j = l := by
  rcases x with _|⟨i,k⟩
  · exact congrArg Prod.snd (Option.some.inj h)
  have inj : ∀ a b c : Layer, 2*a-c = 2*b-c → a=b := by decide
  apply inj j l k
  rw [← layer_of v j i k,← layer_of w l i k,h]

theorem same_position (v w : Vector3) (j : Layer) (x : Point)
    (h : basic j v x = basic j w x) :
    get v j = get w j ∨ ∃ k l : Layer, k ≠ l ∧
      get v l-get v k = get w l-get w k := by
  rcases x with _|⟨i,k⟩
  · exact Or.inl (congrArg Prod.fst (Option.some.inj h))
  by_cases e : k = j
  · subst k
    left
    have refl : ∀ a b c : Block, reflect a c = reflect b c → a = b := by decide +kernel
    simp only [basic,ite_true] at h
    split_ifs at h with p q q
    · exact p.symm.trans q
    exact refl _ _ _ (congrArg Prod.fst (Option.some.inj h))
  right
  have ne : ∀ a b : Layer, a ≠ b → a ≠ 2*b-a := by decide
  refine ⟨k,2*j-k,ne k j e,?_⟩
  simp only [basic,ite_eq_right e,Option.some.injEq,Prod.mk.injEq,and_true] at h
  apply add_left_cancel (a := i)
  rw [show ∀ a b : Block, i+(a-b) = i-b+a from fun a b => by ring,
      show ∀ a b : Block, i+(a-b) = i-b+a from fun a b => by ring]
  exact h

end WildExchange.Sectors
