import Conjectures.UlamOddAlignBase

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {A B : Finset V}

theorem permute (eq : A.card = B.card) : ∃ p : Equiv.Perm V, A.image p = B := by
  let e := Fintype.equivOfCardEq (show Fintype.card ↥A = Fintype.card ↥B by simpa using eq)
  obtain ⟨p,h⟩ := Equiv.Perm.exists_extending_pair (fun x : ↥A => x.val)
    (fun x => (e x).val) Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨p,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,m,rfl⟩ := mem_image.mp hx
    exact (h ⟨y,m⟩).symm ▸ (e ⟨y,m⟩).property
  intro hx
  obtain ⟨a,k⟩ := e.surjective ⟨x,hx⟩
  exact mem_image.mpr ⟨a.val,a.property,(h a).trans (congrArg Subtype.val k)⟩

variable [Fintype V] [Nonempty V]

theorem force_image (eq : A.card = B.card) :
    1/(Fintype.card V:ℝ)^A.card ≤ prob (fun f : V → V => A.image f = B) := by
  obtain ⟨p,rfl⟩ := permute eq
  let E (x y : V) := y ∈ ({p x} : Finset V)
  have one (x) : prob (E x) = 1/Fintype.card V := by
    rw [show prob (E x) = _ from Embed.prob_mem ({p x} : Finset V),card_singleton,Nat.cast_one]
  have sub (f : V → V) (h : ∀ x ∈ A, E x (f x)) : A.image f = A.image p :=
    image_congr fun x m => mem_singleton.mp (h x m)
  refine le_trans ?_ (prob_mono sub)
  rw [prob_all A E]
  simp only [one,prod_const,div_pow,one_pow,le_refl]

theorem inside_prob (A B : Finset V) :
    prob (fun f : V → V => ∀ x ∈ A, f x ∈ B) = ((B.card:ℝ)/Fintype.card V)^A.card := by
  rw [prob_all A (fun _ y => y ∈ B)]
  simp only [Embed.prob_mem,prod_const]

theorem fibers_prob {I Ω : Type} [Fintype Ω] (T : Finset I) (f : Ω → I) :
    prob (fun w => f w ∈ T) = ∑ i ∈ T, prob (fun w => f w = i) := by
  unfold prob
  rw [← avg_sum]
  congr 1
  funext w
  by_cases h : f w ∈ T
  · rw [ite_eq_left h,sum_eq_single_of_mem _ h]
    · exact (ite_eq_left rfl).symm
    exact fun _ _ ne => ite_eq_right (Ne.symm ne)
  rw [ite_eq_right h]
  symm
  apply sum_eq_zero
  intro i m
  apply ite_eq_right
  intro e
  exact h (e.symm ▸ m)

theorem conditional_estimate {E F : (V → V) → Prop} (S : Finset V) {c : ℝ}
    (read : ∀ a b : V → V, (∀ x ∉ S, a x = b x) → (E a ↔ E b))
    (bound : ∀ a, E a → prob (fun b => F (mix S a b)) ≤ c) :
    prob (fun f => E f ∧ F f) ≤ c * prob E := by
  rw [← prob_mix S,prob_bind]
  unfold prob
  rw [← avg_mul]
  apply avg_mono
  intro a
  have same (b) : E (mix S a b) ↔ E a :=
    read _ _ fun x h => by simp [mix,h]
  by_cases h : E a
  · simpa only [same,h,true_and,ite_true,mul_one,prob] using bound a h
  simp [same,h,avg_const]

end
end Ulam.Odd.Align
