import Conjectures.PostageTally

namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}


theorem num_bij (f : I → I) (hf : Function.Bijective f)
    (hp : ∀ i, p (f i) ↔ q i) : num p = num q := by
  have hh := Equiv.sum_comp (Equiv.ofBijective f hf) (fun i => bit (p i))
  simp only [Equiv.ofBijective_apply,hp] at hh
  rw [num_sum,num_sum,hh]

variable [AddGroup I]

theorem average (p : I → Prop) (δ : J → I) :
    num p * Fintype.card J = ∑ i, num (fun j => p (i + δ j)) := by
  refine reindex p _ (fun z => (z.1+δ z.2,z.2)) ?_ (fun _ _ => Iff.rfl)
  apply Finite.injective_iff_bijective.mp
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  obtain ⟨hi,hj⟩ := Prod.mk.inj he
  dsimp at hi hj
  subst j'
  exact Prod.ext (add_right_cancel hi) rfl

theorem shift_bound (δ : J → I)
    (hs : ∀ i j k, p (i + δ j) → p (i + δ k) → j = k) :
    num p * Fintype.card J ≤ Fintype.card I := by
  rw [average p δ]
  simpa using sum_max (b:=1) (fun i => num_one (p:=fun j => p (i+δ j))
    fun j hj k hk => hs i j k hj hk)

theorem shift_num (p : I → Prop) (i : I) :
    num (fun j => p (i+j)) = num p :=
  (num_bij (fun j => i+j) (Equiv.addLeft i).bijective (fun _ => Iff.rfl)).symm

end
end Postage.Place
