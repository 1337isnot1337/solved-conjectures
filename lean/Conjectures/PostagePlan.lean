import Conjectures.PostageTally

namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]


def Meet (x y : Fin h → T) : Prop := ∃ i j, x i = y j

/-- The main labels of a team are distinct. A set of labels determines
a team, and the number of teams meeting a fixed team is small. -/
structure Plan (pos : Bool) (h n : ℕ) (S T : Type) [Fintype S] where
  K : ℕ
  O : ℕ
  d : ℕ
  posK : 0 < K
  mark : T → ℤ
  team : S → Fin h ↪ T
  score : S → ℕ
  allowed : pos = true → ∀ a, 0 ≤ mark a
  size : Fintype.card S + d * K = n*K
  scarce : n*O ≤ K
  below : ∀ u, score u < n
  value : ∀ u, (∑ i, mark (team u i)) = (score u:ℤ)
  recover : ∀ u v, (∀ i, ∃ j, team u i = team v j) → u = v
  fiber : ∀ z, num (fun u => score u = z) ≤ K
  nearby : ∀ u, num (fun v => Meet (team u) (team v)) ≤ O

omit [Fintype T] in
theorem same_sum {x y : Fin h → T} (hx : Function.Injective x)
     (hxy : ∀ i, ∃ j, x i = y j) (f : T → ℤ) :
    ∑ i, f (x i) = ∑ i, f (y i) := by
  choose g hg using hxy
  have hi : Function.Injective g := fun i j he =>
    hx (by rw [hg,hg j,he])
  simp_rw [hg]
  exact Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)) (f ∘ y)

theorem restrict_num {p : (Fin h → T) → Prop} (i : Fin h)
    (hp : ∀ a, p a → ∀ b, p b → (∀ j, j ≠ i → a j = b j) → a = b) :
    num p ≤ Fintype.card T ^ (h-1) := by
  let U := univ.erase i
  let f : (Fin h → T) → (↥U → T) := fun a j => a j
  have hu := num_inj_card (p:=p) f fun a ha b hb he => hp a ha b hb fun j hj =>
    congrFun he (⟨j, mem_erase.mpr ⟨hj,mem_univ _⟩⟩ : U)
  simpa [U,card_erase_of_mem] using hu

theorem fixed_num (i : Fin h) (a : T) :
    num (fun x : Fin h → T => x i = a) ≤ Fintype.card T ^ (h-1) := by
  refine restrict_num i ?_
  intro x hx y hy he
  funext j
  exact if hj : j = i then by rw [hj,hx,hy] else he j hj

end
end Postage.Place
