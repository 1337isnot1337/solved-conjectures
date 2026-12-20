import Conjectures.UlamOddLocalCover

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

variable {S : Finset (Fin r)} {x : Fin r} {f : Rule r} {b : ℕ}

def marked (T : Finset (Fin n)) (C : Finset (Fin n) → Finset (Fin n))
    (x : Fin r) : Rule.ListAt r n := fun i U => if i = x then C U else T ∪ C U

theorem mark_bound {T : Finset (Fin n)} {C : Finset (Fin n) → Finset (Fin n)}
    (cost : ∀ U, (C U).card ≤ b) (gen : Rule.cl f S = univ) (out : x ∈ Sᶜ) :
    (Rule.family f (marked T C x)).card ≤ n^S.card * (b*(T.card+b)^(r-S.card-1)) := by
  let K (i : Fin r) := if i ∈ S then n else if i = x then b else T.card+b
  have free (i) (hi : i ∈ S) : n ≤ K i := by simp [K,hi]
  have budget (i : Fin r) (U : Finset (Fin n)) : (marked T C x i U).card ≤ K i := by
    by_cases j : i ∈ S
    · simpa [K,j] using card_le_univ (marked T C x i U)
    by_cases e : i = x
    · simpa [K,j,e,marked,mem_compl.mp out] using cost U
    simpa [K,j,e,marked] using (card_union_le T (C U)).trans (Nat.add_le_add_left (cost U) _)
  apply (Rule.volume gen free budget).trans
  rw [← prod_mul_prod_compl S,← mul_prod_erase _ K out]
  have a : ∏ i ∈ S, K i = n^S.card := by
    rw [← prod_const]
    exact prod_congr rfl fun _ hi => ite_eq_left hi
  have l : (Sᶜ.erase x).card = r-S.card-1 := by
    rw [card_erase_of_mem out,card_compl,Fintype.card_fin]
  have g : ∏ i ∈ Sᶜ.erase x, K i = (T.card+b)^(r-S.card-1) := by
    rw [← l,← prod_const]
    apply prod_congr rfl
    intro i hi
    obtain ⟨ne,off⟩ := mem_erase.mp hi
    simp [K,ne,mem_compl.mp off]
  rw [a,g,show K x = b by simp [K,mem_compl.mp out]]

theorem off_position {T : Finset (Fin n)} {e : Finset (Fin n)} {g : Fin r → Fin n}
    (len : S.card = d) (eq : r = arity d)
    (small : (e ∩ T).card ≤ d) (inj : Injective g) (im : univ.image g = e) :
    ∃ x ∈ Sᶜ, g x ∉ T := by
  by_contra! fail
  have sub : Sᶜ.image g ⊆ e ∩ T := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_inter.mpr ⟨im ▸ mem_image_of_mem _ (mem_univ _),fail x hx⟩
  have l := card_le_card sub
  rw [card_image_of_injective _ inj,card_compl,Fintype.card_fin,len,eq,arity] at l
  omega

end Low

end
end Ulam.Odd
