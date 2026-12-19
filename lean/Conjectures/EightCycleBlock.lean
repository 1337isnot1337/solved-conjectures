import Conjectures.EightCycleThick

namespace EightCycle.Shifts.System
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (S : System C F M D R) {i j h : C} {x y z : M × M} {a b' : M}
variable {S} {g : (M × M) × (M × M) → K} {c : K}
  {A B : Finset (M × M)} {E : Finset ((M × M) × (M × M))}
  {T V' : Finset ((M × M) × (M × M))}

theorem Block.sides (h : S.Block i g c E) (hp : ∀ e ∈ E, S.proj i e.1 = a) :
    (E.image Prod.fst).card ≤ D ∧ (E.image Prod.snd).card ≤ D := by
  rcases E.eq_empty_or_nonempty with he|⟨e,he⟩
  · simp [he]
  constructor
  · apply single_coset (S:=S) (i:=i) (y:=e.2)
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact (h.cross _ hu _ he).same (by rw [hp _ hu,← across (h.near _ he),hp _ he])
  · apply single_coset (S:=S) (i:=i) (y:=e.1)
    intro y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact reverse ((h.cross _ he _ hu).same (by rw [hp _ he,← across (h.near _ hu),hp _ hu]))

theorem block_product [DecidableEq X] [DecidableEq Y] (T : Finset (X × Y)) :
    T.card ≤ (T.image Prod.fst).card * (T.image Prod.snd).card := by
  rw [← card_product]
  exact card_le_card fun _ h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩

theorem Block.capacity (h : S.Block i g c E) (hp : ∀ e ∈ E, S.proj i e.1 = a) :
    E.card ≤ D^2 := by
  obtain ⟨ha,hb⟩ := h.sides hp
  rw [sq]
  exact (block_product E).trans (Nat.mul_le_mul ha hb)

theorem Block.dense (h : S.Block i g c E) (hg : rectangle_free n g) (hn : 0 < n)
    (ht : T ⊆ E) (hv : V' ⊆ E)
    (hp : ∀ e ∈ T, S.proj i e.1 = a) (hq : ∀ e ∈ V', S.proj i e.1 = b')
    (ha : side (2*R) n * D < T.card) (hb : side (2*R) n * D < V'.card) :
    a = b' := by
  have h₁ : side (2*R) n ≤ (T.image Prod.fst).card := by
    by_contra! h'
    exact ha.not_ge ((block_product T).trans (Nat.mul_le_mul h'.le ((h.smaller ht).sides hp).2))
  have h₂ : side (2*R) n ≤ (V'.image Prod.snd).card := by
    by_contra! h'
    rw [mul_comm] at hb
    exact hb.not_ge ((block_product V').trans (Nat.mul_le_mul ((h.smaller hv).sides hq).1 h'.le))
  refine one_thick (S:=S) (i:=i) hg (c:=c) hn h₁ h₂ ?_ ?_ ?_
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact hp e he
  · intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact (across (h.near _ (hv he))).symm.trans (hq e he)
  · intro x hx y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
    exact h.cross _ (ht he) _ (hv hu)

end
end EightCycle.Shifts.System
