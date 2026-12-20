import Conjectures.YanPengCoreExtend

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q : ℕ} {G H : Graph V} {U e : Finset V}
  {x y z : V} {F : Graph (Fin t)} {φ : Fin t → V}

def allStrong (r t n : ℕ) (G : Graph V) (e : Finset V) :=
  ∀ x ∈ e, ∀ y ∈ e, x ≠ y → Strong r t n G x y

def prune (r t : ℕ) (U : Finset V) (G : Graph V) :=
  G.filter (allStrong r t U.card G)

theorem prune_sub (r t : ℕ) (U : Finset V) (G : Graph V) : prune r t U G ⊆ G :=
  filter_subset _ _

theorem prune_weak (u : IsUniform r G) (onU : On G U) (free : Free F G) :
    WeakFree F (prune r t U G) := by
  intro f core pairs
  apply free
  refine extend_all u onU ⟨core.1,fun e h => (mem_filter.mp (core.2 e h)).1⟩ ?_
  intro i j ne
  obtain ⟨e,he,hi,hj⟩ := pairs i j ne
  exact (show allStrong r t U.card G e from (mem_filter.mp he).2) _ hi _ hj (fun e => ne (core.1 e))

theorem prune_bound (hr : 3 ≤ r) (t : ℕ) (onU : On G U) :
    G.card ≤ (prune r t U G).card + space r t * U.card^(r-1) := by
  let D := (U ×ˢ U).filter fun p => ¬ Strong r t U.card G p.1 p.2
  let lost := D.biUnion fun p => pairStar G p.1 p.2
  have sub : G ⊆ prune r t U G ∪ lost := by
    intro e he
    by_cases h : ∀ x ∈ e, ∀ y ∈ e, x ≠ y → Strong r t U.card G x y
    · have g : allStrong r t U.card G e := h
      exact mem_union_left _ (mem_filter.mpr ⟨he,g⟩)
    push Not at h
    obtain ⟨x,hx,y,hy,_,b⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_product.mpr ⟨onU _ he hx,onU _ he hy⟩,b⟩,mem_pairStar.mpr ⟨⟨he,hx⟩,hy⟩⟩)
  have count : D.card ≤ U.card * U.card :=
    (card_le_card (filter_subset _ _)).trans_eq (card_product _ _)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => space r t*U.card^(r-3)) ?_).trans ?_)
  · intro p hp
    have h := (mem_filter.mp hp).2
    exact le_of_not_gt h
  rw [sum_const,smul_eq_mul]
  refine (Nat.mul_le_mul_right _ count).trans_eq ?_
  rw [show r-1 = (r-3)+2 by omega,pow_add,sq]
  ring

end
end YanPengSparsePerfection.Turan
