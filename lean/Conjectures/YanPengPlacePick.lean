import Conjectures.YanPengPlaceScale
import Conjectures.YanPengPlaceIncident

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

def rich (r t n : ℕ) (G : Graph V) (W : Finset V) (c : V → Fin q) (x : V) (i : Fin q) :=
  (part c W i).filter fun z => Strong r t n G x z

def options (r t n : ℕ) (G : Graph V) (W e : Finset V) (c : V → Fin q) (x y : V)
    (i : Fin q) := rich r t n G W c x i \ (e ∪ weak r t n c W G y)

theorem options_mem {i : Fin q} (hi : i ≠ c y) {z : V}
    (h : z ∈ options r t n G W e c x y i) :
    z ∈ W ∧ c z = i ∧ z ∉ e ∧ Strong r t n G x z ∧ Strong r t n G y z := by
  obtain ⟨hz,hb⟩ := mem_sdiff.mp h
  obtain ⟨hp,hs⟩ := mem_filter.mp hz
  obtain ⟨hw,eq⟩ := mem_filter.mp hp
  refine ⟨hw,eq,fun a => hb (mem_union_left _ a),hs,?_⟩
  by_contra bad
  exact hb (mem_union_right _ (mem_filter.mpr ⟨hw,fun eq' => hi (eq.symm.trans eq'),bad⟩))

theorem options_count {i : Fin q} (hq : 0 < q) (size : threshold r q ≤ W.card)
    (he : e.card = r)
    (enough : (W.card:ℝ)/(2*K r*q) ≤ (rich r t n G W c x i).card)
    (few : ((weak r t n c W G y).card:ℝ) ≤ slack r q*W.card) :
    binSize r q W.card ≤ (options r t n G W e c x y i).card := by
  have sub : rich r t n G W c x i ⊆
      options r t n G W e c x y i ∪ (e ∪ weak r t n c W G y) :=
    fun z hz => by
      by_cases h : z ∈ e ∪ weak r t n c W G y
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  have card := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add le_rfl (card_union_le _ _)))
  rw [he] at card
  have le := (Nat.cast_le (α:=ℝ)).mpr card
  push_cast at le
  apply (Nat.cast_le (α:=ℝ)).mp
  linarith only [enough,le,few,binSize_upper hq size]

theorem rich_inside {i : Fin q} (hq : 0 < q) (ne : i ≠ c x)
    (lo : (1/(q:ℝ)-slack r q)*W.card ≤ (part c W i).card)
    (few : ((weak r t n c W G x).card:ℝ) ≤ slack r q*W.card) :
    (W.card:ℝ)/(2*K r*q) ≤ (rich r t n G W c x i).card := by
  have sub : part c W i ⊆ rich r t n G W c x i ∪ weak r t n c W G x := by
    intro z hz
    by_cases h : Strong r t n G x z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    obtain ⟨hw,eq⟩ := mem_filter.mp hz
    exact mem_union_right _ (mem_filter.mpr ⟨hw,fun h' => ne (eq.symm.trans h'),h⟩)
  have le := (Nat.cast_le (α:=ℝ)).mpr ((card_le_card sub).trans (card_union_le _ _))
  rw [Nat.cast_add] at le
  linarith only [le,lo,few,rich_half r W.card hq]

end Place

end
end YanPengSparsePerfection.Turan
