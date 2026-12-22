import Conjectures.YanPengPlaceIncident
import Conjectures.YanPengPlaceProbability

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

structure Ready (r n : ℕ) (G : Graph V) (W e : Finset V) (c : V → Fin q)
    (x y : V) (A : Box V a b m) (δ : ℝ) : Prop extends Allowed r n G W e c x y A where
  rank : 3 ≤ r
  size : 0 < W.card
  scale : (W.card:ℝ) ≤ 8*(K r:ℝ)*((((slots a b).card-r)*m:ℕ):ℝ)
  ne : a ≠ b
  apart : x ≠ y
  xe : x ∈ e
  ye : y ∈ e
  ordinary : y ∈ W
  small : δ ≤ gap r q
  holes : ∀ z ∈ W, ((star (absent r c W G) z).card:ℝ) ≤ δ*(W.card:ℝ)^(r-1)
  few : ∀ z ∈ W, ((weak r t n c W G z).card:ℝ) ≤ δ*W.card
  special : (x ∈ W ∧ c x = c y) ∨
    ((missedLink r W G x).card:ℝ) ≤ gap r q*(W.card:ℝ)^(r-1)

namespace Ready
variable {δ : ℝ} (h : Ready r n G W e c x y A δ)

include h in
theorem bound [Nonempty (Draw (slots a b) m)] {M : Graph V} {d : ℝ}
    (hs : T ⊆ slots a b) (hr : T.card ≤ r)
    (hu : ∀ s ∈ M, s.card ≤ r) (size : (M.card:ℝ) ≤ d*(W.card:ℝ)^T.card)
    {E : Draw (slots a b) m → Prop}
    (witness : ∀ ω, E ω → ∃ s ∈ M, T.image (place A x y ω) ⊆ s) :
    freq E ≤ d * rate r :=
  probability h.injective hs hr (fixed a x y)
    (Nat.cast_pos.mpr h.size) (by
      have hp : 1 ≤ (K r:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (K_pos r)
      linarith)
    h.scale hu (by have := h.rank; omega) size witness

include h in
theorem missing_cross (ω : Draw (slots a b) m) (ht : T.card = r)
    (hab : a ∈ T → b ∉ T) (ax : a ∈ T → x ∈ W ∧ c x = c y)
    (miss : T.image (place A x y ω) ∉ G) :
    T.image (place A x y ω) ∈ absent r c W G := by
  have inj := h.inj h.ne h.xe h.ye h.apart ω
  refine mem_sdiff.mpr ⟨mem_completeParts.mpr ⟨?_,?_,?_⟩,miss⟩
  · exact h.inside_all h.ne ω h.ordinary fun z => (ax z).1
  · rw [card_image_of_injective _ inj,ht]
  · exact h.cross h.ne ω hab fun z => (ax z).2

include h in
theorem slot_a (ω : Draw (slots a b) m) (ht : T.card = r)
    (ha : a ∈ T) (miss : T.image (place A x y ω) ∉ G) :
    (T.erase a).image (place A x y ω) ∈ missedLink r W G x := by
  have inj := h.inj h.ne h.xe h.ye h.apart ω
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
  · exact h.inside_all h.ne ω h.ordinary fun z => (notMem_erase _ _ z).elim
  · rw [card_image_of_injective _ inj,card_erase_of_mem ha,ht]
  · rw [← insert_erase ha,image_insert,place_a] at miss
    exact miss

end Ready
end Place

end
end YanPengSparsePerfection.Turan
