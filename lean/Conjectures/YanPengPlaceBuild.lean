import Conjectures.YanPengPlaceGlue
import Conjectures.YanPengPlaceUnion

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

structure Supply (r t n : ℕ) (G : Graph V) (W : Finset V) (c : V → Fin q) (δ : ℝ) :
    Prop where
  rank : 3 ≤ r
  many : 2*r+2 ≤ q
  count : t = q+1
  size : 0 < W.card
  large : threshold r q ≤ W.card
  pos : 0 ≤ δ
  tight : δ ≤ slack r q
  small : δ ≤ gap r q
  lo : ∀ i, (1/(q:ℝ)-slack r q)*W.card ≤ (part c W i).card
  holes : ∀ z ∈ W, ((star (absent r c W G) z).card:ℝ) ≤ δ*(W.card:ℝ)^(r-1)
  few : ∀ z ∈ W, ((weak r t n c W G z).card:ℝ) ≤ δ*W.card

variable {δ : ℝ}

theorem Supply.force (h : Supply r t U.card G W c δ)
    (uf : IsUniform r F) (hab : ({a,b} : Finset _) ∈ missing F)
    (ug : IsUniform r G) (onU : On G U)
    (cheap : (degree F a:ℝ)*(gap r q*rate r) ≤ 1/4)
    (low : δ * budget F a b r ≤ 1/4)
    (xy : x ≠ y) (hy : y ∈ W)
    (pair : Covered G x y)
    (enough : ∀ i, i ≠ c y → (W.card:ℝ)/(2*K r*q) ≤ (rich r t U.card G W c x i).card)
    (special : (x ∈ W ∧ c x = c y) ∨
      ((missedLink r W G x).card:ℝ) ≤ gap r q*(W.card:ℝ)^(r-1)) :
    Extended F G := by
  obtain ⟨e,he,hx,hy'⟩ := pair
  have ne : a ≠ b := by
    intro eq
    have card := (mem_powersetCard.mp (mem_filter.mp hab).1).2
    simp [eq] at card
  have hq : 0 < q := by have := h.many; omega
  have few := (h.few y hy).trans
    (mul_le_mul_of_nonneg_right h.tight (Nat.cast_nonneg _))
  obtain ⟨A,ha⟩ := pick_box h.count ne (fun i hi =>
    options_count hq h.large (ug e he) (enough i hi) few)
  have ready : Ready r U.card G W e c x y A δ :=
    ⟨ha,h.rank,h.size,binSize_scale h.many h.count ne _,ne,xy,hx,hy',hy,
      h.small,h.holes,h.few,special⟩
  let _ : NeZero (binSize r q W.card) := ⟨(binSize_pos r hq h.size).ne'⟩
  exact ready.extended uf hab ug onU he h.pos cheap low

end Place

end
end YanPengSparsePerfection.Turan
