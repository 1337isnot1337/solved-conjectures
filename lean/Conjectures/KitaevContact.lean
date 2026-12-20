import Conjectures.KitaevMaximal

/-!
# Contacts of two good odd tours with one tree

Each failed cut gives a lower bound for the cost of a connection.
Consecutive costs on a tour then sum to at most one. The one pair
summing to zero accounts for every neighbor of the tree, and two
such contacts on different tours would allow a free exchange.
-/

namespace KitaevTours.Surplus.Contact
open Finset Obstruction
open scoped Classical
noncomputable section

variable {V I J : Type*} [Fintype I] [Fintype J] {F : Costs V} {p q : ℕ}
    {C : Frame F I p} {E : Frame F J q} {w : V → ℕ} {i : I} {j : J}

def step (C : Frame F I p) (i : I) := F.c (C.u (C.next i)) (C.u i)

/-- No affordable insertion into either tour, no exchange through a
tree path in either direction, and no free exchange of two steps. -/
structure Refusal (C : Frame F I p) (E : Frame F J q) (w : V → ℕ) : Prop where
  positive : 0 < p
  positive' : 0 < q
  cap : ∀ v, w v ≤ 2
  high : ∀ i, step C i < w (C.u i)
  high' : ∀ j, step E j < w (E.u j)
  first : ∀ i j, step C i + step E j + 2 ≤ w (C.u i) + F.c (C.u (C.next i)) (E.u j)
  last : ∀ i j, step C i + step E j + 2 ≤ w (E.u j) + F.c (E.u (E.next j)) (C.u i)
  exchange : ∀ i j, step C i + step E j <
    F.c (C.u (C.next i)) (E.u j) + F.c (E.u (E.next j)) (C.u i)

namespace Refusal

theorem flip (h : Refusal C E w) : Refusal E C w := by
  refine ⟨h.positive',h.positive,h.cap,h.high',h.high,?_,?_,?_⟩
  · intro j i
    have := h.last i j
    omega
  · intro j i
    have := h.first i j
    omega
  intro j i
  have := h.exchange i j
  omega

private theorem small (h : Refusal C E w) (i) : step C i ≤ 1 := by
  have := h.high i
  have := h.cap (C.u i)
  omega

private theorem one (h : Refusal C E w) : ∃ i, step C i = 1 := by
  by_contra! bad
  have zero (i) (_ : i ∈ univ) : step C i = 0 := by
    have := h.small i
    have := bad i
    omega
  exact h.positive.ne' (C.price.symm.trans (sum_eq_zero zero))

private theorem reverse_zero {a b : V} (large : 2 ≤ F.c a b) : F.c b a = 0 := by
  by_cases e : a = b
  · rw [e,F.diag]
  have := F.pair a b e
  omega

private theorem zero (h : Refusal C E w)
    (low : w (C.u i) ≤ step C i + 1) (unit : step E j = 1) :
    F.c (E.u j) (C.u (C.next i)) = 0 := by
  apply reverse_zero
  have := h.first i j
  omega

private theorem next_zero (h : Refusal C E w)
    (low : w (C.u i) ≤ step C i + 1) : step C (C.next i) = 0 := by
  obtain ⟨j,hj⟩ := h.flip.one
  by_contra nonzero
  have unit : step C (C.next i) = 1 := by have := h.small (C.next i); omega
  have direct := h.flip.zero (i := j) (by have := h.cap (E.u j); omega) unit
  have high := h.first i j
  have bound := F.tri (C.u (C.next i)) (E.u (E.next j)) (E.u j)
  rw [hj] at high
  unfold step at hj
  omega

private theorem small_sum (h : Refusal C E w) (i) :
    step C i + step C (C.next i) ≤ 1 := by
  by_cases unit : step C i = 1
  · have := h.next_zero (i := i) (by have := h.cap (C.u i); omega)
    omega
  have := h.small i
  have := h.small (C.next i)
  omega

private theorem gap (h : Refusal C E w) :
    ∃! i, step C i + step C (C.next i) = 0 := by
  let f (i) := step C i + step C (C.next i)
  have price : (∑ i, step C i) = p := C.price
  have count : (∑ i, f i) = p+p := by
    unfold f
    rw [sum_add_distrib,Equiv.sum_comp C.next (step C),price]
  have eq : (∑ i, if f i = 0 then (1:ℕ) else 0) + (∑ i, f i) = Fintype.card I := by
    rw [← sum_add_distrib]
    have each (i) : (if f i = 0 then (1:ℕ) else 0) + f i = 1 := by
      have le : f i ≤ 1 := h.small_sum i
      split <;> omega
    simp [each]
  rw [sum_boole,C.order] at eq
  simp only [Nat.cast_id] at eq
  obtain ⟨i,hi⟩ := card_eq_one.mp
    (show (univ.filter fun i => f i = 0).card = 1 by omega)
  have he (j) : f j = 0 ↔ j = i := by
    simpa using (show j ∈ univ.filter (fun i => f i = 0) ↔ j ∈ ({i} : Finset I) by rw [hi])
  exact ⟨i,(he i).mpr rfl,fun j hj => (he j).mp hj⟩

private theorem contact_gap (h : Refusal C E w) (hi : w (C.u i) ≤ 1) :
    step C i + step C (C.next i) = 0 := by
  have := h.high i
  have := h.next_zero (i := i) (by omega)
  omega

theorem same (h : Refusal C E w) {l : I} (hi : w (C.u i) ≤ 1) (hl : w (C.u l) ≤ 1) :
    i = l := h.gap.unique (h.contact_gap hi) (h.contact_gap hl)

private theorem after_gap (h : Refusal C E w) (hi : w (C.u i) ≤ 1) :
    step C (C.next (C.next i)) = 1 := by
  have gap := h.contact_gap hi
  have := h.small (C.next (C.next i))
  by_contra bad
  exact C.moves i (h.gap.unique (by omega) gap)

theorem apart (h : Refusal C E w) (hi : w (C.u i) ≤ 1) (hj : w (E.u j) ≤ 1) : False := by
  have := h.zero (i := i) (by omega) (h.flip.after_gap hj)
  have := h.flip.zero (i := j) (by omega) (h.after_gap hi)
  have := h.exchange (C.next i) (E.next j)
  omega

end Refusal
end
end KitaevTours.Surplus.Contact
