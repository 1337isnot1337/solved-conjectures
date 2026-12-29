import Conjectures.EdgeCriticalTreeTriples.Count

/-!
# The allowance of a light pair

Once the exceptional pairs are erased, each light pair has a budget of `t` triples.  The graphs of
heavy pairs use only part of the budget of the pairs that they touch.
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
  {T : SimpleGraph α} [DecidableRel T.Adj] {H : Finset (Finset V)} {M t : ℕ} {U X : Finset V}

/-- The vertices whose pair with `y` is retained. -/
def ret (R : Finset (V × V)) (y : V) : Finset V := {x | (x, y) ∈ R}

/-- The part of the list `oneHv x y` using only retained pairs. -/
def lst (H : Finset (Finset V)) (M : ℕ) (U : Finset V) (R : Finset (V × V)) (x y : V) :
    Finset V := oneHv H M U x y ∩ ret R y

/-- The vertices with an edge at `y` and with fewer than `r` labels. -/
def low (H : Finset (Finset V)) (M : ℕ) (U X : Finset V) (R : Finset (V × V)) (r : ℕ) (y : V) :
    Finset V := {x ∈ ret R y | 0 < #(lst H M U R x y) ∧ #(twoHv H M X x y) < r}

omit [Fintype V] in
lemma sum_card_inter_comm (N : V → Finset V) (A B : Finset V)
    (h : ∀ x ∈ A, ∀ z ∈ B, z ∈ N x ↔ x ∈ N z) :
    ∑ x ∈ A, #(N x ∩ B) = ∑ z ∈ B, #(N z ∩ A) := by
  have h1 : ∀ (C : Finset V) x, #(N x ∩ C) = ∑ z ∈ C, if z ∈ N x then 1 else 0 := by
    intro C x; rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  simp only [h1]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun z hz => sum_congr rfl fun x hx => by simp only [h x hx z hz]

/-- The budget of the pairs at `y` covers the edges at `y` and leaves a positive proportion of
the number of pairs used, up to the excess. -/
theorem TreeData.row (D : TreeData T t) {R : Finset (V × V)}
    (h3 : ∀ x y, (x, y) ∈ R → D.r ≤ #(twoHv H M X x y) → 0 < #(oneHv H M U x y) →
      #(oneHv H M U x y) + #(twoHv H M X x y) ≤ t) (y : V) :
    #{x ∈ ret R y | 0 < #(lst H M U R x y)} +
      (M + 1) * ∑ x ∈ ret R y with 0 < #(lst H M U R x y), #(lst H M U R x y) ≤
    (M + 1) * (∑ x ∈ ret R y with 0 < #(lst H M U R x y), 2 * (t - #(twoHv H M X x y)) +
      D.excess H M U (low H M U X R D.r) y) := by
  set O := {x ∈ ret R y | 0 < #(lst H M U R x y)}
  set L := low H M U X R D.r y
  set P := {x ∈ ret R y | 0 < #(lst H M U R x y) ∧ ¬ #(twoHv H M X x y) < D.r}
  let N : V → Finset V := fun x => lst H M U R x y
  have hsymN : ∀ x z, x ∈ ret R y → z ∈ N x → x ∈ N z := fun x z hx hz => by
    simp only [N, lst, mem_inter] at hz ⊢
    exact ⟨oneHv_symm hz.1, hx⟩
  have hLP : Disjoint L P := by
    rw [disjoint_left]; intro x hx hx'
    simp only [L, P, low, mem_filter] at hx hx'; exact hx'.2.2 hx.2.2
  have hO : O = L ∪ P := by
    ext x; simp only [O, L, P, low, mem_filter, mem_union]; tauto
  have hOret : ∀ x ∈ O, x ∈ ret R y := fun x hx => (mem_filter.1 hx).1
  have hLO : L ⊆ O := hO ▸ subset_union_left
  have hPO : P ⊆ O := hO ▸ subset_union_right
  have hNO : ∀ x ∈ O, N x ⊆ O := by
    intro x hx z hz
    refine mem_filter.2 ⟨(mem_inter.1 hz).2, card_pos.2 ⟨x, hsymN x z (hOret x hx) hz⟩⟩
  have hsplit : ∀ x ∈ O, #(N x) = #(N x ∩ P) + #(N x ∩ L) := by
    intro x hx
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hLP.symm)), ← inter_union_distrib_left,
      union_comm P L, ← hO, inter_eq_left.2 (hNO x hx)]
  have hNLe : ∀ x, N x ∩ L = oneHv H M U x y ∩ L := by
    intro x; ext z
    simp only [N, lst, mem_inter]
    constructor
    · tauto
    · rintro ⟨h, h'⟩; exact ⟨⟨h, hOret z (hLO h')⟩, h'⟩
  have hc : ∑ x ∈ L, #(N x ∩ P) = ∑ x ∈ P, #(N x ∩ L) :=
    sum_card_inter_comm N L P fun x hx z hz =>
      ⟨hsymN x z (hOret x (hLO hx)), hsymN z x (hOret z (hPO hz))⟩
  have hM' : ∀ x ∈ O, #(N x) ≤ M := by
    intro x hx
    have h0 := (mem_filter.1 hx).2
    refine (card_le_card inter_subset_left).trans
      (card_oneHv_lt (card_pos.1 (h0.trans_le (card_le_card inter_subset_left)))).le
  have hr := D.card_eq
  -- the four quantities
  set ePP := ∑ x ∈ P, #(N x ∩ P)
  set c := ∑ x ∈ P, #(N x ∩ L)
  set eLL := ∑ x ∈ L, #(N x ∩ L)
  have e1 : ∑ x ∈ O, #(lst H M U R x y) = ePP + 2 * c + eLL := by
    rw [hO, sum_union hLP]
    have a1 : ∑ x ∈ L, #(N x) = c + eLL := by
      rw [← hc, ← sum_add_distrib]; exact sum_congr rfl fun x hx => hsplit x (hLO hx)
    have a2 : ∑ x ∈ P, #(N x) = ePP + c := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun x hx => hsplit x (hPO hx)
    change ∑ x ∈ L, #(N x) + ∑ x ∈ P, #(N x) = _
    omega
  have e2 : #P ≤ ePP + c := by
    rw [← sum_add_distrib, card_eq_sum_ones]
    refine sum_le_sum fun x hx => ?_
    rw [← hsplit x (hPO hx)]; exact (mem_filter.1 hx).2.1
  have e3 : c ≤ M * #L := by
    rw [← hc, mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx =>
      (card_le_card inter_subset_left).trans (hM' x (hLO hx))
  have e4 : 2 * (ePP + c) + 2 * (#D.I * #L) ≤ ∑ x ∈ O, 2 * (t - #(twoHv H M X x y)) := by
    rw [hO, sum_union hLP, add_comm]
    refine Nat.add_le_add ?_ ?_
    · rw [mul_comm #D.I, ← mul_assoc, mul_comm 2, mul_assoc, ← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      have := (mem_filter.1 hx).2.2
      omega
    · rw [← sum_add_distrib, mul_sum]
      refine sum_le_sum fun x hx => ?_
      rw [← hsplit x (hPO hx)]
      have hx' := mem_filter.1 hx
      have hle : #(N x) ≤ #(oneHv H M U x y) := card_le_card inter_subset_left
      have := h3 x y (by simpa [ret] using hx'.1) (not_lt.1 hx'.2.2) (hx'.2.1.trans_le hle)
      omega
  have e5 : eLL ≤ #D.I * #L + D.excess H M U (low H M U X R D.r) y := by
    have : eLL = ∑ x ∈ L, #(oneHv H M U x y ∩ L) := sum_congr rfl fun x _ => by rw [hNLe]
    rw [this]
    change _ ≤ _ + (∑ x ∈ L, #(oneHv H M U x y ∩ L) - #D.I * #L)
    omega
  have e6 : #O = #L + #P := by rw [hO, card_union_of_disjoint hLP]
  have e7 : #L ≤ #D.I * #L := Nat.le_mul_of_pos_left _ (by have := D.two_le; omega)
  rw [e1, e6]
  set exc := D.excess H M U (low H M U X R D.r) y
  set s := ∑ x ∈ O, 2 * (t - #(twoHv H M X x y))
  have e8 : ePP + 2 * c + eLL + (ePP + #D.I * #L) ≤ s + exc := by omega
  have e9 := Nat.mul_le_mul_left (M + 1) e8
  have e10 : #L + #P ≤ (M + 1) * (ePP + #D.I * #L) := by
    have : M * #L ≤ M * (#D.I * #L) := Nat.mul_le_mul_left _ e7
    nlinarith [Nat.zero_le (M * ePP)]
  rw [mul_add] at e9
  omega

/-- **The budget inequality.** The retained pairs with other than `t` labels each leave a fixed
proportion of a unit unused. -/
theorem TreeData.budget (D : TreeData T t) {R : Finset (V × V)}
    (hsym : ∀ x y, (x, y) ∈ R → (y, x) ∈ R)
    (h1 : ∀ x y, (x, y) ∈ R → #(twoHv H M X x y) ≤ t)
    (h2 : ∀ x y, (x, y) ∈ R → ¬ ((oneHv H M U x y).Nonempty ∧ (oneHv H M U y x).Nonempty))
    (h3 : ∀ x y, (x, y) ∈ R → D.r ≤ #(twoHv H M X x y) → 0 < #(oneHv H M U x y) →
      #(oneHv H M U x y) + #(twoHv H M X x y) ≤ t) :
    #{q ∈ R | #(twoHv H M X q.1 q.2) ≠ t} + 2 * (M + 1) *
        ∑ q ∈ R, (#(twoHv H M X q.1 q.2) + #(lst H M U R q.1 q.2)) ≤
      2 * (M + 1) * (t * #R + ∑ y, D.excess H M U (low H M U X R D.r) y) := by
  let s : V × V → ℕ := fun q => t - #(twoHv H M X q.1 q.2)
  let p : V × V → ℕ := fun q => #(lst H M U R q.1 q.2)
  have rows : ∀ (P : V × V → Prop) [DecidablePred P] (f : V × V → ℕ),
      ∑ q ∈ R with P q, f q = ∑ y, ∑ x ∈ ret R y with P (x, y), f (x, y) := by
    intro P _ f
    rw [← sum_fiberwise_of_maps_to (s := {q ∈ R | P q}) (t := (univ : Finset V))
      (g := Prod.snd) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun y _ => ?_
    refine sum_bij' (fun q _ => q.1) (fun x _ => (x, y)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h; simp only [mem_filter] at h; obtain ⟨h, rfl⟩ := h
      simpa [ret] using h
    · intro a h; simpa [ret] using h
    · rintro ⟨a, b⟩ h; simp only [mem_filter] at h; obtain ⟨h, rfl⟩ := h; rfl
    · intro a _; rfl
    · rintro ⟨a, b⟩ h; simp only [mem_filter] at h; obtain ⟨h, rfl⟩ := h; rfl
  set R₁ := {q ∈ R | 0 < p q}
  set R₂ := {q ∈ R | 0 < p q.swap}
  set R₀ := {q ∈ R | ¬ 0 < p q ∧ ¬ 0 < p q.swap}
  have hp12 : ∀ q ∈ R, ¬ (0 < p q ∧ 0 < p q.swap) := by
    rintro ⟨x, y⟩ hq ⟨h, h'⟩
    refine h2 x y hq ⟨?_, ?_⟩
    · exact (card_pos.1 h).mono inter_subset_left
    · exact (card_pos.1 h').mono inter_subset_left
  have hR : ∀ f : V × V → ℕ, ∑ q ∈ R, f q = ∑ q ∈ R₀, f q + ∑ q ∈ R₁, f q + ∑ q ∈ R₂, f q := by
    intro f
    have e : R = (R₀ ∪ R₁) ∪ R₂ := by
      ext q
      simp only [R₀, R₁, R₂, mem_union, mem_filter]; tauto
    have d1 : Disjoint R₀ R₁ := by
      rw [disjoint_left]; intro q h h'
      simp only [R₀, R₁, mem_filter] at h h'; exact h.2.1 h'.2
    have d2 : Disjoint (R₀ ∪ R₁) R₂ := by
      rw [disjoint_left]; intro q h h'
      simp only [R₀, R₁, R₂, mem_union, mem_filter] at h h'
      rcases h with h | h
      · exact h.2.2 h'.2
      · exact hp12 q h.1 ⟨h.2, h'.2⟩
    conv_lhs => rw [e]
    rw [sum_union d2, sum_union d1]
  have swapsum : ∀ f : V × V → ℕ, (∀ q, f q.swap = f q) → ∑ q ∈ R₂, f q = ∑ q ∈ R₁, f q := by
    intro f hf
    refine sum_bij' (fun q _ => q.swap) (fun q _ => q.swap) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h; simp only [R₁, R₂, mem_filter] at h ⊢; exact ⟨hsym _ _ h.1, h.2⟩
    · rintro ⟨x, y⟩ h; simp only [R₁, R₂, mem_filter] at h ⊢; exact ⟨hsym _ _ h.1, h.2⟩
    · intro q _; exact q.swap_swap
    · intro q _; exact q.swap_swap
    · intro q _; exact (hf q).symm
  have hs : ∀ q, s q.swap = s q := fun q => by
    simp only [s, Prod.fst_swap, Prod.snd_swap, twoHv_comm q.2 q.1]
  have c1 : ∑ q ∈ R, s q = ∑ q ∈ R₀, s q + 2 * ∑ q ∈ R₁, s q := by
    rw [hR s, swapsum s hs]; ring
  have c2 : ∑ q ∈ R, p q = ∑ q ∈ R₁, p q := by
    rw [hR p, sum_eq_zero (s := R₀), sum_eq_zero (s := R₂)]
    · ring
    · intro q hq
      have := mem_filter.1 hq
      by_contra h; exact hp12 q this.1 ⟨Nat.pos_of_ne_zero h, this.2⟩
    · intro q hq
      have := (mem_filter.1 hq).2.1; omega
  have c3 : #R₂ = #R₁ := by
    simpa using swapsum (fun _ => 1) fun _ => rfl
  have c4 : #{q ∈ R | #(twoHv H M X q.1 q.2) ≠ t} ≤ ∑ q ∈ R₀, s q + 2 * #R₁ := by
    rw [card_filter, hR]
    have a1 : ∑ q ∈ R₀, (if #(twoHv H M X q.1 q.2) ≠ t then 1 else 0) ≤ ∑ q ∈ R₀, s q := by
      refine sum_le_sum fun q hq => ?_
      have := h1 q.1 q.2 (mem_filter.1 hq).1
      simp only [s]; split_ifs <;> omega
    have a2 : ∀ Q : Finset (V × V), ∑ q ∈ Q, (if #(twoHv H M X q.1 q.2) ≠ t then 1 else 0) ≤
        #Q := by
      intro Q; rw [card_eq_sum_ones]; exact sum_le_sum fun q _ => by split_ifs <;> omega
    have := a2 R₁; have := a2 R₂; omega
  have c5 : #R₁ + (M + 1) * ∑ q ∈ R₁, p q ≤
      (M + 1) * (2 * ∑ q ∈ R₁, s q + ∑ y, D.excess H M U (low H M U X R D.r) y) := by
    have b1 := rows (fun q => 0 < p q) p
    have b2 := rows (fun q => 0 < p q) fun q => 2 * s q
    have b3 := rows (fun q => 0 < p q) fun _ => 1
    rw [← card_eq_sum_ones] at b3
    change #R₁ = _ at b3
    change ∑ q ∈ R₁, p q = _ at b1
    change ∑ q ∈ R₁, 2 * s q = _ at b2
    rw [show 2 * ∑ q ∈ R₁, s q = ∑ q ∈ R₁, 2 * s q from mul_sum .., b1, b2, b3, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have := D.row (U := U) h3 y
    rw [card_eq_sum_ones] at this
    exact this
  have c6 : ∑ q ∈ R, #(twoHv H M X q.1 q.2) + ∑ q ∈ R, s q = t * #R := by
    rw [← sum_add_distrib, sum_congr rfl (g := fun _ => t)]
    · rw [sum_const, smul_eq_mul, mul_comm]
    · intro q hq; have := h1 q.1 q.2 hq; simp only [s]; omega
  rw [sum_add_distrib]
  change _ + 2 * (M + 1) * (_ + ∑ q ∈ R, p q) ≤ _
  set A := ∑ q ∈ R, #(twoHv H M X q.1 q.2)
  rw [← c6, c1, c2]
  have : ∑ q ∈ R₀, s q ≤ 2 * (M + 1) * ∑ q ∈ R₀, s q := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

end EdgeCriticalTreeTriples
