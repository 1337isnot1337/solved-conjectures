import Conjectures.ChromaticTuranSecondLayer.Exchange
import Conjectures.ChromaticTuranSecondLayer.Arrange

/-!
# The distribution of the additional vertices

A block with its additional vertices is in one of fifteen states. Fourteen pairs of states and one
single state allow an improving exchange. The states that remain determine the number of blocks in
each state.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ChromaticTuranSecondLayer

open Finset

section Table

/-- The number of exceptional vertices of a block in state `s`. -/
def stC : Fin 15 → ℕ := ![0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3]

/-- The additional vertices of a block in state `s`. -/
def stE : Fin 15 → Fin 4 → ℕ :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 0],
    ![1, 0, 0, 0], ![0, 0, 1, 0], ![1, 0, 1, 0], ![1, 1, 1, 0], ![0, 0, 0, 0], ![1, 0, 0, 0],
    ![1, 0, 0, 1], ![1, 1, 0, 1], ![1, 1, 1, 1]]

/-- The number of additional vertices of a block in state `s`. -/
def stW : Fin 15 → ℕ := ![0, 1, 0, 1, 2, 0, 1, 1, 2, 3, 0, 1, 2, 3, 4]

/-- The pairs of states that allow an improving exchange. -/
def bad : Finset (Fin 15 × Fin 15) :=
  {(3, 3), (5, 3), (5, 4), (6, 3), (6, 4), (5, 8), (10, 12), (10, 6), (10, 8), (11, 6), (11, 8),
    (12, 9), (13, 13), (13, 9)}

lemma stW_eq : ∀ s, ∑ i ∈ parts (stC s), stE s i = stW s := by decide

lemma stE_le : ∀ s i, stE s i ≤ 1 := by decide

lemma stC_le : ∀ s, stC s ≤ 3 := by decide

/-- The states compatible with a given balance of the enlarged degrees. -/
def okAt (u : ℤ) (s : Fin 15) : Prop :=
  ∀ i ∈ parts (stC s), ((stE s i + dg (stC s) i : ℕ) : ℤ) = u ∨ ((stE s i + dg (stC s) i : ℕ) : ℤ) = u + 1

instance (u : ℤ) (s : Fin 15) : Decidable (okAt u s) := by unfold okAt; infer_instance

lemma exists_state {c : ℕ} (hc : c ≤ 3) {e : Fin 4 → ℕ} (he : ∀ i, e i ≤ 1)
    (h0 : ∀ i, i ∉ parts c → e i = 0) (hn : Normal c fun a => e (Fin.ofNat 4 a)) {u : ℤ}
    (hu : ∀ i ∈ parts c, ((e i + dg c i : ℕ) : ℤ) = u ∨ ((e i + dg c i : ℕ) : ℤ) = u + 1) :
    ∃ s, c = stC s ∧ e = stE s := by
  have h1 : ∀ c ≤ 3, ∀ e : Fin 4 → Fin 2, (∀ i, i ∉ parts c → (e i).val = 0) →
      ((c = 1 → (e 1).val ≤ (e 0).val) ∧
        (c = 3 → (e 3).val < (e 0).val ∨ (e 3).val = (e 0).val ∧ (e 2).val ≤ (e 1).val)) →
      (∀ i ∈ parts c, ∀ j ∈ parts c, (e i).val + dg c i ≤ (e j).val + dg c j + 1) →
      ∃ s, c = stC s ∧ (fun i => (e i).val) = stE s := by
    intro c hc; interval_cases c <;> decide +kernel
  obtain ⟨f, hf⟩ : ∃ f : Fin 4 → Fin 2, e = fun i => (f i).val :=
    ⟨fun i => ⟨e i, by have := he i; omega⟩, rfl⟩
  subst hf
  exact h1 c hc f h0 hn fun i hi j hj => by have := hu i hi; have := hu j hj; push_cast at *; omega

lemma okAt_cases {u : ℤ} {s : Fin 15} (h : okAt u s) : (u = -1 ∧ s = 0) ∨
    (u = 0 ∧ (s = 0 ∨ s = 1 ∨ s = 2)) ∨
    (u = 1 ∧ (s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 10 ∨ s = 11 ∨ s = 12)) ∨
    (u = 2 ∧ (s = 4 ∨ s = 8 ∨ s = 9 ∨ s = 12 ∨ s = 13 ∨ s = 14)) := by
  have h0 := h 0 (by simp [parts])
  have h1 : ∀ s, stE s 0 + dg (stC s) 0 ≤ 2 := by decide
  have h2 := h1 s
  have h3 : -1 ≤ u ∧ u ≤ 2 := by omega
  have h4 : ∀ v : Fin 4, ∀ s, okAt ((v.val : ℕ) - 1) s → ((v = 0 ∧ s = 0) ∨
    (v = 1 ∧ (s = 0 ∨ s = 1 ∨ s = 2)) ∨
    (v = 2 ∧ (s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 10 ∨ s = 11 ∨ s = 12)) ∨
    (v = 3 ∧ (s = 4 ∨ s = 8 ∨ s = 9 ∨ s = 12 ∨ s = 13 ∨ s = 14))) := by decide +kernel
  obtain ⟨v, hv⟩ : ∃ v : Fin 4, u = (v.val : ℕ) - 1 := ⟨⟨(u + 1).toNat, by omega⟩, by simp; omega⟩
  subst hv
  rcases h4 v s h with ⟨rfl, h5⟩ | ⟨rfl, h5⟩ | ⟨rfl, h5⟩ | ⟨rfl, h5⟩
  · exact Or.inl ⟨rfl, h5⟩
  · exact Or.inr (Or.inl ⟨rfl, h5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h5⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, h5⟩))

end Table

section Count

variable {ι : Type*} [Fintype ι]

/-- A family of states without an improving exchange. -/
structure Stable (q : ℕ) (u : ℤ) (s : ι → Fin 15) : Prop where
  len : ∀ b, stC (s b) = q ∨ stC (s b) = q + 1
  ok : ∀ b, okAt u (s b)
  single : ∀ b, s b ≠ 7
  pair : ∀ b b', b ≠ b' → (s b, s b') ∉ bad

/-- The number of blocks in a state. -/
def num (s : ι → Fin 15) (x : Fin 15) : ℕ := #(univ.filter fun b => s b = x)

lemma sum_num (s : ι → Fin 15) (f : Fin 15 → ℕ) : ∑ b, f (s b) = ∑ x, num s x * f x := by
  rw [← sum_fiberwise (s := univ) (g := s)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2], sum_const, smul_eq_mul]; rfl

lemma num_zero {s : ι → Fin 15} {x : Fin 15} (h : ∀ b, s b ≠ x) : num s x = 0 :=
  card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ => h b)

namespace Stable

variable {q : ℕ} {u : ℤ} {s : ι → Fin 15} (h : Stable q u s)

include h

lemma exclude {x y : Fin 15} (hxy : (x, y) ∈ bad) (hne : x ≠ y) : num s x = 0 ∨ num s y = 0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨b, hb⟩ := card_pos.1 (Nat.pos_of_ne_zero hcon.1)
  obtain ⟨b', hb'⟩ := card_pos.1 (Nat.pos_of_ne_zero hcon.2)
  have h1 := (mem_filter.1 hb).2
  have h2 := (mem_filter.1 hb').2
  refine h.pair b b' (fun h3 => hne ?_) (by rw [h1, h2]; exact hxy)
  rw [← h1, ← h2, h3]

lemma at_most_one {x : Fin 15} (hx : (x, x) ∈ bad) : num s x ≤ 1 := by
  refine card_le_one.2 fun b hb b' hb' => ?_
  by_contra hne
  exact h.pair b b' hne (by rw [(mem_filter.1 hb).2, (mem_filter.1 hb').2]; exact hx)

end Stable

lemma sum_fifteen (f : Fin 15 → ℕ) : ∑ x, f x = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9
    + f 10 + f 11 + f 12 + f 13 + f 14 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← add_assoc]; rfl

/-- The conditions on the numbers of blocks of a stable family. -/
def Supp (N : Fin 15 → ℕ) : Prop :=
  (((N 3 = 0 ∧ N 4 = 0 ∧ (N 5 = 0 ∨ N 8 = 0)) ∨ (N 5 = 0 ∧ N 6 = 0)) ∧
    ((N 6 = 0 ∧ N 8 = 0 ∧ (N 10 = 0 ∨ N 12 = 0)) ∨
      (N 10 = 0 ∧ N 11 = 0 ∧ (N 5 = 0 ∨ N 8 = 0))) ∧
    (N 9 = 0 ∨ (N 12 = 0 ∧ N 13 = 0)) ∧ N 3 ≤ 1 ∧ N 13 ≤ 1 ∧ N 7 = 0)

/-- Two distributions with the same totals. -/
structure Same (N N' : Fin 15 → ℕ) : Prop where
  supp : Supp N
  supp_second : Supp N'
  card :
    N 0 + N 1 + N 2 + N 3 + N 4 + N 5 + N 6 + N 7 + N 8 + N 9 + N 10 + N 11 + N 12 + N 13 +
      N 14
    = N' 0 + N' 1 + N' 2 + N' 3 + N' 4 + N' 5 + N' 6 + N' 7 + N' 8 + N' 9 + N' 10 + N' 11 +
      N' 12 + N' 13 + N' 14
  exc :
    N 2 + N 3 + N 4 + 2 * N 5 + 2 * N 6 + 2 * N 7 + 2 * N 8 + 2 * N 9 + 3 * N 10 +
      3 * N 11 + 3 * N 12 + 3 * N 13 + 3 * N 14
    = N' 2 + N' 3 + N' 4 + 2 * N' 5 + 2 * N' 6 + 2 * N' 7 + 2 * N' 8 + 2 * N' 9 + 3 * N' 10 +
      3 * N' 11 + 3 * N' 12 + 3 * N' 13 + 3 * N' 14
  add :
    N 1 + N 3 + 2 * N 4 + N 6 + N 7 + 2 * N 8 + 3 * N 9 + N 11 + 2 * N 12 + 3 * N 13 +
      4 * N 14
    = N' 1 + N' 3 + 2 * N' 4 + N' 6 + N' 7 + 2 * N' 8 + 3 * N' 9 + N' 11 + 2 * N' 12 +
      3 * N' 13 + 4 * N' 14

section Arithmetic

variable {N N' : Fin 15 → ℕ} (h : Same N N')

include h

lemma same_a (hz : ∀ x, x ∉ ({0} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨-, -, -, -, -, -⟩, ⟨-, -, -, -, -, -⟩, h1, h2, h3⟩ := h
  obtain ⟨z1, y1⟩ := hz 1 (by decide)
  obtain ⟨z2, y2⟩ := hz 2 (by decide)
  obtain ⟨z3, y3⟩ := hz 3 (by decide)
  obtain ⟨z4, y4⟩ := hz 4 (by decide)
  obtain ⟨z5, y5⟩ := hz 5 (by decide)
  obtain ⟨z6, y6⟩ := hz 6 (by decide)
  obtain ⟨z7, y7⟩ := hz 7 (by decide)
  obtain ⟨z8, y8⟩ := hz 8 (by decide)
  obtain ⟨z9, y9⟩ := hz 9 (by decide)
  obtain ⟨z10, y10⟩ := hz 10 (by decide)
  obtain ⟨z11, y11⟩ := hz 11 (by decide)
  obtain ⟨z12, y12⟩ := hz 12 (by decide)
  obtain ⟨z13, y13⟩ := hz 13 (by decide)
  obtain ⟨z14, y14⟩ := hz 14 (by decide)
  simp only [z1, y1, z2, y2, z3, y3, z4, y4, z5, y5, z6, y6, z7, y7, z8, y8, z9, y9, z10, y10, z11,
    y11, z12, y12, z13, y13, z14, y14,
    mul_zero, zero_add, add_zero] at h1 h2 h3
  intro x
  by_cases hx : x ∈ ({0} : Finset (Fin 15))
  · simp only [mem_singleton] at hx
    rcases hx with rfl
    omega
  · rw [(hz x hx).1, (hz x hx).2]

lemma same_b (hz : ∀ x, x ∉ ({0, 1, 2} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨-, -, -, -, -, -⟩, ⟨-, -, -, -, -, -⟩, h1, h2, h3⟩ := h
  obtain ⟨z3, y3⟩ := hz 3 (by decide)
  obtain ⟨z4, y4⟩ := hz 4 (by decide)
  obtain ⟨z5, y5⟩ := hz 5 (by decide)
  obtain ⟨z6, y6⟩ := hz 6 (by decide)
  obtain ⟨z7, y7⟩ := hz 7 (by decide)
  obtain ⟨z8, y8⟩ := hz 8 (by decide)
  obtain ⟨z9, y9⟩ := hz 9 (by decide)
  obtain ⟨z10, y10⟩ := hz 10 (by decide)
  obtain ⟨z11, y11⟩ := hz 11 (by decide)
  obtain ⟨z12, y12⟩ := hz 12 (by decide)
  obtain ⟨z13, y13⟩ := hz 13 (by decide)
  obtain ⟨z14, y14⟩ := hz 14 (by decide)
  simp only [z3, y3, z4, y4, z5, y5, z6, y6, z7, y7, z8, y8, z9, y9, z10, y10, z11, y11, z12, y12, z13,
    y13, z14, y14,
    mul_zero, zero_add, add_zero] at h1 h2 h3
  intro x
  by_cases hx : x ∈ ({0, 1, 2} : Finset (Fin 15))
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · rw [(hz x hx).1, (hz x hx).2]

lemma same_c0 (hz : ∀ x, x ∉ ({1, 2, 3, 4} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨-, -, -, a4, -, -⟩, ⟨-, -, -, b4, -, -⟩, h1, h2, h3⟩ := h
  obtain ⟨z0, y0⟩ := hz 0 (by decide)
  obtain ⟨z5, y5⟩ := hz 5 (by decide)
  obtain ⟨z6, y6⟩ := hz 6 (by decide)
  obtain ⟨z7, y7⟩ := hz 7 (by decide)
  obtain ⟨z8, y8⟩ := hz 8 (by decide)
  obtain ⟨z9, y9⟩ := hz 9 (by decide)
  obtain ⟨z10, y10⟩ := hz 10 (by decide)
  obtain ⟨z11, y11⟩ := hz 11 (by decide)
  obtain ⟨z12, y12⟩ := hz 12 (by decide)
  obtain ⟨z13, y13⟩ := hz 13 (by decide)
  obtain ⟨z14, y14⟩ := hz 14 (by decide)
  simp only [z0, y0, z5, y5, z6, y6, z7, y7, z8, y8, z9, y9, z10, y10, z11, y11, z12, y12, z13, y13,
    z14, y14,
    mul_zero, zero_add, add_zero] at h1 h2 h3
  intro x
  by_cases hx : x ∈ ({1, 2, 3, 4} : Finset (Fin 15))
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  · rw [(hz x hx).1, (hz x hx).2]

lemma same_c1 (hz : ∀ x, x ∉ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨a1, -, -, a4, -, a6⟩, ⟨b1, -, -, b4, -, b6⟩, h1, h2, h3⟩ := h
  obtain ⟨z0, y0⟩ := hz 0 (by decide)
  obtain ⟨z1, y1⟩ := hz 1 (by decide)
  obtain ⟨z9, y9⟩ := hz 9 (by decide)
  obtain ⟨z10, y10⟩ := hz 10 (by decide)
  obtain ⟨z11, y11⟩ := hz 11 (by decide)
  obtain ⟨z12, y12⟩ := hz 12 (by decide)
  obtain ⟨z13, y13⟩ := hz 13 (by decide)
  obtain ⟨z14, y14⟩ := hz 14 (by decide)
  simp only [z0, y0, z1, y1, z9, y9, z10, y10, z11, y11, z12, y12, z13, y13, z14, y14,
    mul_zero, zero_add, add_zero, true_and, and_true, or_true, true_or] at h1 h2 h3 a1 b1
  intro x
  by_cases hx : x ∈ ({2, 3, 4, 5, 6, 7, 8} : Finset (Fin 15))
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases a1 with a1 | a1 <;> rcases b1 with b1 | b1 <;> omega
  · rw [(hz x hx).1, (hz x hx).2]

lemma same_c2 (hz : ∀ x, x ∉ ({5, 6, 7, 8, 10, 11, 12} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨-, a2, -, -, -, a6⟩, ⟨-, b2, -, -, -, b6⟩, h1, h2, h3⟩ := h
  obtain ⟨z0, y0⟩ := hz 0 (by decide)
  obtain ⟨z1, y1⟩ := hz 1 (by decide)
  obtain ⟨z2, y2⟩ := hz 2 (by decide)
  obtain ⟨z3, y3⟩ := hz 3 (by decide)
  obtain ⟨z4, y4⟩ := hz 4 (by decide)
  obtain ⟨z9, y9⟩ := hz 9 (by decide)
  obtain ⟨z13, y13⟩ := hz 13 (by decide)
  obtain ⟨z14, y14⟩ := hz 14 (by decide)
  simp only [z0, y0, z1, y1, z2, y2, z3, y3, z4, y4, z9, y9, z13, y13, z14, y14,
    mul_zero, zero_add, add_zero, true_and, and_true, or_true, true_or] at h1 h2 h3 a2 b2
  intro x
  by_cases hx : x ∈ ({5, 6, 7, 8, 10, 11, 12} : Finset (Fin 15))
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2 <;> omega
  · rw [(hz x hx).1, (hz x hx).2]

lemma same_c3 (hz : ∀ x, x ∉ ({10, 11, 12} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨-, a2, -, -, -, -⟩, ⟨-, b2, -, -, -, -⟩, h1, h2, h3⟩ := h
  obtain ⟨z0, y0⟩ := hz 0 (by decide)
  obtain ⟨z1, y1⟩ := hz 1 (by decide)
  obtain ⟨z2, y2⟩ := hz 2 (by decide)
  obtain ⟨z3, y3⟩ := hz 3 (by decide)
  obtain ⟨z4, y4⟩ := hz 4 (by decide)
  obtain ⟨z5, y5⟩ := hz 5 (by decide)
  obtain ⟨z6, y6⟩ := hz 6 (by decide)
  obtain ⟨z7, y7⟩ := hz 7 (by decide)
  obtain ⟨z8, y8⟩ := hz 8 (by decide)
  obtain ⟨z9, y9⟩ := hz 9 (by decide)
  obtain ⟨z13, y13⟩ := hz 13 (by decide)
  obtain ⟨z14, y14⟩ := hz 14 (by decide)
  simp only [z0, y0, z1, y1, z2, y2, z3, y3, z4, y4, z5, y5, z6, y6, z7, y7, z8, y8, z9, y9, z13, y13,
    z14, y14,
    mul_zero, zero_add, add_zero, true_and, and_true, or_true, true_or] at h1 h2 h3 a2 b2
  intro x
  by_cases hx : x ∈ ({10, 11, 12} : Finset (Fin 15))
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;>
      rcases a2 with a2 | a2 <;> rcases b2 with b2 | b2 <;> omega
  · rw [(hz x hx).1, (hz x hx).2]

lemma same_d0 (hz : ∀ x, x ∉ ({4} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨-, -, -, -, -, -⟩, ⟨-, -, -, -, -, -⟩, h1, h2, h3⟩ := h
  obtain ⟨z0, y0⟩ := hz 0 (by decide)
  obtain ⟨z1, y1⟩ := hz 1 (by decide)
  obtain ⟨z2, y2⟩ := hz 2 (by decide)
  obtain ⟨z3, y3⟩ := hz 3 (by decide)
  obtain ⟨z5, y5⟩ := hz 5 (by decide)
  obtain ⟨z6, y6⟩ := hz 6 (by decide)
  obtain ⟨z7, y7⟩ := hz 7 (by decide)
  obtain ⟨z8, y8⟩ := hz 8 (by decide)
  obtain ⟨z9, y9⟩ := hz 9 (by decide)
  obtain ⟨z10, y10⟩ := hz 10 (by decide)
  obtain ⟨z11, y11⟩ := hz 11 (by decide)
  obtain ⟨z12, y12⟩ := hz 12 (by decide)
  obtain ⟨z13, y13⟩ := hz 13 (by decide)
  obtain ⟨z14, y14⟩ := hz 14 (by decide)
  simp only [z0, y0, z1, y1, z2, y2, z3, y3, z5, y5, z6, y6, z7, y7, z8, y8, z9, y9, z10, y10, z11,
    y11, z12, y12, z13, y13, z14, y14,
    mul_zero, zero_add, add_zero] at h1 h2 h3
  intro x
  by_cases hx : x ∈ ({4} : Finset (Fin 15))
  · simp only [mem_singleton] at hx
    rcases hx with rfl
    omega
  · rw [(hz x hx).1, (hz x hx).2]

lemma same_d1 (hz : ∀ x, x ∉ ({4, 8, 9} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨-, -, -, -, -, -⟩, ⟨-, -, -, -, -, -⟩, h1, h2, h3⟩ := h
  obtain ⟨z0, y0⟩ := hz 0 (by decide)
  obtain ⟨z1, y1⟩ := hz 1 (by decide)
  obtain ⟨z2, y2⟩ := hz 2 (by decide)
  obtain ⟨z3, y3⟩ := hz 3 (by decide)
  obtain ⟨z5, y5⟩ := hz 5 (by decide)
  obtain ⟨z6, y6⟩ := hz 6 (by decide)
  obtain ⟨z7, y7⟩ := hz 7 (by decide)
  obtain ⟨z10, y10⟩ := hz 10 (by decide)
  obtain ⟨z11, y11⟩ := hz 11 (by decide)
  obtain ⟨z12, y12⟩ := hz 12 (by decide)
  obtain ⟨z13, y13⟩ := hz 13 (by decide)
  obtain ⟨z14, y14⟩ := hz 14 (by decide)
  simp only [z0, y0, z1, y1, z2, y2, z3, y3, z5, y5, z6, y6, z7, y7, z10, y10, z11, y11, z12, y12, z13,
    y13, z14, y14,
    mul_zero, zero_add, add_zero] at h1 h2 h3
  intro x
  by_cases hx : x ∈ ({4, 8, 9} : Finset (Fin 15))
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · rw [(hz x hx).1, (hz x hx).2]

lemma same_d2 (hz : ∀ x, x ∉ ({8, 9, 12, 13, 14} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨-, -, a3, -, a5, -⟩, ⟨-, -, b3, -, b5, -⟩, h1, h2, h3⟩ := h
  obtain ⟨z0, y0⟩ := hz 0 (by decide)
  obtain ⟨z1, y1⟩ := hz 1 (by decide)
  obtain ⟨z2, y2⟩ := hz 2 (by decide)
  obtain ⟨z3, y3⟩ := hz 3 (by decide)
  obtain ⟨z4, y4⟩ := hz 4 (by decide)
  obtain ⟨z5, y5⟩ := hz 5 (by decide)
  obtain ⟨z6, y6⟩ := hz 6 (by decide)
  obtain ⟨z7, y7⟩ := hz 7 (by decide)
  obtain ⟨z10, y10⟩ := hz 10 (by decide)
  obtain ⟨z11, y11⟩ := hz 11 (by decide)
  simp only [z0, y0, z1, y1, z2, y2, z3, y3, z4, y4, z5, y5, z6, y6, z7, y7, z10, y10, z11, y11,
    mul_zero, zero_add, add_zero, true_and, and_true, or_true, true_or] at h1 h2 h3 a3 b3
  intro x
  by_cases hx : x ∈ ({8, 9, 12, 13, 14} : Finset (Fin 15))
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases a3 with a3 | a3 <;> rcases b3 with b3 | b3 <;> omega
  · rw [(hz x hx).1, (hz x hx).2]

lemma same_d3 (hz : ∀ x, x ∉ ({12, 13, 14} : Finset (Fin 15)) → N x = 0 ∧ N' x = 0) :
    ∀ x, N x = N' x := by
  obtain ⟨⟨-, -, -, -, a5, -⟩, ⟨-, -, -, -, b5, -⟩, h1, h2, h3⟩ := h
  obtain ⟨z0, y0⟩ := hz 0 (by decide)
  obtain ⟨z1, y1⟩ := hz 1 (by decide)
  obtain ⟨z2, y2⟩ := hz 2 (by decide)
  obtain ⟨z3, y3⟩ := hz 3 (by decide)
  obtain ⟨z4, y4⟩ := hz 4 (by decide)
  obtain ⟨z5, y5⟩ := hz 5 (by decide)
  obtain ⟨z6, y6⟩ := hz 6 (by decide)
  obtain ⟨z7, y7⟩ := hz 7 (by decide)
  obtain ⟨z8, y8⟩ := hz 8 (by decide)
  obtain ⟨z9, y9⟩ := hz 9 (by decide)
  obtain ⟨z10, y10⟩ := hz 10 (by decide)
  obtain ⟨z11, y11⟩ := hz 11 (by decide)
  simp only [z0, y0, z1, y1, z2, y2, z3, y3, z4, y4, z5, y5, z6, y6, z7, y7, z8, y8, z9, y9, z10, y10,
    z11, y11,
    mul_zero, zero_add, add_zero] at h1 h2 h3
  intro x
  by_cases hx : x ∈ ({12, 13, 14} : Finset (Fin 15))
  · simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · rw [(hz x hx).1, (hz x hx).2]

end Arithmetic

/-- The possible supports of a stable family. -/
lemma Stable.support {q : ℕ} {u : ℤ} {s : ι → Fin 15} (h : Stable q u s) :
    Supp (num s) := by
  have a1 := h.exclude (x := 5) (y := 3) (by decide) (by decide)
  have a2 := h.exclude (x := 5) (y := 4) (by decide) (by decide)
  have a3 := h.exclude (x := 6) (y := 3) (by decide) (by decide)
  have a4 := h.exclude (x := 6) (y := 4) (by decide) (by decide)
  have a5 := h.exclude (x := 5) (y := 8) (by decide) (by decide)
  have a6 := h.exclude (x := 10) (y := 12) (by decide) (by decide)
  have a7 := h.exclude (x := 10) (y := 6) (by decide) (by decide)
  have a8 := h.exclude (x := 10) (y := 8) (by decide) (by decide)
  have a9 := h.exclude (x := 11) (y := 6) (by decide) (by decide)
  have b1 := h.exclude (x := 11) (y := 8) (by decide) (by decide)
  have b2 := h.exclude (x := 12) (y := 9) (by decide) (by decide)
  have b3 := h.exclude (x := 13) (y := 9) (by decide) (by decide)
  refine ⟨by omega, by omega, by omega, h.at_most_one (by decide), h.at_most_one (by decide),
    num_zero h.single⟩

/-- **Two stable families with the same totals have the same number of blocks in each state.** -/
theorem num_unique {ι' : Type*} [Fintype ι'] {q : ℕ} (hq : q ≤ 3) {u : ℤ} {s : ι → Fin 15}
    {s' : ι' → Fin 15} (h : Stable q u s) (h' : Stable q u s') (hc : Fintype.card ι = Fintype.card ι')
    (hC : ∑ b, stC (s b) = ∑ b, stC (s' b)) (hW : ∑ b, stW (s b) = ∑ b, stW (s' b)) :
    ∀ x, num s x = num s' x := by
  have h1 : ∑ b, (fun _ => 1) (s b) = ∑ b, (fun _ => 1) (s' b) := by simpa using hc
  rw [sum_num s stC, sum_num s' stC, sum_fifteen, sum_fifteen] at hC
  rw [sum_num s stW, sum_num s' stW, sum_fifteen, sum_fifteen] at hW
  rw [sum_num s fun _ => 1, sum_num s' fun _ => 1, sum_fifteen, sum_fifteen] at h1
  simp only [stC, stW, Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero] at hC hW h1
  have hs : Same (num s) (num s') :=
    ⟨h.support, h'.support, by omega, by omega, by omega⟩
  have hz : ∀ x, (stC x = q ∨ stC x = q + 1 → ¬ okAt u x) → num s x = 0 ∧ num s' x = 0 := fun x hx =>
    ⟨num_zero fun b hb => hx (hb ▸ h.len b) (hb ▸ h.ok b),
      num_zero fun b hb => hx (hb ▸ h'.len b) (hb ▸ h'.ok b)⟩
  by_cases hu : u = -1 ∨ u = 0 ∨ u = 1 ∨ u = 2
  · rcases hu with rfl | rfl | rfl | rfl
    · have key : ∀ x, okAt (-1) x → x ∈ ({0} : Finset (Fin 15)) := by decide
      exact same_a hs fun x hx => hz x fun _ h4 => hx (key x h4)
    · have key : ∀ x, okAt 0 x → x ∈ ({0, 1, 2} : Finset (Fin 15)) := by decide
      exact same_b hs fun x hx => hz x fun _ h4 => hx (key x h4)
    · interval_cases q
      · exact same_c0 hs fun x hx => hz x (by revert hx x; decide)
      · exact same_c1 hs fun x hx => hz x (by revert hx x; decide)
      · exact same_c2 hs fun x hx => hz x (by revert hx x; decide)
      · exact same_c3 hs fun x hx => hz x (by revert hx x; decide)
    · interval_cases q
      · exact same_d0 hs fun x hx => hz x (by revert hx x; decide)
      · exact same_d1 hs fun x hx => hz x (by revert hx x; decide)
      · exact same_d2 hs fun x hx => hz x (by revert hx x; decide)
      · exact same_d3 hs fun x hx => hz x (by revert hx x; decide)
  · intro x
    obtain ⟨h2, h3⟩ := hz x fun _ h3 => hu (by have := okAt_cases h3; omega)
    rw [h2, h3]

end Count

end ChromaticTuranSecondLayer
