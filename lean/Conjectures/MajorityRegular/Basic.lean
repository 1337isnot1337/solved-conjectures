module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Counting words on three symbols
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

def mark (b : Prop) : ℝ := if b then 1 else 0
def mass (P : Ω → Prop) : ℝ := ∑ a, mark (P a)

lemma mark_nn (b : Prop) : 0 ≤ mark b := by
  unfold mark
  split <;> norm_num

lemma mass_nn (P : Ω → Prop) : 0 ≤ mass P :=
  sum_nonneg fun _ _ => mark_nn _

theorem mass_mono {P Q : Ω → Prop} (h : ∀ y, P y → Q y) : mass P ≤ mass Q := by
  apply sum_le_sum
  intro i _
  by_cases hi : P i
  · simp [mark, hi, h i hi]
  · simpa [mark, hi] using mark_nn (Q i)

abbrev Label := Fin 3
abbrev Draw (V : Type*) := V → Label

variable {V : Type*} [Fintype V]

def spaceSize (V : Type*) [Fintype V] : ℝ := Fintype.card (Draw V)

theorem space_pos (V : Type*) [Fintype V] : 0 < spaceSize V := by
  unfold spaceSize
  exact_mod_cast Fintype.card_pos

def splice (s : Finset V) (c d : Draw V) : Draw V := fun v => if v ∈ s then c v else d v

end
end RegularMajority

/-!
# Count words meeting a fixed threshold

`ways k j` counts words of length `k` on three symbols with at least `j`
matches to prescribed symbols. All finite tests use the Lean kernel.
-/

namespace RegularMajority

def ways : ℕ → ℕ → ℕ
  | 0, q => if q = 0 then 1 else 0
  | k+1, 0 => 3^(k+1)
  | k+1, q+1 => ways k q + 2*ways k (q+1)

theorem ways_zero (n : ℕ) : ways n 0 = 3^n := by
  cases n <;> simp [ways]

theorem ways_gt (n j : ℕ) (h : n < j) : ways n j = 0 := by
  induction n generalizing j with
  | zero => cases j <;> simp_all [ways]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j => rw [ways, ih j (by omega), ih (j+1) (by omega)]

def layer (n j : ℕ) := n.choose j * 2^(n-j)

theorem ways_split (n j : ℕ) : ways n j = layer n j + ways n (j+1) := by
  induction n generalizing j with
  | zero => cases j <;> simp [ways, layer]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [ways_zero, layer, Nat.choose_zero_right, Nat.sub_zero, one_mul] at h
      rw [ways_zero, ways, ways_zero]
      simp only [layer, Nat.choose_zero_right, Nat.sub_zero, one_mul, pow_succ]
      omega
    | succ j =>
      have h : layer (n+1) (j+1) = layer n j + 2 * layer n (j+1) := by
        unfold layer
        rw [Nat.choose_succ_succ', Nat.add_sub_add_right, add_mul]
        by_cases hj : j+1 ≤ n
        · conv_lhs => rhs; rw [show n-j = n-(j+1)+1 by omega, pow_succ]
          ring
        · rw [Nat.choose_eq_zero_of_lt (by omega : n < j+1)]
          simp
      rw [ways, ways, h]
      have h₁ := ih j
      have h₂ := ih (j+1)
      omega

end RegularMajority

/-!
# The number of matches on a specified set of positions
-/

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

lemma mass_scoped (P : Draw V → Prop) (v : V)
    (hp : ∀ c d, (∀ x, x ≠ v → c x = d x) → (P c ↔ P d))
    (a : Label) : 3 * mass (fun c => c v = a ∧ P c) = mass P := by
  have eq (b : Label) : mass (fun c => c v = a ∧ P c) =
      mass (fun c => c v = b ∧ P c) := by
    let e : Draw V ≃ Draw V :=
      Equiv.piCongrRight fun i => if i = v then Equiv.swap a b else Equiv.refl _
    apply Fintype.sum_equiv e
    intro c
    have at_v : c v = a ↔ e c v = b := by
      change _ ↔ (if v = v then Equiv.swap a b else Equiv.refl _) (c v) = b
      rw [ite_eq_left rfl]
      exact ⟨fun h => by rw [h, Equiv.swap_apply_left],
        fun h => (Equiv.swap a b).injective (h.trans (Equiv.swap_apply_left _ _).symm)⟩
    have away (x : V) (hx : x ≠ v) : c x = e c x := by
      change _ = (if x = v then Equiv.swap a b else Equiv.refl _) (c x)
      rw [ite_eq_right hx]
      rfl
    change mark (c v = a ∧ P c) = mark (e c v = b ∧ P (e c))
    rw [at_v, hp c (e c) away]
  calc
    _ = ∑ _b : Label, mass (fun c => c v = a ∧ P c) := by simp [Label]
    _ = ∑ b : Label, mass (fun c => c v = b ∧ P c) := sum_congr rfl fun b _ => eq b
    _ = _ := by
      unfold mass
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : P i <;> simp [mark, hi]

def hits (s : Finset V) (d c : Draw V) : ℕ := (s.filter fun v => c v = d v).card

def reaches (s : Finset V) (d : Draw V) (q : ℕ) (c : Draw V) : Prop := q ≤ hits s d c

omit [Fintype V] in
lemma reaches_mono {s : Finset V} {d c c' : Draw V} {q : ℕ}
    (h : ∀ i ∈ s, c i = d i → c' i = d i) (hc : reaches s d q c) :
    reaches s d q c' := by
  refine le_trans hc (card_le_card ?_)
  intro i hi
  obtain ⟨hs, hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hs, h i hs hp⟩

lemma scoped_reaches {s : Finset V} {v : V} (hv : v ∉ s) (d : Draw V) (q : ℕ) (a : Label) :
    3 * mass (fun c => c v = a ∧ reaches s d q c) = mass (reaches s d q) := by
  apply mass_scoped
  intro c c' h
  have eq (i : V) (hi : i ∈ s) : c i = c' i := h i (by rintro rfl; exact hv hi)
  exact ⟨reaches_mono fun i hi he => (eq i hi).symm.trans he,
    reaches_mono fun i hi he => (eq i hi).trans he⟩

lemma mass_step {s : Finset V} {v : V} (hv : v ∉ s) (d : Draw V) (q : ℕ) :
    3 * mass (reaches (insert v s) d (q+1)) =
      mass (reaches s d q) + 2 * mass (reaches s d (q+1)) := by
  have h : mass (reaches (insert v s) d (q+1)) +
      mass (fun c => c v = d v ∧ reaches s d (q+1) c) =
      mass (fun c => c v = d v ∧ reaches s d q c) + mass (reaches s d (q+1)) := by
    unfold mass
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    by_cases he : c v = d v
    · have h' : reaches (insert v s) d (q+1) c ↔ reaches s d q c := by
        simp [reaches, hits, filter_insert, he, hv]
      simp [h', he]
    · have h' : reaches (insert v s) d (q+1) c ↔ reaches s d (q+1) c := by
        simp [reaches, hits, filter_insert, he]
      simp [h', he, mark]
  linarith only [h, scoped_reaches hv d q (d v), scoped_reaches hv d (q+1) (d v)]

theorem mass_reaches (s : Finset V) (d : Draw V) (q : ℕ) :
    (3:ℝ)^s.card * mass (reaches s d q) = ways s.card q * spaceSize V := by
  induction s using Finset.induction_on generalizing q with
  | empty =>
    cases q <;> simp [mass, reaches, hits, ways, mark, spaceSize]
  | @insert v s hv ih =>
    rw [card_insert_of_notMem hv]
    cases q with
    | zero => simp [mass, reaches, mark, ways_zero, spaceSize]
    | succ q =>
      rw [pow_succ, mul_assoc, mass_step hv, ways, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_add, ih, mul_left_comm _ 2, ih]
      ring

end
end RegularMajority
