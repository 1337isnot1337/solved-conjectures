import PebblingHall

/-! Turn a forbidden Hall pair into two vertex sets without a crossing edge.
Each vertex has a primary slot (pairs or demand) and a relay slot (parity).
One extra slot per side accounts for capacity kept for two-pair deliveries. -/

open Finset
open scoped Classical

namespace StrongTarget
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V}
open Sum

def Separated (G : SimpleGraph V) (P Q : Finset V) : Prop :=
  P.Nonempty ∧ Q.Nonempty ∧ ∀ x ∈ P, ∀ y ∈ Q, x ≠ y ∧ ¬ G.Adj x y

abbrev Slot (V : Type u) := V ⊕ V ⊕ Unit
def mainSlot (x : V) : Slot V := inl x
def relay (x : V) : Slot V := inr (inl x)
def bin : Slot V := inr (inr ())

def cap (p o : V → ℕ) (m : ℕ) : Slot V → ℕ
  | inl x => p x
  | inr (inl x) => o x
  | inr (inr _) => m

def link (G : SimpleGraph V) : Slot V → Slot V → Prop
  | inl _, inr (inr _) | inr (inr _), inl _ => True
  | inl x, inl y | inl x, inr (inl y)
  | inr (inl x), inl y | inr (inl x), inr (inl y) => x = y ∨ G.Adj x y
  | _, _ => False

variable [Fintype V] {p d o : V → ℕ} {h : ℕ} {A B : Slot V → Prop}

theorem slots_sum (f : Slot V → ℕ) :
    ∑ i, f i = (∑ x, f (mainSlot x)) + ((∑ x, f (relay x)) + f bin) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  rfl

theorem cap_mass (p o : V → ℕ) (m : ℕ) : mass (cap p o m) = mass p + (mass o + m) :=
  slots_sum _

theorem cap_part (p o : V → ℕ) (m : ℕ) (A : Slot V → Prop) :
    part (cap p o m) A = part p (A ∘ mainSlot) +
      (part o (A ∘ relay) + if A bin then m else 0) := by
  unfold part
  rw [slots_sum]
  rfl

def side (A : Slot V → Prop) : Finset V := univ.filter fun x => A (mainSlot x) ∨ A (relay x)

def Blocked (G : SimpleGraph V) (A B : Slot V → Prop) :=
  ∀ i j, A i → B j → ¬ link G i j

theorem Blocked.apart (b : Blocked G A B) (x : V) (hx : x ∈ side A)
    (y : V) (hy : y ∈ side B) : x ≠ y ∧ ¬ G.Adj x y := by
  have n : ¬ (x = y ∨ G.Adj x y) := by
    rcases (mem_filter.mp hx).2 with a|a <;> rcases (mem_filter.mp hy).2 with c|c <;>
      exact b _ _ a c
  exact not_or.mp n

theorem share_relay (b : Blocked G A B) (o : V → ℕ) :
    part o (A ∘ relay) + part o (B ∘ relay) ≤ mass o := by
  unfold part mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have bad : A (relay i) → B (relay i) → False :=
    fun a c => b _ _ a c (show i = i ∨ G.Adj i i from Or.inl rfl)
  simp only [Function.comp_apply]
  split_ifs <;> first | omega | exact (bad (by assumption) (by assumption)).elim

theorem main_bound (p : V → ℕ) (h : ℕ) (A B : Slot V → Prop)
    (no : ∀ i, A (mainSlot i) → ¬ B bin) :
    part p (A ∘ mainSlot) + (if B bin then mass p - h else 0) ≤ mass p ∧
    (0 < part p (A ∘ mainSlot) → ¬ B bin) := by
  by_cases yes : B bin
  · have e : part p (A ∘ mainSlot) = 0 := by
      apply sum_eq_zero
      intro i _
      simp [show ¬ A (mainSlot i) from fun z => no i z yes]
    rw [e]
    simp [yes]
  rw [ite_eq_right yes]
  refine ⟨?_, fun _ => yes⟩
  rw [add_zero]
  apply sum_le_sum
  intro i _
  split <;> omega

theorem main_nonempty (a : 0 < part p (A ∘ mainSlot)) : (side A).Nonempty := by
  obtain ⟨x, _, b⟩ := sum_pos_iff.mp a
  refine ⟨x, mem_filter.mpr ⟨mem_univ x, Or.inl ?_⟩⟩
  by_contra k
  simp [k] at b

/-- All unrepresented relay and demand vertices contribute at least one
unit of unused capacity outside the separated sides. -/
theorem omitted (b : Blocked G A B)
    (odd : ∀ x, o x + (if 0 < d x then 1 else 0) ≤ 1) (p : V → ℕ) :
    part p (A ∘ mainSlot) + part o (A ∘ relay) + part d (B ∘ mainSlot) +
      part o (B ∘ relay) + mass o + supp d ≤
        mass p + mass d + mass o + #(side A ∪ side B) := by
  have u : ∑ i, (if i ∈ side A ∪ side B then 1 else 0) = #(side A ∪ side B) := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext
    simp
  unfold part mass supp
  rw [card_filter, ← u]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have t := odd i
  have bad : A (relay i) → B (relay i) → False :=
    fun a c => b _ _ a c (show i = i ∨ G.Adj i i from Or.inl rfl)
  simp only [Function.comp_apply]
  by_cases eq : i ∈ side A ∪ side B
  · rw [ite_eq_left eq]
    have av : (if A (relay i) then o i else 0) + (if B (relay i) then o i else 0) ≤ o i := by
      split_ifs <;> first | omega | exact (bad (by assumption) (by assumption)).elim
    have aa : (if A (mainSlot i) then p i else 0) ≤ p i := by split <;> omega
    have bb : (if B (mainSlot i) then d i else 0) ≤ d i := by split <;> omega
    omega
  rw [ite_eq_right eq]
  simp [side] at eq
  simp only [eq.1.1, eq.1.2, eq.2.1, eq.2.2, ite_false]
  split <;> omega


/-- The cut condition needed for h one-pair deliveries. -/
def Enough (G : SimpleGraph V) (d o : V → ℕ) (h : ℕ) :=
  ∀ P Q, Separated G P Q → #(P ∪ Q) + h ≤ mass o + supp d

theorem hall_cut (hp : h ≤ mass p) (hd : h ≤ mass d) (b : Blocked G A B)
    (odd : ∀ x, o x + (if 0 < d x then 1 else 0) ≤ 1) (en : Enough G d o h) :
    part (cap p o (mass d - h)) A + part (cap d o (mass p - h)) B ≤
      mass (cap p o (mass d - h)) := by
  rw [cap_part, cap_part, cap_mass]
  obtain ⟨a, a'⟩ := main_bound p h A B (fun i l r => b _ _ l r trivial)
  obtain ⟨c, c'⟩ := main_bound d h B A (fun i r l => b _ _ l r trivial)
  have both := share_relay b o
  by_cases x : 0 < part p (A ∘ mainSlot)
  · by_cases y : 0 < part d (B ∘ mainSlot)
    · rw [ite_eq_right (a' x), ite_eq_right (c' y)]
      have sizes := en _ _ ⟨main_nonempty x, main_nonempty y, b.apart⟩
      have := omitted b odd p
      omega
    split_ifs at a c ⊢ <;> omega
  split_ifs at a c ⊢ <;> omega

end
end StrongTarget
