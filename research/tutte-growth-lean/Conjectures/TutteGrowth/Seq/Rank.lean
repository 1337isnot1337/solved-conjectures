import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Tutte sums of rank functions

`IsRk r` is a matroid rank function on finite sets.  Its Tutte sum over a set without loops satisfies a
recursion that removes a whole parallel class.  All facts used later follow from this recursion by
induction: nonnegative coefficients, monotonicity and the comparison of `T(x, y)` with `T(x, 0)`.
-/

namespace TutteGrowth

open Finset

variable {α : Type*} [DecidableEq α] {r : Finset α → ℕ} {A B E : Finset α} {e f : α} {x y : ℝ}

/-- A matroid rank function. -/
structure IsRk (r : Finset α → ℕ) : Prop where
  empty : r ∅ = 0
  mono : ∀ A B, A ⊆ B → r A ≤ r B
  le_succ : ∀ e A, r (insert e A) ≤ r A + 1
  submod : ∀ e A B, A ⊆ B → r (insert e B) + r A ≤ r (insert e A) + r B

/-- The Tutte sum over the subsets of `E`. -/
def tutteSum (r : Finset α → ℕ) (E : Finset α) (x y : ℝ) : ℝ :=
  ∑ A ∈ E.powerset, (x - 1) ^ (r E - r A) * (y - 1) ^ (A.card - r A)

/-- The sum `1 + y + ⋯ + y ^ (p - 1)`. -/
def geo (p : ℕ) (y : ℝ) : ℝ := ∑ i ∈ range p, y ^ i

namespace IsRk

theorem le_card (h : IsRk r) (A : Finset α) : r A ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => rw [h.empty]; exact Nat.zero_le _
  | insert e A he ih =>
    rw [Finset.card_insert_of_notMem he]
    exact (h.le_succ e A).trans (Nat.succ_le_succ ih)

/-- An element that does not increase the rank of `A` does not increase the rank of a larger set. -/
theorem absorb (h : IsRk r) (hAB : A ⊆ B) (he : r (insert e A) = r A) : r (insert e B) = r B := by
  have h₁ := h.submod e A B hAB
  have h₂ := h.mono B (insert e B) (Finset.subset_insert _ _)
  omega

/-- The elements of `E` parallel to `e`. -/
def par (r : Finset α → ℕ) (E : Finset α) (e : α) : Finset α := E.filter fun f => r {f, e} = 1

/-- The contraction of `e`. -/
def con (r : Finset α → ℕ) (e : α) (A : Finset α) : ℕ := r (insert e A) - 1

theorem one_le (h : IsRk r) (he : r {e} = 1) (A : Finset α) : 1 ≤ r (insert e A) :=
  he ▸ h.mono _ _ (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))

theorem isRk_con (h : IsRk r) (he : r {e} = 1) : IsRk (con r e) where
  empty := by rw [con, insert_empty_eq, he]
  mono A B hAB := Nat.sub_le_sub_right (h.mono _ _ (Finset.insert_subset_insert _ hAB)) _
  le_succ f A := by
    have := h.le_succ f (insert e A)
    have := h.one_le he A
    rw [con, con, Finset.insert_comm]
    omega
  submod f A B hAB := by
    have h₁ := h.submod f _ _ (Finset.insert_subset_insert e hAB)
    have h₂ := h.one_le he A
    have h₃ := h.one_le he B
    have h₄ := h.one_le he (insert f A)
    have h₅ := h.one_le he (insert f B)
    simp only [con]
    rw [Finset.insert_comm e f A, Finset.insert_comm e f B] at *
    omega

/-- Adding a nonempty set of parallel elements has the same effect as adding `e`. -/
theorem par_union (h : IsRk r) (he : r {e} = 1) (hE : ∀ f ∈ E, r {f} = 1) {D : Finset α}
    (hD : D ⊆ par r E e) (hD0 : D.Nonempty) (A : Finset α) : r (D ∪ A) = r (insert e A) := by
  have h₁ : ∀ D ⊆ par r E e, r (D ∪ insert e A) = r (insert e A) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; rw [Finset.empty_union]
    | insert f D _ ih =>
      intro hD
      have hf := (Finset.mem_filter.1 (hD (Finset.mem_insert_self _ _))).2
      rw [Finset.insert_union, h.absorb (A := {e}) (by simp) (by rw [hf, he]),
        ih ((Finset.subset_insert _ _).trans hD)]
  obtain ⟨f, hf⟩ := hD0
  obtain ⟨hfE, hf'⟩ := Finset.mem_filter.1 (hD hf)
  have h₂ : r (insert e (D ∪ A)) = r (D ∪ A) := h.absorb (A := {f})
    (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ hf))
    (by rw [Finset.pair_comm, hf', hE f hfE])
  rw [← h₂, ← Finset.union_insert, h₁ D hD]

end IsRk

omit [DecidableEq α] in
theorem sum_powerset_pow (C : Finset α) (y : ℝ) :
    ∑ D ∈ C.powerset, (y - 1) ^ D.card = y ^ C.card := by
  have h := Finset.sum_pow_mul_eq_add_pow (y - 1) 1 C
  simpa using h

theorem sum_powerset_geo (C : Finset α) (y : ℝ) :
    ∑ D ∈ C.powerset, (if D = ∅ then 0 else (y - 1) ^ (D.card - 1)) = geo C.card y := by
  induction C using Finset.induction_on with
  | empty => simp [geo]
  | insert e C he ih =>
    rw [Finset.sum_powerset_insert he, ih, Finset.card_insert_of_notMem he, geo, geo,
      Finset.sum_range_succ, ← sum_powerset_pow C y]
    congr 1
    refine Finset.sum_congr rfl fun D hD => ?_
    rw [ite_eq_right (Finset.insert_ne_empty _ _), Finset.card_insert_of_notMem
      fun h => he (Finset.mem_powerset.1 hD h), Nat.add_sub_cancel]

theorem sum_powerset_parts {C U : Finset α} (hd : Disjoint C U) (F : Finset α → ℝ) :
    ∑ B ∈ (C ∪ U).powerset, F B = ∑ D ∈ C.powerset, ∑ A ∈ U.powerset, F (D ∪ A) := by
  induction C using Finset.induction_on generalizing F with
  | empty => simp
  | insert e C he ih =>
    have hd' := Finset.disjoint_insert_left.1 hd
    rw [Finset.insert_union, Finset.sum_powerset_insert
      fun h => (Finset.mem_union.1 h).elim he hd'.1, Finset.sum_powerset_insert he, ih hd'.2,
      ih hd'.2 fun B => F (insert e B)]
    simp only [Finset.insert_union]

namespace IsRk

/-- **The recursion.**  All elements parallel to `e` are removed at once. -/
theorem recursion (h : IsRk r) (hE : ∀ f ∈ E, r {f} = 1) (he : e ∈ E) :
    r E = con r e (E \ par r E e) + 1 ∧
      ∀ x y, tutteSum r E x y = (x - 1) ^ (r E - r (E \ par r E e)) *
        tutteSum r (E \ par r E e) x y +
          geo (par r E e).card y * tutteSum (con r e) (E \ par r E e) x y := by
  have he1 := hE e he
  have hC : par r E e ⊆ E := Finset.filter_subset _ _
  have heC : e ∈ par r E e := Finset.mem_filter.2 ⟨he, by rw [Finset.pair_eq_singleton, he1]⟩
  have hU : par r E e ∪ (E \ par r E e) = E := Finset.union_sdiff_of_subset hC
  have h₀ : ∀ A, r (insert e A) = con r e A + 1 := fun A =>
    (Nat.sub_add_cancel (h.one_le he1 A)).symm
  have hrE : r E = con r e (E \ par r E e) + 1 := by
    conv_lhs => rw [← hU, h.par_union he1 hE subset_rfl ⟨e, heC⟩, h₀]
  refine ⟨hrE, fun x y => ?_⟩
  set C := par r E e
  set U := E \ C
  have hd : Disjoint C U := Finset.disjoint_sdiff
  have hinner : ∀ D ∈ C.powerset, ∑ A ∈ U.powerset,
      (x - 1) ^ (r E - r (D ∪ A)) * (y - 1) ^ ((D ∪ A).card - r (D ∪ A)) =
      (if D = ∅ then (x - 1) ^ (r E - r U) * tutteSum r U x y else 0) +
        (if D = ∅ then 0 else (y - 1) ^ (D.card - 1)) * tutteSum (con r e) U x y := by
    intro D hD
    have hD := Finset.mem_powerset.1 hD
    by_cases h0 : D = ∅
    · subst h0
      rw [ite_eq_left rfl, ite_eq_left rfl, zero_mul, add_zero, tutteSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have h₁ := h.mono A U (Finset.mem_powerset.1 hA)
      have h₂ := h.mono U E Finset.sdiff_subset
      rw [Finset.empty_union, ← mul_assoc, ← pow_add]
      congr 2
      omega
    · rw [ite_eq_right h0, ite_eq_right h0, zero_add, tutteSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have h₁ := (h.isRk_con he1).le_card A
      have h₂ := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h0)
      rw [h.par_union he1 hE hD (Finset.nonempty_iff_ne_empty.2 h0), h₀, hrE,
        Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_left hD (Finset.disjoint_of_subset_right
            (Finset.mem_powerset.1 hA) hd)), Nat.add_sub_add_right, mul_left_comm, ← pow_add]
      congr 2
      omega
  rw [tutteSum, ← hU, sum_powerset_parts hd fun B => (x - 1) ^ (r (C ∪ U) - r B) *
    (y - 1) ^ (B.card - r B), hU, Finset.sum_congr rfl hinner, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_powerset_geo, Finset.sum_ite_eq' C.powerset ∅,
    ite_eq_left (Finset.empty_mem_powerset C)]

end IsRk

/-- The functions generated by the recursion, with the number of elements and the rank. -/
inductive TP : ℕ → ℕ → (ℝ → ℝ → ℝ) → Prop
  | one : TP 0 0 fun _ _ => 1
  | add {m n p : ℕ} {f g : ℝ → ℝ → ℝ} : 1 ≤ p → TP m (n + 1) f → TP m n g →
      TP (m + p) (n + 1) fun x y => f x y + geo p y * g x y
  | mul {m n p : ℕ} {g : ℝ → ℝ → ℝ} : 1 ≤ p → TP m n g →
      TP (m + p) (n + 1) fun x y => (x - 1 + geo p y) * g x y

theorem IsRk.tp (h : IsRk r) (hE : ∀ f ∈ E, r {f} = 1) : TP E.card (r E) (tutteSum r E) := by
  induction hm : E.card using Nat.strong_induction_on generalizing r E with
  | _ m ih =>
    subst hm
    rcases E.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · have : tutteSum r ∅ = fun _ _ => 1 := by funext x y; simp [tutteSum, h.empty]
      rw [this, h.empty, Finset.card_empty]
      exact .one
    have he1 := hE e he
    obtain ⟨hrE, hrec⟩ := h.recursion hE he
    have heC : e ∈ par r E e := Finset.mem_filter.2 ⟨he, by rw [Finset.pair_eq_singleton, he1]⟩
    have hp : 1 ≤ (par r E e).card := Finset.card_pos.2 ⟨e, heC⟩
    have hcard : (E \ par r E e).card + (par r E e).card = E.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hsub : E \ par r E e ⊆ E := Finset.sdiff_subset
    set C := par r E e with hCdef
    set U := E \ C with hUdef
    have t₁ := ih U.card (by omega) h (fun f hf => hE f (hsub hf)) rfl
    have t₂ := ih U.card (by omega) (h.isRk_con he1) (fun f hf => by
      have hfE := hsub hf
      have hfC : f ∉ C := (Finset.mem_sdiff.1 hf).2
      have h₁ : r {f, e} ≠ 1 := fun h1 => hfC (Finset.mem_filter.2 ⟨hfE, h1⟩)
      have h₂ := h.le_succ f {e}
      have h₃ := h.one_le (hE f hfE) {e}
      have h₄ : con r e {f} = r {f, e} - 1 := by rw [con, Finset.pair_comm]
      have h₅ : r (insert f {e}) = r {f, e} := rfl
      omega) rfl
    have h₁ := h.mono U E hsub
    have h₂ : r E ≤ r U + 1 := by
      have := h.le_succ e U
      rw [con] at hrE
      have := h.one_le he1 U
      omega
    rcases Nat.eq_or_lt_of_le h₁ with h₃ | h₃
    · have : tutteSum r E = fun x y => tutteSum r U x y + geo C.card y * tutteSum (con r e) U x y := by
        funext x y
        rw [hrec x y, h₃, Nat.sub_self, pow_zero, one_mul]
      rw [this, ← hcard, hrE]
      exact .add hp (by rwa [h₃, hrE] at t₁) t₂
    · have h₄ : ∀ A ⊆ U, con r e A = r A := fun A hA => by
        have h₅ := h.submod e A U hA
        have h₆ := h.le_succ e A
        have h₇ := h.one_le he1 U
        simp only [con] at hrE ⊢
        omega
      have h₅ : ∀ x y, tutteSum r U x y = tutteSum (con r e) U x y := fun x y =>
        Finset.sum_congr rfl fun A hA => by rw [h₄ A (Finset.mem_powerset.1 hA), h₄ U subset_rfl]
      have : tutteSum r E = fun x y => (x - 1 + geo C.card y) * tutteSum (con r e) U x y := by
        funext x y
        rw [hrec x y, show r E - r U = 1 by omega, pow_one, h₅]
        ring
      rw [this, ← hcard, hrE]
      exact .mul hp t₂

end TutteGrowth
