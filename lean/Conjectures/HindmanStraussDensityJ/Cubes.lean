import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sums over cubes of words

Words are functions `ι → β`. This file has the bookkeeping for the proof of the density
Hales–Jewett theorem: products of cubes, the subspaces of a product and the passage from lines to
subspaces of higher dimension.
-/

open Finset Combinatorics
open scoped Classical

namespace HindmanStraussDensityJ

/-- The indicator function of a set with real values. -/
noncomputable def ind {X : Type*} (A : Set X) (x : X) : ℝ := if x ∈ A then 1 else 0

theorem ind_of_mem {X : Type*} {A : Set X} {x : X} (h : x ∈ A) : ind A x = 1 := ite_eq_left h

theorem ind_of_notMem {X : Type*} {A : Set X} {x : X} (h : x ∉ A) : ind A x = 0 := ite_eq_right h

theorem ind_nonneg {X : Type*} (A : Set X) (x : X) : 0 ≤ ind A x := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one {X : Type*} (A : Set X) (x : X) : ind A x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem ind_mono {X : Type*} {A B : Set X} {x : X} (h : x ∈ A → x ∈ B) : ind A x ≤ ind B x := by
  by_cases hx : x ∈ A
  · rw [ind_of_mem hx, ind_of_mem (h hx)]
  · rw [ind_of_notMem hx]; exact ind_nonneg B x

theorem ind_congr {X Y : Type*} {A : Set X} {B : Set Y} {x : X} {y : Y} (h : x ∈ A ↔ y ∈ B) :
    ind A x = ind B y := by
  by_cases hx : x ∈ A
  · rw [ind_of_mem hx, ind_of_mem (h.1 hx)]
  · rw [ind_of_notMem hx, ind_of_notMem (mt h.2 hx)]

/-- The density Hales–Jewett property of an alphabet: dense sets of long words contain lines. -/
def DHJ (α : Type) [Fintype α] : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (ι : Type) [Fintype ι], N ≤ Fintype.card ι → ∀ A : Set (ι → α),
    δ * Fintype.card (ι → α) ≤ ∑ x, ind A x → ∃ l : Line α ι, ∀ a, l a ∈ A

/-- A copy of `Fin n` for index sets of coordinates. -/
def Idx (n : ℕ) : Type := Fin n

instance (n : ℕ) : Fintype (Idx n) := inferInstanceAs (Fintype (Fin n))

@[simp] theorem card_idx (n : ℕ) : Fintype.card (Idx n) = n := Fintype.card_fin n

section Glue

variable {ι κ ζ β α η : Type} [Fintype ι] [Fintype κ] [Fintype ζ] [Fintype β] [Fintype α]

/-- The word with the parts `t` and `y`. -/
def glue (e : ι ⊕ κ ≃ ζ) (t : ι → β) (y : κ → β) : ζ → β := fun i => Sum.elim t y (e.symm i)

omit [Fintype ι] [Fintype κ] [Fintype ζ] [Fintype β] in
@[simp] theorem glue_inl (e : ι ⊕ κ ≃ ζ) (t : ι → β) (y : κ → β) (i : ι) :
    glue e t y (e (.inl i)) = t i := by simp [glue]

omit [Fintype ι] [Fintype κ] [Fintype ζ] [Fintype β] in
@[simp] theorem glue_inr (e : ι ⊕ κ ≃ ζ) (t : ι → β) (y : κ → β) (i : κ) :
    glue e t y (e (.inr i)) = y i := by simp [glue]

theorem exists_split {n : ℕ} (h : n ≤ Fintype.card ζ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : Idx n ⊕ κ ≃ ζ), Fintype.card κ = Fintype.card ζ - n := by
  refine ⟨Fin (Fintype.card ζ - n), inferInstance, ?_, by simp⟩
  exact Fintype.equivOfCardEq (by simp; omega)

theorem sum_glue (e : ι ⊕ κ ≃ ζ) (f : (ζ → β) → ℝ) :
    ∑ x, f x = ∑ t : ι → β, ∑ y : κ → β, f (glue e t y) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv ((Equiv.sumArrowEquivProdArrow ι κ β).symm.trans
    (Equiv.arrowCongr e (Equiv.refl β))) _ _ fun p => ?_).symm
  rfl

theorem card_glue (e : ι ⊕ κ ≃ ζ) : (Fintype.card (ζ → β) : ℝ) =
    Fintype.card (ι → β) * Fintype.card (κ → β) := by
  have := sum_glue (β := β) e fun _ => (1 : ℝ)
  simpa using this

omit [Fintype ι] [Fintype κ] [Fintype ζ] [Fintype β] in
/-- A subspace of the first factor at a fixed second part. -/
theorem exists_left (e : ι ⊕ κ ≃ ζ) (V : Subspace η β ι) (y : κ → β) :
    ∃ W : Subspace η β ζ, ∀ x, W x = glue e (V x) y := by
  refine ⟨⟨fun i => Sum.elim V.idxFun (fun j => .inl (y j)) (e.symm i), fun q => ?_⟩, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := V.proper q
    exact ⟨e (.inl i), by simpa using hi⟩
  · funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp [Subspace.apply_def, glue]

omit [Fintype ι] [Fintype κ] [Fintype ζ] [Fintype β] in
/-- A subspace of the second factor at a fixed first part. -/
theorem exists_right (e : ι ⊕ κ ≃ ζ) (t : ι → β) (V : Subspace η β κ) :
    ∃ W : Subspace η β ζ, ∀ x, W x = glue e t (V x) := by
  refine ⟨⟨fun i => Sum.elim (fun j => .inl (t j)) V.idxFun (e.symm i), fun q => ?_⟩, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := V.proper q
    exact ⟨e (.inr i), by simpa using hi⟩
  · funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp [Subspace.apply_def, glue]

omit [Fintype ι] [Fintype κ] [Fintype ζ] [Fintype β] in
/-- The product of a line and a subspace. -/
theorem exists_line_prod (e : ι ⊕ κ ≃ ζ) (l : Line β ι) {d : ℕ} (V : Subspace (Fin d) β κ) :
    ∃ W : Subspace (Fin (d + 1)) β ζ, ∀ x, W x = glue e (l (x 0)) (V fun j => x j.succ) := by
  refine ⟨⟨fun i => Sum.elim (fun j => (l.idxFun j).elim (.inr 0) .inl)
    (fun j => (V.idxFun j).map id Fin.succ) (e.symm i), fun q => ?_⟩, fun x => ?_⟩
  · refine Fin.cases ?_ (fun q => ?_) q
    · obtain ⟨i, hi⟩ := l.proper
      exact ⟨e (.inl i), by simp [hi]⟩
    · obtain ⟨i, hi⟩ := V.proper q
      exact ⟨e (.inr i), by simp [hi]⟩
  · funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    cases j with
    | inl j => cases h : l.idxFun j <;> simp [Subspace.apply_def, h]
    | inr j => cases h : V.idxFun j <;> simp [Subspace.apply_def, h]

omit [Fintype ι] [Fintype κ] [Fintype ζ] [Fintype β] in
/-- The composition of subspaces. -/
theorem exists_comp (V : Subspace ι β ζ) (W : Subspace η β ι) :
    ∃ U : Subspace η β ζ, ∀ x, U x = V (W x) := by
  refine ⟨⟨fun i => (V.idxFun i).elim .inl W.idxFun, fun q => ?_⟩, fun x => ?_⟩
  · obtain ⟨j, hj⟩ := W.proper q
    obtain ⟨i, hi⟩ := V.proper j
    exact ⟨i, by simpa [hi] using hj⟩
  · funext i
    cases h : V.idxFun i <;> simp [Subspace.apply_def, h]

omit [Fintype ι] [Fintype ζ] [Fintype β] in
/-- A line of a subspace is a line. -/
theorem exists_comp_line (V : Subspace ι β ζ) (l : Line β ι) :
    ∃ m : Line β ζ, ∀ a, m a = V (l a) := by
  refine ⟨⟨fun i => (V.idxFun i).elim some l.idxFun, ?_⟩, fun a => ?_⟩
  · obtain ⟨j, hj⟩ := l.proper
    obtain ⟨i, hi⟩ := V.proper j
    exact ⟨i, by simpa [hi] using hj⟩
  · funext i
    cases h : V.idxFun i <;> simp [Subspace.apply_def, h]

end Glue

/-- If the average of a function with values in `[0, 1]` is at least `δ`, it is at least `δ / 2` on a
proportion at least `δ / 2` of the points. -/
theorem half_le_sum {X : Type*} [Fintype X] {f : X → ℝ} (h1 : ∀ x, f x ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (h : δ * Fintype.card X ≤ ∑ x, f x) :
    δ / 2 * Fintype.card X ≤ ∑ x, ind {x | δ / 2 ≤ f x} x := by
  have h2 : ∑ x, f x ≤ ∑ x, (ind {x | δ / 2 ≤ f x} x + δ / 2) := by
    refine sum_le_sum fun x _ => ?_
    by_cases hx : δ / 2 ≤ f x
    · rw [ind_of_mem (A := {x | δ / 2 ≤ f x}) hx]; linarith [h1 x]
    · rw [ind_of_notMem (A := {x | δ / 2 ≤ f x}) hx]; linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at h2
  linarith

/-- Pigeonhole for a cover of the points of a set by finitely many sets. -/
theorem exists_dense_part {X L : Type*} [Fintype X] [Fintype L] {A : Set X} {B : L → Set X}
    (h : ∀ x ∈ A, ∃ l, x ∈ B l) {δ : ℝ} (hδ : 0 < δ) [Nonempty X]
    (hA : δ * Fintype.card X ≤ ∑ x, ind A x) :
    0 < (Fintype.card L : ℝ) ∧
      ∃ l, δ / Fintype.card L * Fintype.card X ≤ ∑ x, ind (B l) x := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∑ x, ind A x ≤ ∑ l, ∑ x, ind (B l) x := by
    rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ A
    · obtain ⟨l, hl⟩ := h x hx
      rw [ind_of_mem hx, ← ind_of_mem hl]
      exact single_le_sum (f := fun l => ind (B l) x) (fun l _ => ind_nonneg _ _) (mem_univ l)
    · rw [ind_of_notMem hx]
      exact sum_nonneg fun l _ => ind_nonneg _ _
  have hL : (0 : ℝ) < Fintype.card L := by
    rcases isEmpty_or_nonempty L with hL | hL
    · simp only [univ_eq_empty, sum_empty] at h1
      nlinarith
    · exact Nat.cast_pos.2 Fintype.card_pos
  refine ⟨hL, ?_⟩
  by_contra! hcon
  have h2 : ∑ l, ∑ x, ind (B l) x < ∑ _l : L, δ / Fintype.card L * Fintype.card X :=
    sum_lt_sum_of_nonempty (card_pos.1 (by exact_mod_cast hL)) fun l _ => hcon l
  rw [sum_const, nsmul_eq_mul, card_univ, ← mul_assoc, mul_div_cancel₀ _ hL.ne'] at h2
  linarith

noncomputable instance (α ι : Type) [Fintype α] [Fintype ι] : Fintype (Line α ι) :=
  Fintype.ofInjective Line.idxFun fun _ _ h => Line.ext h

noncomputable instance (η α ι : Type) [Fintype η] [Fintype α] [Fintype ι] :
    Fintype (Subspace η α ι) :=
  Fintype.ofInjective Subspace.idxFun fun _ _ h => Subspace.ext h

/-- The multidimensional density Hales–Jewett theorem follows from the version for lines. -/
theorem DHJ.subspace {α : Type} [Fintype α] [Nonempty α] (h : DHJ α) (d : ℕ) :
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ (ι : Type) [Fintype ι], N ≤ Fintype.card ι → ∀ A : Set (ι → α),
      δ * Fintype.card (ι → α) ≤ ∑ x, ind A x → ∃ V : Subspace (Fin d) α ι, ∀ x, V x ∈ A := by
  induction d with
  | zero =>
    refine fun δ hδ => ⟨0, fun ι _ _ A hA => ?_⟩
    have hX : (0 : ℝ) < Fintype.card (ι → α) := Nat.cast_pos.2 Fintype.card_pos
    obtain ⟨x, hx⟩ : ∃ x, x ∈ A := by
      by_contra! hcon
      rw [sum_eq_zero fun x _ => ind_of_notMem (hcon x)] at hA
      nlinarith
    refine ⟨⟨fun i => .inl (x i), fun q => q.elim0⟩, fun y => ?_⟩
    exact hx
  | succ d ih =>
    intro δ hδ
    obtain ⟨n, hn⟩ := h (δ / 2) (by positivity)
    obtain ⟨N, hN⟩ := ih (δ / 2 / (Fintype.card (Line α (Idx n)) + 1)) (by positivity)
    refine ⟨n + N, fun ι _ hι A hA => ?_⟩
    obtain ⟨κ, _, e, hκ⟩ := exists_split (n := n) (ζ := ι) (by omega)
    have hn0 : (0 : ℝ) < Fintype.card (Idx n → α) := Nat.cast_pos.2 Fintype.card_pos
    let f : (κ → α) → ℝ := fun y => (∑ t, ind A (glue e t y)) / Fintype.card (Idx n → α)
    have h1 : δ * Fintype.card (κ → α) ≤ ∑ y, f y := by
      rw [← sum_div, le_div_iff₀ hn0, sum_comm, ← sum_glue e (ind A)]
      rw [card_glue e] at hA
      linarith
    have h2 := half_le_sum (fun y => by
      rw [div_le_one hn0]
      refine (sum_le_sum fun t _ => ind_le_one _ _).trans (by simp)) hδ h1
    obtain ⟨hL, l, hl⟩ := exists_dense_part (B := fun l : Line α (Idx n) =>
        {y : κ → α | ∀ a, glue e (l a) y ∈ A}) (fun y (hy : δ / 2 ≤ f y) =>
        hn (Idx n) (by simp) {t | glue e t y ∈ A} (by
          rw [le_div_iff₀ hn0] at hy
          exact hy)) (by positivity) h2
    obtain ⟨V, hV⟩ := hN κ (by omega) _ (le_trans (by gcongr; linarith) hl)
    obtain ⟨W, hW⟩ := exists_line_prod e l V
    exact ⟨W, fun x => by rw [hW]; exact hV _ _⟩

end HindmanStraussDensityJ
