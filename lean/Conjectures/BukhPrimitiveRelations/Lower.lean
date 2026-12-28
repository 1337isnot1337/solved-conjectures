import Conjectures.BukhPrimitiveRelations.Tables
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The quadratic lower bound

Definitions of `L`-matrices, primitive linear relations and `N(r, L)`, and the construction of
symmetric `L`-matrices of every order `n` and rank `O(√n)` from a primitive linear relation.
-/

namespace BukhPrimitiveRelations

open Finset Matrix

variable {F : Type*} [Field F]

/-- Square matrices with zero diagonal and all off-diagonal entries in `L`. -/
def IsLMatrix (L : Finset F) {n : ℕ} (M : Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ i, M i i = 0) ∧ ∀ i j, i ≠ j → M i j ∈ L

/-- There are integers `A x`, for `x ∈ L`, whose sum is one in `ℤ` and with `∑ A x • x = 0`
in the field. -/
def HasPrimitiveRelation (L : Finset F) : Prop :=
  ∃ A : F → ℤ, ∑ x ∈ L, A x = 1 ∧ ∑ x ∈ L, (A x : F) * x = 0

/-- The supremum of the orders of `L`-matrices of rank at most `r`, as an extended natural
number. -/
noncomputable def N (r : ℕ) (L : Finset F) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ M : Matrix (Fin n) (Fin n) F, IsLMatrix L M ∧ M.rank ≤ r), (n : ℕ∞)

theorem le_N {r n : ℕ} {L : Finset F} {M : Matrix (Fin n) (Fin n) F} (hM : IsLMatrix L M)
    (hr : M.rank ≤ r) : (n : ℕ∞) ≤ N r L :=
  le_iSup₂_of_le n ⟨M, hM, hr⟩ le_rfl

theorem N_le {r b : ℕ} {L : Finset F}
    (h : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) F), IsLMatrix L M → M.rank ≤ r → n ≤ b) :
    N r L ≤ b :=
  iSup₂_le fun n ⟨M, hM, hr⟩ => by exact_mod_cast h n M hM hr

/-- Splitting the coefficients of a primitive relation into signed units. -/
theorem exists_labels [DecidableEq F] {L : Finset F} {A : F → ℤ} (hA : ∑ x ∈ L, A x = 1) :
    ∃ s, 3 ≤ s ∧ ∃ g : Fin (s + 1) ⊕ Fin s → F, (∀ l, g l ∈ L) ∧
      ∀ h : F → F, ∑ l, (units s l : F) * h (g l) = ∑ x ∈ L, (A x : F) * h x := by
  classical
  let p : L → ℕ := fun x => (A x).toNat + 3
  let q : L → ℕ := fun x => (-A x).toNat + 3
  have hpq : ∀ x : L, (p x : ℤ) - q x = A x := fun x => by simp only [p, q]; omega
  have hsum : (∑ x, (p x : ℤ)) = (∑ x, (q x : ℤ)) + 1 := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    simp_rw [hpq]
    rw [Finset.sum_coe_sort L A, hA]
  have hne : L.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hA
  obtain ⟨x₀, hx₀⟩ := hne
  have eP : Fintype.card (Σ x : L, Fin (p x)) = Fintype.card (Fin ((∑ x, q x) + 1)) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact_mod_cast hsum
  have eQ : Fintype.card (Σ x : L, Fin (q x)) = Fintype.card (Fin (∑ x, q x)) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
  let e₁ := Fintype.equivOfCardEq eP
  let e₂ := Fintype.equivOfCardEq eQ
  refine ⟨∑ x, q x, ?_, Sum.elim (fun i => ((e₁.symm i).1 : F)) (fun i => ((e₂.symm i).1 : F)),
    ?_, fun h => ?_⟩
  · exact (show 3 ≤ q ⟨x₀, hx₀⟩ by simp [q]).trans
      (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  · rintro (i | i)
    · exact (e₁.symm i).1.2
    · exact (e₂.symm i).1.2
  · rw [Fintype.sum_sum_type]
    simp only [units, Sum.elim_inl, Sum.elim_inr, Int.cast_one, one_mul, Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
    rw [Equiv.sum_comp e₁.symm (fun y : Σ x : L, Fin (p x) => h (y.1 : F)),
      Equiv.sum_comp e₂.symm (fun y : Σ x : L, Fin (q x) => h (y.1 : F)),
      Fintype.sum_sigma, Fintype.sum_sigma, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      ← Finset.sum_coe_sort L]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hpq x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **The construction.** Over any field, if `L` has a primitive linear relation, there are
symmetric `L`-matrices of every order `n` with rank at most `C √n`, where `C` depends only
on `L`. -/
theorem exists_symmetric_matrix {L : Finset F} (hL : HasPrimitiveRelation L) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∃ M : Matrix (Fin n) (Fin n) F,
      M.IsSymm ∧ IsLMatrix L M ∧ (M.rank : ℝ) ≤ C * √n := by
  classical
  obtain ⟨A, hA1, hA0⟩ := hL
  obtain ⟨s, hs, g, hg, hsum⟩ := exists_labels hA1
  obtain ⟨C, hC⟩ := attainable_units hs
  set k := Fintype.card (Fin (s + 1) ⊕ Fin s)
  refine ⟨2 * (k * C) + 1, by positivity, fun n => ?_⟩
  obtain ⟨c, hcs, hcr⟩ := hC n
  let M : Matrix (Fin n) (Fin n) F :=
    ∑ l, g l • (coord (units s) c l).map (Int.castRingHom F)
  have hdiag : ∀ i, M i i = 0 := by
    intro i
    have := hsum id
    simp only [id, hA0] at this
    simp only [M, coord, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      ite_true, smul_eq_mul, Int.coe_castRingHom]
    rw [← this]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hoff : ∀ i j, i ≠ j → M i j = g (c i j) := by
    intro i j hij
    simp [M, coord, Matrix.sum_apply, hij, -Fintype.sum_sum_type]
  refine ⟨M, ?_, ⟨hdiag, fun i j hij => by rw [hoff i j hij]; exact hg _⟩, ?_⟩
  · ext i j
    rw [Matrix.transpose_apply]
    by_cases hij : i = j
    · rw [hij]
    · rw [hoff i j hij, hoff j i (Ne.symm hij), hcs]
  · have hr : M.rank ≤ k * (C * (Nat.sqrt n + 1)) :=
      (FacRank.sum univ fun l _ => ((hcr l).map (Int.castRingHom F)).smul (g l)).rank_le
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : M.rank = 0 := Nat.le_zero.1 (by simpa using M.rank_le_card_width)
      simp [this]
    · have h1 : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
      have h2 : (Nat.sqrt n : ℝ) ≤ √n := Real.nat_sqrt_le_real_sqrt
      have hr' : (M.rank : ℝ) ≤ (k * C) * (Nat.sqrt n + 1) := by
        rw [mul_assoc]; exact_mod_cast hr
      have hkC : (0 : ℝ) ≤ k * C := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h1) hkC]

/-- **Bukh's question.** A primitive linear relation forces `N(r, L) ≥ c r²` for all `r`, with
`c > 0` depending only on `L`. -/
theorem quadratic_growth {L : Finset F} (hL : HasPrimitiveRelation L) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, ∃ n : ℕ, c * (r : ℝ) ^ 2 ≤ n ∧ (n : ℕ∞) ≤ N r L := by
  obtain ⟨C, hC, h⟩ := exists_symmetric_matrix hL
  refine ⟨1 / (2 * C ^ 2), by positivity, fun r => ?_⟩
  set x : ℝ := (r : ℝ) ^ 2 / C ^ 2 with hx
  have hcx : 1 / (2 * C ^ 2) * (r : ℝ) ^ 2 = x / 2 := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by positivity
  rw [hcx]
  by_cases h1 : x < 1
  · refine ⟨1, by push_cast; linarith, le_N (M := 0) ⟨fun _ => rfl, fun i j hij => ?_⟩ (by simp)⟩
    exact absurd (Subsingleton.elim i j) hij
  · push Not at h1
    obtain ⟨M, -, hM, hr⟩ := h ⌊x⌋₊
    refine ⟨⌊x⌋₊, ?_, le_N hM ?_⟩
    · have h2 := Nat.lt_floor_add_one x
      have h3 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).2 h1
      linarith
    · have h2 : √(⌊x⌋₊ : ℝ) ≤ r / C := by
        rw [show (r : ℝ) / C = √x by
          rw [hx, ← div_pow, Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (Nat.floor_le hx0)
      have h3 : (M.rank : ℝ) ≤ r := by
        calc _ ≤ C * √(⌊x⌋₊ : ℝ) := hr
          _ ≤ C * (r / C) := by gcongr
          _ = r := by field_simp
      exact_mod_cast h3

end BukhPrimitiveRelations
