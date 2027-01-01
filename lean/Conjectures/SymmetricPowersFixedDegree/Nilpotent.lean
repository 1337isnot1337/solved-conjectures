import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The nilpotent approximation of the local transfer lemma (LOCAL.md, §1)

* `span_lattice`: for an operator `T` with `T ^ e M ⊆ M`, the lattice `M' = ∑_{j < e} T ^ j M`
  contains `M` and satisfies `T M' ⊆ M'`.  With `T = ϖ^{-w} N` this is the statement
  `M ⊆ M'` and `N M' ⊆ ϖ^w M'` of the written proof.
* `pow_eq_zero_of_levels`: a matrix whose nonzero entries all raise a level function `b` by at
  least `s`, with `e * s` larger than the spread of `b`, has zero `e`-th power.
* `nilpotent_approximation`: the entry-deletion step.  If in a basis `v_u` the entry of `N` in
  row `u`, column `v` is divisible by `ϖ ^ k` whenever `k ≤ w + b_v - b_u`, where
  `0 ≤ b_u ≤ (e - 1) w` and `w = e t`, then deleting the entries divisible by `ϖ ^ t` leaves a
  matrix `N'` with `N' ^ e = 0` and `N - N'` divisible by `ϖ ^ t` entrywise.
-/

namespace SymmetricPowersFixedDegree

open Matrix

section Lattice

variable {O V : Type*} [CommSemiring O] [AddCommMonoid V] [Module O V]

/-- The lattice `M' = ∑_{j < e} T ^ j M` of LOCAL.md §1 (with `T = ϖ^{-w} N`). -/
def levelLattice (T : V →ₗ[O] V) (M : Submodule O V) (e : ℕ) : Submodule O V :=
  ⨆ j : Fin e, M.map (T ^ (j : ℕ))

theorem le_levelLattice (T : V →ₗ[O] V) (M : Submodule O V) {e : ℕ} (he : 1 ≤ e) :
    M ≤ levelLattice T M e := by
  have h : M.map (T ^ ((⟨0, he⟩ : Fin e) : ℕ)) = M := by
    simp only [pow_zero, Module.End.one_eq_id, Submodule.map_id]
  calc M = M.map (T ^ ((⟨0, he⟩ : Fin e) : ℕ)) := h.symm
    _ ≤ _ := le_iSup (fun j : Fin e ↦ M.map (T ^ (j : ℕ))) ⟨0, he⟩

/-- `T` preserves `M' = ∑_{j < e} T ^ j M` when `T ^ e M ⊆ M`. -/
theorem span_lattice (T : V →ₗ[O] V) (M : Submodule O V) {e : ℕ} (he : 1 ≤ e)
    (hT : M.map (T ^ e) ≤ M) :
    (levelLattice T M e).map T ≤ levelLattice T M e := by
  rw [levelLattice, Submodule.map_iSup, iSup_le_iff]
  intro j
  rw [← Submodule.map_comp]
  have hpow : T ∘ₗ T ^ (j : ℕ) = T ^ ((j : ℕ) + 1) := by
    rw [pow_succ']; rfl
  rw [hpow]
  by_cases hj : (j : ℕ) + 1 < e
  · exact le_iSup (fun j : Fin e ↦ M.map (T ^ (j : ℕ))) ⟨(j : ℕ) + 1, hj⟩
  · have : (j : ℕ) + 1 = e := by omega
    rw [this]
    exact hT.trans (le_levelLattice T M he)

end Lattice

section Levels

variable {R : Type*} [Semiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonzero entries of `N ^ k` raise the level by at least `k * s`. -/
theorem levels_pow (N : Matrix ι ι R) (b : ι → ℤ) (s : ℤ)
    (hN : ∀ u v, N u v ≠ 0 → s ≤ b u - b v) (k : ℕ) :
    ∀ u v, (N ^ k) u v ≠ 0 → (k : ℤ) * s ≤ b u - b v := by
  induction k with
  | zero =>
    intro u v h
    rw [pow_zero, one_apply] at h
    split_ifs at h with huv
    · subst huv; simp
    · exact absurd rfl h
  | succ k ih =>
    intro u v h
    rw [pow_succ, mul_apply] at h
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := ih u w (left_ne_zero_of_mul hw)
    have h2 := hN w v (right_ne_zero_of_mul hw)
    push_cast; linarith

/-- If nonzero entries raise a level function by at least `s` and `e * s` exceeds every
difference of levels, then the `e`-th power vanishes. -/
theorem pow_eq_zero_of_levels (N : Matrix ι ι R) (b : ι → ℤ) (s : ℤ)
    (hN : ∀ u v, N u v ≠ 0 → s ≤ b u - b v) (e : ℕ) (he : ∀ u v, b u - b v < e * s) :
    N ^ e = 0 := by
  ext u v
  by_contra h
  have := levels_pow N b s hN e u v h
  have := he u v
  simp only [zero_apply] at *
  linarith

end Levels

section Deletion

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- Delete the entries divisible by `ϖ ^ t`. -/
noncomputable def truncate (ϖ : R) (t : ℕ) (N : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun u v ↦ if ϖ ^ t ∣ N u v then 0 else N u v

/-- **Nilpotent approximation (LOCAL.md §1).**  Let `w = e * t`, `e ≥ 1`, and let
`b : ι → ℕ` take values in `[0, (e - 1) w]`.  If the entry `N u v` is divisible by `ϖ ^ k`
whenever `k ≤ w + b v - b u`, then the truncation `N'` (entries divisible by `ϖ ^ t` deleted)
satisfies `N' ^ e = 0`, and `N - N'` is divisible by `ϖ ^ t` entrywise. -/
theorem nilpotent_approximation (ϖ : R) {e t w : ℕ} (he : 1 ≤ e) (hw : w = e * t)
    (b : ι → ℕ) (hb : ∀ u, b u ≤ (e - 1) * w) (N : Matrix ι ι R)
    (hN : ∀ u v (k : ℕ), (k : ℤ) ≤ w + b v - b u → ϖ ^ k ∣ N u v) :
    truncate ϖ t N ^ e = 0 ∧ ∀ u v, ϖ ^ t ∣ (N - truncate ϖ t N) u v := by
  classical
  constructor
  · refine pow_eq_zero_of_levels _ (fun u ↦ (b u : ℤ)) ((w : ℤ) - t + 1) ?_ e ?_
    · intro u v h
      simp only [truncate, of_apply] at h
      split_ifs at h with hd
      · exact absurd rfl h
      · by_contra hlt
        exact hd (hN u v t (by linarith))
    · intro u v
      have h1 := hb u
      have h2 : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by omega
      have h3 : ((b u : ℕ) : ℤ) ≤ ((e : ℤ) - 1) * w := by
        rw [← h2]; exact_mod_cast h1
      have h4 : (0 : ℤ) ≤ b v := by positivity
      have h5 : (w : ℤ) = e * t := by exact_mod_cast hw
      have h6 : (1 : ℤ) ≤ e := by exact_mod_cast he
      nlinarith
  · intro u v
    simp only [truncate, sub_apply, of_apply]
    split_ifs with hd
    · simpa using hd
    · simp

end Deletion

/-- The arithmetic check of REVIEW.md: with `w = e t`, `e (w - t + 1) - (e - 1) w = e`. -/
theorem review_arith (e t : ℤ) : e * (e * t - t + 1) - (e - 1) * (e * t) = e := by ring

end SymmetricPowersFixedDegree
