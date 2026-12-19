module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraDigits.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraMidpoint
public import Mathlib.Algebra.BigOperators.Fin

/-!
Section 2. Integer base expansions and the strict signed-digit uniqueness
needed to transfer a relation from a whole lift to each digit.
-/

@[expose] public section

namespace Erdos66.Radicals

open Finset

def assemble {R : Type*} [CommRing R] {d : ℕ} (l : ℕ) (v : Fin d → R) : R :=
  ∑ i, ((l ^ i.val : ℕ) : R) * v i

variable {d l : ℕ}

theorem assemble_add {R : Type*} [CommRing R] (l : ℕ) (x y : Fin d → R) :
    assemble l (x + y) = assemble l x + assemble l y := by
  simp only [assemble, Pi.add_apply, mul_add, sum_add_distrib]

theorem assemble_sub {R : Type*} [CommRing R] (l : ℕ) (x y : Fin d → R) :
    assemble l (x - y) = assemble l x - assemble l y := by
  simp only [assemble, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem assemble_mul {R : Type*} [CommRing R] (l : ℕ) (x : R) (v : Fin d → R) :
    assemble l (fun i ↦ x * v i) = x * assemble l v := by
  simp only [assemble, mul_sum]
  exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

theorem expand_int {x : ℤ} (h0 : 0 ≤ x) (hx : x < ((l ^ d : ℕ) : ℤ)) :
    ∃ v : Fin d → ℤ, assemble l v = x ∧ ∀ i, 0 ≤ v i ∧ v i < (l : ℤ) := by
  let t : Fin (l ^ d) := ⟨x.toNat, by omega⟩
  obtain ⟨v, hv⟩ := finFunctionFinEquiv.surjective t
  refine ⟨fun i ↦ (v i).val, ?_, fun i ↦ ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (v i).isLt⟩⟩
  have he : ∑ i, (v i).val * l ^ i.val = x.toNat := congrArg Fin.val hv
  have h := congrArg (Nat.cast : ℕ → ℤ) he
  rw [Nat.cast_sum, Int.toNat_of_nonneg h0] at h
  rw [← h]
  exact sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul, mul_comm]

theorem signed_zero_int (hl : 0 < l) {v : Fin d → ℤ}
    (hb : ∀ i, |v i| < (l : ℤ)) (he : assemble l v = 0) : ∀ i, v i = 0 := by
  induction d with
  | zero => exact fun i ↦ i.elim0
  | succ d ih =>
    let w := fun i : Fin d ↦ v i.succ
    have h : v 0 + (l : ℤ) * assemble l w = 0 := by
      simpa only [assemble, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero,
        Nat.cast_one, one_mul, pow_succ', Nat.cast_mul, mul_assoc, mul_sum, w] using he
    have hdiv : (l : ℤ) ∣ v 0 := ⟨-assemble l w, by rw [mul_neg]; omega⟩
    have hz : v 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      have hh := abs_lt.mp (hb 0)
      omega
    rw [hz, zero_add] at h
    have he' := (mul_eq_zero.mp h).resolve_left (Int.ofNat_ne_zero.mpr hl.ne')
    exact Fin.forall_fin_succ.mpr ⟨hz, ih (v := w) (fun i ↦ hb i.succ) he'⟩

namespace Model

def Digits (M : Model) (l : ℕ) (v : Fin d → M.R) : Prop :=
  ∀ i j, 0 ≤ M.e (v i) j ∧ M.e (v i) j < (l : ℤ)

variable {M : Model}

theorem assemble_coord (M : Model) (l : ℕ) (v : Fin d → M.R) (j : M.J) :
    M.e (assemble l v) j = assemble l (fun i ↦ M.e (v i) j) := by
  unfold assemble
  rw [map_sum, sum_apply]
  exact sum_congr rfl fun i _ ↦ by
    rw [← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul]

theorem expand {x : M.R} (hx : ∀ j, 0 ≤ M.e x j ∧ M.e x j < ((l ^ d : ℕ) : ℤ)) :
    ∃ v : Fin d → M.R, assemble l v = x ∧ M.Digits l v := by
  choose a ha hb using fun j ↦ expand_int (hx j).1 (hx j).2
  let v := fun i ↦ M.e.symm (fun j ↦ a j i)
  have hv (i : Fin d) (j : M.J) : M.e (v i) j = a j i := by simp [v]
  refine ⟨v, M.e.injective ?_, ?_⟩
  · funext j
    rw [assemble_coord]
    simpa only [hv] using ha j
  · intro i j
    rw [hv]
    exact hb j i

theorem signed_zero (hl : 0 < l) {v : Fin d → M.R}
    (hb : ∀ i j, |M.e (v i) j| < (l : ℤ)) (he : assemble l v = 0) : ∀ i, v i = 0 := by
  intro i
  apply M.e.injective
  funext j
  rw [map_zero, Pi.zero_apply]
  refine signed_zero_int hl (v := fun i ↦ M.e (v i) j) (fun i ↦ hb i j) ?_ i
  rw [← assemble_coord, he, map_zero, Pi.zero_apply]

theorem unique_digits (hl : 0 < l) {v w : Fin d → M.R}
    (hv : M.Digits l v) (hw : M.Digits l w) (he : assemble l v = assemble l w) : v = w := by
  have hb : ∀ i j, |M.e ((v - w) i) j| < (l : ℤ) := by
    intro i j
    rw [Pi.sub_apply, map_sub, Pi.sub_apply, abs_lt]
    have h := hv i j
    have h' := hw i j
    omega
  have hz := signed_zero hl hb (by rw [assemble_sub, he, sub_self])
  exact sub_eq_zero.mp (funext hz)

def shift (M : Model) (B : ℕ) := M.e.symm (fun _ ↦ (B : ℤ))

theorem shifted_expand {x : M.R} {B : ℕ} (hx : Box M.e x B) (hB : 2 * B < l ^ d) :
    ∃ v : Fin d → M.R, assemble l v = x + M.shift B ∧ M.Digits l v := by
  apply expand
  intro j
  simp only [shift, map_add, Pi.add_apply, AddEquiv.apply_symm_apply]
  have hj := abs_le.mp (hx j)
  omega

end Model

end Erdos66.Radicals
