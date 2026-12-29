import Conjectures.EssentialCrMatrixPreimages
import Conjectures.HindmanStraussDensityJ.Residues
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The two sign conventions for translates

The positive convention for translates of idempotents passes to preimages exactly under condition
(h), both for J-sets and for positive upper Banach density. The negative convention does not: the
matrix of the forms `x`, `2 x + y` is a counterexample. For matrices with nonnegative entries the
negative convention passes to preimages exactly if the matrix is image partition regular and
`A t = 1` for some vector `t` of positive integers.
-/

open Finset Filter Matrix
open scoped Classical

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (im im_apply ImagePartitionRegular solPNat Essential IsJSet
  exists_clear)
open EssentialCrMatrixPreimages.Scalar (toInt)

attribute [local instance] Ultrafilter.add

variable {ι κ : Type} [Fintype κ]

theorem exists_idempotent_density : ∃ p : Ultrafilter ℕ+, p + p = p ∧ ∀ D ∈ p, 0 < upperDensity D :=
  let ⟨p, hp, h, _⟩ := exists_idempotent_U
  ⟨p, hp, h⟩

section Positive

variable {L₁ : Set ℕ+ → Prop} {L : Set (κ → ℕ+) → Prop}

/-- The comparison of the positive convention with condition (h) for a property that holds for all
sets of positive density and whose idempotents pass to preimages. -/
theorem posShift_tfae_of [Finite ι] (A : Matrix ι κ ℚ) (hL : ∀ D, 0 < upperDensity D → L₁ D)
    (hpre : ImagePartitionRegular A → ∀ C, Essential L₁ C → Essential L (solPNat A C)) : List.TFAE
    [∀ C, PosShift L₁ C → PosShift L (solPNat A C),
     ∀ C, PosShift L₁ C → (solPNat A C).Nonempty,
     ∀ C, NegShift L₁ C → (solPNat A C).Nonempty,
     Unital A] := by
  obtain ⟨p, hp, hd⟩ := exists_idempotent_density
  tfae_have 1 → 2 := fun h C hC => nonempty_of_posShift (h C hC)
  tfae_have 2 → 4 := fun h => unital_of_exists hp (fun D hD => hL D (hd D hD)) (Or.inl h)
  tfae_have 3 → 4 := fun h => unital_of_exists hp (fun D hD => hL D (hd D hD)) (Or.inr h)
  tfae_have 4 → 1 := fun ⟨hA, z, hz⟩ C hC => posShift_solPNat (hpre hA) hz hC
  tfae_have 4 → 3 := fun ⟨hA, z, hz⟩ C hC => nonempty_of_neg (hpre hA) hz hC
  tfae_finish

end Positive

/-- **The positive convention for J-sets**, with existence under either convention. -/
theorem posShift_isJSet_tfae [Fintype ι] (A : Matrix ι κ ℚ) : List.TFAE
    [∀ C : Set ℕ+, PosShift IsJSet C → PosShift IsJSet (solPNat A C),
     ∀ C : Set ℕ+, PosShift IsJSet C → (solPNat A C).Nonempty,
     ∀ C : Set ℕ+, NegShift IsJSet C → (solPNat A C).Nonempty,
     Unital A] :=
  posShift_tfae_of A (fun _ => isJSet_of_upperDensity) fun hA _ hC =>
    EssentialCrMatrixPreimages.isCSet_solPNat hA hC

/-- **The positive convention for positive upper Banach density**, with existence under either
convention. -/
theorem posShift_density_tfae [Finite ι] (A : Matrix ι κ ℚ) : List.TFAE
    [∀ C, PosShift (fun D => 0 < upperDensity D) C →
       PosShift (fun D => 0 < upperBanachDensity D) (solPNat A C),
     ∀ C, PosShift (fun D => 0 < upperDensity D) C → (solPNat A C).Nonempty,
     ∀ C, NegShift (fun D => 0 < upperDensity D) C → (solPNat A C).Nonempty,
     Unital A] :=
  posShift_tfae_of A (fun _ => id) fun hA _ hC => isDSet_solPNat hA hC

/-! ### The negative convention -/

/-- If the preimage of `U 16 - 1` belongs to `-a + q` for an idempotent `q`, then the entries of
`A a` are integers less than two. -/
theorem entry_of_negShift [Finite ι] {A : Matrix ι κ ℚ} {a : κ → ℕ+} {q : Ultrafilter (κ → ℕ+)}
    (hq : q + q = q) (h : {y | ∃ b ∈ solPNat A signSet, a + b = y} ∈ q) (i : ι) :
    ∃ n : ℤ, im A (toZ a) i = n ∧ n < 2 := by
  obtain ⟨d, hd, hA⟩ := exists_clear A
  have key : ∀ k : ℕ, ∃ (m : ℤ) (c : ℕ+), c ∈ signSet ∧ (2 ^ k : ℤ) ∣ m ∧
      im A (toZ a) i = m - ((c : ℕ) : ℚ) := by
    intro k
    obtain ⟨_, ⟨b, hb, rfl⟩, hy⟩ := q.nonempty_of_mem
      (inter_mem h (multiples_mem_pi hq (N := d * 2 ^ k) (Nat.mul_pos hd (by positivity))))
    obtain ⟨m, hm, hm'⟩ := hA (2 ^ k) (toZ (a + b))
      (fun j => Int.natCast_dvd_natCast.2 (hy j)) i
    obtain ⟨c, hc, h1⟩ := mem_solPNat_iff.1 hb i
    refine ⟨m, c, hc, by exact_mod_cast hm', ?_⟩
    rw [show toZ (a + b) = toZ a + toZ b from funext fun j => by simp [toZ], map_add, Pi.add_apply,
      h1] at hm
    linarith
  obtain ⟨m, c, -, -, h1⟩ := key 0
  refine ⟨m - (c : ℕ), by rw [h1]; push_cast; rfl, ?_⟩
  by_contra! hcon
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m - (c : ℕ) by omega)
  obtain ⟨k, hk⟩ := signSet_avoids (m := n) (by omega)
  obtain ⟨m', c', hc', h2, h3⟩ := key k
  refine hk c' hc' ?_
  have h4 : ((m : ℚ) - ((c : ℕ) : ℚ)) = m' - ((c' : ℕ) : ℚ) := h1.symm.trans h3
  have h5 : m - (c : ℕ) = m' - (c' : ℕ) := by exact_mod_cast h4
  have h6 : (((c' : ℕ) + n : ℕ) : ℤ) = m' := by push_cast; omega
  have h7 : ((2 ^ k : ℕ) : ℤ) ∣ (((c' : ℕ) + n : ℕ) : ℤ) := by rw [h6]; exact_mod_cast h2
  exact Int.natCast_dvd_natCast.1 h7

/-- The matrix of the forms `x`, `2 x + y`. -/
def signMatrix : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 2, 1]

theorem im_signMatrix (z : Fin 2 → ℤ) :
    im signMatrix z 0 = z 0 ∧ im signMatrix z 1 = 2 * z 0 + z 1 := by
  simp [im_apply, signMatrix, mulVec, dotProduct, Fin.sum_univ_two]

theorem unital_signMatrix : Unital signMatrix := by
  refine ⟨fun r χ => ?_, ![1, -1], ?_⟩
  · obtain ⟨a, ha⟩ := exists_dense_class χ
    obtain ⟨M, -, h1, h2⟩ := upperDensity_pos_iff.1 ha
    have h3 : ∀ K : ℤ, ∃ x ∈ χ ⁻¹' {a}, K < toInt x := fun K => by
      obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := M.nonempty_of_mass_pos (h2.trans_eq
        (M.mass_inter_of_one (h1 K)).symm)
      exact ⟨x, hx, h⟩
    obtain ⟨x, hx, -⟩ := h3 0
    obtain ⟨z, hz, h4⟩ := h3 (2 * toInt x)
    have h5 : 2 * (x : ℕ) < z := by simp only [toInt] at h4; omega
    obtain ⟨y, hy⟩ : ∃ y : ℕ+, (y : ℕ) = z - 2 * x := ⟨⟨z - 2 * x, by omega⟩, rfl⟩
    refine ⟨a, ![x, y], mem_solPNat_iff.2 fun i => ?_⟩
    fin_cases i
    · refine ⟨x, hx, (im_signMatrix _).1.trans ?_⟩
      simp [toZ]
    · refine ⟨z, hz, (im_signMatrix _).2.trans ?_⟩
      have h6 : 2 * (x : ℕ) + y = z := by omega
      simp only [toZ, cons_val_zero, cons_val_one]
      exact_mod_cast h6
  · funext i
    have h := im_signMatrix ![1, -1]
    fin_cases i
    · exact h.1.trans (by simp)
    · exact h.2.trans (by norm_num)

theorem rank_signMatrix : signMatrix.rank = 2 := by
  have h : IsUnit signMatrix := by
    rw [isUnit_iff_isUnit_det]
    simp [signMatrix, det_fin_two]
  simpa using rank_of_isUnit _ h

/-- **The negative convention fails.** The matrix of the forms `x`, `2 x + y` has full rank and
satisfies condition (h). One set `C` of positive integers satisfies the negative convention both for
J-sets and for positive upper Banach density, but no translate `-a + q` of an idempotent `q`
contains the preimage of `C`. -/
theorem negShift_counterexample : signMatrix.rank = 2 ∧ Unital signMatrix ∧ ∃ C : Set ℕ+,
    NegShift IsJSet C ∧ NegShift (fun D => 0 < upperDensity D) C ∧
      ∀ L, ¬ NegShift L (solPNat signMatrix C) := by
  refine ⟨rank_signMatrix, unital_signMatrix, signSet,
    negShift_signSet fun _ => isJSet_of_upperDensity, negShift_signSet fun _ => id, ?_⟩
  rintro L ⟨a, q, hq, -, h⟩
  obtain ⟨n, h1, h2⟩ := entry_of_negShift hq h 1
  rw [(im_signMatrix _).2] at h1
  have h3 : 2 * toZ a 0 + toZ a 1 = n := by exact_mod_cast h1
  have := (a 0).pos
  have := (a 1).pos
  simp only [toZ] at h3
  omega

section Nonnegative

variable {L₁ : Set ℕ+ → Prop} {L : Set (κ → ℕ+) → Prop}

/-- The criterion for the negative convention for a property that holds for all sets of positive
density and whose idempotents pass to preimages. -/
theorem negShift_iff_of [Finite ι] {A : Matrix ι κ ℚ} (h0 : ∀ i j, 0 ≤ A i j)
    (hL : ∀ D, 0 < upperDensity D → L₁ D)
    (hpre : ImagePartitionRegular A → ∀ C, Essential L₁ C → Essential L (solPNat A C)) :
    (∀ C, NegShift L₁ C → NegShift L (solPNat A C)) ↔
      ImagePartitionRegular A ∧ ∃ t : κ → ℕ+, (A *ᵥ fun j => ((t j : ℕ) : ℚ)) = 1 := by
  constructor
  · intro h
    obtain ⟨p, hp, hd⟩ := exists_idempotent_density
    have hA : ImagePartitionRegular A := (unital_of_exists hp (fun D hD => hL D (hd D hD))
      (Or.inr fun C hC => nonempty_of_negShift (h C hC))).1
    obtain ⟨a, q, hq, -, h1⟩ := h _ (negShift_signSet hL)
    refine ⟨hA, a, funext fun i => ?_⟩
    obtain ⟨n, h2, h3⟩ := entry_of_negShift hq h1 i
    have h4 : im A (toZ a) i = ∑ j, A i j * ((a j : ℕ) : ℚ) := by
      simp only [im_apply, mulVec, dotProduct, toZ, Int.cast_natCast]
    -- the row is not zero
    have h5 : 0 < im A (toZ a) i := by
      obtain ⟨_, x, hx⟩ := hA 1 fun _ => 0
      obtain ⟨c, -, hc⟩ := hx i
      by_contra! hcon
      have h6 : ∀ j ∈ univ, A i j * ((a j : ℕ) : ℚ) = 0 :=
        (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (h0 i j) (Nat.cast_nonneg _)).1
          (le_antisymm (h4 ▸ hcon) (sum_nonneg fun j _ => mul_nonneg (h0 i j) (Nat.cast_nonneg _)))
      have h7 : (A *ᵥ fun j => ((x j : ℕ) : ℚ)) i = 0 := sum_eq_zero fun j hj => by
        have : ((a j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (a j).ne_zero
        exact mul_eq_zero_of_left ((mul_eq_zero.1 (h6 j hj)).resolve_right this) _
      rw [h7] at hc
      exact c.ne_zero (by exact_mod_cast hc.symm)
    have h6 : (0 : ℚ) < n := h2 ▸ h5
    have h7 : n = 1 := by
      have : 0 < n := by exact_mod_cast h6
      omega
    rw [h4, h7] at h2
    exact h2.trans (by simp)
  · rintro ⟨hA, t, ht⟩ C ⟨n, p, hp, hL', hC⟩
    obtain ⟨q, hq, h1, h2⟩ := hpre hA _ ⟨p, hp, hC, hL'⟩
    refine ⟨fun j => n * t j, q, hq, h2, ?_⟩
    filter_upwards [h1, tail_mem_pi hq fun j => ((n * t j : ℕ+) : ℕ)] with y hy hy'
    have h3 : ∀ j, n * t j < y j := fun j => by
      have h4 : (((n * t j : ℕ+) : ℕ) : ℤ) < ((y j : ℕ) : ℤ) := hy' j
      exact PNat.coe_lt_coe _ _ |>.1 (by exact_mod_cast h4)
    refine ⟨fun j => y j - n * t j, mem_solPNat_iff.2 fun i => ?_,
      funext fun j => PNat.add_sub_of_lt (h3 j)⟩
    obtain ⟨_, ⟨c, hc, rfl⟩, h4⟩ := mem_solPNat_iff.1 hy i
    refine ⟨c, hc, ?_⟩
    have h5 : toZ y = (n : ℤ) • toZ t + toZ fun j => y j - n * t j := funext fun j => by
      have h6 := congrArg (fun m : ℕ+ => ((m : ℕ) : ℤ)) (PNat.add_sub_of_lt (h3 j))
      simp only [PNat.add_coe, PNat.mul_coe, Nat.cast_add, Nat.cast_mul] at h6
      simp only [toZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact h6.symm
    have h6 : im A (toZ t) i = 1 := by
      have := congrFun ht i
      simpa only [im_apply, toZ, Int.cast_natCast, Pi.one_apply] using this
    rw [h5, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, h6, zsmul_eq_mul] at h4
    push_cast at h4
    linarith

end Nonnegative

/-- **The negative convention for J-sets and matrices with nonnegative entries.** -/
theorem negShift_isJSet_iff [Fintype ι] {A : Matrix ι κ ℚ} (h0 : ∀ i j, 0 ≤ A i j) :
    (∀ C : Set ℕ+, NegShift IsJSet C → NegShift IsJSet (solPNat A C)) ↔
      ImagePartitionRegular A ∧ ∃ t : κ → ℕ+, (A *ᵥ fun j => ((t j : ℕ) : ℚ)) = 1 :=
  negShift_iff_of h0 (fun _ => isJSet_of_upperDensity) fun hA _ hC =>
    EssentialCrMatrixPreimages.isCSet_solPNat hA hC

/-- **The negative convention for positive upper Banach density and matrices with nonnegative
entries.** -/
theorem negShift_density_iff [Finite ι] {A : Matrix ι κ ℚ} (h0 : ∀ i j, 0 ≤ A i j) :
    (∀ C, NegShift (fun D => 0 < upperDensity D) C →
        NegShift (fun D => 0 < upperBanachDensity D) (solPNat A C)) ↔
      ImagePartitionRegular A ∧ ∃ t : κ → ℕ+, (A *ᵥ fun j => ((t j : ℕ) : ℚ)) = 1 :=
  negShift_iff_of h0 (fun _ => id) fun hA _ hC => isDSet_solPNat hA hC

end HindmanStraussDensityJ
