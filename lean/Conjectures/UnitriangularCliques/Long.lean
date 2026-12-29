import Conjectures.UnitriangularCliques.Chain
import Mathlib.Data.Matrix.Basis

/-!
# Matrices with a long row of nonzero superdiagonal entries

We work in dimension `n = m + 3`. If the superdiagonal entries of `X` do not vanish, except possibly
the last one, or except possibly the first one, then the strictly upper triangular matrices
commuting with `X` are the combinations of `X, …, X^(m+1)` and the corner matrix unit. In
particular they commute with one another.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F] {m : ℕ}

/-- The first standard basis vector. -/
def e₀ (F : Type*) [Field F] (m : ℕ) : Fin (m + 3) → F := Pi.single 0 1

/-- The last standard basis vector. -/
def eₗ (F : Type*) [Field F] (m : ℕ) : Fin (m + 3) → F := Pi.single (Fin.last _) 1

/-- The matrix unit in the upper right corner. -/
def corner (F : Type*) [Field F] (m : ℕ) : Matrix (Fin (m + 3)) (Fin (m + 3)) F :=
  vecMulVec (e₀ F m) (eₗ F m)

/-- The entry `(1, n-1)` of `X^(n-2)` is nonzero (in one-based notation). -/
def LeftLong (X : Matrix (Fin (m + 3)) (Fin (m + 3)) F) : Prop :=
  StrictUpper X ∧ ent (X ^ (m + 1)) 0 (m + 1) ≠ 0

/-- The entry `(2, n)` of `X^(n-2)` is nonzero (in one-based notation). -/
def RightLong (X : Matrix (Fin (m + 3)) (Fin (m + 3)) F) : Prop :=
  StrictUpper X ∧ ent (X ^ (m + 1)) 1 (m + 2) ≠ 0

theorem mulVec_single_apply (X : Matrix (Fin (m + 3)) (Fin (m + 3)) F) (i j : Fin (m + 3)) :
    (X *ᵥ Pi.single j 1) i = X i j := by
  rw [mulVec_single_one]; rfl

theorem strictUpper_mulVec_e₀ {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X) :
    X *ᵥ e₀ F m = 0 := by
  ext i
  rw [e₀, mulVec_single_apply, hX i 0 (Fin.zero_le _)]; rfl

theorem eₗ_vecMul_strictUpper {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X) :
    eₗ F m ᵥ* X = 0 := by
  ext j
  rw [eₗ, single_one_vecMul]
  exact hX _ j (Fin.le_last _)

theorem vecMulVec_strictUpper {v φ : Fin (m + 3) → F} (h : ∀ i j, j ≤ i → v i * φ j = 0) :
    StrictUpper (vecMulVec v φ) := h

theorem corner_strictUpper : StrictUpper (corner F m) := by
  intro i j h
  simp only [corner, vecMulVec_apply, e₀, eₗ, Pi.single_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · have : j ≠ Fin.last (m + 2) := by
      rintro rfl
      exact absurd h (by simp)
    simp [this]
  · simp [hi]

theorem ent_corner {i j : ℕ} (h : ¬ (i = 0 ∧ j = m + 2)) : ent (corner F m) i j = 0 := by
  unfold ent
  split_ifs with h'
  · simp only [corner, vecMulVec_apply, e₀, eₗ, Pi.single_apply, Fin.ext_iff]
    simp only [Fin.val_zero, Fin.val_last]
    by_cases hi : i = 0
    · simp [show j ≠ m + 2 from fun e => h ⟨hi, e⟩]
    · simp [hi]
  · rfl

theorem ent_corner_self : ent (corner F m) 0 (m + 2) = 1 := by
  rw [ent_of_lt _ (by omega) (by omega)]
  simp [corner, vecMulVec_apply, e₀, eₗ, Pi.single_apply, Fin.ext_iff]

theorem strictUpper_mul_corner {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X) :
    X * corner F m = 0 := by
  rw [corner, mul_vecMulVec, strictUpper_mulVec_e₀ hX, zero_vecMulVec]

theorem corner_mul_strictUpper {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X) :
    corner F m * X = 0 := by
  rw [corner, vecMulVec_mul, eₗ_vecMul_strictUpper hX, vecMulVec_zero]

theorem corner_commute {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X) :
    Commute (corner F m) X := by
  rw [Commute, SemiconjBy, strictUpper_mul_corner hX, corner_mul_strictUpper hX]

/-- Matrices which agree on all standard basis vectors are equal. -/
theorem matrix_ext_mulVec {X Y : Matrix (Fin (m + 3)) (Fin (m + 3)) F}
    (h : ∀ v, X *ᵥ v = Y *ᵥ v) : X = Y := by
  ext i j
  rw [← mulVec_single_apply X, h, mulVec_single_apply]

/-- A strictly upper triangular matrix commuting with a matrix whose superdiagonal is nonzero,
except possibly in the last place, is a combination of its powers and the corner unit. -/
theorem LeftLong.exists_coeff {X Y : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : LeftLong X)
    (hY : StrictUpper Y) (hc : Commute X Y) :
    ∃ (c : Fin (m + 1) → F) (u : F), Y = powSum X c + u • corner F m := by
  obtain ⟨hX, hX1⟩ := hX
  let e : Fin (m + 3) → F := Pi.single ⟨m + 1, by omega⟩ 1
  have he : ∀ (Z : Matrix (Fin (m + 3)) (Fin (m + 3)) F) (i : Fin (m + 3)),
      (Z *ᵥ e) i = ent Z i (m + 1) := by
    intro Z i; rw [mulVec_single_apply, ent_of_lt _ i.2 (by omega)]
  have hv : X ^ (m + 2 - 1) *ᵥ e ≠ 0 := by
    intro h
    have := congrFun h 0
    rw [he] at this
    exact hX1 this
  have hv0 : X ^ (m + 2) *ᵥ e = 0 := by
    ext i
    rw [he, ent_pow_eq_zero hX _ (by omega)]; rfl
  have hlast : ∀ c : ℕ → F, (∑ j ∈ range (m + 2), c j • (X ^ j *ᵥ e)) (Fin.last _) = 0 := by
    intro c
    rw [Finset.sum_apply]
    refine sum_eq_zero fun j _ => ?_
    rw [Pi.smul_apply, he, ent_pow_eq_zero hX _ (by simp; omega), smul_zero]
  have hcoord := mulVec_chain_exists_coeff X e (eₗ F m) (k := m + 2) rfl hv hv0 (by
    intro c h
    have := congrFun h (Fin.last _)
    rw [hlast c] at this
    simp [eₗ] at this)
  -- vectors with last coordinate zero are combinations of the chain
  have hcoord' : ∀ x : Fin (m + 3) → F, x (Fin.last _) = 0 →
      ∃ c : ℕ → F, x = ∑ j ∈ range (m + 2), c j • (X ^ j *ᵥ e) := by
    intro x hx
    obtain ⟨c, β, h⟩ := hcoord x
    have h1 := congrFun h (Fin.last _)
    rw [Pi.add_apply, hlast c, hx] at h1
    have : β = 0 := by simpa [eₗ] using h1.symm
    exact ⟨c, by rw [h, this, zero_smul, add_zero]⟩
  obtain ⟨c, hcY⟩ := hcoord' (Y *ᵥ e) (by rw [he, ent_strict hY (by simp)])
  have hc0 : c 0 = 0 := by
    have h1 := congrFun hcY ⟨m + 1, by omega⟩
    rw [he, ent_strict hY le_rfl, Finset.sum_apply,
      sum_eq_single_of_mem 0 (mem_range.2 (by omega))] at h1
    · simpa [e] using h1.symm
    · intro j _ hj
      rw [Pi.smul_apply, he, ent_pow_eq_zero hX _ (by simp; omega), smul_zero]
  let Y' := Y - powSum X (fun j : Fin (m + 1) => c (j + 1))
  have hY' : StrictUpper Y' := hY.sub (hX.powSum _)
  have hcY' : Commute X Y' := hc.sub_right (powSum_commute (Commute.refl X) _).symm
  have hY'e : Y' *ᵥ e = 0 := by
    rw [sub_mulVec, powSum_mulVec, hcY, sum_range_succ', hc0, zero_smul, add_zero,
      Fin.sum_univ_eq_sum_range (fun j => c (j + 1) • (X ^ (j + 1) *ᵥ e)) (m + 1), sub_self]
  have hY'0 : ∀ x : Fin (m + 3) → F, x (Fin.last _) = 0 → Y' *ᵥ x = 0 := by
    intro x hx
    obtain ⟨c, rfl⟩ := hcoord' x hx
    rw [mulVec_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [mulVec_smul, mulVec_mulVec, ← (hcY'.pow_left j).eq, ← mulVec_mulVec, hY'e, mulVec_zero,
      smul_zero]
  obtain ⟨c', hz⟩ := hcoord' (Y' *ᵥ eₗ F m) (by
    rw [eₗ, mulVec_single_apply]; exact hY' _ _ le_rfl)
  have hXz : X *ᵥ (Y' *ᵥ eₗ F m) = 0 := by
    rw [mulVec_mulVec, hcY'.eq, ← mulVec_mulVec]
    apply hY'0
    rw [eₗ, mulVec_single_apply]; exact hX _ _ le_rfl
  have hc' : ∀ j < m + 1, c' j = 0 := by
    have h0 := mulVec_chain_coeff_eq_zero X e hv hv0 (fun j => if j = 0 then 0 else c' (j - 1)) (by
      rw [sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, ite_true,
        zero_smul, add_zero]
      rw [hz, mulVec_sum, sum_range_succ] at hXz
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ', hv0, smul_zero, add_zero] at hXz
      rw [← hXz]
      refine sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ'])
    intro j hj
    simpa using h0 (j + 1) (by omega)
  rw [sum_range_succ, sum_eq_zero (fun j hj => by rw [hc' j (mem_range.1 hj), zero_smul]),
    zero_add] at hz
  refine ⟨fun j => c (j + 1), Y' 0 (Fin.last _), ?_⟩
  rw [← sub_eq_iff_eq_add']
  change Y' = _
  ext i j
  by_cases hj : j = Fin.last _
  · subst hj
    by_cases hi : i = 0
    · subst hi
      simp [corner, vecMulVec_apply, e₀, eₗ]
    · have h1 := congrFun hz i
      rw [eₗ, mulVec_single_apply, Pi.smul_apply, he, ent_pow_eq_zero hX, smul_zero] at h1
      · rw [h1]
        simp [corner, vecMulVec_apply, e₀, hi]
      · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        omega
  · have h1 := congrFun (hY'0 (Pi.single j 1) (by simp [Ne.symm hj])) i
    rw [mulVec_single_apply] at h1
    rw [h1]
    simp [corner, vecMulVec_apply, eₗ, hj]

/-! ### Reflection across the antidiagonal -/

/-- Reflection across the antidiagonal. -/
def antiT {n : ℕ} (X : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  (X.submatrix Fin.rev Fin.rev)ᵀ

section antiT

variable {n : ℕ}

omit [Field F] in
theorem antiT_apply (X : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    antiT X i j = X j.rev i.rev := rfl

omit [Field F] in
theorem antiT_antiT (X : Matrix (Fin n) (Fin n) F) : antiT (antiT X) = X := by
  ext i j; simp [antiT_apply]

theorem antiT_mul (X Y : Matrix (Fin n) (Fin n) F) : antiT (X * Y) = antiT Y * antiT X := by
  ext i j
  rw [antiT_apply, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp Fin.revPerm]
  exact sum_congr rfl fun k _ => by simp [antiT_apply, mul_comm]

theorem antiT_pow (X : Matrix (Fin n) (Fin n) F) (r : ℕ) : antiT (X ^ r) = antiT X ^ r := by
  induction r with
  | zero => ext i j; simp [antiT_apply, Matrix.one_apply, eq_comm]
  | succ r ih => rw [pow_succ, antiT_mul, ih, pow_succ']

theorem antiT_powSum {r : ℕ} (X : Matrix (Fin n) (Fin n) F) (c : Fin r → F) :
    antiT (powSum X c) = powSum (antiT X) c := by
  ext i j
  simp only [antiT_apply, powSum, Matrix.sum_apply, Matrix.smul_apply, ← antiT_pow]

theorem antiT_strictUpper {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X) :
    StrictUpper (antiT X) := by
  intro i j h
  exact hX _ _ (by simpa using h)

theorem antiT_commute {X Y : Matrix (Fin n) (Fin n) F} (h : Commute X Y) :
    Commute (antiT X) (antiT Y) := by
  rw [Commute, SemiconjBy, ← antiT_mul, ← antiT_mul, h.eq]

theorem ent_antiT (X : Matrix (Fin n) (Fin n) F) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ent (antiT X) i j = ent X (n - (j + 1)) (n - (i + 1)) := by
  rw [ent_of_lt _ hi hj, ent_of_lt _ (by omega) (by omega)]; rfl

end antiT

theorem antiT_corner : antiT (corner F m) = corner F m := by
  ext i j
  simp only [antiT_apply, corner, vecMulVec_apply, e₀, eₗ, Pi.single_apply]
  rw [mul_comm]
  congr 2 <;> simp [Fin.rev_eq_iff]

theorem RightLong.antiT {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : RightLong X) :
    LeftLong (antiT X) := by
  refine ⟨antiT_strictUpper hX.1, ?_⟩
  rw [← antiT_pow, ent_antiT _ (by omega) (by omega)]
  convert hX.2 using 2 <;> omega

/-- One of the two entries next to the corner in `X^(n-2)` is nonzero. -/
def Long (X : Matrix (Fin (m + 3)) (Fin (m + 3)) F) : Prop := LeftLong X ∨ RightLong X

theorem Long.strictUpper {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : Long X) :
    StrictUpper X := hX.elim (·.1) (·.1)

theorem Long.exists_coeff {X Y : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : Long X)
    (hY : StrictUpper Y) (hc : Commute X Y) :
    ∃ (c : Fin (m + 1) → F) (u : F), Y = powSum X c + u • corner F m := by
  rcases hX with hX | hX
  · exact hX.exists_coeff hY hc
  · obtain ⟨c, u, h⟩ := hX.antiT.exists_coeff (antiT_strictUpper hY) (antiT_commute hc)
    refine ⟨c, u, ?_⟩
    have := congrArg UnitriangularCliques.antiT h
    rw [antiT_antiT] at this
    rw [this]
    ext i j
    have h1 := congrFun (congrFun (antiT_powSum (antiT X) c) i) j
    have h2 := congrFun (congrFun (antiT_corner (F := F) (m := m)) i) j
    rw [antiT_antiT] at h1
    rw [Matrix.add_apply, ← h1, Matrix.smul_apply, ← h2]
    rfl

section ent

variable {n : ℕ}

theorem ent_add (X Y : Matrix (Fin n) (Fin n) F) (i j : ℕ) :
    ent (X + Y) i j = ent X i j + ent Y i j := by
  unfold ent; split_ifs <;> simp

theorem ent_smul (c : F) (X : Matrix (Fin n) (Fin n) F) (i j : ℕ) :
    ent (c • X) i j = c * ent X i j := by
  unfold ent; split_ifs <;> simp

theorem ent_powSum {r : ℕ} (X : Matrix (Fin n) (Fin n) F) (c : Fin r → F) (i j : ℕ) :
    ent (powSum X c) i j = ∑ t, c t * ent (X ^ (t.1 + 1)) i j := by
  unfold ent; split_ifs <;> simp [powSum, Matrix.sum_apply]

/-- The superdiagonal of a combination of powers. -/
theorem ent_powSum_superdiag {r : ℕ} {X : Matrix (Fin n) (Fin n) F} (hX : StrictUpper X)
    (c : Fin (r + 1) → F) (l : ℕ) :
    ent (powSum X c) l (l + 1) = c 0 * ent X l (l + 1) := by
  rw [ent_powSum, Fin.sum_univ_succ, sum_eq_zero, add_zero]
  · simp
  · intro t _
    rw [ent_pow_eq_zero hX _ (by simp), mul_zero]

end ent

theorem ent_coeff_pow {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X)
    (c : Fin (m + 1) → F) (u : F) (r : ℕ) {i : ℕ} (hi : i + r < m + 3) :
    ent ((powSum X c + u • corner F m) ^ r) i (i + r) = c 0 ^ r * ent (X ^ r) i (i + r) := by
  rw [ent_pow_diag ((hX.powSum c).add (corner_strictUpper.smul u)) r hi, ent_pow_diag hX r hi]
  have : ∀ l, ent (powSum X c + u • corner F m) l (l + 1) = c 0 * ent X l (l + 1) := by
    intro l
    rw [ent_add, ent_smul, ent_corner (by omega), ent_powSum_superdiag hX, mul_zero, add_zero]
  simp only [this, prod_mul_distrib, prod_const, card_range]

/-- Independence of the powers and the corner unit. -/
theorem Long.coeff_eq_zero {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : Long X)
    {c : Fin (m + 1) → F} {u : F} (h : powSum X c + u • corner F m = 0) : c = 0 ∧ u = 0 := by
  have hSU := hX.strictUpper
  obtain ⟨i, hi, hne⟩ : ∃ i ≤ 1, ent (X ^ (m + 1)) i (i + (m + 1)) ≠ 0 := by
    rcases hX with hX | hX
    · exact ⟨0, by omega, by simpa using hX.2⟩
    · exact ⟨1, le_rfl, by rw [show 1 + (m + 1) = m + 2 by omega]; exact hX.2⟩
  have hc : ∀ j : ℕ, ∀ hj : j < m + 1, c ⟨j, hj⟩ = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have h1 := congrArg (fun Y => ent Y i (i + (j + 1))) h
      have h0 : ent (0 : Matrix (Fin (m + 3)) (Fin (m + 3)) F) i (i + (j + 1)) = 0 := by
        unfold ent; split_ifs <;> rfl
      simp only [h0] at h1
      rw [ent_add, ent_smul, ent_corner (by omega), mul_zero, add_zero, ent_powSum,
        sum_eq_single_of_mem ⟨j, hj⟩ (mem_univ _)] at h1
      · refine (mul_eq_zero.1 h1).resolve_right ?_
        rw [ent_pow_diag hSU _ (by omega)] at hne ⊢
        rw [prod_ne_zero_iff] at hne
        refine prod_ne_zero_iff.2 ?_
        exact fun l hl => hne l (mem_range.2 (by have := mem_range.1 hl; simp at this; omega))
      · intro t _ ht
        have ht' : t.1 ≠ j := fun e => ht (Fin.ext e)
        rcases lt_or_gt_of_ne ht' with h2 | h2
        · rw [ih t.1 h2 t.2, zero_mul]
        · rw [ent_pow_eq_zero hSU _ (by omega), mul_zero]
  have hc' : c = 0 := funext fun j => hc j.1 j.2
  refine ⟨hc', ?_⟩
  have h1 := congrArg (fun Y => ent Y 0 (m + 2)) h
  have h0 : ent (0 : Matrix (Fin (m + 3)) (Fin (m + 3)) F) 0 (m + 2) = 0 := by
    unfold ent; split_ifs <;> rfl
  simp only [h0] at h1
  simpa [ent_add, ent_smul, ent_corner_self, hc', powSum, h0] using h1

/-- For `X` with a long row of nonzero superdiagonal entries, the strictly upper triangular
matrices which commute with `X` commute with each other. -/
theorem Long.commute_trans {X Y Z : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : Long X)
    (hY : StrictUpper Y) (hZ : StrictUpper Z) (hXY : Commute X Y) (hXZ : Commute X Z) :
    Commute Y Z := by
  obtain ⟨c, u, rfl⟩ := hX.exists_coeff hY hXY
  exact (powSum_commute hXZ c).add_left ((corner_commute hZ).smul_left u)

theorem Long.coeff_long {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : StrictUpper X)
    {c : Fin (m + 1) → F} {u : F} (h : Long (powSum X c + u • corner F m)) : c 0 ≠ 0 := by
  intro h0
  rcases h with h | h
  · apply h.2
    have := ent_coeff_pow hX c u (m + 1) (i := 0) (by omega)
    simpa [h0] using this
  · apply h.2
    have := ent_coeff_pow hX c u (m + 1) (i := 1) (by omega)
    rw [show 1 + (m + 1) = m + 2 by omega] at this
    simpa [h0] using this

theorem LeftLong.coeff {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : LeftLong X)
    {c : Fin (m + 1) → F} (hc : c 0 ≠ 0) (u : F) : LeftLong (powSum X c + u • corner F m) := by
  refine ⟨(hX.1.powSum c).add (corner_strictUpper.smul u), ?_⟩
  have := ent_coeff_pow hX.1 c u (m + 1) (i := 0) (by omega)
  rw [Nat.zero_add] at this
  rw [this]
  exact mul_ne_zero (pow_ne_zero _ hc) hX.2

theorem RightLong.coeff {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hX : RightLong X)
    {c : Fin (m + 1) → F} (hc : c 0 ≠ 0) (u : F) : RightLong (powSum X c + u • corner F m) := by
  refine ⟨(hX.1.powSum c).add (corner_strictUpper.smul u), ?_⟩
  have := ent_coeff_pow hX.1 c u (m + 1) (i := 1) (by omega)
  rw [show 1 + (m + 1) = m + 2 by omega] at this
  rw [this]
  exact mul_ne_zero (pow_ne_zero _ hc) hX.2

/-! ### Counting the blocks -/

section Finite

variable [Fintype F]

theorem ncard_coeff_ne_zero (F : Type*) [Field F] [Fintype F] (r : ℕ) :
    {c : Fin (r + 1) → F | c 0 ≠ 0}.ncard = (Fintype.card F - 1) * Fintype.card F ^ r := by
  classical
  have : {c : Fin (r + 1) → F | c 0 ≠ 0} =
      (Fintype.piFinset fun i : Fin (r + 1) => if i = 0 then univ.erase (0 : F) else univ) := by
    ext c
    simp only [Set.mem_ofPred_eq, mem_coe, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · subst hi; simpa using h
      · simp
    · intro h; simpa using h 0
  rw [this, Set.ncard_coe_finset, Fintype.card_piFinset, Fin.prod_univ_succ]
  simp [Fin.succ_ne_zero, card_erase_of_mem]

/-- A property of long matrices which passes to combinations with nonzero linear coefficient. -/
theorem ncMax_long_blocks (P : Matrix (Fin (m + 3)) (Fin (m + 3)) F → Prop)
    (hP : ∀ X, P X → Long X)
    (hP' : ∀ X, P X → ∀ (c : Fin (m + 1) → F) (u : F), c 0 ≠ 0 →
      P (powSum X c + u • corner F m)) :
    ncMax {X | P X} * ((Fintype.card F - 1) * Fintype.card F ^ (m + 1)) = {X | P X}.ncard := by
  classical
  have hfin : {X | P X}.Finite := Set.toFinite _
  have h := isNcMax_blocks hfin.toFinset (fun X Y => Commute X Y)
    ((Fintype.card F - 1) * Fintype.card F ^ (m + 1)) 1 (fun X _ => Commute.refl X)
    (fun X _ Y _ h => h.symm)
    (fun X hX Y hY Z hZ h h' => by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hX hY hZ
      exact (hP Y hY).commute_trans (hP X hX).strictUpper (hP Z hZ).strictUpper h.symm h')
    (fun X _ Y _ h => h) ?_ ?_
  · rw [Set.Finite.coe_toFinset, one_mul] at h
    rw [h, Set.ncard_eq_toFinset_card _ hfin]
  · intro X hX
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hX ⊢
    have hL := hP X hX
    have himg : {Y | P Y ∧ Commute X Y} =
        (fun p : (Fin (m + 1) → F) × F => powSum X p.1 + p.2 • corner F m) ''
          ({c | c 0 ≠ 0} ×ˢ Set.univ) := by
      ext Y
      constructor
      · rintro ⟨hY, hc⟩
        obtain ⟨c, u, rfl⟩ := hL.exists_coeff (hP Y hY).strictUpper hc
        exact ⟨(c, u), ⟨Long.coeff_long hL.strictUpper (hP _ hY), trivial⟩, rfl⟩
      · rintro ⟨⟨c, u⟩, ⟨hc, -⟩, rfl⟩
        exact ⟨hP' X hX c u hc, ((powSum_commute (Commute.refl X) c).symm).add_right
          ((corner_commute hL.strictUpper).symm.smul_right u)⟩
    rw [himg, Set.ncard_image_of_injective, Set.ncard_prod, ncard_coeff_ne_zero,
      Set.ncard_univ, Nat.card_eq_fintype_card, pow_succ, mul_assoc]
    rintro ⟨c, u⟩ ⟨c', u'⟩ h
    have h0 : powSum X (c - c') + (u - u') • corner F m = 0 := by
      have h' : powSum X c + u • corner F m = powSum X c' + u' • corner F m := h
      have : powSum X (c - c') = powSum X c - powSum X c' := by
        simp [powSum, sub_smul, sum_sub_distrib]
      rw [this, sub_smul, ← sub_eq_zero.2 h']
      abel
    obtain ⟨h1, h2⟩ := hL.coeff_eq_zero h0
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  · intro X hX
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hX ⊢
    have hL := hP X hX
    refine ⟨fun I hI hn => card_le_one.2 fun Y hY Z hZ => ?_, {X}, ?_, ?_, card_singleton X⟩
    · by_contra hne
      obtain ⟨hY1, hY2⟩ := hI hY
      obtain ⟨hZ1, hZ2⟩ := hI hZ
      exact hn hY hZ hne
        (hL.commute_trans (hP Y hY1).strictUpper (hP Z hZ1).strictUpper hY2 hZ2)
    · simpa using hX
    · rw [coe_singleton]; exact Set.pairwise_singleton X _

end Finite

end UnitriangularCliques
