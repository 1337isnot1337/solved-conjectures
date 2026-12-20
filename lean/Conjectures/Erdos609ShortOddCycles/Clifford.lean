import Conjectures.Erdos609ShortOddCycles.Tensor

/-!
# Erdős 609: Clifford matrices

Section 4 of `results/erdos-609-short-odd-cycles/PROOF.md` uses `N` pairwise anticommuting
symmetric involutions on `(ℝ²)^{⊗N}` (Jordan–Wigner matrices).  Here they act on functions
`(Fin N → Bool) → ℝ`.  For a label `u` with `n² = ∑ u_z²`, `n > 0`, the matrix
`Proj u n = (1 + Γ(u)/n)/2` is the projection onto the positive eigenspace of `Γ(u)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos609ShortOddCycles

open Matrix Finset

variable {N : ℕ}

/-- `±1` sign of a bit. -/
def sgnb (b : Bool) : ℝ := if b then -1 else 1

/-- Jordan–Wigner sign: the product of the signs of the bits before position `j`. -/
def jw (j : Fin N) (ω : Fin N → Bool) : ℝ := ∏ i ∈ univ.filter (· < j), sgnb (ω i)

/-- Flip the bit at position `j`. -/
def flipb (j : Fin N) (ω : Fin N → Bool) : Fin N → Bool := Function.update ω j (!ω j)

/-- The Clifford generator `Z ⊗ ⋯ ⊗ Z ⊗ X ⊗ 1 ⊗ ⋯ ⊗ 1` (with `X` at position `j`). -/
def Gm (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℝ :=
  Matrix.of fun ω ω' => if ω' = flipb j ω then jw j ω else 0

theorem flipb_flipb (j : Fin N) (ω : Fin N → Bool) : flipb j (flipb j ω) = ω := by
  funext i
  by_cases h : i = j
  · subst h; simp [flipb]
  · simp [flipb, Function.update_of_ne h]

theorem flipb_comm (j l : Fin N) (ω : Fin N → Bool) :
    flipb j (flipb l ω) = flipb l (flipb j ω) := by
  funext i
  by_cases hj : i = j <;> by_cases hl : i = l
  · subst hj; subst hl; rfl
  · subst hj; simp [flipb, Function.update_of_ne hl, Function.update_of_ne (Ne.symm hl)]
  · subst hl; simp [flipb, Function.update_of_ne hj, Function.update_of_ne (Ne.symm hj)]
  · simp [flipb, Function.update_of_ne hj, Function.update_of_ne hl]

theorem flipb_ne (j : Fin N) (ω : Fin N → Bool) : flipb j ω ≠ ω := by
  intro h
  have := congrFun h j
  simp [flipb] at this

theorem flipb_apply_ne (j : Fin N) (ω : Fin N → Bool) (i : Fin N) (h : i ≠ j) :
    flipb j ω i = ω i := by simp [flipb, Function.update_of_ne h]

theorem sgnb_mul_self (b : Bool) : sgnb b * sgnb b = 1 := by cases b <;> simp [sgnb]

theorem sgnb_not (b : Bool) : sgnb (!b) = - sgnb b := by cases b <;> simp [sgnb]

theorem jw_mul_self (j : Fin N) (ω : Fin N → Bool) : jw j ω * jw j ω = 1 := by
  rw [jw, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => sgnb_mul_self _

theorem jw_flipb_of_not_lt (j l : Fin N) (h : ¬ l < j) (ω : Fin N → Bool) :
    jw j (flipb l ω) = jw j ω := by
  unfold jw
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : i < j := (Finset.mem_filter.mp hi).2
  have : i ≠ l := fun e => h (e ▸ hi')
  rw [flipb_apply_ne l ω i this]

theorem jw_flipb_of_lt (j l : Fin N) (h : l < j) (ω : Fin N → Bool) :
    jw j (flipb l ω) = - jw j ω := by
  unfold jw
  have hl : l ∈ univ.filter (· < j) := by simp [h]
  rw [← Finset.mul_prod_erase _ _ hl, ← Finset.mul_prod_erase _ _ hl]
  have hrest : ∏ i ∈ (univ.filter (· < j)).erase l, sgnb (flipb l ω i) =
      ∏ i ∈ (univ.filter (· < j)).erase l, sgnb (ω i) :=
    Finset.prod_congr rfl fun i hi => by rw [flipb_apply_ne l ω i (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  simp [flipb, sgnb_not]

theorem Gm_apply (j : Fin N) (ω ω' : Fin N → Bool) :
    Gm j ω ω' = if ω' = flipb j ω then jw j ω else 0 := rfl

theorem Gm_mulVec (j : Fin N) (v : (Fin N → Bool) → ℝ) (ω : Fin N → Bool) :
    (Gm j *ᵥ v) ω = jw j ω * v (flipb j ω) := by
  simp [mulVec, dotProduct, Gm_apply, ite_mul]

theorem Gm_mul_apply (j : Fin N) (M : Matrix (Fin N → Bool) (Fin N → Bool) ℝ)
    (ω ω'' : Fin N → Bool) : (Gm j * M) ω ω'' = jw j ω * M (flipb j ω) ω'' := by
  simp [mul_apply, Gm_apply, ite_mul]

theorem Gm_transpose (j : Fin N) : (Gm j)ᵀ = Gm j := by
  ext ω ω'
  simp only [transpose_apply, Gm_apply]
  by_cases h : ω' = flipb j ω
  · subst h
    rw [ite_eq_left (flipb_flipb j ω).symm, ite_eq_left rfl,
      jw_flipb_of_not_lt j j (lt_irrefl j)]
  · have h' : ¬ ω = flipb j ω' := fun e => h (by rw [e, flipb_flipb])
    rw [ite_eq_right h, ite_eq_right h']

theorem Gm_mul_self (j : Fin N) : Gm j * Gm j = 1 := by
  ext ω ω''
  rw [Gm_mul_apply, Gm_apply, jw_flipb_of_not_lt j j (lt_irrefl j), flipb_flipb, one_apply]
  by_cases h : ω'' = ω
  · subst h; simp [jw_mul_self]
  · simp [h, Ne.symm h]

theorem Gm_anticomm (j l : Fin N) (hjl : j ≠ l) : Gm j * Gm l + Gm l * Gm j = 0 := by
  ext ω ω''
  simp only [Matrix.add_apply, Gm_mul_apply, Gm_apply, Matrix.zero_apply, flipb_comm j l ω]
  rcases lt_or_gt_of_ne hjl with h | h
  · rw [jw_flipb_of_lt l j h, jw_flipb_of_not_lt j l (not_lt.mpr h.le)]
    split_ifs <;> ring
  · rw [jw_flipb_of_lt j l h, jw_flipb_of_not_lt l j (not_lt.mpr h.le)]
    split_ifs <;> ring

theorem Gm_trace (j : Fin N) : (Gm j).trace = 0 := by
  simp only [trace, Matrix.diag, Gm_apply]
  exact Finset.sum_eq_zero fun ω _ => by rw [ite_eq_right (flipb_ne j ω).symm]

/-- Norm preservation: `‖Γ_j v‖² = ‖v‖²`. -/
theorem Gm_dot (j : Fin N) (v : (Fin N → Bool) → ℝ) :
    (Gm j *ᵥ v) ⬝ᵥ (Gm j *ᵥ v) = v ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← Gm_transpose j, vecMul_transpose, mulVec_mulVec, Gm_transpose,
    Gm_mul_self, one_mulVec, dotProduct_comm]

/-- `Γ(u) = ∑_z u_z Γ_z`. -/
noncomputable def Gam (u : Fin N → ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℝ :=
  ∑ z, u z • Gm z

theorem Gam_transpose (u : Fin N → ℝ) : (Gam u)ᵀ = Gam u := by
  simp [Gam, transpose_sum, transpose_smul, Gm_transpose]

theorem Gam_trace (u : Fin N → ℝ) : (Gam u).trace = 0 := by
  simp [Gam, trace_sum, trace_smul, Gm_trace]

theorem Gam_add (u w : Fin N → ℝ) : Gam (u + w) = Gam u + Gam w := by
  simp [Gam, add_smul, Finset.sum_add_distrib]

theorem Gam_mul_self (u : Fin N → ℝ) : Gam u * Gam u = (∑ z, u z ^ 2) • (1 : Matrix _ _ ℝ) := by
  have hsum : Gam u * Gam u = ∑ z, ∑ z', (u z * u z') • (Gm z * Gm z') := by
    simp only [Gam, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    exact Finset.sum_comm
  have hsym : (2 : ℝ) • (Gam u * Gam u) =
      ∑ z, ∑ z', (u z * u z') • (Gm z * Gm z' + Gm z' * Gm z) := by
    rw [hsum, two_smul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [smul_add, mul_comm (u z') (u z)]
  have hdiag : ∀ z z' : Fin N, (u z * u z') • (Gm z * Gm z' + Gm z' * Gm z) =
      if z = z' then (2 * u z ^ 2) • (1 : Matrix _ _ ℝ) else 0 := by
    intro z z'
    by_cases h : z = z'
    · subst h; rw [ite_eq_left rfl, Gm_mul_self, ← two_smul ℝ (1 : Matrix _ _ ℝ), smul_smul]
      ring_nf
    · rw [ite_eq_right h, Gm_anticomm z z' h, smul_zero]
  simp only [hdiag, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsym
  rw [← Finset.sum_smul] at hsym
  have : (∑ z, 2 * u z ^ 2) = 2 * ∑ z, u z ^ 2 := by rw [Finset.mul_sum]
  rw [this, mul_smul] at hsym
  exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) hsym

/-- Projection onto the positive eigenspace of `Γ(u)`, where `n² = ∑ u_z²`. -/
noncomputable def Proj (u : Fin N → ℝ) (n : ℝ) : Matrix (Fin N → Bool) (Fin N → Bool) ℝ :=
  (1 / 2 : ℝ) • (1 + (1 / n) • Gam u)

section Proj

variable (u : Fin N → ℝ) (n : ℝ) (hn : 0 < n) (hn2 : n ^ 2 = ∑ z, u z ^ 2)

theorem Proj_transpose : (Proj u n)ᵀ = Proj u n := by
  simp [Proj, transpose_add, transpose_smul, Gam_transpose]

include hn hn2 in
theorem Gam_mul_Proj : Gam u * Proj u n = n • Proj u n := by
  simp only [Proj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
    Gam_mul_self, ← hn2, smul_add, smul_smul]
  rw [add_comm]
  congr 1
  · congr 1; field_simp
  · congr 1; field_simp

include hn hn2 in
theorem Proj_mul_Gam : Proj u n * Gam u = n • Proj u n := by
  have h := congrArg Matrix.transpose (Gam_mul_Proj u n hn hn2)
  rwa [transpose_mul, Proj_transpose, Gam_transpose, transpose_smul, Proj_transpose] at h

include hn hn2 in
theorem Proj_idem : Proj u n * Proj u n = Proj u n := by
  have h1 : Proj u n * Proj u n = (1 / 2 : ℝ) • (Proj u n + (1 / n) • (Gam u * Proj u n)) := by
    show (1 / 2 : ℝ) • (1 + (1 / n) • Gam u) * Proj u n = _
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [h1, Gam_mul_Proj u n hn hn2, smul_smul, one_div_mul_cancel hn.ne', one_smul, ← two_smul ℝ,
    smul_smul]
  norm_num

theorem Proj_trace : (Proj u n).trace = (Fintype.card (Fin N → Bool) : ℝ) / 2 := by
  simp [Proj, trace_add, trace_smul, Gam_trace, trace_one]
  ring

end Proj

end Erdos609ShortOddCycles
