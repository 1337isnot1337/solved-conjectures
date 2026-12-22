import Conjectures.Erdos404FactorialSums.Moments
import Conjectures.Erdos404FactorialSums.Stretch
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős #404, fixed start: the lemma bounding runs of small representatives

§1 of `hankel.md`: for `B = (3d)^(3d)`, `ρ = q^(-1/(d+1)) / (2(d+1)B)` and
`L = 3d + d(4d+1)(1 + log₂ q)`, nonzero integers `y_0, …, y_{H-1}` with
`y_{j+1} ≡ (a+j) y_j (mod q)` and `|y_j| ≤ ρ q` satisfy `H ≤ L`.
-/

namespace Erdos404FactorialSums

open Polynomial Finset Matrix

/-- `B = (3d)^(3d)`. -/
noncomputable def Bc (d : ℕ) : ℝ := ((3 * d : ℕ) : ℝ) ^ (3 * d)

/-- `ρ = q^(-1/(d+1)) / (2 (d+1) B)`. -/
noncomputable def rho (q d : ℕ) : ℝ :=
  (q : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) / (2 * ((d : ℝ) + 1) * Bc d)

/-- `L = 3d + d (4d+1) (1 + log₂ q)`. -/
noncomputable def Lc (q d : ℕ) : ℝ := 3 * d + d * (4 * d + 1) * (1 + Real.logb 2 q)

/-- Integer moments `m_{i,k} = ℓ_i(X^k)`. -/
def mom (y : ℕ → ℤ) (i k : ℕ) : ℤ := ∑ j ∈ range (k + 1), sig k j * y (i + j)

theorem mom_zero (y : ℕ → ℤ) (i : ℕ) : mom y i 0 = y i := by simp [mom, sig]

theorem ell_X_pow_mom (y : ℕ → ℤ) (i k : ℕ) :
    ell (fun j => (y (i + j) : ℚ)) (X ^ k) = (mom y i k : ℚ) := by
  rw [ell_X_pow, mom]; push_cast; rfl

theorem asc_cong (q : ℕ) (a : ℤ) (H : ℕ) (y : ℕ → ℤ)
    (hrec : ∀ j, j + 1 < H → (q : ℤ) ∣ y (j + 1) - (a + j) * y j) (i : ℕ) :
    ∀ j, i + j < H → (q : ℤ) ∣ y (i + j) - y i * (ascPochhammer ℤ j).eval (a + i) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hrec (i + j) (by omega)
    rw [ascPochhammer_succ_eval]
    have : y (i + (j + 1)) - y i * ((ascPochhammer ℤ j).eval (a + i) * (a + i + j)) =
        (y (i + j + 1) - (a + ↑(i + j)) * y (i + j)) +
          (a + i + j) * (y (i + j) - y i * (ascPochhammer ℤ j).eval (a + i)) := by
      rw [show i + (j + 1) = i + j + 1 by ring]; push_cast; ring
    rw [this]
    exact dvd_add h2 (dvd_mul_of_dvd_right h1 _)

theorem mom_cong (q : ℕ) (a : ℤ) (H : ℕ) (y : ℕ → ℤ)
    (hrec : ∀ j, j + 1 < H → (q : ℤ) ∣ y (j + 1) - (a + j) * y j) (i k : ℕ) (hik : i + k < H) :
    (q : ℤ) ∣ mom y i k - mom y i 0 * (a + i) ^ k := by
  rw [mom_zero]
  have hx := congrArg (Polynomial.eval (a + (i : ℤ))) (X_pow_eq_sum k)
  rw [eval_pow, eval_X, eval_finsetSum] at hx
  simp only [eval_mul, eval_C] at hx
  rw [hx, mom, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j hj => ?_
  have := asc_cong q a H y hrec i j (by simp at hj; omega)
  have e : sig k j * y (i + j) - y i * (sig k j * (ascPochhammer ℤ j).eval (a + i)) =
      sig k j * (y (i + j) - y i * (ascPochhammer ℤ j).eval (a + i)) := by ring
  rw [e]; exact dvd_mul_of_dvd_right this _

theorem mom_bound (y : ℕ → ℤ) (i k : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (hy : ∀ j ≤ k, |(y (i + j) : ℝ)| ≤ R) : |(mom y i k : ℝ)| ≤ (k.factorial : ℝ) * R := by
  rw [mom]; push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ range (k + 1), |(sig k j : ℝ) * y (i + j)|
      ≤ ∑ j ∈ range (k + 1), |(sig k j : ℝ)| * R := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hy j (by simp at hj; omega)) (abs_nonneg _)
    _ = (∑ j ∈ range (k + 1), |(sig k j : ℝ)|) * R := by rw [Finset.sum_mul]
    _ ≤ (k.factorial : ℝ) * R := by
        gcongr
        have := sig_abs_sum_le k
        have h2 : ((∑ j ∈ range (k + 1), |sig k j| : ℤ) : ℝ) ≤ ((k.factorial : ℤ) : ℝ) := by
          exact_mod_cast this
        push_cast at h2
        exact h2

/-- From a rational null vector, a monic `Q` of degree `≤ d` with `ℓ(X^h Q) = 0`. -/
theorem monic_of_null (ℓ : ℚ[X] →ₗ[ℚ] ℚ) (d : ℕ) (v : Fin (d + 1) → ℚ) (hv : v ≠ 0)
    (hnull : ∀ h ≤ 2 * d, ∑ j : Fin (d + 1), v j * ℓ (X ^ (h + (j : ℕ))) = 0) :
    ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree ≤ d ∧ ∀ h ≤ 2 * d, ℓ (X ^ h * Q) = 0 := by
  set P0 : ℚ[X] := ∑ j : Fin (d + 1), C (v j) * X ^ (j : ℕ) with hP0
  have hcoeff : ∀ j : Fin (d + 1), P0.coeff j = v j := by
    intro j
    rw [hP0, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [coeff_C_mul_X_pow, ite_eq_right]; exact fun h => hb (Fin.ext h.symm)
    · simp
  have hP00 : P0 ≠ 0 := by
    intro h0; apply hv; funext j; rw [← hcoeff j, h0]; simp
  have hdeg : P0.natDegree ≤ d := by
    rw [hP0]
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := j.2; omega
  obtain ⟨hm, hnd⟩ := monic_normalize P0 hP00
  refine ⟨_, hm, hnd ▸ hdeg, fun h hh => ?_⟩
  rw [mul_left_comm, ← smul_eq_C_mul, map_smul, hP0, Finset.mul_sum, map_sum]
  have : ∑ j : Fin (d + 1), ℓ (X ^ h * (C (v j) * X ^ (j : ℕ))) =
      ∑ j : Fin (d + 1), v j * ℓ (X ^ (h + (j : ℕ))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← pow_add]
  rw [this, hnull h hh, smul_zero]

/-! ### Real-number bookkeeping -/

theorem nat_gram_ineq (d : ℕ) :
    (d + 1).factorial * (2 * d + 1) ^ (d + 1) < (2 * (d + 1)) ^ (2 * (d + 1)) := by
  have h1 : (d + 1).factorial ≤ (2 * (d + 1)) ^ (d + 1) :=
    (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
  have h2 : (2 * d + 1) ^ (d + 1) < (2 * (d + 1)) ^ (d + 1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  calc (d + 1).factorial * (2 * d + 1) ^ (d + 1)
      < (2 * (d + 1)) ^ (d + 1) * (2 * (d + 1)) ^ (d + 1) :=
        Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)
    _ = (2 * (d + 1)) ^ (2 * (d + 1)) := by rw [← pow_add]; ring_nf

theorem M_facts (q d : ℕ) (hq : 1 ≤ q) :
    let M := Bc d * (rho q d * q)
    0 ≤ M ∧ (∀ r, r ≤ d → (r.factorial : ℝ) * M ^ r ≤ (q : ℝ) ^ r) ∧
      ((d + 1).factorial : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * M ^ 2) ^ (d + 1) < (q : ℝ) ^ (2 * d) := by
  intro M
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hB : 0 < Bc d := by
    unfold Bc
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp
    · positivity
  set u : ℝ := (q : ℝ) ^ (-(1 : ℝ) / ((d : ℝ) + 1)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hq0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq)
    (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hud : u ^ (d + 1) = (q : ℝ)⁻¹ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    have : -(1 : ℝ) / ((d : ℝ) + 1) * ((d + 1 : ℕ) : ℝ) = -1 := by
      push_cast; field_simp
    rw [this, Real.rpow_neg_one]
  have hM : M = u * q / (2 * ((d : ℝ) + 1)) := by
    simp only [M, rho, ← hu]; field_simp
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  refine ⟨hM0, ?_, ?_⟩
  · intro r hr
    have hMle : M ≤ q / (2 * ((d : ℝ) + 1)) := by
      rw [hM]; gcongr; nlinarith
    have hf : (r.factorial : ℝ) ≤ ((d : ℝ) + 1) ^ r := by
      have := (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (show r ≤ d + 1 by omega) r)
      exact_mod_cast this
    calc (r.factorial : ℝ) * M ^ r ≤ ((d : ℝ) + 1) ^ r * (q / (2 * ((d : ℝ) + 1))) ^ r := by
          gcongr
      _ = ((q : ℝ) / 2) ^ r := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ (q : ℝ) ^ r := by gcongr; linarith
  · set w : ℝ := 2 * ((d : ℝ) + 1) with hw
    have hw0 : 0 < w := by positivity
    have key : ((d + 1).factorial : ℝ) * (((2 * d + 1 : ℕ) : ℝ) * M ^ 2) ^ (d + 1) =
        (((d + 1).factorial : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ (d + 1) / w ^ (2 * (d + 1))) *
          (q : ℝ) ^ (2 * d) := by
      rw [hM]
      have e1 : (((2 * d + 1 : ℕ) : ℝ) * (u * q / w) ^ 2) ^ (d + 1) =
          ((2 * d + 1 : ℕ) : ℝ) ^ (d + 1) * (u ^ (d + 1)) ^ 2 * (q : ℝ) ^ (2 * (d + 1)) /
            w ^ (2 * (d + 1)) := by
        ring_nf
      rw [e1, hud]
      have e2 : (q : ℝ) ^ (2 * (d + 1)) = (q : ℝ) ^ (2 * d) * q ^ 2 := by
        rw [← pow_add]; ring_nf
      rw [e2]
      field_simp
    rw [key]
    have hlt : ((d + 1).factorial : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ (d + 1) < w ^ (2 * (d + 1)) := by
      have := nat_gram_ineq d
      rw [hw]
      exact_mod_cast this
    have hcoef : ((d + 1).factorial : ℝ) * ((2 * d + 1 : ℕ) : ℝ) ^ (d + 1) / w ^ (2 * (d + 1)) < 1 :=
      (div_lt_one (by positivity)).mpr hlt
    have hqp : (0 : ℝ) < (q : ℝ) ^ (2 * d) := by positivity
    nlinarith

/-! ### The lemma -/

/-- **Lemma (runs of small representatives).** Let `d ≥ 1`, `B = (3d)^(3d)`,
`ρ = q^(-1/(d+1)) / (2(d+1)B)` and `L = 3d + d(4d+1)(1 + log₂ q)`. If nonzero integers
`y_0, …, y_{H-1}` satisfy `y_{j+1} ≡ (a+j) y_j (mod q)` and `|y_j| ≤ ρ q`, then `H ≤ L`. -/
theorem small_run_length (q d : ℕ) (hq : 1 ≤ q) (hd : 1 ≤ d) (a : ℤ) (H : ℕ) (y : ℕ → ℤ)
    (hy0 : ∀ j < H, y j ≠ 0)
    (hrec : ∀ j, j + 1 < H → y (j + 1) ≡ (a + j) * y j [ZMOD q])
    (hsmall : ∀ j < H, |(y j : ℝ)| ≤ rho q d * q) :
    (H : ℝ) ≤ Lc q d := by
  classical
  have hlog : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  have hrec' : ∀ j, j + 1 < H → (q : ℤ) ∣ y (j + 1) - (a + j) * y j := by
    intro j hj
    have := (hrec j hj).symm.dvd
    exact this
  by_cases hH : H ≤ 3 * d
  · unfold Lc
    have : (H : ℝ) ≤ 3 * d := by exact_mod_cast hH
    have : 0 ≤ (d : ℝ) * (4 * d + 1) * (1 + Real.logb 2 q) := by positivity
    linarith
  push Not at hH
  set n := H - 3 * d with hn
  obtain ⟨hM0, hMr, hMg⟩ := M_facts q d hq
  set M := Bc d * (rho q d * q) with hMdef
  have hB1 : (((3 * d).factorial : ℕ) : ℝ) ≤ Bc d := by
    unfold Bc; exact_mod_cast Nat.factorial_le_pow _
  have hρq : 0 ≤ rho q d * q := (abs_nonneg _).trans (hsmall 0 (by omega))
  -- the finite functionals
  set ℓ : ℕ → (ℚ[X] →ₗ[ℚ] ℚ) := fun i => ell (fun j => (y (i + j) : ℚ)) with hℓ
  have hbd : ∀ i < n, ∀ k ≤ 3 * d, |(mom y i k : ℝ)| ≤ M := by
    intro i hi k hk
    refine (mom_bound y i k (rho q d * q) hρq fun j hj => hsmall _ (by omega)).trans ?_
    rw [hMdef]
    gcongr
    refine le_trans ?_ hB1
    exact_mod_cast Nat.factorial_le hk
  have hcg : ∀ i < n, ∀ k ≤ 3 * d, (q : ℤ) ∣ mom y i k - mom y i 0 * (a + i) ^ k :=
    fun i hi k hk => mom_cong q a H y hrec' i k (by omega)
  -- local recurrences
  have hex : ∀ i < n, ∃ Λ : ℚ[X] →ₗ[ℚ] ℚ, ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree ≤ d ∧ Annih Λ Q ∧
      ∀ P : ℚ[X], P.natDegree ≤ 2 * d → Λ P = ℓ i P := by
    intro i hi
    set Cm : Matrix (Fin (2 * d + 1)) (Fin (d + 1)) ℤ :=
      Matrix.of fun h j => mom y i ((h : ℕ) + (j : ℕ)) with hCm
    obtain ⟨v, hv, hnull⟩ := exists_null Cm (a + i) q (fun h j => by
        simp only [hCm, Matrix.of_apply, Fin.val_zero, add_zero]
        have h1 := hcg i hi ((h : ℕ) + (j : ℕ)) (by have := h.2; have := j.2; omega)
        have h2 := hcg i hi (h : ℕ) (by have := h.2; omega)
        have : mom y i (↑h + ↑j) - (a + ↑i) ^ (j : ℕ) * mom y i ↑h =
            (mom y i (↑h + ↑j) - mom y i 0 * (a + ↑i) ^ ((h : ℕ) + (j : ℕ))) -
              (a + ↑i) ^ (j : ℕ) * (mom y i ↑h - mom y i 0 * (a + ↑i) ^ (h : ℕ)) := by ring
        rw [this]; exact dvd_sub h1 (dvd_mul_of_dvd_right h2 _))
      M (fun h j => by
        simp only [hCm, Matrix.of_apply]
        exact hbd i hi _ (by have := h.2; have := j.2; omega))
      (by simpa using hMg)
    obtain ⟨Q, hQm, hQd, hQv⟩ := monic_of_null (ℓ i) d v hv (by
      intro h hh
      have := congrFun hnull ⟨h, by omega⟩
      simp only [Matrix.mulVec, dotProduct, hCm, Matrix.map_apply, Matrix.of_apply,
        Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hℓ]; simp only; rw [ell_X_pow_mom, mul_comm])
    obtain ⟨Λ, hΛA, hΛe⟩ := exists_ext (ℓ i) Q hQm (2 * d) hQv
    exact ⟨Λ, Q, hQm, hQd, hΛA, fun P hP => hΛe P (by omega)⟩
  set Λf : ℕ → (ℚ[X] →ₗ[ℚ] ℚ) := fun i => if h : i < n then (hex i h).choose else 0 with hΛf
  have hΛspec : ∀ i (hi : i < n), ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree ≤ d ∧ Annih (Λf i) Q ∧
      ∀ P : ℚ[X], P.natDegree ≤ 2 * d → Λf i P = ℓ i P := by
    intro i hi
    have := (hex i hi).choose_spec
    simp only [hΛf, dite_eq_left hi]
    exact this
  have hΛmom : ∀ i < n, ∀ k ≤ 2 * d, Λf i (X ^ k) = mom y i k := by
    intro i hi k hk
    obtain ⟨Q, -, -, -, he⟩ := hΛspec i hi
    rw [he _ (by simpa using hk), hℓ]; simp only; rw [ell_X_pow_mom]
  let S : StretchData n d q M :=
    { Λ := Λf
      m := mom y
      t := fun i => a + i
      hE := fun i hi => by
        obtain ⟨Q, h1, h2, h3, -⟩ := hΛspec i hi; exact ⟨Q, h1, h2, h3⟩
      hone := fun i hi => by
        have := hΛmom i hi 0 (by omega)
        rw [pow_zero, mom_zero] at this
        rw [this]; exact_mod_cast hy0 i (by omega)
      hmom := hΛmom
      hcong := fun i hi k hk => hcg i hi k (by omega)
      hbd := fun i hi k hk => hbd i hi k (by omega)
      hsh := by
        intro i hi P
        obtain ⟨Q1, h11, h12, h13, h14⟩ := hΛspec (i + 1) hi
        obtain ⟨Q0, h01, h02, h03, h04⟩ := hΛspec i (by omega)
        have hA := annih_shift (Λ' := Λf i ∘ₗ shiftMap) (fun P => by
          rw [LinearMap.comp_apply, shiftMap_apply]) h03
        have heq := eq_of_annih h11 (h01.comp_X_sub_C 1) h12 (by rw [natDegree_comp_shift]; exact h02)
          h13 hA (by
            intro k hk
            rw [LinearMap.comp_apply, shiftMap_apply, h14 _ (by simp; omega)]
            have hdeg : (X * (X ^ k : ℚ[X]).comp (X + 1)).natDegree ≤ 2 * d := by
              rw [X_pow_comp]
              refine natDegree_mul_le.trans ?_
              have : ((X + 1 : ℚ[X]) ^ k).natDegree ≤ k := by
                refine natDegree_pow_le.trans ?_
                rw [show (X + 1 : ℚ[X]) = X + C 1 by simp, natDegree_X_add_C]; simp
              have := natDegree_X_le (R := ℚ)
              omega
            rw [h04 _ hdeg, hℓ]
            simp only
            have := ell_shift (fun j => (y (i + j) : ℚ)) (X ^ k)
            rw [← this]
            have hf : (fun j => (y (i + 1 + j) : ℚ)) = (fun j => (y (i + (j + 1)) : ℚ)) := by
              funext j; congr 2; ring
            rw [hf])
        rw [heq, LinearMap.comp_apply, shiftMap_apply] }
  have hcard := S.card_bound hq hMr
  have hHn : (H : ℝ) = n + 3 * d := by
    have : H = n + 3 * d := by omega
    rw [this]; push_cast; ring
  rw [hHn]; unfold Lc; linarith

end Erdos404FactorialSums
