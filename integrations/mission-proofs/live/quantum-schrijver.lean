import Mathlib
import Definitions.Def_Prove2MeQuantumThree

open Prove2MeQuantumThree
open scoped ComplexOrder

private def matTr (M : Mat) : ℂ :=
  ∑ i : Fin 3, M i i

private lemma matTr_add (A B : Mat) : matTr (A + B) = matTr A + matTr B := by
  simp [matTr, Finset.sum_add_distrib]

private lemma matTr_sub (A B : Mat) : matTr (A - B) = matTr A - matTr B := by
  simp [matTr, Finset.sum_sub_distrib]

private lemma matTr_smul (c : ℂ) (A : Mat) : matTr (c • A) = c * matTr A := by
  simp [matTr, Finset.mul_sum]

private lemma matTr_one : matTr (1 : Mat) = 3 := by
  norm_num [matTr, Fin.sum_univ_three]

private lemma matTr_mul_comm (A B : Mat) : matTr (A * B) = matTr (B * A) := by
  simp only [matTr, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma matTr_conjTranspose (A : Mat) :
    matTr A.conjTranspose = starRingEnd ℂ (matTr A) := by
  simp [matTr, Matrix.conjTranspose_apply, Complex.star_def, map_sum]

private lemma spectral_decomp_psd {A : Mat} (hA : A.PosSemidef) :
    ∃ (U : Mat) (lam : Fin 3 → ℝ),
      U * U.conjTranspose = 1 ∧
      U.conjTranspose * U = 1 ∧
      (∀ i, 0 ≤ lam i) ∧
      A = U * Matrix.diagonal (fun i => (lam i : ℂ)) * U.conjTranspose := by
  let hH := hA.isHermitian
  refine ⟨(hH.eigenvectorUnitary : Mat), hH.eigenvalues, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.prop.2
  · simpa [Matrix.star_eq_conjTranspose] using hH.eigenvectorUnitary.prop.1
  · intro i
    exact hA.eigenvalues_nonneg i
  · simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem

private lemma matTr_conj_unitary {U M : Mat} (hU : U.conjTranspose * U = 1) :
    matTr (U * M * U.conjTranspose) = matTr M := by
  rw [matTr_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

private lemma det_conj_unitary {U M : Mat} (hU : U * U.conjTranspose = 1) :
    (U * M * U.conjTranspose).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU, Matrix.det_one, one_mul]

private lemma conj_unitary_mul {U M N : Mat} (hU : U.conjTranspose * U = 1) :
    (U * M * U.conjTranspose) * (U * N * U.conjTranspose) = U * (M * N) * U.conjTranspose := by
  calc
    (U * M * U.conjTranspose) * (U * N * U.conjTranspose)
        = U * M * (U.conjTranspose * U) * N * U.conjTranspose := by
            simp only [Matrix.mul_assoc]
    _ = U * (M * N) * U.conjTranspose := by
            rw [hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]

private lemma conj_unitary_sub_one {U M : Mat} (hU : U * U.conjTranspose = 1) :
    1 - U * M * U.conjTranspose = U * (1 - M) * U.conjTranspose := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]

private lemma one_sub_diagonal (f : Fin 3 → ℂ) :
    (1 : Mat) - Matrix.diagonal f = Matrix.diagonal (fun i => 1 - f i) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]

private lemma posSemidef_conj_unitary_diag {U : Mat} {d : Fin 3 → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose).PosSemidef := by
  let D : Mat := Matrix.diagonal (fun i => (Real.sqrt (d i) : ℂ))
  let S : Mat := D * U.conjTranspose
  have hD_herm : D.conjTranspose = D := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Complex.star_def]
    · simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm h]
  have hDD : D * D = Matrix.diagonal (fun i => (d i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
  have hSS : S.conjTranspose * S = U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose := by
    calc
      S.conjTranspose * S
          = (U * D.conjTranspose) * (D * U.conjTranspose) := by
              simp [S, Matrix.conjTranspose_mul]
      _ = U * (D * D) * U.conjTranspose := by
              rw [hD_herm]
              simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose := by
              rw [hDD]
  rw [← hSS]
  exact Matrix.posSemidef_conjTranspose_mul_self S

private lemma exists_hermitian_sqrt {M : Mat} (hM : M.PosSemidef) :
    ∃ S : Mat, S.conjTranspose = S ∧ S * S = M := by
  rcases spectral_decomp_psd hM with ⟨U, lam, hU1, hU2, hlam, rfl⟩
  let D : Mat := Matrix.diagonal (fun i => (Real.sqrt (lam i) : ℂ))
  let S : Mat := U * D * U.conjTranspose
  have hD_herm : D.conjTranspose = D := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Complex.star_def]
    · simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply, h, Ne.symm h]
  have hDD : D * D = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam i)]
  refine ⟨S, ?_, ?_⟩
  · simp [S, Matrix.conjTranspose_mul, hD_herm, Matrix.mul_assoc]
  · rw [conj_unitary_mul hU2, hDD]

private lemma psd_tr_one_props {A : Mat} (hA : A.PosSemidef) (htr : matTr A = 1) :
    ∃ q : ℝ, 0 ≤ q ∧ (1 - A).det = (q : ℂ) ∧
      (q = 0 → A * (1 - A) = 0) ∧
      (0 < q → ∃ (s : ℝ) (R : Mat),
        0 ≤ s ∧ s ≤ 1 / 8 ∧ R.PosSemidef ∧
        A * R = (s : ℂ) • (1 : Mat) ∧
        R * A = (s : ℂ) • (1 : Mat) ∧
        matTr R = ((1 + s : ℝ) : ℂ) ∧
        A * (1 - A) = (q : ℂ) • (((1 + s : ℝ) : ℂ) • (1 : Mat) - R)) := by
  rcases spectral_decomp_psd hA with ⟨U, lam, hU1, hU2, hlam, hspec⟩
  set a : ℝ := lam 0
  set b : ℝ := lam 1
  set c : ℝ := lam 2
  have ha : 0 ≤ a := hlam 0
  have hb : 0 ≤ b := hlam 1
  have hc : 0 ≤ c := hlam 2
  have hsum : a + b + c = 1 := by
    have h1 : matTr (U * Matrix.diagonal (fun i => (lam i : ℂ)) * U.conjTranspose) = 1 := by
      rw [← hspec, htr]
    rw [matTr_conj_unitary hU2] at h1
    have h2 : matTr (Matrix.diagonal (fun i => (lam i : ℂ))) = ((a + b + c : ℝ) : ℂ) := by
      simp [matTr, Fin.sum_univ_three, a, b, c]
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simpa using h3
  set q : ℝ := (1 - a) * (1 - b) * (1 - c)
  have h1a : 1 - a = b + c := by linarith
  have h1b : 1 - b = c + a := by linarith
  have h1c : 1 - c = a + b := by linarith
  have hq_nonneg : 0 ≤ q := by
    rw [show q = (b + c) * (c + a) * (a + b) by rw [← h1a, ← h1b, ← h1c]]
    positivity
  have hdet : (1 - A).det = (q : ℂ) := by
    rw [hspec, conj_unitary_sub_one hU1, det_conj_unitary hU1, one_sub_diagonal,
      Matrix.det_diagonal, Fin.prod_univ_three]
    simp [q, a, b, c]
  refine ⟨q, hq_nonneg, hdet, ?_, ?_⟩
  · intro hq0
    have hzero : ∀ i : Fin 3, lam i * (1 - lam i) = 0 := by
      have hfac : (1 - a) * (1 - b) * (1 - c) = 0 := hq0
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have ha0 : a * (1 - a) = 0 := by nlinarith
          have hb0 : b * (1 - b) = 0 := by nlinarith
          have hc0 : c * (1 - c) = 0 := by nlinarith
          intro i; fin_cases i
          · exact ha0
          · exact hb0
          · exact hc0
        · have ha0 : a * (1 - a) = 0 := by nlinarith
          have hb0 : b * (1 - b) = 0 := by nlinarith
          have hc0 : c * (1 - c) = 0 := by nlinarith
          intro i; fin_cases i
          · exact ha0
          · exact hb0
          · exact hc0
      · have ha0 : a * (1 - a) = 0 := by nlinarith
        have hb0 : b * (1 - b) = 0 := by nlinarith
        have hc0 : c * (1 - c) = 0 := by nlinarith
        intro i; fin_cases i
        · exact ha0
        · exact hb0
        · exact hc0
    rw [hspec, conj_unitary_sub_one hU1, conj_unitary_mul hU2, one_sub_diagonal,
      Matrix.diagonal_mul_diagonal]
    have hdiag0 :
        Matrix.diagonal (fun i : Fin 3 => (lam i : ℂ) * (1 - (lam i : ℂ))) = 0 := by
      ext i j
      by_cases h : i = j
      · subst h
        have hi := hzero i
        simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
        calc
          (lam i : ℂ) * (1 - (lam i : ℂ)) = ((lam i * (1 - lam i) : ℝ) : ℂ) := by push_cast; ring
          _ = 0 := by simp [hi]
      · simp [Matrix.diagonal_apply_ne, h]
    rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  · intro hq_pos
    have hq_ne : q ≠ 0 := ne_of_gt hq_pos
    set s : ℝ := a * b * c / q
    let dR : Fin 3 → ℝ
      | ⟨0, _⟩ => b * c / q
      | ⟨1, _⟩ => c * a / q
      | ⟨2, _⟩ => a * b / q
    let R : Mat := U * Matrix.diagonal (fun i => (dR i : ℂ)) * U.conjTranspose
    have hs_nonneg : 0 ≤ s := by positivity
    have hs_le : s ≤ 1 / 8 := by
      have hineq : 8 * (a * b * c) ≤ q := by
        have hdiff : q - 8 * (a * b * c) =
            a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by
          rw [show q = (b + c) * (c + a) * (a + b) by rw [← h1a, ← h1b, ← h1c]]
          ring
        have hnn : 0 ≤ a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2 := by positivity
        linarith
      rw [div_le_iff₀ hq_pos]
      linarith
    have hR_psd : R.PosSemidef := by
      refine posSemidef_conj_unitary_diag ?_
      intro i
      fin_cases i <;> dsimp [dR] <;> positivity
    have hdiag_mul :
        Matrix.diagonal (fun i => (lam i : ℂ)) * Matrix.diagonal (fun i => (dR i : ℂ)) =
          (s : ℂ) • (1 : Mat) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one]
        fin_cases i <;>
          (dsimp [dR, s]; rw [← Complex.ofReal_mul]; congr 1; simp only [a, b, c]; ring)
      · simp [Matrix.diagonal_apply_ne, h, Matrix.one_apply_ne]
    have hAR : A * R = (s : ℂ) • (1 : Mat) := by
      rw [hspec, conj_unitary_mul hU2, hdiag_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU1]
    have hRA : R * A = (s : ℂ) • (1 : Mat) := by
      rw [hspec, conj_unitary_mul hU2]
      have hcomm :
          Matrix.diagonal (fun i => (dR i : ℂ)) * Matrix.diagonal (fun i => (lam i : ℂ)) =
            (s : ℂ) • (1 : Mat) := by
        rw [Matrix.diagonal_mul_diagonal, ← hdiag_mul, Matrix.diagonal_mul_diagonal]
        congr 1; ext i; ring
      rw [hcomm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    have hq_id : b * c + c * a + a * b = q + a * b * c := by
      rw [show q = (b + c) * (c + a) * (a + b) by rw [← h1a, ← h1b, ← h1c]]
      have hpoly : (b + c) * (c + a) * (a + b) + a * b * c =
          (a + b + c) * (a * b + b * c + c * a) := by ring
      rw [hpoly, hsum]
      ring
    have hR_tr : matTr R = ((1 + s : ℝ) : ℂ) := by
      rw [matTr_conj_unitary hU2]
      simp only [matTr, Matrix.diagonal_apply_eq, Fin.sum_univ_three]
      dsimp [dR, s]
      rw [← Complex.ofReal_add, ← Complex.ofReal_add]
      congr 1
      field_simp [hq_ne]
      linarith
    have hA1A : A * (1 - A) = (q : ℂ) • (((1 + s : ℝ) : ℂ) • (1 : Mat) - R) := by
      rw [hspec, conj_unitary_sub_one hU1, conj_unitary_mul hU2, one_sub_diagonal,
        Matrix.diagonal_mul_diagonal]
      have hRHS :
          (q : ℂ) • (((1 + s : ℝ) : ℂ) • (1 : Mat) - R) =
            U * Matrix.diagonal (fun i => ((q * (1 + s - dR i) : ℝ) : ℂ)) * U.conjTranspose := by
        have h1 :
            ((1 + s : ℝ) : ℂ) • (1 : Mat) - R =
              U * Matrix.diagonal (fun i => ((1 + s - dR i : ℝ) : ℂ)) * U.conjTranspose := by
          have hI :
              ((1 + s : ℝ) : ℂ) • (1 : Mat) =
                U * Matrix.diagonal (fun _ : Fin 3 => ((1 + s : ℝ) : ℂ)) * U.conjTranspose := by
            have hdiag :
                Matrix.diagonal (fun _ : Fin 3 => ((1 + s : ℝ) : ℂ)) =
                  ((1 + s : ℝ) : ℂ) • (1 : Mat) := by
              ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]
            rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
          rw [hI]
          simp only [R, ← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2
          ext i j
          by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]
        rw [h1, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        ext i j
        by_cases h : i = j
        · subst h
          simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
          push_cast; ring
        · simp [Matrix.diagonal_apply_ne, h]
      rw [hRHS]
      congr 2
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Matrix.diagonal_apply_eq]
        have hre : lam i * (1 - lam i) = q * (1 + s - dR i) := by
          fin_cases i <;> (dsimp [dR, s]; field_simp [hq_ne]; simp only [a, b, c] at hsum hq_id ⊢; nlinarith)
        calc
          (lam i : ℂ) * (1 - (lam i : ℂ)) = ((lam i * (1 - lam i) : ℝ) : ℂ) := by push_cast; ring
          _ = ((q * (1 + s - dR i) : ℝ) : ℂ) := by rw [hre]
      · simp [Matrix.diagonal_apply_ne, h]
    exact ⟨s, R, hs_nonneg, hs_le, hR_psd, hAR, hRA, hR_tr, hA1A⟩

private lemma sum_perm_fin3 {α : Type*} [AddCommMonoid α] (f : Equiv.Perm (Fin 3) → α) :
    ∑ σ : Equiv.Perm (Fin 3), f σ =
      f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2) +
      f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  let p0 : Equiv.Perm (Fin 3) := 1
  let p1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let p3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let p4 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let p5 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hcard : ({p0, p1, p2, p3, p4, p5} : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
  have huniv : ({p0, p1, p2, p3, p4, p5} : Finset (Equiv.Perm (Fin 3))) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_perm, Fintype.card_fin]; rfl)
  rw [← huniv]
  have h0 : p0 ∉ ({p1, p2, p3, p4, p5} : Finset _) := by decide
  have h1 : p1 ∉ ({p2, p3, p4, p5} : Finset _) := by decide
  have h2 : p2 ∉ ({p3, p4, p5} : Finset _) := by decide
  have h3 : p3 ∉ ({p4, p5} : Finset _) := by decide
  have h4 : p4 ∉ ({p5} : Finset _) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_insert h4, Finset.sum_singleton]
  simp only [p0, p1, p2, p3, p4, p5, add_assoc]

private lemma mixed_sum_eq_tr (B : Fin 3 → Mat) :
    (∑ σ : Equiv.Perm (Fin 3), (Matrix.of fun i j => B (σ j) i j).det) =
      matTr (B 0) * matTr (B 1) * matTr (B 2) -
      matTr (B 0) * matTr (B 1 * B 2) -
      matTr (B 1) * matTr (B 2 * B 0) -
      matTr (B 2) * matTr (B 0 * B 1) +
      matTr (B 0 * B 1 * B 2) +
      matTr (B 0 * B 2 * B 1) := by
  rw [sum_perm_fin3]
  have h01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have h02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have h12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  simp only [Matrix.det_fin_three, Matrix.of_apply, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, h01_2, h02_1, h12_0,
    matTr, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)
  | _ + 3, hn => omega

private lemma mat_ext3 {M N : Mat}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

private lemma mixed_zero_of_exists_zero {B : Fin 3 → Mat} (h : ∃ k : Fin 3, B k = 0) :
    mixed B = 0 := by
  rcases h with ⟨k, hk⟩
  unfold mixed
  have hsum : (∑ σ : Equiv.Perm (Fin 3), (Matrix.of fun i j => B (σ j) i j).det) = 0 := by
    refine Finset.sum_eq_zero fun σ _ => ?_
    rcases fin3_cases (σ.symm k) with hj | hj | hj
    · have hσ : σ 0 = k := by rw [← hj, σ.apply_symm_apply]
      simp [Matrix.det_fin_three, hσ, hk]
    · have hσ : σ 1 = k := by rw [← hj, σ.apply_symm_apply]
      simp [Matrix.det_fin_three, hσ, hk]
    · have hσ : σ 2 = k := by rw [← hj, σ.apply_symm_apply]
      simp [Matrix.det_fin_three, hσ, hk]
  rw [hsum, Complex.zero_re]

private lemma mixed_smul (q : Fin 3 → ℝ) (M : Fin 3 → Mat) :
    mixed (fun i => (q i : ℂ) • M i) = (q 0 * q 1 * q 2) * mixed M := by
  have hfac :
      (∑ σ : Equiv.Perm (Fin 3),
        (Matrix.of fun i j => ((fun k => (q k : ℂ) • M k) (σ j)) i j).det) =
      ((q 0 * q 1 * q 2 : ℝ) : ℂ) *
        (∑ σ : Equiv.Perm (Fin 3), (Matrix.of fun i j => M (σ j) i j).det) := by
    rw [mixed_sum_eq_tr (fun k => (q k : ℂ) • M k), mixed_sum_eq_tr M]
    simp only [smul_mul_assoc, mul_smul_comm, matTr_smul]
    push_cast
    ring
  unfold mixed
  rw [hfac, Complex.re_ofReal_mul]

private lemma mixed_sub_eq {c : Fin 3 → ℝ} {R : Fin 3 → Mat}
    (hRherm : ∀ i, (R i).conjTranspose = R i)
    (hRtr : ∀ i, matTr (R i) = (c i : ℂ)) :
    mixed (fun i => (c i : ℂ) • (1 : Mat) - R i) =
      2 * (c 0 * c 1 * c 2 - (matTr (R 0 * R 1 * R 2)).re) := by
  let M : Fin 3 → Mat := fun i => (c i : ℂ) • (1 : Mat) - R i
  have htr1 : ∀ i, matTr (M i) = 2 * (c i : ℂ) := by
    intro i
    simp only [M, matTr_sub, matTr_smul, matTr_one, hRtr i]
    ring
  have htr2 : ∀ i j, matTr (M i * M j) = (c i : ℂ) * (c j : ℂ) + matTr (R i * R j) := by
    intro i j
    simp only [M, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      matTr_add, matTr_sub, matTr_smul, matTr_one, hRtr]
    ring
  have htr3 : ∀ i j k, matTr (M i * M j * M k) =
      (c i : ℂ) * matTr (R j * R k) + (c j : ℂ) * matTr (R i * R k) +
      (c k : ℂ) * matTr (R i * R j) - matTr (R i * R j * R k) := by
    intro i j k
    simp only [M, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      matTr_add, matTr_sub, matTr_smul, matTr_one, hRtr]
    ring
  have hcomm02 : matTr (R 0 * R 2) = matTr (R 2 * R 0) := matTr_mul_comm _ _
  have hcomm12 : matTr (R 2 * R 1) = matTr (R 1 * R 2) := matTr_mul_comm _ _
  have hconj : matTr (R 0 * R 2 * R 1) = starRingEnd ℂ (matTr (R 0 * R 1 * R 2)) := by
    have h1 : (R 0 * R 1 * R 2).conjTranspose = R 2 * R 1 * R 0 := by
      simp only [Matrix.conjTranspose_mul, hRherm, Matrix.mul_assoc]
    have h2 : matTr (R 2 * R 1 * R 0) = matTr (R 0 * R 2 * R 1) := by
      rw [matTr_mul_comm, Matrix.mul_assoc]
    rw [← h2, ← h1, matTr_conjTranspose]
  unfold mixed
  change (∑ σ : Equiv.Perm (Fin 3), (Matrix.of fun i j => M (σ j) i j).det).re = _
  rw [mixed_sum_eq_tr, htr1, htr1, htr1, htr2, htr2, htr2, htr3, htr3,
    hcomm02, hcomm12, hconj]
  have hsim :
      2 * (c 0 : ℂ) * (2 * (c 1 : ℂ)) * (2 * (c 2 : ℂ)) -
      2 * (c 0 : ℂ) * ((c 1 : ℂ) * (c 2 : ℂ) + matTr (R 1 * R 2)) -
      2 * (c 1 : ℂ) * ((c 2 : ℂ) * (c 0 : ℂ) + matTr (R 2 * R 0)) -
      2 * (c 2 : ℂ) * ((c 0 : ℂ) * (c 1 : ℂ) + matTr (R 0 * R 1)) +
      ((c 0 : ℂ) * matTr (R 1 * R 2) + (c 1 : ℂ) * matTr (R 2 * R 0) +
        (c 2 : ℂ) * matTr (R 0 * R 1) - matTr (R 0 * R 1 * R 2)) +
      ((c 0 : ℂ) * matTr (R 1 * R 2) + (c 2 : ℂ) * matTr (R 0 * R 1) +
        (c 1 : ℂ) * matTr (R 2 * R 0) - starRingEnd ℂ (matTr (R 0 * R 1 * R 2))) =
      ((2 * (c 0 * c 1 * c 2) : ℝ) : ℂ) -
        (matTr (R 0 * R 1 * R 2) + starRingEnd ℂ (matTr (R 0 * R 1 * R 2))) := by
    push_cast; ring
  rw [hsim, Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.conj_re]
  ring

private noncomputable def frobSq (X : Mat) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ‖X i j‖ ^ 2

private lemma frobSq_nonneg (X : Mat) : 0 ≤ frobSq X := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma frobSq_eq_tr_re (X : Mat) :
    frobSq X = (matTr (X.conjTranspose * X)).re := by
  simp only [frobSq, matTr, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

private lemma frobSq_mul_le (X Y : Mat) :
    frobSq (X * Y) ≤ frobSq X * frobSq Y := by
  have hrow : ∀ i k : Fin 3,
      ‖(X * Y) i k‖ ^ 2 ≤ (∑ j : Fin 3, ‖X i j‖ ^ 2) * (∑ j : Fin 3, ‖Y j k‖ ^ 2) := by
    intro i k
    have h1 : ‖(X * Y) i k‖ ≤ ∑ j : Fin 3, ‖X i j‖ * ‖Y j k‖ := by
      rw [Matrix.mul_apply]
      calc
        ‖∑ j : Fin 3, X i j * Y j k‖ ≤ ∑ j : Fin 3, ‖X i j * Y j k‖ := norm_sum_le _ _
        _ = ∑ j : Fin 3, ‖X i j‖ * ‖Y j k‖ := by simp only [norm_mul]
    have h2 : ‖(X * Y) i k‖ ^ 2 ≤ (∑ j : Fin 3, ‖X i j‖ * ‖Y j k‖) ^ 2 := by
      nlinarith [norm_nonneg ((X * Y) i k)]
    exact h2.trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖X i j‖) (fun j => ‖Y j k‖))
  calc
    frobSq (X * Y)
        = ∑ i : Fin 3, ∑ k : Fin 3, ‖(X * Y) i k‖ ^ 2 := rfl
    _ ≤ ∑ i : Fin 3, ∑ k : Fin 3,
          (∑ j : Fin 3, ‖X i j‖ ^ 2) * (∑ j : Fin 3, ‖Y j k‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hrow i k
    _ = (∑ i : Fin 3, ∑ j : Fin 3, ‖X i j‖ ^ 2) * (∑ k : Fin 3, ∑ j : Fin 3, ‖Y j k‖ ^ 2) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = frobSq X * frobSq Y := by
        congr 1
        exact Finset.sum_comm

private lemma tr_mul_re_sq_le (X Y : Mat) :
    ((matTr (X * Y)).re) ^ 2 ≤ frobSq X * frobSq Y := by
  have hre : ((matTr (X * Y)).re) ^ 2 ≤ ‖matTr (X * Y)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (matTr (X * Y)).im]
  have htr : matTr (X * Y) = ∑ p : Fin 3 × Fin 3, X p.1 p.2 * Y p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    simp only [matTr, Matrix.mul_apply]
  have h1 : ‖matTr (X * Y)‖ ≤ ∑ p : Fin 3 × Fin 3, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by
    rw [htr]
    calc
      ‖∑ p : Fin 3 × Fin 3, X p.1 p.2 * Y p.2 p.1‖
          ≤ ∑ p : Fin 3 × Fin 3, ‖X p.1 p.2 * Y p.2 p.1‖ := norm_sum_le _ _
      _ = ∑ p : Fin 3 × Fin 3, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖ := by simp only [norm_mul]
  have h2 : ‖matTr (X * Y)‖ ^ 2 ≤ (∑ p : Fin 3 × Fin 3, ‖X p.1 p.2‖ * ‖Y p.2 p.1‖) ^ 2 := by
    nlinarith [norm_nonneg (matTr (X * Y))]
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin 3 × Fin 3 => ‖X p.1 p.2‖) (fun p : Fin 3 × Fin 3 => ‖Y p.2 p.1‖)
  have hX : (∑ p : Fin 3 × Fin 3, ‖X p.1 p.2‖ ^ 2) = frobSq X := Fintype.sum_prod_type _
  have hY : (∑ p : Fin 3 × Fin 3, ‖Y p.2 p.1‖ ^ 2) = frobSq Y := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hX, hY] at h3
  exact hre.trans (h2.trans h3)

private lemma tr_psd_mul_le {M N : Mat} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (matTr (M * N)).re ≤ (matTr M).re * (matTr N).re := by
  rcases exists_hermitian_sqrt hM with ⟨P, hPh, hPP⟩
  rcases exists_hermitian_sqrt hN with ⟨Q, hQh, hQQ⟩
  have hPQ : frobSq (P * Q) = (matTr (M * N)).re := by
    rw [frobSq_eq_tr_re, Matrix.conjTranspose_mul, hPh, hQh]
    have htr : matTr (Q * P * (P * Q)) = matTr (M * N) := by
      calc
        matTr (Q * P * (P * Q)) = matTr (Q * (P * P) * Q) := by simp only [Matrix.mul_assoc]
        _ = matTr (Q * M * Q) := by rw [hPP]
        _ = matTr (Q * Q * M) := by rw [matTr_mul_comm, ← Matrix.mul_assoc]
        _ = matTr (N * M) := by rw [hQQ]
        _ = matTr (M * N) := matTr_mul_comm _ _
    rw [htr]
  have hP : frobSq P = (matTr M).re := by
    rw [frobSq_eq_tr_re, hPh, hPP]
  have hQ : frobSq Q = (matTr N).re := by
    rw [frobSq_eq_tr_re, hQh, hQQ]
  rw [← hPQ, ← hP, ← hQ]
  exact frobSq_mul_le P Q

private lemma tr_G_eq {A R : Fin 3 → Mat} {s : Fin 3 → ℝ}
    (hsum : A 0 + A 1 + A 2 = 1)
    (hAR : ∀ i, A i * R i = (s i : ℂ) • (1 : Mat))
    (hRA : ∀ i, R i * A i = (s i : ℂ) • (1 : Mat)) :
    matTr (R 0 * A 2 * R 1 * A 0 * R 2 * A 1) =
      matTr (R 0 * R 1 * R 2) -
      (s 0 : ℂ) * matTr (R 1 * R 2) -
      (s 1 : ℂ) * matTr (R 2 * R 0) -
      (s 2 : ℂ) * matTr (R 0 * R 1) +
      3 * ((s 0 : ℂ) * (s 1 : ℂ) * (s 2 : ℂ)) := by
  have hA2 : A 2 = 1 - A 0 - A 1 := by
    calc
      A 2 = (A 0 + A 1 + A 2) - A 0 - A 1 := by abel
      _ = 1 - A 0 - A 1 := by rw [hsum]
  have hA0 : A 0 = 1 - A 1 - A 2 := by
    calc
      A 0 = (A 0 + A 1 + A 2) - A 1 - A 2 := by abel
      _ = 1 - A 1 - A 2 := by rw [hsum]
  have hA1 : A 1 = 1 - A 0 - A 2 := by
    calc
      A 1 = (A 0 + A 1 + A 2) - A 0 - A 2 := by abel
      _ = 1 - A 0 - A 2 := by rw [hsum]
  have hstep1 : R 0 * A 2 * R 1 = R 0 * R 1 - (s 0 : ℂ) • R 1 - (s 1 : ℂ) • R 0 := by
    calc
      R 0 * A 2 * R 1 = R 0 * (1 - A 0 - A 1) * R 1 := by rw [hA2]
      _ = R 0 * R 1 - (R 0 * A 0) * R 1 - R 0 * (A 1 * R 1) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = R 0 * R 1 - (s 0 : ℂ) • R 1 - (s 1 : ℂ) • R 0 := by
          rw [hRA 0, hAR 1, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hstep2 : R 1 * A 0 * R 2 = R 1 * R 2 - (s 1 : ℂ) • R 2 - (s 2 : ℂ) • R 1 := by
    calc
      R 1 * A 0 * R 2 = R 1 * (1 - A 1 - A 2) * R 2 := by rw [hA0]
      _ = R 1 * R 2 - (R 1 * A 1) * R 2 - R 1 * (A 2 * R 2) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = R 1 * R 2 - (s 1 : ℂ) • R 2 - (s 2 : ℂ) • R 1 := by
          rw [hRA 1, hAR 2, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have ht1 : matTr (R 1 * A 0 * R 2 * A 1) = (s 1 : ℂ) * matTr (R 2 * A 0) := by
    calc
      matTr (R 1 * A 0 * R 2 * A 1) = matTr (A 1 * (R 1 * A 0 * R 2)) := matTr_mul_comm _ _
      _ = matTr ((A 1 * R 1) * (A 0 * R 2)) := by simp only [Matrix.mul_assoc]
      _ = (s 1 : ℂ) * matTr (A 0 * R 2) := by
          rw [hAR 1, Matrix.smul_mul, Matrix.one_mul, matTr_smul]
      _ = (s 1 : ℂ) * matTr (R 2 * A 0) := by rw [matTr_mul_comm]
  have ht2 : matTr (R 0 * A 0 * R 2 * A 1) = (s 0 : ℂ) * matTr (R 2 * A 1) := by
    rw [hRA 0, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, matTr_smul]
  have ht12 : matTr (R 2 * A 0) + matTr (R 2 * A 1) = matTr (R 2) - 3 * (s 2 : ℂ) := by
    have h1 : R 2 * A 0 + R 2 * A 1 = R 2 - R 2 * A 2 := by
      rw [← Matrix.mul_add]
      have h01 : A 0 + A 1 = 1 - A 2 := by
        calc
          A 0 + A 1 = (A 0 + A 1 + A 2) - A 2 := by abel
          _ = 1 - A 2 := by rw [hsum]
      rw [h01, Matrix.mul_sub, Matrix.mul_one]
    rw [← matTr_add, h1, matTr_sub, hRA 2, matTr_smul, matTr_one]
    ring
  have ht3 : matTr (R 0 * R 1 * R 2 * A 1) =
      matTr (R 0 * R 1 * R 2) - (s 0 : ℂ) * matTr (R 1 * R 2) - (s 2 : ℂ) * matTr (R 0 * R 1) := by
    have h1 : R 0 * R 1 * R 2 * A 1 =
        R 0 * R 1 * R 2 - R 0 * R 1 * R 2 * A 0 - R 0 * R 1 * (R 2 * A 2) := by
      rw [hA1]
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, matTr_sub, matTr_sub]
    have ha0 : matTr (R 0 * R 1 * R 2 * A 0) = (s 0 : ℂ) * matTr (R 1 * R 2) := by
      calc
        matTr (R 0 * R 1 * R 2 * A 0) = matTr (A 0 * (R 0 * R 1 * R 2)) := matTr_mul_comm _ _
        _ = matTr ((A 0 * R 0) * (R 1 * R 2)) := by simp only [Matrix.mul_assoc]
        _ = (s 0 : ℂ) * matTr (R 1 * R 2) := by
            rw [hAR 0, Matrix.smul_mul, Matrix.one_mul, matTr_smul]
    have ha2 : matTr (R 0 * R 1 * (R 2 * A 2)) = (s 2 : ℂ) * matTr (R 0 * R 1) := by
      rw [hRA 2, Matrix.mul_smul, Matrix.mul_one, matTr_smul]
    rw [ha0, ha2]
  have ht4 : matTr (R 0 * R 2 * A 1) =
      matTr (R 2 * R 0) - (s 0 : ℂ) * matTr (R 2) - (s 2 : ℂ) * matTr (R 0) := by
    have h1 : R 0 * R 2 * A 1 = R 0 * R 2 - R 0 * R 2 * A 0 - R 0 * (R 2 * A 2) := by
      rw [hA1]
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, matTr_sub, matTr_sub, matTr_mul_comm (R 0) (R 2)]
    have ha0 : matTr (R 0 * R 2 * A 0) = (s 0 : ℂ) * matTr (R 2) := by
      calc
        matTr (R 0 * R 2 * A 0) = matTr (A 0 * (R 0 * R 2)) := matTr_mul_comm _ _
        _ = matTr ((A 0 * R 0) * R 2) := by simp only [Matrix.mul_assoc]
        _ = (s 0 : ℂ) * matTr (R 2) := by
            rw [hAR 0, Matrix.smul_mul, Matrix.one_mul, matTr_smul]
    have ha2 : matTr (R 0 * (R 2 * A 2)) = (s 2 : ℂ) * matTr (R 0) := by
      rw [hRA 2, Matrix.mul_smul, Matrix.mul_one, matTr_smul]
    rw [ha0, ha2]
  have ht5 : matTr (R 0 * R 1 * A 1) = (s 1 : ℂ) * matTr (R 0) := by
    rw [Matrix.mul_assoc, hRA 1, Matrix.mul_smul, Matrix.mul_one, matTr_smul]
  have hmain : matTr (R 0 * R 1 * A 0 * R 2 * A 1) =
      matTr (R 0 * R 1 * R 2 * A 1) - (s 1 : ℂ) * matTr (R 0 * R 2 * A 1) -
      (s 2 : ℂ) * matTr (R 0 * R 1 * A 1) := by
    have h1 : R 0 * R 1 * A 0 * R 2 * A 1 =
        R 0 * (R 1 * A 0 * R 2) * A 1 := by simp only [Matrix.mul_assoc]
    rw [h1, hstep2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, matTr_sub,
      matTr_smul, Matrix.mul_assoc]
  have hfull : matTr (R 0 * A 2 * R 1 * A 0 * R 2 * A 1) =
      matTr (R 0 * R 1 * A 0 * R 2 * A 1) -
      (s 0 : ℂ) * matTr (R 1 * A 0 * R 2 * A 1) -
      (s 1 : ℂ) * matTr (R 0 * A 0 * R 2 * A 1) := by
    have h1 : R 0 * A 2 * R 1 * A 0 * R 2 * A 1 =
        (R 0 * A 2 * R 1) * (A 0 * R 2 * A 1) := by simp only [Matrix.mul_assoc]
    rw [h1, hstep1]
    simp only [Matrix.sub_mul, Matrix.smul_mul, matTr_sub, matTr_smul, Matrix.mul_assoc]
  rw [hfull, hmain, ht1, ht2, ht3, ht4, ht5]
  linear_combination -(s 0 : ℂ) * (s 1 : ℂ) * ht12

private lemma frobSq_factor_le {A R Aj Ak : Mat} {s : ℝ}
    (hR : R.PosSemidef)
    (hsum : A + Aj + Ak = 1)
    (hRA : R * A = (s : ℂ) • (1 : Mat))
    (hRtr : matTr R = ((1 + s : ℝ) : ℂ))
    {Pj Pk : Mat} (hPjh : Pj.conjTranspose = Pj) (hPj2 : Pj * Pj = Aj)
    (hPkh : Pk.conjTranspose = Pk) (hPk2 : Pk * Pk = Ak) :
    frobSq (Pj * R * Pk) ≤ (1 - 2 * s) ^ 2 / 4 := by
  rcases exists_hermitian_sqrt hR with ⟨Q, hQh, hQQ⟩
  have hsplit : Pj * R * Pk = (Pj * Q) * (Q * Pk) := by
    rw [← hQQ]
    simp only [Matrix.mul_assoc]
  have hf1 : frobSq (Pj * Q) = (matTr (R * Aj)).re := by
    rw [frobSq_eq_tr_re, Matrix.conjTranspose_mul, hQh, hPjh]
    have htr : matTr (Q * Pj * (Pj * Q)) = matTr (R * Aj) := by
      calc
        matTr (Q * Pj * (Pj * Q)) = matTr (Q * (Pj * Pj) * Q) := by simp only [Matrix.mul_assoc]
        _ = matTr (Q * Aj * Q) := by rw [hPj2]
        _ = matTr (Q * Q * Aj) := by rw [matTr_mul_comm, ← Matrix.mul_assoc]
        _ = matTr (R * Aj) := by rw [hQQ]
    rw [htr]
  have hf2 : frobSq (Q * Pk) = (matTr (R * Ak)).re := by
    rw [frobSq_eq_tr_re, Matrix.conjTranspose_mul, hQh, hPkh]
    have htr : matTr (Pk * Q * (Q * Pk)) = matTr (R * Ak) := by
      calc
        matTr (Pk * Q * (Q * Pk)) = matTr (Pk * (Q * Q) * Pk) := by simp only [Matrix.mul_assoc]
        _ = matTr (Pk * R * Pk) := by rw [hQQ]
        _ = matTr (Pk * Pk * R) := by rw [matTr_mul_comm, ← Matrix.mul_assoc]
        _ = matTr (Ak * R) := by rw [hPk2]
        _ = matTr (R * Ak) := matTr_mul_comm _ _
    rw [htr]
  have hsum_tr : (matTr (R * Aj)).re + (matTr (R * Ak)).re = 1 - 2 * s := by
    have hjk : Aj + Ak = 1 - A := by
      calc
        Aj + Ak = (A + Aj + Ak) - A := by abel
        _ = 1 - A := by rw [hsum]
    have h1 : matTr (R * Aj) + matTr (R * Ak) = matTr (R * (Aj + Ak)) := by
      rw [Matrix.mul_add, matTr_add]
    rw [hjk, Matrix.mul_sub, Matrix.mul_one, matTr_sub, hRA, matTr_smul, matTr_one, hRtr] at h1
    have h2 := congrArg Complex.re h1
    simp [Complex.mul_re] at h2
    linarith
  have hle : frobSq (Pj * R * Pk) ≤ (matTr (R * Aj)).re * (matTr (R * Ak)).re := by
    rw [hsplit, ← hf1, ← hf2]
    exact frobSq_mul_le (Pj * Q) (Q * Pk)
  have hamgm : (matTr (R * Aj)).re * (matTr (R * Ak)).re ≤ (1 - 2 * s) ^ 2 / 4 := by
    have hsq : ((matTr (R * Aj)).re + (matTr (R * Ak)).re) ^ 2 = (1 - 2 * s) ^ 2 := by
      rw [hsum_tr]
    nlinarith [sq_nonneg ((matTr (R * Aj)).re - (matTr (R * Ak)).re)]
  exact hle.trans hamgm

private lemma tr_G_re_le {A R : Fin 3 → Mat} {s : Fin 3 → ℝ}
    (hApsd : ∀ i, (A i).PosSemidef)
    (hRpsd : ∀ i, (R i).PosSemidef)
    (hsum : A 0 + A 1 + A 2 = 1)
    (hRA : ∀ i, R i * A i = (s i : ℂ) • (1 : Mat))
    (hRtr : ∀ i, matTr (R i) = ((1 + s i : ℝ) : ℂ))
    (hs : ∀ i, s i ≤ 1 / 8) :
    (matTr (R 0 * A 2 * R 1 * A 0 * R 2 * A 1)).re ≤
      (1 - 2 * s 0) * (1 - 2 * s 1) * (1 - 2 * s 2) / 8 := by
  rcases exists_hermitian_sqrt (hApsd 0) with ⟨P0, hP0h, hP02⟩
  rcases exists_hermitian_sqrt (hApsd 1) with ⟨P1, hP1h, hP12⟩
  rcases exists_hermitian_sqrt (hApsd 2) with ⟨P2, hP2h, hP22⟩
  let X0 : Mat := P1 * R 0 * P2
  let X1 : Mat := P2 * R 1 * P0
  let X2 : Mat := P0 * R 2 * P1
  have hG : matTr (R 0 * A 2 * R 1 * A 0 * R 2 * A 1) = matTr (X0 * (X1 * X2)) := by
    calc
      matTr (R 0 * A 2 * R 1 * A 0 * R 2 * A 1)
          = matTr (R 0 * (P2 * P2) * R 1 * (P0 * P0) * R 2 * (P1 * P1)) := by
              rw [hP02, hP12, hP22]
      _ = matTr (P1 * (R 0 * (P2 * P2) * R 1 * (P0 * P0) * R 2 * P1)) := by
              rw [← Matrix.mul_assoc, matTr_mul_comm]
      _ = matTr (X0 * (X1 * X2)) := by
              simp only [X0, X1, X2, Matrix.mul_assoc]
  have h0 : frobSq X0 ≤ (1 - 2 * s 0) ^ 2 / 4 :=
    frobSq_factor_le (hRpsd 0) hsum (hRA 0) (hRtr 0) hP1h hP12 hP2h hP22
  have h1 : frobSq X1 ≤ (1 - 2 * s 1) ^ 2 / 4 :=
    frobSq_factor_le (hRpsd 1) (by rw [← hsum]; abel) (hRA 1) (hRtr 1)
      hP2h hP22 hP0h hP02
  have h2 : frobSq X2 ≤ (1 - 2 * s 2) ^ 2 / 4 :=
    frobSq_factor_le (hRpsd 2) (by rw [← hsum]; abel) (hRA 2) (hRtr 2)
      hP0h hP02 hP1h hP12
  have hsq : ((matTr (R 0 * A 2 * R 1 * A 0 * R 2 * A 1)).re) ^ 2 ≤
      ((1 - 2 * s 0) * (1 - 2 * s 1) * (1 - 2 * s 2) / 8) ^ 2 := by
    rw [hG]
    have hcs := tr_mul_re_sq_le X0 (X1 * X2)
    have hsub := frobSq_mul_le X1 X2
    have h12 : frobSq X1 * frobSq X2 ≤ ((1 - 2 * s 1) ^ 2 / 4) * ((1 - 2 * s 2) ^ 2 / 4) :=
      mul_le_mul h1 h2 (frobSq_nonneg X2) (by positivity)
    have h012 : frobSq X0 * (frobSq X1 * frobSq X2) ≤
        ((1 - 2 * s 0) ^ 2 / 4) * (((1 - 2 * s 1) ^ 2 / 4) * ((1 - 2 * s 2) ^ 2 / 4)) :=
      mul_le_mul h0 h12 (mul_nonneg (frobSq_nonneg X1) (frobSq_nonneg X2)) (by positivity)
    have hchain : frobSq X0 * frobSq (X1 * X2) ≤
        ((1 - 2 * s 0) ^ 2 / 4) * (((1 - 2 * s 1) ^ 2 / 4) * ((1 - 2 * s 2) ^ 2 / 4)) :=
      (mul_le_mul_of_nonneg_left hsub (frobSq_nonneg X0)).trans h012
    have hEq :
        ((1 - 2 * s 0) ^ 2 / 4) * (((1 - 2 * s 1) ^ 2 / 4) * ((1 - 2 * s 2) ^ 2 / 4)) =
          ((1 - 2 * s 0) * (1 - 2 * s 1) * (1 - 2 * s 2) / 8) ^ 2 := by ring
    linarith
  have hm_nonneg : 0 ≤ (1 - 2 * s 0) * (1 - 2 * s 1) * (1 - 2 * s 2) / 8 := by
    have h0' : 0 ≤ 1 - 2 * s 0 := by linarith [hs 0]
    have h1' : 0 ≤ 1 - 2 * s 1 := by linarith [hs 1]
    have h2' : 0 ≤ 1 - 2 * s 2 := by linarith [hs 2]
    positivity
  nlinarith

private lemma lower_bound (A : Fin 3 → Mat) (hbal : balanced A) :
    (7 / 4 : ℝ) * productDet A ≤ lhsValue A := by
  have h0 := psd_tr_one_props (hbal.1 0).1 (hbal.1 0).2
  have h1 := psd_tr_one_props (hbal.1 1).1 (hbal.1 1).2
  have h2 := psd_tr_one_props (hbal.1 2).1 (hbal.1 2).2
  rcases h0 with ⟨q0, hq0_nn, hdet0, hq0_zero, hq0_pos⟩
  rcases h1 with ⟨q1, hq1_nn, hdet1, hq1_zero, hq1_pos⟩
  rcases h2 with ⟨q2, hq2_nn, hdet2, hq2_zero, hq2_pos⟩
  have hprod : productDet A = q0 * q1 * q2 := by
    unfold productDet
    rw [Fin.prod_univ_three, hdet0, hdet1, hdet2]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  by_cases hq_zero : q0 = 0 ∨ q1 = 0 ∨ q2 = 0
  · have hprod0 : productDet A = 0 := by
      rw [hprod]
      rcases hq_zero with rfl | rfl | rfl <;> ring
    have hlhs0 : lhsValue A = 0 := by
      unfold lhsValue
      apply mixed_zero_of_exists_zero
      rcases hq_zero with h | h | h
      · exact ⟨0, hq0_zero h⟩
      · exact ⟨1, hq1_zero h⟩
      · exact ⟨2, hq2_zero h⟩
    rw [hprod0, hlhs0]
    norm_num
  · push Not at hq_zero
    rcases hq_zero with ⟨hq0_ne, hq1_ne, hq2_ne⟩
    have hq0p : 0 < q0 := lt_of_le_of_ne hq0_nn (Ne.symm hq0_ne)
    have hq1p : 0 < q1 := lt_of_le_of_ne hq1_nn (Ne.symm hq1_ne)
    have hq2p : 0 < q2 := lt_of_le_of_ne hq2_nn (Ne.symm hq2_ne)
    rcases hq0_pos hq0p with ⟨s0, R0, hs0_nn, hs0_le, hR0_psd, hAR0, hRA0, hR0_tr, hA1A0⟩
    rcases hq1_pos hq1p with ⟨s1, R1, hs1_nn, hs1_le, hR1_psd, hAR1, hRA1, hR1_tr, hA1A1⟩
    rcases hq2_pos hq2p with ⟨s2, R2, hs2_nn, hs2_le, hR2_psd, hAR2, hRA2, hR2_tr, hA1A2⟩
    let q : Fin 3 → ℝ
      | ⟨0, _⟩ => q0
      | ⟨1, _⟩ => q1
      | ⟨2, _⟩ => q2
    let s : Fin 3 → ℝ
      | ⟨0, _⟩ => s0
      | ⟨1, _⟩ => s1
      | ⟨2, _⟩ => s2
    let R : Fin 3 → Mat
      | ⟨0, _⟩ => R0
      | ⟨1, _⟩ => R1
      | ⟨2, _⟩ => R2
    have hRpsd : ∀ i, (R i).PosSemidef := by
      intro i; fin_cases i <;> assumption
    have hRherm : ∀ i, (R i).conjTranspose = R i := fun i => (hRpsd i).isHermitian
    have hAR : ∀ i, A i * R i = (s i : ℂ) • (1 : Mat) := by
      intro i; fin_cases i <;> assumption
    have hRA : ∀ i, R i * A i = (s i : ℂ) • (1 : Mat) := by
      intro i; fin_cases i <;> assumption
    have hRtr : ∀ i, matTr (R i) = ((1 + s i : ℝ) : ℂ) := by
      intro i; fin_cases i <;> assumption
    have hs_le : ∀ i, s i ≤ 1 / 8 := by
      intro i; fin_cases i <;> assumption
    have hsumA : A 0 + A 1 + A 2 = 1 := by
      have h := hbal.2
      rw [Fin.sum_univ_three] at h
      exact h
    have hlhs : lhsValue A = (q0 * q1 * q2) *
        (2 * ((1 + s0) * (1 + s1) * (1 + s2) - (matTr (R0 * R1 * R2)).re)) := by
      have hfun : (fun i : Fin 3 => A i * (1 - A i)) =
          fun i : Fin 3 => (q i : ℂ) • (((1 + s i : ℝ) : ℂ) • (1 : Mat) - R i) := by
        funext i
        fin_cases i
        · exact hA1A0
        · exact hA1A1
        · exact hA1A2
      unfold lhsValue
      rw [hfun, mixed_smul, mixed_sub_eq hRherm hRtr]
    have hGeq : (matTr (R0 * A 2 * R1 * A 0 * R2 * A 1)).re =
        (matTr (R0 * R1 * R2)).re -
        s0 * (matTr (R1 * R2)).re - s1 * (matTr (R2 * R0)).re - s2 * (matTr (R0 * R1)).re +
        3 * (s0 * s1 * s2) := by
      have h := congrArg Complex.re (tr_G_eq hsumA hAR hRA)
      simpa [R, s, Complex.re_ofReal_mul] using h
    have hGle : (matTr (R0 * A 2 * R1 * A 0 * R2 * A 1)).re ≤
        (1 - 2 * s0) * (1 - 2 * s1) * (1 - 2 * s2) / 8 := by
      simpa [R, s] using tr_G_re_le (fun i => (hbal.1 i).1) hRpsd hsumA hRA hRtr hs_le
    have hH0 : (matTr (R1 * R2)).re ≤ (1 + s1) * (1 + s2) := by
      have h := tr_psd_mul_le hR1_psd hR2_psd
      rw [hR1_tr, hR2_tr, Complex.ofReal_re, Complex.ofReal_re] at h
      exact h
    have hH1 : (matTr (R2 * R0)).re ≤ (1 + s2) * (1 + s0) := by
      have h := tr_psd_mul_le hR2_psd hR0_psd
      rw [hR2_tr, hR0_tr, Complex.ofReal_re, Complex.ofReal_re] at h
      exact h
    have hH2 : (matTr (R0 * R1)).re ≤ (1 + s0) * (1 + s1) := by
      have h := tr_psd_mul_le hR0_psd hR1_psd
      rw [hR0_tr, hR1_tr, Complex.ofReal_re, Complex.ofReal_re] at h
      exact h
    have hratio : (7 / 4 : ℝ) ≤
        2 * ((1 + s0) * (1 + s1) * (1 + s2) - (matTr (R0 * R1 * R2)).re) := by
      have ht_le : (matTr (R0 * R1 * R2)).re ≤
          (1 - 2 * s0) * (1 - 2 * s1) * (1 - 2 * s2) / 8 +
          s0 * ((1 + s1) * (1 + s2)) + s1 * ((1 + s2) * (1 + s0)) + s2 * ((1 + s0) * (1 + s1)) -
          3 * (s0 * s1 * s2) := by
        nlinarith [mul_le_mul_of_nonneg_left hH0 hs0_nn,
          mul_le_mul_of_nonneg_left hH1 hs1_nn,
          mul_le_mul_of_nonneg_left hH2 hs2_nn]
      have hT : 8 * (s0 * s1 + s1 * s2 + s2 * s0) ≤ s0 + s1 + s2 := by nlinarith
      have hP : 0 ≤ s0 * s1 * s2 := by positivity
      linarith
    rw [hprod, hlhs]
    have hq_prod_nn : 0 ≤ q0 * q1 * q2 := by positivity
    nlinarith

private noncomputable def sharpB (h : ℝ) : Fin 3 → Mat :=
  let d : ℝ := h + 2
  let r : ℝ := Real.sqrt (2 * h + 1)
  ![Matrix.of ![![((h / d : ℝ) : ℂ), ((1 / d : ℝ) : ℂ), ((1 / d : ℝ) : ℂ)],
                ![0, ((r / d : ℝ) : ℂ), ((-r / d : ℝ) : ℂ)],
                ![0, 0, 0]],
    Matrix.of ![![((1 / d : ℝ) : ℂ), ((h / d : ℝ) : ℂ), ((1 / d : ℝ) : ℂ)],
                ![((-r / d : ℝ) : ℂ), 0, ((r / d : ℝ) : ℂ)],
                ![0, 0, 0]],
    Matrix.of ![![((1 / d : ℝ) : ℂ), ((1 / d : ℝ) : ℂ), ((h / d : ℝ) : ℂ)],
                ![((r / d : ℝ) : ℂ), ((-r / d : ℝ) : ℂ), 0],
                ![0, 0, 0]]]

private noncomputable def sharpA (h : ℝ) (k : Fin 3) : Mat :=
  (sharpB h k).conjTranspose * sharpB h k

private noncomputable def sharpR (h : ℝ) : Fin 3 → Mat :=
  let m : ℝ := 2 * h ^ 2 + 4
  ![Matrix.of ![![((4 / m : ℝ) : ℂ), ((-2 * h / m : ℝ) : ℂ), ((-2 * h / m : ℝ) : ℂ)],
                ![((-2 * h / m : ℝ) : ℂ), ((h ^ 2 / m : ℝ) : ℂ), ((h ^ 2 / m : ℝ) : ℂ)],
                ![((-2 * h / m : ℝ) : ℂ), ((h ^ 2 / m : ℝ) : ℂ), ((h ^ 2 / m : ℝ) : ℂ)]],
    Matrix.of ![![((h ^ 2 / m : ℝ) : ℂ), ((-2 * h / m : ℝ) : ℂ), ((h ^ 2 / m : ℝ) : ℂ)],
                ![((-2 * h / m : ℝ) : ℂ), ((4 / m : ℝ) : ℂ), ((-2 * h / m : ℝ) : ℂ)],
                ![((h ^ 2 / m : ℝ) : ℂ), ((-2 * h / m : ℝ) : ℂ), ((h ^ 2 / m : ℝ) : ℂ)]],
    Matrix.of ![![((h ^ 2 / m : ℝ) : ℂ), ((h ^ 2 / m : ℝ) : ℂ), ((-2 * h / m : ℝ) : ℂ)],
                ![((h ^ 2 / m : ℝ) : ℂ), ((h ^ 2 / m : ℝ) : ℂ), ((-2 * h / m : ℝ) : ℂ)],
                ![((-2 * h / m : ℝ) : ℂ), ((-2 * h / m : ℝ) : ℂ), ((4 / m : ℝ) : ℂ)]]]

private lemma sharpA_eq_0 {h : ℝ} (hh : 5 ≤ h) :
    sharpA h 0 =
      let d2 : ℝ := (h + 2) ^ 2
      Matrix.of ![![((h ^ 2 / d2 : ℝ) : ℂ), ((h / d2 : ℝ) : ℂ), ((h / d2 : ℝ) : ℂ)],
                  ![((h / d2 : ℝ) : ℂ), (((2 * h + 2) / d2 : ℝ) : ℂ), ((-2 * h / d2 : ℝ) : ℂ)],
                  ![((h / d2 : ℝ) : ℂ), ((-2 * h / d2 : ℝ) : ℂ), (((2 * h + 2) / d2 : ℝ) : ℂ)]] := by
  have hdC : (h : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : h + 2 ≠ 0)
  have hmulC : ((Real.sqrt (2 * h + 1) : ℝ) : ℂ) * ((Real.sqrt (2 * h + 1) : ℝ) : ℂ) = 2 * (h : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast
    ring
  have hr2C : ((Real.sqrt (2 * h + 1) : ℝ) : ℂ) ^ 2 = 2 * (h : ℂ) + 1 := by
    rw [sq]; exact hmulC
  apply mat_ext3 <;>
    (simp [sharpA, sharpB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Complex.star_def, map_div₀, map_add, map_neg, map_mul, map_ofNat, Complex.conj_ofReal]
     try field_simp [hdC]
     try simp only [hmulC, hr2C]
     try ring)

private lemma sharpA_eq_1 {h : ℝ} (hh : 5 ≤ h) :
    sharpA h 1 =
      let d2 : ℝ := (h + 2) ^ 2
      Matrix.of ![![(((2 * h + 2) / d2 : ℝ) : ℂ), ((h / d2 : ℝ) : ℂ), ((-2 * h / d2 : ℝ) : ℂ)],
                  ![((h / d2 : ℝ) : ℂ), ((h ^ 2 / d2 : ℝ) : ℂ), ((h / d2 : ℝ) : ℂ)],
                  ![((-2 * h / d2 : ℝ) : ℂ), ((h / d2 : ℝ) : ℂ), (((2 * h + 2) / d2 : ℝ) : ℂ)]] := by
  have hdC : (h : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : h + 2 ≠ 0)
  have hmulC : ((Real.sqrt (2 * h + 1) : ℝ) : ℂ) * ((Real.sqrt (2 * h + 1) : ℝ) : ℂ) = 2 * (h : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast
    ring
  have hr2C : ((Real.sqrt (2 * h + 1) : ℝ) : ℂ) ^ 2 = 2 * (h : ℂ) + 1 := by
    rw [sq]; exact hmulC
  apply mat_ext3 <;>
    (simp [sharpA, sharpB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Complex.star_def, map_div₀, map_add, map_neg, map_mul, map_ofNat, Complex.conj_ofReal]
     try field_simp [hdC]
     try simp only [hmulC, hr2C]
     try ring)

private lemma sharpA_eq_2 {h : ℝ} (hh : 5 ≤ h) :
    sharpA h 2 =
      let d2 : ℝ := (h + 2) ^ 2
      Matrix.of ![![(((2 * h + 2) / d2 : ℝ) : ℂ), ((-2 * h / d2 : ℝ) : ℂ), ((h / d2 : ℝ) : ℂ)],
                  ![((-2 * h / d2 : ℝ) : ℂ), (((2 * h + 2) / d2 : ℝ) : ℂ), ((h / d2 : ℝ) : ℂ)],
                  ![((h / d2 : ℝ) : ℂ), ((h / d2 : ℝ) : ℂ), ((h ^ 2 / d2 : ℝ) : ℂ)]] := by
  have hdC : (h : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : h + 2 ≠ 0)
  have hmulC : ((Real.sqrt (2 * h + 1) : ℝ) : ℂ) * ((Real.sqrt (2 * h + 1) : ℝ) : ℂ) = 2 * (h : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    push_cast
    ring
  have hr2C : ((Real.sqrt (2 * h + 1) : ℝ) : ℂ) ^ 2 = 2 * (h : ℂ) + 1 := by
    rw [sq]; exact hmulC
  apply mat_ext3 <;>
    (simp [sharpA, sharpB, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Complex.star_def, map_div₀, map_add, map_neg, map_mul, map_ofNat, Complex.conj_ofReal]
     try field_simp [hdC]
     try simp only [hmulC, hr2C]
     try ring)

private lemma sharpA_balanced {h : ℝ} (hh : 5 ≤ h) : balanced (sharpA h) := by
  have hdC : (h : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : h + 2 ≠ 0)
  refine ⟨fun k => ⟨Matrix.posSemidef_conjTranspose_mul_self (sharpB h k), ?_⟩, ?_⟩
  · change matTr (sharpA h k) = 1
    rcases fin3_cases k with rfl | rfl | rfl
    · rw [sharpA_eq_0 hh]
      simp [matTr, Fin.sum_univ_three]
      field_simp [hdC]; ring
    · rw [sharpA_eq_1 hh]
      simp [matTr, Fin.sum_univ_three]
      field_simp [hdC]; ring
    · rw [sharpA_eq_2 hh]
      simp [matTr, Fin.sum_univ_three]
      field_simp [hdC]; ring
  · rw [Fin.sum_univ_three, sharpA_eq_0 hh, sharpA_eq_1 hh, sharpA_eq_2 hh]
    apply mat_ext3 <;>
      (simp [Matrix.one_apply]
       field_simp [hdC]; ring)

private lemma sharpA_det_one_sub {h : ℝ} (hh : 5 ≤ h) (k : Fin 3) :
    (1 - sharpA h k).det = (((h ^ 2 + 2) * (4 * h + 2) / (h + 2) ^ 4 : ℝ) : ℂ) := by
  have hdC : (h : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : h + 2 ≠ 0)
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [sharpA_eq_0 hh]
    simp [Matrix.det_fin_three, Matrix.one_apply]
    field_simp [hdC]; ring
  · rw [sharpA_eq_1 hh]
    simp [Matrix.det_fin_three, Matrix.one_apply]
    field_simp [hdC]; ring
  · rw [sharpA_eq_2 hh]
    simp [Matrix.det_fin_three, Matrix.one_apply]
    field_simp [hdC]; ring

private lemma sharpA_mul_one_sub {h : ℝ} (hh : 5 ≤ h) (k : Fin 3) :
    sharpA h k * (1 - sharpA h k) =
      (((h ^ 2 + 2) * (4 * h + 2) / (h + 2) ^ 4 : ℝ) : ℂ) • ((1 : Mat) - sharpR h k) := by
  have hdC : (h : ℂ) + 2 ≠ 0 := by exact_mod_cast (by linarith : h + 2 ≠ 0)
  have hmC : 2 * (h : ℂ) ^ 2 + 4 ≠ 0 := by exact_mod_cast (by nlinarith : 2 * h ^ 2 + 4 ≠ 0)
  rcases fin3_cases k with rfl | rfl | rfl
  · rw [sharpA_eq_0 hh]
    apply mat_ext3 <;>
      (simp [sharpR, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
       field_simp [hdC, hmC]; ring)
  · rw [sharpA_eq_1 hh]
    apply mat_ext3 <;>
      (simp [sharpR, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
       field_simp [hdC, hmC]; ring)
  · rw [sharpA_eq_2 hh]
    apply mat_ext3 <;>
      (simp [sharpR, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
       field_simp [hdC, hmC]; ring)

private lemma sharpR_props {h : ℝ} (hh : 5 ≤ h) :
    (∀ k, (sharpR h k).conjTranspose = sharpR h k) ∧
    (∀ k, matTr (sharpR h k) = 1) ∧
    matTr (sharpR h 0 * sharpR h 1 * sharpR h 2) =
      (((h ^ 2 - 4 * h) / (2 * h ^ 2 + 4)) ^ 3 : ℝ) := by
  have hmC : 2 * (h : ℂ) ^ 2 + 4 ≠ 0 := by exact_mod_cast (by nlinarith : 2 * h ^ 2 + 4 ≠ 0)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      (apply mat_ext3 <;>
        simp [sharpR, Matrix.conjTranspose_apply, Complex.star_def])
  · intro k
    rcases fin3_cases k with rfl | rfl | rfl <;>
      (simp [sharpR, matTr, Fin.sum_univ_three]
       field_simp [hmC]; ring)
  · simp [sharpR, matTr, Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [hmC]; ring

private lemma sharp_upper_bound (c : ℝ) (hc : 7 / 4 < c) :
    ∃ A : Fin 3 → Mat, balanced A ∧ 0 < productDet A ∧ lhsValue A < c * productDet A := by
  set h : ℝ := max 5 (5 / (c - 7 / 4))
  have hh : 5 ≤ h := le_max_left _ _
  have hh_c : 5 / (c - 7 / 4) ≤ h := le_max_right _ _
  have hpos : 0 < h := by linarith
  set q : ℝ := (h ^ 2 + 2) * (4 * h + 2) / (h + 2) ^ 4
  have hq_pos : 0 < q := by
    have h1 : 0 < h ^ 2 + 2 := by positivity
    have h2 : 0 < 4 * h + 2 := by linarith
    have h3 : 0 < (h + 2) ^ 4 := by positivity
    positivity
  refine ⟨sharpA h, sharpA_balanced hh, ?_, ?_⟩
  · have hprod : productDet (sharpA h) = q ^ 3 := by
      unfold productDet
      rw [Fin.prod_univ_three, sharpA_det_one_sub hh 0, sharpA_det_one_sub hh 1,
        sharpA_det_one_sub hh 2]
      norm_cast
      ring
    rw [hprod]
    positivity
  · have hprod : productDet (sharpA h) = q ^ 3 := by
      unfold productDet
      rw [Fin.prod_univ_three, sharpA_det_one_sub hh 0, sharpA_det_one_sub hh 1,
        sharpA_det_one_sub hh 2]
      norm_cast
      ring
    rcases sharpR_props hh with ⟨hRherm, hRtr, hR3⟩
    have hlhs : lhsValue (sharpA h) =
        q ^ 3 * (2 - 2 * ((h ^ 2 - 4 * h) / (2 * h ^ 2 + 4)) ^ 3) := by
      have hfun : (fun k : Fin 3 => sharpA h k * (1 - sharpA h k)) =
          fun k : Fin 3 => (q : ℂ) • (((1 : ℝ) : ℂ) • (1 : Mat) - sharpR h k) := by
        funext k
        simpa [q] using sharpA_mul_one_sub hh k
      unfold lhsValue
      rw [hfun, mixed_smul (fun _ => q), mixed_sub_eq (c := fun _ => (1 : ℝ)) hRherm (by simpa using hRtr),
        hR3, Complex.ofReal_re]
      ring
    rw [hprod, hlhs]
    have hlt : 2 - 2 * ((h ^ 2 - 4 * h) / (2 * h ^ 2 + 4)) ^ 3 < c := by
      set δ : ℝ := (2 * h + 1) / (h ^ 2 + 2)
      have hden : 0 < h ^ 2 + 2 := by positivity
      have hden2 : 2 * h ^ 2 + 4 ≠ 0 := by positivity
      have hhalf : (h ^ 2 - 4 * h) / (2 * h ^ 2 + 4) = 1 / 2 - δ := by
        dsimp [δ]
        field_simp [ne_of_gt hden, hden2]
        ring
      have hδ_nn : 0 ≤ δ := by positivity
      have hδ_le : δ ≤ 1 / 2 := by
        rw [div_le_iff₀ hden]
        nlinarith
      have hpoly : 2 - 2 * (1 / 2 - δ) ^ 3 - 7 / 4 ≤ 3 / 2 * δ := by
        have h1 : 2 - 2 * (1 / 2 - δ) ^ 3 - 7 / 4 = 3 / 2 * δ - δ ^ 2 * (3 - 2 * δ) := by ring
        have h2 : 0 ≤ δ ^ 2 * (3 - 2 * δ) := by nlinarith [sq_nonneg δ]
        linarith
      have hδ_bound : 3 / 2 * δ < 5 / h := by
        have h1 : 3 * (2 * h + 1) / (2 * (h ^ 2 + 2)) < 5 / h := by
          rw [div_lt_div_iff₀ (by positivity) hpos]
          nlinarith
        have h2 : 3 / 2 * δ = 3 * (2 * h + 1) / (2 * (h ^ 2 + 2)) := by
          dsimp [δ]
          rw [mul_div_mul_comm]
        linarith
      have h5h : 5 / h ≤ c - 7 / 4 := by
        rw [div_le_iff₀ hpos]
        have h1 : 5 ≤ h * (c - 7 / 4) := (div_le_iff₀ (by linarith)).mp hh_c
        linarith
      rw [hhalf]
      linarith
    have hq3_pos : 0 < q ^ 3 := by positivity
    nlinarith

theorem solution :
    (∀ A : Fin 3 → Mat, balanced A → (7/4 : ℝ) * productDet A ≤ lhsValue A) ∧
    ∀ c : ℝ, 7/4 < c → ∃ A : Fin 3 → Mat, balanced A ∧
      0 < productDet A ∧ lhsValue A < c * productDet A :=
  ⟨lower_bound, sharp_upper_bound⟩
