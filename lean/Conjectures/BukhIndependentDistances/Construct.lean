import Conjectures.BukhIndependentDistances.Signs
import Conjectures.BukhIndependentDistances.Field

/-!
# Bukh independent distances: the concrete construction

Section 2 of `finite.md`: the roots of unity `ζ_u`, the heights `c_t = √(1 - (t/m)^2)`, the
number field lattice realizing multiplication by `ζ_u` and `i c_t ζ_u`, and the choice of all
parameters so that the hypotheses `Setup.Good` of the lattice obstruction hold.
-/

namespace BukhIndependentDistances

open Complex Finset

/-- The root of unity `ζ_u = e(u / n)`. -/
noncomputable def zeta (n u : ℕ) : ℂ := e ((u : ℝ) / n)

/-- The height factor `c_t = √(1 - (t/m)^2)`. -/
noncomputable def cc (m t : ℕ) : ℝ := Real.sqrt (1 - ((t : ℝ) / m) ^ 2)

lemma norm_zeta (n u : ℕ) : ‖zeta n u‖ = 1 := norm_e _

lemma zeta_integral (n u : ℕ) (hn : 0 < n) : IsIntegral ℚ (zeta n u) := by
  have h : zeta n u ^ n = 1 := by
    unfold zeta; rw [← e_nat_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have : (n : ℝ) * ((u : ℝ) / n) = ((u : ℤ) : ℝ) := by push_cast; field_simp
    rw [this, e_int]
  exact IsIntegral.of_pow hn (h ▸ isIntegral_one)

lemma zeta_inj (n : ℕ) (u u' : Fin n) (h : zeta n u = zeta n u') : u = u' := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have h1 : e ((u : ℝ) / n - (u' : ℝ) / n) = 1 := by
    rw [e_sub]; unfold zeta at h; rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e]
    simp
  obtain ⟨z, hz⟩ := (e_eq_one_iff _).1 h1
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : ((u : ℕ) : ℤ) - ((u' : ℕ) : ℤ) = z * n := by
    have : ((u : ℕ) : ℝ) - ((u' : ℕ) : ℝ) = z * n := by
      rw [← sub_div] at hz; field_simp at hz; linarith
    exact_mod_cast this
  have hu := u.isLt
  have hu' := u'.isLt
  have hz0 : z = 0 := by
    rcases lt_trichotomy z 0 with hz0 | hz0 | hz0
    · have : z * (n : ℤ) ≤ -(n : ℤ) := by nlinarith
      omega
    · exact hz0
    · have : z * (n : ℤ) ≥ (n : ℤ) := by nlinarith
      omega
  subst hz0
  exact Fin.ext (by omega)

lemma cc_sq (m t : ℕ) (hm : 0 < m) (ht : t ≤ m) : cc m t ^ 2 = 1 - ((t : ℝ) / m) ^ 2 := by
  unfold cc
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (t : ℝ) / m ≤ 1 := by rw [div_le_one hmr]; exact_mod_cast ht
  have h2 : ((t : ℝ) / m) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h1
  exact Real.sq_sqrt (by linarith)

lemma cc_inj (m t t' : ℕ) (hm : 0 < m) (ht : t ≤ m) (ht' : t' ≤ m) (h : cc m t = cc m t') :
    t = t' := by
  have h1 := cc_sq m t hm ht
  have h2 := cc_sq m t' hm ht'
  rw [h] at h1
  have h3 : ((t : ℝ) / m) ^ 2 = ((t' : ℝ) / m) ^ 2 := by linarith
  have h4 : (t : ℝ) / m = (t' : ℝ) / m :=
    (sq_eq_sq₀ (by positivity) (by positivity)).1 h3
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have : (t : ℝ) = t' := by field_simp at h4; exact h4
  exact_mod_cast this

lemma cc_integral (m t : ℕ) (hm : 0 < m) (ht : t ≤ m) : IsIntegral ℚ ((cc m t : ℂ)) := by
  have h : ((cc m t : ℂ)) ^ 2 = algebraMap ℚ ℂ (1 - ((t : ℚ) / m) ^ 2) := by
    rw [← Complex.ofReal_pow, cc_sq m t hm ht]
    simp
  exact IsIntegral.of_pow two_pos (h ▸ isIntegral_algebraMap)

lemma I_integral : IsIntegral ℚ Complex.I := by
  have h : Complex.I ^ 2 = algebraMap ℚ ℂ (-1) := by simp
  exact IsIntegral.of_pow two_pos (h ▸ isIntegral_algebraMap)


/-- The algebraic numbers of the construction. -/
noncomputable def Zset (nU m : ℕ) : Finset ℂ :=
  (Finset.univ : Finset (Fin nU)).image (fun u : Fin nU => zeta nU u) ∪
    (Finset.univ : Finset (Fin m × Fin nU)).image
      (fun w : Fin m × Fin nU => Complex.I * (cc m w.1 : ℂ) * zeta nU w.2)

lemma Zset_integral (nU m : ℕ) (hnU : 0 < nU) (hm : 0 < m) :
    ∀ z ∈ Zset nU m, IsIntegral ℚ z := by
  intro z hz
  unfold Zset at hz
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hz
  rcases hz with ⟨u, _, rfl⟩ | ⟨w, _, rfl⟩
  · exact zeta_integral _ _ hnU
  · exact (I_integral.mul (cc_integral m w.1 hm w.1.isLt.le)).mul (zeta_integral _ _ hnU)

variable {d : ℕ}

lemma entry_le (F : Finset (Mat d)) (B : Mat d) (hB : B ∈ F) (k l : Fin d) :
    |(B k l : ℝ)| + |(adjZ B k l : ℝ)| ≤
      ∑ B ∈ F, ∑ k, ∑ l, (|(B k l : ℝ)| + |(adjZ B k l : ℝ)|) := by
  calc |(B k l : ℝ)| + |(adjZ B k l : ℝ)| ≤ ∑ l, (|(B k l : ℝ)| + |(adjZ B k l : ℝ)|) :=
        Finset.single_le_sum (f := fun l => |(B k l : ℝ)| + |(adjZ B k l : ℝ)|)
          (fun _ _ => by positivity) (Finset.mem_univ l)
    _ ≤ ∑ k, ∑ l, (|(B k l : ℝ)| + |(adjZ B k l : ℝ)|) :=
        Finset.single_le_sum (f := fun k => ∑ l, (|(B k l : ℝ)| + |(adjZ B k l : ℝ)|))
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (Finset.mem_univ k)
    _ ≤ _ := Finset.single_le_sum
          (f := fun B : Mat d => ∑ k, ∑ l, (|(B k l : ℝ)| + |(adjZ B k l : ℝ)|))
          (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
          hB

lemma natAbs_hgt_lt {m : ℕ} (p p' : Fin m) : (hgt p p').natAbs < m := by
  have hp := p.isLt
  have hp' := p'.isLt
  unfold hgt
  rcases Int.natAbs_eq ((p : ℤ) - p') with h | h <;> omega

/-- **Construction.** For every number of colours `q ≥ 1`, the parameters of `finite.md`
satisfy all hypotheses of the lattice obstruction, and the matrices realize multiplication by
`C ζ_u` and `C i c_t ζ_u` in a number field lattice. -/
theorem construct (q : ℕ) (hq : 0 < q) :
    ∃ (d : ℕ) (S : Setup d) (H a0 : ℝ) (bv : Fin d → ℂ) (C : ℕ),
      0 < d ∧ S.Good H a0 ∧
      ((2 * S.ε + Real.sqrt (2 / S.m + S.ε)) * S.J + 4) * (4 * q) ≤ S.J ∧
      Odd (S.J * S.N ^ d) ∧ 0 < C ∧ (∀ x, emb bv x = 0 → x = 0) ∧
      (∀ u, Realizes bv (S.Au u) ((C : ℂ) * zeta S.nU u)) ∧
      ∀ (n : ℤ) (u : Fin S.nU), n.natAbs < S.m →
        Realizes bv (S.Ac n u) ((C : ℂ) * (Complex.I * (cc S.m n.natAbs : ℂ) * zeta S.nU u)) := by
  classical
  set R : ℕ := 100 * q with hR
  have hRpos : 0 < R := by omega
  set nU : ℕ := 2 * R ^ 4 with hnU
  set m : ℕ := 2 * R ^ 2 with hm
  have hnUpos : 0 < nU := by positivity
  have hmpos : 0 < m := by positivity
  obtain ⟨d, bv, C, A, hd, hC, hinj, hreal⟩ := field_lattice (Zset nU m) (Zset_integral nU m hnUpos hmpos)
  set Au : Fin nU → Mat d := fun u => A (zeta nU u) with hAu
  set Ac : ℤ → Fin nU → Mat d := fun n u => A (Complex.I * (cc m n.natAbs : ℂ) * zeta nU u) with hAc
  have hRu : ∀ u, Realizes bv (Au u) ((C : ℂ) * zeta nU u) := fun u =>
    hreal _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
  have hRc : ∀ (n : ℤ) (u : Fin nU), n.natAbs < m →
      Realizes bv (Ac n u) ((C : ℂ) * (Complex.I * (cc m n.natAbs : ℂ) * zeta nU u)) := by
    intro n u hn
    refine hreal _ (Finset.mem_union_right _ ?_)
    rw [Finset.mem_image]
    exact ⟨(⟨n.natAbs, hn⟩, u), Finset.mem_univ _, rfl⟩
  set ε : ℝ := 1 / (R : ℝ) ^ 2 with hε
  set K : ℝ := (R : ℝ) ^ 4 with hK
  set S0 : Setup d := ⟨nU, m, 1, 1, 1, Au, Ac, ε, K⟩ with hS0
  -- nonsingular difference matrices
  have hdet0 : ∀ B ∈ S0.famB, B.det ≠ 0 := by
    intro B hB
    have hC0 : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    unfold Setup.famB at hB
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hB
    rcases hB with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [Finset.mem_filter] at hw
      refine det_ne_zero_of_realizes hinj ((hRu w.1).sub (hRu w.2)) ?_
      rw [← mul_sub]
      refine mul_ne_zero hC0 (sub_ne_zero.2 (fun h => hw.2 (zeta_inj _ _ _ h)))
    · rw [Finset.mem_filter] at hw
      obtain ⟨p, p', r, r', u, u'⟩ := w
      simp only at hw
      have h1 := natAbs_hgt_lt p p'
      have h2 := natAbs_hgt_lt r r'
      refine det_ne_zero_of_realizes hinj
        (((hRc _ u h1).sub (hRc _ u h2)).sub ((hRc _ u' h1).sub (hRc _ u' h2))) ?_
      have : (C : ℂ) * (Complex.I * (cc m (hgt p p').natAbs : ℂ) * zeta nU u) -
          (C : ℂ) * (Complex.I * (cc m (hgt r r').natAbs : ℂ) * zeta nU u) -
          ((C : ℂ) * (Complex.I * (cc m (hgt p p').natAbs : ℂ) * zeta nU u') -
          (C : ℂ) * (Complex.I * (cc m (hgt r r').natAbs : ℂ) * zeta nU u')) =
          (C : ℂ) * Complex.I * (((cc m (hgt p p').natAbs - cc m (hgt r r').natAbs : ℝ) : ℂ) *
            (zeta nU u - zeta nU u')) := by push_cast; ring
      rw [this]
      refine mul_ne_zero (mul_ne_zero hC0 Complex.I_ne_zero) (mul_ne_zero ?_ ?_)
      · rw [Complex.ofReal_ne_zero, sub_ne_zero]
        exact fun h => hw.2.1 (cc_inj m _ _ hmpos h1.le h2.le h)
      · exact sub_ne_zero.2 (fun h => hw.2.2 (zeta_inj _ _ _ h))
  set H : ℝ := ∑ B ∈ S0.famA ∪ S0.famB, ∑ k, ∑ l, (|(B k l : ℝ)| + |(adjZ B k l : ℝ)|) with hH
  have hH0 : 0 ≤ H := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
  have hEnt : ∀ B ∈ S0.famA ∪ S0.famB, ∀ k l, |(B k l : ℝ)| ≤ H ∧ |(adjZ B k l : ℝ)| ≤ H := by
    intro B hB k l
    have := entry_le _ B hB k l
    exact ⟨by linarith [abs_nonneg (adjZ B k l : ℝ)], by linarith [abs_nonneg (B k l : ℝ)]⟩
  have hRr : (100 : ℝ) ≤ R := by
    have : 100 ≤ R := by omega
    exact_mod_cast this
  have hεpos : 0 < ε := by positivity
  set a0 : ℝ := ε / (8 * (d * d * H + 1)) with ha0
  have ha0pos : 0 < a0 := by positivity
  set P0 : ℤ := ∏ B ∈ S0.famB, B.det with hP0
  have hP0ne : P0 ≠ 0 := Finset.prod_ne_zero_iff.2 hdet0
  set M : ℕ := ⌈d * H * K / a0⌉₊ + 1 with hM
  set L : ℕ := P0.natAbs * M with hL
  have hP0abs : 1 ≤ P0.natAbs := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 hP0ne)
  have hML : M ≤ L := Nat.le_mul_of_pos_left M hP0abs
  set J : ℕ := R + 1 with hJ
  set X : ℝ := 2 * (d * H) * (L : ℝ) ^ J * (d * H * K) with hX
  set N : ℕ := 2 * ⌈X⌉₊ + 1 with hN
  refine ⟨d, ⟨nU, m, L, N, J, Au, Ac, ε, K⟩, H, a0, bv, C, hd, ?_, ?_, ?_, hC, hinj, hRu, hRc⟩
  · have hfA : Setup.famA ⟨nU, m, L, N, J, Au, Ac, ε, K⟩ = S0.famA := rfl
    have hfB : Setup.famB ⟨nU, m, L, N, J, Au, Ac, ε, K⟩ = S0.famB := rfl
    refine
      { nU_pos := hnUpos
        m_pos := hmpos
        N_pos := by simp only [hN]; omega
        L_pos := le_trans (by omega) hML
        K_pos := by positivity
        ε_nonneg := hεpos.le
        ε_le := ?_
        a0_pos := ha0pos
        cancel := ?_
        hA := fun B hB k l => (hEnt B (Finset.mem_union_left _ (hfA ▸ hB)) k l).1
        hBadj := fun B hB k l => (hEnt B (Finset.mem_union_right _ (hfB ▸ hB)) k l).2
        hBent := fun B hB k l => (hEnt B (Finset.mem_union_right _ (hfB ▸ hB)) k l).1
        hdet := fun B hB => ⟨hdet0 B (hfB ▸ hB), ?_⟩
        hsmall := ?_
        hLa := ?_
        hNbig := ?_ }
    · show ε ≤ 1 / 2
      rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    · show 1 / ((nU : ℕ) : ℝ) + 1 / (2 * K) ≤ ε ^ 2
      apply le_of_eq
      rw [hnU, hK, hε]; push_cast
      have : (R : ℝ) ≠ 0 := by positivity
      field_simp; ring
    · show B.det ∣ ((L : ℕ) : ℤ)
      rw [hL, Nat.cast_mul, Int.natCast_natAbs]
      exact Dvd.dvd.mul_right ((dvd_abs _ _).2 (Finset.dvd_prod_of_mem _ (hfB ▸ hB))) _
    · show 2 * Real.pi * (d * d * H * a0) ≤ ε
      have hD : 0 ≤ (d : ℝ) * d * H := by positivity
      have h8 : 8 * ((d : ℝ) * d * H + 1) * a0 = ε := by
        rw [ha0]; field_simp
      have hpi := Real.pi_le_four
      nlinarith [mul_nonneg (mul_nonneg hD ha0pos.le) (sub_nonneg.2 hpi)]
    · show (d : ℝ) * H * K < (L : ℝ) * a0
      have h1 : d * H * K / a0 ≤ (⌈d * H * K / a0⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((M : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hML
      have h3 : ((M : ℕ) : ℝ) = (⌈d * H * K / a0⌉₊ : ℝ) + 1 := by rw [hM]; push_cast; ring
      have h4 : d * H * K / a0 * a0 = d * H * K := div_mul_cancel₀ _ ha0pos.ne'
      nlinarith
    · show X < ((N : ℕ) : ℝ)
      have hX0 : 0 ≤ X := by positivity
      have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil _
      rw [hN]; push_cast; linarith
  · show ((2 * ε + Real.sqrt (2 / ((m : ℕ) : ℝ) + ε)) * ((J : ℕ) : ℝ) + 4) * (4 * q) ≤ ((J : ℕ) : ℝ)
    have hr0 : (0 : ℝ) < R := by positivity
    have hεr : ε ≤ 1 / R := by
      rw [hε, div_le_div_iff₀ (by positivity) hr0]; nlinarith
    have hs : Real.sqrt (2 / ((m : ℕ) : ℝ) + ε) ≤ 2 / R := by
      have h1 : 2 / ((m : ℕ) : ℝ) + ε ≤ (2 / R) ^ 2 := by
        rw [hm, hε]; push_cast
        rw [div_pow]
        have : (R : ℝ) ≠ 0 := hr0.ne'
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith [sq_nonneg (R : ℝ)]
      calc Real.sqrt (2 / ((m : ℕ) : ℝ) + ε) ≤ Real.sqrt ((2 / R) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 / R := Real.sqrt_sq (by positivity)
    have hJr : ((J : ℕ) : ℝ) = R + 1 := by rw [hJ]; push_cast; ring
    have hqr : (q : ℝ) = R / 100 := by rw [hR]; push_cast; ring
    rw [hJr, hqr]
    have ht : (2 * ε + Real.sqrt (2 / ((m : ℕ) : ℝ) + ε)) * (R + 1) ≤ 5 := by
      have h1 : (2 * ε + Real.sqrt (2 / ((m : ℕ) : ℝ) + ε)) ≤ 4 / R := by
        have : 2 * (1 / (R : ℝ)) + 2 / R = 4 / R := by ring
        linarith
      have h2 : 4 / (R : ℝ) * (R + 1) ≤ 5 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hr0]; nlinarith
      have h3 : 0 ≤ (R : ℝ) + 1 := by positivity
      nlinarith
    nlinarith
  · show Odd (J * N ^ d)
    exact (by rw [hJ, hR]; exact ⟨50 * q, by ring⟩ : Odd J).mul
      ((by rw [hN]; exact odd_two_mul_add_one _ : Odd N).pow)

end BukhIndependentDistances
