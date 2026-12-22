import Conjectures.Erdos404FactorialSums.Functionals
import Conjectures.Erdos404FactorialSums.Matrices
import Conjectures.Erdos404FactorialSums.Roots

/-!
# Erdős #404, fixed start: counting valid starts through constant-degree stretches

Abstract form of §1 of `hankel.md` after the local recurrences have been built: a family of
functionals `Λ_i`, each with a monic annihilator of degree `≤ d`, with integer low moments that
are small and congruent to a geometric progression modulo `q`, and related by the exact shift
identity, has at most `d (4d+1) (1 + log₂ q)` members.
-/

namespace Erdos404FactorialSums

open Polynomial Finset Matrix

/-- Hypotheses on the extended functionals at the valid starts `i < n`. -/
structure StretchData (n d q : ℕ) (M : ℝ) where
  Λ : ℕ → (ℚ[X] →ₗ[ℚ] ℚ)
  m : ℕ → ℕ → ℤ
  t : ℕ → ℤ
  hE : ∀ i < n, ∃ Q : ℚ[X], Q.Monic ∧ Q.natDegree ≤ d ∧ Annih (Λ i) Q
  hone : ∀ i < n, Λ i 1 ≠ 0
  hmom : ∀ i < n, ∀ k ≤ 2 * d, Λ i (X ^ k) = m i k
  hcong : ∀ i < n, ∀ k ≤ 2 * d, (q : ℤ) ∣ m i k - m i 0 * t i ^ k
  hbd : ∀ i < n, ∀ k ≤ 2 * d, |(m i k : ℝ)| ≤ M
  hsh : ∀ i, i + 1 < n → ∀ P, Λ (i + 1) P = Λ i (X * P.comp (X + 1))

namespace StretchData

variable {n d q : ℕ} {M : ℝ} (S : StretchData n d q M)

theorem hE' {i : ℕ} (hi : i < n) : ∃ Q : ℚ[X], Q.Monic ∧ Annih (S.Λ i) Q := by
  obtain ⟨Q, h1, _, h3⟩ := S.hE i hi; exact ⟨Q, h1, h3⟩

theorem rdeg_le_d {i : ℕ} (hi : i < n) : rdeg (S.Λ i) ≤ d := by
  obtain ⟨Q, h1, h2, h3⟩ := S.hE i hi
  exact (rdeg_le (S.hE' hi) h1 h3).trans h2

theorem one_le_rdeg {i : ℕ} (hi : i < n) : 1 ≤ rdeg (S.Λ i) := by
  obtain ⟨Q, h1, h2, h3⟩ := rdeg_spec (S.hE' hi)
  by_contra h
  have h0 : Q.natDegree = 0 := by omega
  have hQ1 := eq_one_of_monic_natDegree_zero h1 h0
  have := h3 1
  rw [hQ1, one_mul] at this
  exact S.hone i hi this

theorem rdeg_succ_le {i : ℕ} (hi : i + 1 < n) : rdeg (S.Λ (i + 1)) ≤ rdeg (S.Λ i) := by
  obtain ⟨Q, h1, h2, h3⟩ := rdeg_spec (S.hE' (by omega : i < n))
  have hA := annih_shift (S.hsh i hi) h3
  have := rdeg_le (S.hE' hi) (h1.comp_X_sub_C 1) hA
  rwa [natDegree_comp_shift, h2] at this

theorem rdeg_antitone {i j : ℕ} (hij : i ≤ j) (hj : j < n) : rdeg (S.Λ j) ≤ rdeg (S.Λ i) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (S.rdeg_succ_le hj).trans (ih (by omega))

/-- Bounds on the Hankel determinant at a valid start. -/
theorem det_bounds (hM : ∀ r, r ≤ d → (r.factorial : ℝ) * M ^ r ≤ (q : ℝ) ^ r)
    {i : ℕ} (hi : i < n) :
    (q : ℝ) ^ (rdeg (S.Λ i) - 1) ≤ |(((hank (S.Λ i) (rdeg (S.Λ i))).det : ℚ) : ℝ)| ∧
      |(((hank (S.Λ i) (rdeg (S.Λ i))).det : ℚ) : ℝ)| ≤ (q : ℝ) ^ rdeg (S.Λ i) := by
  set r := rdeg (S.Λ i) with hr
  have hr1 := S.one_le_rdeg hi
  have hrd := S.rdeg_le_d hi
  set Hz : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun h j => S.m i ((h : ℕ) + (j : ℕ)) with hHz
  have hent : ∀ h j : Fin r, (h : ℕ) + (j : ℕ) ≤ 2 * d := by
    intro h j; have := h.2; have := j.2; omega
  have hH : hank (S.Λ i) r = Hz.map (Int.cast : ℤ → ℚ) := by
    ext h j
    simp only [hank, hHz, Matrix.of_apply, Matrix.map_apply]
    exact S.hmom i hi _ (hent h j)
  have hdet : (hank (S.Λ i) r).det = (Hz.det : ℚ) := by rw [hH, det_map_cast]
  have hne : Hz.det ≠ 0 := by
    have := det_hank_ne_zero (S.hE' hi)
    rw [← hr, hdet] at this
    exact_mod_cast this
  have hreal : (((hank (S.Λ i) r).det : ℚ) : ℝ) = (Hz.det : ℝ) := by
    rw [hdet]; push_cast; rfl
  rw [hreal]
  constructor
  · obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hdvd : (q : ℤ) ^ r' ∣ Hz.det := by
      have key : ∀ (H : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℤ),
          (∀ h j : Fin (r' + 1), H h j = S.m i ((h : ℕ) + (j : ℕ))) → (q : ℤ) ^ r' ∣ H.det := by
        intro H hHe
        refine dvd_det_square H (S.t i) q fun h j => ?_
        rw [hHe, hHe]
        have h1 := S.hcong i hi ((h : ℕ) + (j : ℕ)) (by have := h.2; have := j.2; omega)
        have h2 := S.hcong i hi (h : ℕ) (by have := h.2; omega)
        have : S.m i (↑h + ↑j) - S.t i ^ (j : ℕ) * S.m i (↑h + ↑(0 : Fin (r' + 1))) =
            (S.m i (↑h + ↑j) - S.m i 0 * S.t i ^ ((h : ℕ) + (j : ℕ))) -
              S.t i ^ (j : ℕ) * (S.m i (h : ℕ) - S.m i 0 * S.t i ^ (h : ℕ)) := by
          simp only [Fin.val_zero, add_zero]; ring
        rw [this]
        exact dvd_sub h1 (dvd_mul_of_dvd_right h2 _)
      clear_value r
      subst hr'
      exact key Hz (fun h j => rfl)
    have hle := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
    have : ((q : ℤ) ^ r' : ℤ) ≤ |Hz.det| := hle
    have h' : ((q : ℝ) ^ r') ≤ |(Hz.det : ℝ)| := by
      have := (Int.cast_le (R := ℝ)).mpr this
      rw [Int.cast_abs] at this; exact_mod_cast this
    rw [show r - 1 = r' by omega]; exact h'
  · have := abs_det_le_real Hz M (fun h j => by
      simp only [hHz, Matrix.of_apply]; exact S.hbd i hi _ (hent h j))
    exact this.trans (hM r hrd)

/-- Length of a stretch of constant minimal degree. -/
theorem stretch_bound (hq : 1 ≤ q) (hM : ∀ r, r ≤ d → (r.factorial : ℝ) * M ^ r ≤ (q : ℝ) ^ r)
    (i0 len r : ℕ) (hlen : i0 + len ≤ n) (hr : ∀ j < len, rdeg (S.Λ (i0 + j)) = r) :
    (len : ℝ) ≤ (4 * r + 1) * (1 + Real.logb 2 q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  rcases Nat.eq_zero_or_pos len with h0 | hpos
  · rw [h0]; push_cast; positivity
  have hi0 : i0 < n := by omega
  obtain ⟨Q, hQm, hQd, hQA⟩ := rdeg_spec (S.hE' hi0)
  have hr0 : rdeg (S.Λ i0) = r := by simpa using hr 0 hpos
  rw [hr0] at hQd
  have hr1 : 1 ≤ r := hr0 ▸ S.one_le_rdeg hi0
  -- annihilators along the stretch
  have hann : ∀ j < len, Annih (S.Λ (i0 + j)) (Q.comp (X - C (j : ℚ))) := by
    intro j hj
    induction j with
    | zero => simpa using hQA
    | succ j ih =>
      have := annih_shift (S.hsh (i0 + j) (by omega)) (ih (by omega))
      rw [comp_shift_comp] at this
      simpa [Nat.add_assoc] using this
  set D : ℕ → ℝ := fun j => (((hank (S.Λ (i0 + j)) r).det : ℚ) : ℝ) with hD
  have htrans : ∀ j, j + 1 < len → |D (j + 1)| = |((Q.eval (-(j : ℚ)) : ℚ) : ℝ)| * |D j| := by
    intro j hj
    have hsh := S.hsh (i0 + j) (by omega)
    have := det_hank_shift hsh (hQm.comp_X_sub_C (j : ℚ)) (hann j (by omega))
      (by rw [natDegree_comp_shift, hQd]) hr1
    simp only [hD]
    rw [show i0 + (j + 1) = i0 + j + 1 by ring, this]
    rw [eval_comp]
    simp [abs_mul]
  have hbds : ∀ j < len, (q : ℝ) ^ (r - 1) ≤ |D j| ∧ |D j| ≤ (q : ℝ) ^ r := by
    intro j hj
    have := S.det_bounds hM (i := i0 + j) (by omega)
    rw [hr j hj] at this
    exact this
  obtain ⟨E, hEcard, hEfar⟩ := exceptional_set Q hQm (hQd ▸ hr1)
  rw [hQd] at hEcard
  -- runs of non-exceptional transitions
  have hgrow : ∀ s k, s + k + 1 ≤ len → (∀ u, s ≤ u → u < s + k → u ∉ E) →
      (2 : ℝ) ^ k * |D s| ≤ |D (s + k)| := by
    intro s k hsk hfree
    induction k with
    | zero => simp
    | succ k ih =>
      have ih' := ih (by omega) (fun u h1 h2 => hfree u h1 (by omega))
      have ht := htrans (s + k) (by omega)
      have hf := hEfar (s + k) (hfree (s + k) (by omega) (by omega))
      rw [show s + (k + 1) = s + k + 1 by ring, ht, pow_succ]
      have : 0 ≤ |D (s + k)| := abs_nonneg _
      nlinarith
  have hrun : ∀ s k : ℕ, s + k ≤ len - 1 → (∀ u, s ≤ u → u < s + k → u ∉ E) →
      (k : ℝ) ≤ Real.logb 2 q := by
    intro s k hsk hfree
    have hg := hgrow s k (by omega) hfree
    have h1 := (hbds s (by omega)).1
    have h2 := (hbds (s + k) (by omega)).2
    have hpow : (2 : ℝ) ^ k ≤ q := by
      have hqpos : (0 : ℝ) < (q : ℝ) ^ (r - 1) := by positivity
      have : (2 : ℝ) ^ k * (q : ℝ) ^ (r - 1) ≤ (q : ℝ) ^ (r - 1) * q := by
        have e : (q : ℝ) ^ r = (q : ℝ) ^ (r - 1) * q := by
          rw [← pow_succ]; congr 1; omega
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      nlinarith
    rw [Real.le_logb_iff_rpow_le (by norm_num) hq0]
    simpa using hpow
  have hcount := run_count E (Real.logb 2 q) hlog (len - 1) hrun
  have hc : ((E.filter (· < len - 1)).card : ℝ) ≤ 4 * r := by
    have := (card_filter_le E (· < len - 1)).trans hEcard
    exact_mod_cast this
  have hlen' : (len : ℝ) = ((len - 1 : ℕ) : ℝ) + 1 := by
    have : len = (len - 1) + 1 := by omega
    conv_lhs => rw [this]
    push_cast; ring
  rw [hlen']
  nlinarith

include S in
/-- The number of valid starts. -/
theorem card_bound (hq : 1 ≤ q) (hM : ∀ r, r ≤ d → (r.factorial : ℝ) * M ^ r ≤ (q : ℝ) ^ r) :
    (n : ℝ) ≤ d * (4 * d + 1) * (1 + Real.logb 2 q) := by
  classical
  have hlog : 0 ≤ Real.logb 2 q := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq)
  set f : ℕ → ℕ := fun i => rdeg (S.Λ i) with hf
  have hmaps : ∀ i ∈ range n, f i ∈ Icc 1 d := by
    intro i hi
    rw [mem_range] at hi
    exact mem_Icc.mpr ⟨S.one_le_rdeg hi, S.rdeg_le_d hi⟩
  have hsum := card_eq_sum_card_fiberwise hmaps
  rw [card_range] at hsum
  have hfib : ∀ r ∈ Icc 1 d, (((range n).filter (fun i => f i = r)).card : ℝ) ≤
      (4 * d + 1) * (1 + Real.logb 2 q) := by
    intro r hr
    rw [mem_Icc] at hr
    set F := (range n).filter (fun i => f i = r) with hF
    by_cases hne : F.Nonempty
    · set i0 := F.min' hne
      set i1 := F.max' hne
      have h0 := mem_filter.mp (F.min'_mem hne)
      have h1 := mem_filter.mp (F.max'_mem hne)
      rw [mem_range] at h0 h1
      have hle : i0 ≤ i1 := F.min'_le _ (F.max'_mem hne)
      have hsub : F ⊆ Icc i0 i1 := fun i hi => mem_Icc.mpr ⟨F.min'_le i hi, F.le_max' i hi⟩
      have hcard : F.card ≤ i1 + 1 - i0 := by
        have := card_le_card hsub; rwa [Nat.card_Icc] at this
      have hst := S.stretch_bound hq hM i0 (i1 + 1 - i0) r (by omega) (by
        intro j hj
        have a1 := S.rdeg_antitone (i := i0) (j := i0 + j) (by omega) (by omega)
        have a2 := S.rdeg_antitone (i := i0 + j) (j := i1) (by omega) (by omega)
        have e0 : f i0 = r := h0.2
        have e1 : f i1 = r := h1.2
        simp only [hf] at e0 e1
        omega)
      have hcr : (F.card : ℝ) ≤ ((i1 + 1 - i0 : ℕ) : ℝ) := by exact_mod_cast hcard
      have hrd : (4 * (r : ℝ) + 1) ≤ 4 * d + 1 := by
        have : (r : ℝ) ≤ d := by exact_mod_cast hr.2
        linarith
      calc (F.card : ℝ) ≤ _ := hcr
        _ ≤ _ := hst
        _ ≤ _ := by gcongr
    · rw [not_nonempty_iff_eq_empty.mp hne]; simp; positivity
  have : (n : ℝ) = ∑ r ∈ Icc 1 d, (((range n).filter (fun i => f i = r)).card : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hsum
    push_cast at this
    exact this
  rw [this]
  calc ∑ r ∈ Icc 1 d, (((range n).filter (fun i => f i = r)).card : ℝ)
      ≤ ∑ _r ∈ Icc 1 d, (4 * (d : ℝ) + 1) * (1 + Real.logb 2 q) := sum_le_sum hfib
    _ = d * (4 * d + 1) * (1 + Real.logb 2 q) := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring_nf

end StretchData

end Erdos404FactorialSums
