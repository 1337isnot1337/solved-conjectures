import Conjectures.OneCrossSetPairs.ZeroOne

/-!
# Two scales cannot both be sharp

Let `C' ≤ C` be zero-one matrices of order `m` with ones on the diagonal, of ranks at most `4q`
and `3q`. We show that the numbers of ones cannot both be within a factor `1 + δ` of the lower
bounds `m ^ 2 / (4q)` and `m ^ 2 / (3q)`, where `δ = 1 / 5000 ^ 2`.
-/

namespace OneCrossSetPairs

open Matrix Finset

variable {ι : Type*} [Fintype ι]

lemma fr_add_sq_le (A B : Matrix ι ι ℝ) :
    fr (A + B) (A + B) ≤ 2 * fr A A + 2 * fr B B := by
  have h := fr_self_nonneg (A - B)
  rw [fr_sub_left, fr_sub_right, fr_sub_right] at h
  rw [fr_add_left, fr_add_right, fr_add_right]
  linarith

lemma fr_add_sq_le' (A B : Matrix ι ι ℝ) :
    fr (A + B) (A + B) ≤ 11 / 10 * fr A A + 11 * fr B B := by
  have h := fr_self_nonneg (A - (10 : ℝ) • B)
  rw [fr_sub_left, fr_sub_right, fr_sub_right, fr_smul_left, fr_smul_left, fr_smul_right,
    fr_smul_right] at h
  rw [fr_add_left, fr_add_right, fr_add_right]
  linarith

section Projections

variable {C C' P P' : Matrix ι ι ℝ} {r r' s s' : ℝ}

lemma Proj.fr_image (hP : Proj C P r) (A : Matrix ι ι ℝ) :
    fr (P * A) (P * A) = fr A (P * A) := by
  rw [fr_mul_left hP.symm, ← Matrix.mul_assoc, hP.idem]

/-- Pythagoras for a projection. -/
lemma Proj.pythagoras (hP : Proj C P r) (A : Matrix ι ι ℝ) :
    fr (A - P * A) (A - P * A) = fr A A - fr (P * A) (P * A) := by
  rw [fr_sub_left, fr_sub_right, fr_sub_right, fr_comm (P * A) A, hP.fr_image]
  ring

lemma Proj.contract (hP : Proj C P r) (A : Matrix ι ι ℝ) :
    fr (P * A) (P * A) ≤ fr A A := by
  have h := fr_self_nonneg (A - P * A)
  rw [hP.pythagoras] at h
  linarith

lemma Proj.fr_mul_proj (hP : Proj C P r) (hP' : Proj C' P' r') :
    fr (P' * P) (P' * P) = fr P P' := by
  rw [hP'.fr_image, fr_eq_trace, fr_eq_trace, hP.symm, Matrix.trace_mul_comm,
    Matrix.mul_assoc, hP.idem, Matrix.trace_mul_comm]

/-- If both matrices are close to multiples of projections, then the projection of the larger rank
nearly fixes the columns of the first matrix. -/
lemma projection_nearly_fixes (h : ZeroOne C) (h' : ZeroOne C')
    (hle : ∀ i j, C' i j ≤ C i j) (hP : Proj C P r) (hP' : Proj C' P' r')
    (hs' : s' = 3 / 4 * s) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10)
    (hr : r * s ^ 2 = M) (hE : fr (C - s • P) (C - s • P) ≤ ε ^ 2 * M)
    (hE' : fr (C' - s' • P') (C' - s' • P') ≤ ε ^ 2 * M)
    (h1 : ones C ≤ 2 * M) (h2 : ones C' ≤ 2 * M) (h3 : 3 / 4 * M ≤ ones C') :
    fr (C - P' * C) (C - P' * C) ≤ 11 * ε * M := by
  have hεM : 0 ≤ ε * M := mul_nonneg hε hM
  have hε2 : ε ^ 2 * M ≤ 1 / 10 * (ε * M) := by nlinarith
  -- the inner product of the two projections
  have hCC : fr C C' = ones C' := by
    unfold fr ones
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := hle i j
    rcases h'.entry i j with b | b
    · simp [b]
    · rcases h.entry i j with a | a
      · rw [a, b] at this
        norm_num at this
      · simp [a, b]
  have cs : ∀ A B : Matrix ι ι ℝ, fr A A ≤ 2 * M → fr B B ≤ ε ^ 2 * M →
      fr A B ≤ 3 / 2 * (ε * M) := by
    intro A B hA hB
    apply le_of_sq_le_sq _ (by positivity)
    calc fr A B ^ 2 ≤ fr A A * fr B B := fr_sq_le A B
      _ ≤ (2 * M) * (ε ^ 2 * M) := mul_le_mul hA hB (fr_self_nonneg B) (by positivity)
      _ ≤ (3 / 2 * (ε * M)) ^ 2 := by nlinarith [sq_nonneg (ε * M)]
  have e1 := cs C (C' - s' • P') (h.fr_self ▸ h1) hE'
  have e2 := cs C' (C - s • P) (h'.fr_self ▸ h2) hE
  have e3 : -(ε * M) ≤ fr (C - s • P) (C' - s' • P') := by
    have h0 := fr_self_nonneg ((C - s • P) + (C' - s' • P'))
    rw [fr_add_left, fr_add_right, fr_add_right, fr_comm (C' - s' • P') (C - s • P)] at h0
    linarith
  have e4 : s * s' * fr P P' = fr C C' - fr C (C' - s' • P') - fr C' (C - s • P)
      + fr (C - s • P) (C' - s' • P') := by
    simp only [fr_sub_left, fr_sub_right, fr_smul_left, fr_smul_right, fr_comm C' C,
      fr_comm C' P]
    ring
  have e5 : 3 / 4 * M - 4 * (ε * M) ≤ 3 / 4 * (s ^ 2 * fr P P') := by
    have : s * s' * fr P P' = 3 / 4 * (s ^ 2 * fr P P') := by rw [hs']; ring
    rw [← this, e4, hCC]
    linarith
  have e6 : s ^ 2 * fr (P - P' * P) (P - P' * P) ≤ 16 / 3 * (ε * M) := by
    rw [hP'.pythagoras, hP.fr_mul_proj hP', hP.fr_self]
    have : s ^ 2 * trace P ≤ s ^ 2 * r := mul_le_mul_of_nonneg_left hP.tr (sq_nonneg s)
    nlinarith
  have e7 : C - P' * C = s • (P - P' * P) + ((C - s • P) - P' * (C - s • P)) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, smul_sub]
    abel
  have e8 : fr ((C - s • P) - P' * (C - s • P)) ((C - s • P) - P' * (C - s • P)) ≤
      ε ^ 2 * M := by
    rw [hP'.pythagoras]
    linarith [fr_self_nonneg (P' * (C - s • P))]
  rw [e7]
  refine (fr_add_sq_le _ _).trans ?_
  rw [fr_smul_left, fr_smul_right]
  linarith

/-- A projection with small diagonal shrinks a zero-one matrix with small column sums. -/
lemma shrink_le {Y : Matrix ι ι ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (hP : Proj C P r)
    (hY : ∀ i j, Y i j = 0 ∨ Y i j = 1)
    (hb : ∀ i j, Y i j = 1 → P i i * col Y j ≤ θ ^ 2) :
    fr (P * Y) (P * Y) ≤ θ * fr Y Y := by
  rw [hP.fr_image]
  simp only [fr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rcases hY i j with h | h
  · simp [h]
  · rw [h, one_mul, one_mul, mul_one]
    apply le_of_sq_le_sq _ hθ
    refine le_trans ?_ (hb i j h)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun k => P k i)
      (fun k => Y k j)
    rw [← hP.diag_eq] at h2
    have h3 : ∑ k, Y k j ^ 2 = col Y j :=
      Finset.sum_congr rfl fun k _ => by rcases hY k j with h | h <;> simp [h]
    rw [h3] at h2
    convert h2 using 2
    rw [mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [show P i k = P k i from congrFun (congrFun hP.symm k) i]

/-- The columns with index in `K` contain few ones when `K` is small. -/
lemma heavy_le (h : ZeroOne C) (hs : 0 < s) (K : Finset ι) {T : ℝ}
    (hT : ∑ i, (√(col C i / s) - 1) ^ 2 ≤ T) :
    ∑ i ∈ K, col C i ≤ 2 * s * (K.card + T) := by
  have h1 : ∀ i, col C i ≤ 2 * s * (1 + (√(col C i / s) - 1) ^ 2) := by
    intro i
    have h2 := Real.sq_sqrt (div_nonneg (h.col_nonneg i) hs.le)
    have h3 : col C i = s * √(col C i / s) ^ 2 := by rw [h2]; field_simp
    nlinarith [mul_nonneg hs.le (sq_nonneg (√(col C i / s) - 2))]
  calc ∑ i ∈ K, col C i ≤ ∑ i ∈ K, 2 * s * (1 + (√(col C i / s) - 1) ^ 2) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = 2 * s * (K.card + ∑ i ∈ K, (√(col C i / s) - 1) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; simp
    _ ≤ 2 * s * (K.card + T) := by
        have : ∑ i ∈ K, (√(col C i / s) - 1) ^ 2 ≤ ∑ i, (√(col C i / s) - 1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
            fun _ _ _ => sq_nonneg _
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- An index with small deviation has column sums and a diagonal entry near the ideal values. -/
lemma good_bounds {c c' p s : ℝ} (hs : 0 < s)
    (ht : (√(c / s) - 1) ^ 2 + ((√(c' / (3 / 4 * s)) - 1) ^ 2 +
      (√(3 / 4 * s * p) - 1) ^ 2) ≤ 1 / 100 ^ 2) :
    c ≤ (101 / 100) ^ 2 * s ∧ (99 / 100) ^ 2 * (3 / 4 * s) ≤ c' ∧
      3 / 4 * s * p ≤ (101 / 100) ^ 2 := by
  have hs' : 0 < 3 / 4 * s := by positivity
  have small : ∀ x : ℝ, (x - 1) ^ 2 ≤ 1 / 100 ^ 2 → 99 / 100 ≤ x ∧ x ≤ 101 / 100 := by
    intro x hx
    constructor <;> nlinarith
  have a1 := sq_nonneg (√(c / s) - 1)
  have a2 := sq_nonneg (√(c' / (3 / 4 * s)) - 1)
  have a3 := sq_nonneg (√(3 / 4 * s * p) - 1)
  have s1 := (small _ (by linarith : (√(c / s) - 1) ^ 2 ≤ _)).2
  have s2 := (small _ (by linarith : (√(c' / (3 / 4 * s)) - 1) ^ 2 ≤ _)).1
  have s3 := (small _ (by linarith : (√(3 / 4 * s * p) - 1) ^ 2 ≤ _)).2
  refine ⟨?_, ?_, ?_⟩
  · rwa [Real.sqrt_le_left (by norm_num), div_le_iff₀ hs] at s1
  · rwa [Real.le_sqrt' (by norm_num), le_div_iff₀ hs'] at s2
  · rwa [Real.sqrt_le_left (by norm_num)] at s3

end Projections

variable [DecidableEq ι]

/-- The stability step. The matrices `C' ≤ C` have ranks at most `4q` and `3q`, and `m = 3qs`. -/
theorem two_scales [Nonempty ι] {C C' : Matrix ι ι ℝ} {q s : ℝ}
    (h : ZeroOne C) (h' : ZeroOne C') (hle : ∀ i j, C' i j ≤ C i j)
    (hC : (C.rank : ℝ) ≤ 3 * q) (hC' : (C'.rank : ℝ) ≤ 4 * q) (hs : 0 < s)
    (hm : (Fintype.card ι : ℝ) = 3 * q * s)
    (h1 : ones C ≤ (1 + 1 / 5000 ^ 2) * (Fintype.card ι * s))
    (h2 : ones C' ≤ (1 + 1 / 5000 ^ 2) * (Fintype.card ι * (3 / 4 * s))) : False := by
  have hm' : (Fintype.card ι : ℝ) = 4 * q * (3 / 4 * s) := by rw [hm]; ring
  have hs' : 0 < 3 / 4 * s := by positivity
  have hm0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨P, hP⟩ := exists_proj hC
  obtain ⟨P', hP'⟩ := exists_proj hC'
  obtain ⟨Q, hQ⟩ := exists_proj (C := Cᵀ) (r := 3 * q) (by rw [Matrix.rank_transpose]; exact hC)
  have hl := le_ones h hC hs.le hm
  have hl' := le_ones h' hC' hs'.le hm'
  have hE := error_le h hP hs.le hm
  have hE' := error_le h' hP' hs'.le hm'
  have d := deviation_le h hP hs hm
  have d' := deviation_le h' hP' hs' hm'
  have dt := deviation_le h.transpose hQ hs hm
  rw [ones_transpose] at dt
  have b : ones C / s - Fintype.card ι ≤ 1 / 5000 ^ 2 * Fintype.card ι := by
    rw [sub_le_iff_le_add, div_le_iff₀ hs]; linarith
  have b' : ones C' / (3 / 4 * s) - Fintype.card ι ≤ 1 / 5000 ^ 2 * Fintype.card ι := by
    rw [sub_le_iff_le_add, div_le_iff₀ hs']; linarith
  replace d := d.trans b
  replace d' := d'.trans b'
  replace dt := dt.trans b
  rw [Finset.sum_add_distrib] at d d' dt
  have nn : ∀ f : ι → ℝ, 0 ≤ ∑ i, (f i - 1) ^ 2 := fun f =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nd := nn fun i => √(s * P i i)
  have ndt := nn fun i => √(s * Q i i)
  set m : ℝ := (Fintype.card ι : ℝ)
  have hMpos : 0 < m * s := mul_pos hm0 hs
  -- the first step
  have hF : fr (C - P' * C) (C - P' * C) ≤ 11 * (1 / 5000) * (m * s) :=
    projection_nearly_fixes (s := s) (s' := 3 / 4 * s) (M := m * s) (ε := 1 / 5000)
      h h' hle hP hP' rfl hMpos.le (by norm_num) (by norm_num)
      (by rw [hm]; ring) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  -- the exceptional indices
  let t : ι → ℝ := fun i => (√(col C i / s) - 1) ^ 2 + ((√(col C' i / (3 / 4 * s)) - 1) ^ 2 +
    (√(3 / 4 * s * P' i i) - 1) ^ 2)
  let K : Finset ι := Finset.univ.filter fun i => 1 / 100 ^ 2 < t i
  have htsum : ∑ i, t i ≤ 2 / 5000 ^ 2 * m := by
    simp only [t, Finset.sum_add_distrib]
    linarith
  have hK : (K.card : ℝ) ≤ 20000 / 5000 ^ 2 * m := by
    have e1 : (K.card : ℝ) * (1 / 100 ^ 2) ≤ ∑ i ∈ K, t i := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum _ _ _ fun i hi => (Finset.mem_filter.1 hi).2.le
    have e2 : ∑ i ∈ K, t i ≤ ∑ i, t i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun _ _ _ => by
        simp only [t]; positivity
    linarith
  have hcol := heavy_le h hs K (T := 1 / 5000 ^ 2 * m) (by linarith)
  have hrow := heavy_le h.transpose hs K (T := 1 / 5000 ^ 2 * m) (by linarith)
  -- the difference and its light part
  let X := C - C'
  let Y : Matrix ι ι ℝ := fun i j => if i ∈ K ∨ j ∈ K then 0 else X i j
  have hX : ∀ i j, X i j = 0 ∨ X i j = 1 := by
    intro i j
    have := hle i j
    simp only [X, Matrix.sub_apply]
    rcases h.entry i j with a | a
    · rcases h'.entry i j with b | b
      · simp [a, b]
      · rw [a, b] at this
        norm_num at this
    · rcases h'.entry i j with b | b <;> simp [a, b]
  have hX0 : ∀ i j, 0 ≤ X i j := fun i j => by rcases hX i j with a | a <;> simp [a]
  have hXC : ∀ i j, X i j ≤ C i j := fun i j => by
    simp only [X, Matrix.sub_apply]; linarith [h'.nonneg i j]
  have hXX : fr X X = ones C - ones C' := by
    simp only [fr, ones, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change X i j * X i j = X i j
    rcases hX i j with a | a <;> simp [a]
  have hY : ∀ i j, Y i j = 0 ∨ Y i j = 1 := by
    intro i j
    simp only [Y]
    split_ifs
    · exact Or.inl rfl
    · exact hX i j
  have hYX : ∀ i j, Y i j ≤ X i j := by
    intro i j
    simp only [Y]
    split_ifs
    · exact hX0 i j
    · exact le_rfl
  have hYY : fr Y Y ≤ fr X X := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h0 : 0 ≤ Y i j := by rcases hY i j with a | a <;> simp [a]
    exact mul_self_le_mul_self h0 (hYX i j)
  have hZ : fr (X - Y) (X - Y) ≤ 2 * (2 * s * (20001 / 5000 ^ 2 * m)) := by
    have e1 : fr (X - Y) (X - Y) ≤
        ∑ i, ∑ j, ((if i ∈ K then C i j else 0) + (if j ∈ K then C i j else 0)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hc := h.nonneg i j
      have e : (X - Y) i j * (X - Y) i j = if i ∈ K ∨ j ∈ K then X i j else 0 := by
        change (X i j - if i ∈ K ∨ j ∈ K then 0 else X i j) *
          (X i j - if i ∈ K ∨ j ∈ K then 0 else X i j) = _
        split_ifs
        · rcases hX i j with a | a <;> simp [a]
        · simp
      rw [e]
      by_cases a : i ∈ K <;> by_cases b : j ∈ K <;> simp only [a, b, or_true, true_or, or_self,
        ite_true, ite_false] <;> linarith [hXC i j]
    have e2 : ∑ i, ∑ j, (if i ∈ K then C i j else 0) = ∑ i ∈ K, col Cᵀ i := by
      simp [col, Finset.sum_ite_irrel, Finset.sum_ite_mem]
    have e3 : ∑ i, ∑ j, (if j ∈ K then C i j else 0) = ∑ j ∈ K, col C j := by
      rw [Finset.sum_comm]
      simp [col, Finset.sum_ite_irrel, Finset.sum_ite_mem]
    simp only [Finset.sum_add_distrib] at e1
    rw [e2, e3] at e1
    have e4 : 2 * s * ((K.card : ℝ) + 1 / 5000 ^ 2 * m) ≤ 2 * s * (20001 / 5000 ^ 2 * m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- the projection shrinks the light part
  have hgood : ∀ i, i ∉ K → col C i ≤ (101 / 100) ^ 2 * s ∧
      (99 / 100) ^ 2 * (3 / 4 * s) ≤ col C' i ∧
      3 / 4 * s * P' i i ≤ (101 / 100) ^ 2 := by
    intro i hi
    have ht : t i ≤ 1 / 100 ^ 2 := by
      by_contra hc
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hc⟩)
    exact good_bounds hs ht
  have hshrink : fr (P' * Y) (P' * Y) ≤ 63 / 100 * fr Y Y := by
    refine shrink_le (by norm_num) hP' hY fun i j hij => ?_
    have hK' : ¬ (i ∈ K ∨ j ∈ K) := by
      intro hc
      have h0 : Y i j = 0 := ite_eq_left hc
      rw [h0] at hij
      norm_num at hij
    obtain ⟨hi, hj⟩ := not_or.1 hK'
    have g1 := (hgood i hi).2.2
    obtain ⟨g2, g3, -⟩ := hgood j hj
    have g4 : col Y j ≤ col C j - col C' j := by
      simp only [col, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun k _ => hYX k j
    have g5 : col Y j ≤ 2851 / 10000 * s := by linarith
    have g6 : 0 ≤ P' i i := by
      rw [hP'.diag_eq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc P' i i * col Y j ≤ P' i i * (2851 / 10000 * s) := mul_le_mul_of_nonneg_left g5 g6
      _ = 2851 / 7500 * (3 / 4 * s * P' i i) := by ring
      _ ≤ (63 / 100) ^ 2 := by linarith
  -- the conclusion
  have hFX : C - P' * C = X - P' * X := by
    simp only [X, Matrix.mul_sub, hP'.fix]
    abel
  rw [hFX, hP'.pythagoras] at hF
  have hsplit : P' * X = P' * Y + P' * (X - Y) := by
    rw [← Matrix.mul_add, add_sub_cancel]
  have hup := fr_add_sq_le' (P' * Y) (P' * (X - Y))
  rw [← hsplit] at hup
  have hcon := hP'.contract (X - Y)
  linarith

end OneCrossSetPairs
