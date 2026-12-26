import Definitions.Def_Prove2MeAdjacencyNordhausGaddum

open Prove2MeAdjacencyNordhausGaddum
open scoped BigOperators




namespace AbreuBrondaniAdjacencyNG

open Matrix Finset
open scoped BigOperators

section Spectral

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The eigenvectors of a real symmetric matrix, as plain functions. -/
noncomputable def ev {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) : V → ℝ :=
  fun i => (hA.eigenvectorBasis k) i

lemma ev_mulVec {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) :
    A *ᵥ ev hA k = hA.eigenvalues k • ev hA k :=
  hA.mulVec_eigenvectorBasis k

lemma ev_rows {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) :
    ∑ k, ev hA k i * ev hA k j = if i = j then 1 else 0 := by
  have h := (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
  have := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, Matrix.one_apply, ev, Matrix.star_apply] using this

lemma ev_orth {A : Matrix V V ℝ} (hA : A.IsHermitian) (k l : V) :
    ev hA k ⬝ᵥ ev hA l = if k = l then 1 else 0 := by
  have h := (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2)
  have := congrFun (congrFun h k) l
  simpa [Matrix.mul_apply, Matrix.one_apply, ev, Matrix.star_apply, dotProduct] using this


lemma ev_expand {A : Matrix V V ℝ} (hA : A.IsHermitian) (x : V → ℝ) :
    x = ∑ k, (x ⬝ᵥ ev hA k) • ev hA k := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ev_rows hA]
  simp

lemma parseval {A : Matrix V V ℝ} (hA : A.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ y = ∑ k, (x ⬝ᵥ ev hA k) * (y ⬝ᵥ ev hA k) := by
  conv_lhs => rw [ev_expand hA y]
  rw [dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]

lemma quad_expand {A : Matrix V V ℝ} (hA : A.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = ∑ k, hA.eigenvalues k * (x ⬝ᵥ ev hA k) * (y ⬝ᵥ ev hA k) := by
  conv_lhs => rw [ev_expand hA y]
  rw [mulVec_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulVec_smul, ev_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma sum_eigenvalues_sq {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    ∑ k, hA.eigenvalues k ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  have h1 : ∀ k, hA.eigenvalues k ^ 2 = ∑ i, (A i ⬝ᵥ ev hA k) * (A i ⬝ᵥ ev hA k) := by
    intro k
    have hk := ev_orth hA k k
    simp only [ite_true] at hk
    have : ∀ i, A i ⬝ᵥ ev hA k = hA.eigenvalues k * ev hA k i := by
      intro i
      have := congrFun (ev_mulVec hA k) i
      simpa [Matrix.mulVec] using this
    simp_rw [this]
    have : ∑ i, hA.eigenvalues k * ev hA k i * (hA.eigenvalues k * ev hA k i)
        = hA.eigenvalues k ^ 2 * (ev hA k ⬝ᵥ ev hA k) := by
      rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this, hk, mul_one]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← parseval hA, dotProduct]
  simp [pow_two]

/-- The constant `2n² - 4n + 4 = 4 (n²/2 - n + 1)`. -/
noncomputable def Kc (n : ℕ) : ℝ := 2 * (n : ℝ) ^ 2 - 4 * n + 4


/-- `M_n = (n-2)² + 4⌊n²/4⌋`, the exact maximum squared Seidel spread at order `n`. -/
noncomputable def Mn (n : ℕ) : ℝ := ((n : ℝ) - 2) ^ 2 + 4 * ((n ^ 2 / 4 : ℕ) : ℝ)

lemma Mn_even {n : ℕ} (h : Even n) : Mn n = Kc n := by
  obtain ⟨t, rfl⟩ := h
  have : (t + t) ^ 2 / 4 = t ^ 2 := by
    have : (t + t) ^ 2 = 4 * t ^ 2 := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  simp only [Mn, Kc, this]; push_cast; ring

lemma Mn_odd {n : ℕ} (h : Odd n) : Mn n = Kc n - 1 := by
  obtain ⟨t, rfl⟩ := h
  have : (2 * t + 1) ^ 2 / 4 = t ^ 2 + t := by
    have : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
    rw [this]; omega
  simp only [Mn, Kc, this]; push_cast; ring

lemma Mn_le_Kc (n : ℕ) : Mn n  ≤  Kc n := by
  rcases Nat.even_or_odd n with h | h
  · rw [Mn_even h]
  · rw [Mn_odd h]; linarith

/-- Sum of an odd number of signs `±1` has absolute value at least one. -/
lemma one_le_abs_sum_signs {ι : Type*} (F : Finset ι) (μ : ι → ℝ) (hF : Odd F.card) :
    1  ≤  |∑ k ∈ F, (if 0  ≤  μ k then (1:ℝ) else -1)| := by
  classical
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc := Finset.card_filter_add_card_filter_not (s := F) (fun k => 0  ≤  μ k)
  set a := (F.filter (fun k => 0  ≤  μ k)).card
  set b := (F.filter (fun k => ¬ 0  ≤  μ k)).card
  have hodd : (a : ℤ) - b ≠ 0 := by
    intro h0
    have : a = b := by omega
    rw [this] at hc
    rw [← hc] at hF
    exact (Nat.not_even_iff_odd.mpr hF) ⟨b, rfl⟩
  have h1 : (1 : ℤ)  ≤  |(a : ℤ) - b| := Int.one_le_abs hodd
  have h2 : ((|(a : ℤ) - b| : ℤ) : ℝ) = |(a : ℝ) * 1 + (b : ℝ) * (-1)| := by
    push_cast; ring_nf
  have h3 : (1 : ℝ)  ≤  ((|(a : ℤ) - b| : ℤ) : ℝ) := by exact_mod_cast h1
  linarith

/-- The sharp eigenvalue-spread estimate: if all eigenvalues have absolute value at least one,
sum to zero, and their squares sum to `n(n-1)`, then `(max - min)²  ≤  M_n`. -/
lemma spread_sq_le_Mn {V : Type*} [Fintype V] [DecidableEq V] (μ : V → ℝ)
    (hn : 2  ≤  Fintype.card V) (heig : ∀ k, 1  ≤  |μ k|)
    (hsq : ∑ k, μ k ^ 2 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (htr : ∑ k, μ k = 0) (kM km : V) (hk : kM ≠ km) :
    (μ kM - μ km) ^ 2  ≤  Mn (Fintype.card V) := by
  set n := Fintype.card V
  set F := (Finset.univ.erase kM).erase km
  have hkmF : km ∈ Finset.univ.erase kM := Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩
  have hcard : F.card = n - 2 := by
    rw [Finset.card_erase_of_mem hkmF, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]; omega
  have split : ∀ g : V → ℝ, ∑ k, g k = g kM + (g km + ∑ k ∈ F, g k) := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kM), ← Finset.add_sum_erase _ _ hkmF]
  set δ := ∑ k ∈ F, (μ k ^ 2 - 1)
  have hδ0 : 0  ≤  δ := by
    apply Finset.sum_nonneg; intro k _
    have := heig k
    nlinarith [sq_abs (μ k), abs_nonneg (μ k)]
  have hFsq : ∑ k ∈ F, μ k ^ 2 = ((n : ℝ) - 2) + δ := by
    simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hn]; push_cast; ring
  have hsq' := hsq; rw [split (fun k => μ k ^ 2), hFsq] at hsq'
  have htr' := htr; rw [split μ] at htr'
  set M := μ kM
  set m := μ km
  have hD : (M - m) ^ 2 = Kc n - 2 * δ - (M + m) ^ 2 := by
    simp only [Kc]; nlinarith
  rcases Nat.even_or_odd n with he | ho
  · rw [Mn_even he, hD]; nlinarith [sq_nonneg (M + m)]
  · rw [Mn_odd ho, hD]
    -- odd order: (M + m)² + 2δ  ≥  1
    have hFodd : Odd F.card := by
      rw [hcard]; obtain ⟨t, ht⟩ := ho; exact ⟨t - 1, by omega⟩
    set sg : V → ℝ := fun k => if 0  ≤  μ k then 1 else -1
    set ε : V → ℝ := fun k => |μ k| - 1
    have hsgn : ∀ k, μ k = sg k * (1 + ε k) := by
      intro k; simp only [sg, ε]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    have hε0 : ∀ k, 0  ≤  ε k := fun k => by simp only [ε]; linarith [heig k]
    have hεδ : ∀ k, 2 * ε k  ≤  μ k ^ 2 - 1 := by
      intro k; simp only [ε]; nlinarith [sq_abs (μ k), heig k]
    set a := ∑ k ∈ F, sg k
    set b := ∑ k ∈ F, sg k * ε k
    set E := ∑ k ∈ F, ε k
    have ha : 1  ≤  |a| := one_le_abs_sum_signs F μ hFodd
    have hb : |b|  ≤  E := by
      calc |b|  ≤  ∑ k ∈ F, |sg k * ε k| := Finset.abs_sum_le_sum_abs _ _
        _ = E := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hε0 k)]
          simp only [sg]; split_ifs <;> simp
    have hE : 2 * E  ≤  δ := by
      simp only [E, δ, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hεδ k
    have hE0 : 0  ≤  E := Finset.sum_nonneg fun k _ => hε0 k
    have hsum : ∑ k ∈ F, μ k = a + b := by
      simp only [a, b, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [hsgn k]; ring
    have hMm : M + m = -(a + b) := by linarith
    have key : 1  ≤  (M + m) ^ 2 + 2 * δ := by
      rw [hMm, neg_sq]
      by_cases hE1 : E  ≤  1
      · have h1 : 1 - E  ≤  |a + b| := by
          have := abs_sub_abs_le_abs_sub a (-b)
          rw [sub_neg_eq_add, abs_neg] at this
          linarith
        have h2 : (1 - E) ^ 2  ≤  (a + b) ^ 2 := by
          rw [← sq_abs (a + b)]
          exact pow_le_pow_left₀ (by linarith) h1 2
        nlinarith
      · nlinarith [sq_nonneg (a + b)]
    linarith

/-- Spread bound for a symmetric matrix whose eigenvalues all have absolute value at least one
and whose squared eigenvalues sum to `n(n-1)`. -/
lemma four_quad_le_of_eig {T : Matrix V V ℝ} (hT : T.IsHermitian) (hn : 2  ≤  Fintype.card V)
    (heig : ∀ k, 1  ≤  |hT.eigenvalues k|)
    (hsq : ∑ k, hT.eigenvalues k ^ 2 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (htr : ∑ k, hT.eigenvalues k = 0)
    (p q : V → ℝ) (hpq : p ⬝ᵥ q = 0) :
    4 * (p ⬝ᵥ (T *ᵥ q))  ≤  Real.sqrt (Mn (Fintype.card V)) * (p ⬝ᵥ p + q ⬝ᵥ q) := by
  set μ := hT.eigenvalues
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
  obtain ⟨kM, -, hkM⟩ := Finset.exists_max_image Finset.univ μ hne
  obtain ⟨km, -, hkm⟩ := Finset.exists_min_image Finset.univ μ hne
  set M := μ kM
  set m := μ km
  set D := M - m
  have hD0 : 0  ≤  D := by have := hkM km (Finset.mem_univ _); simp only [D]; linarith
  -- the spread is at most sqrt K
  have hDK : D  ≤  Real.sqrt (Mn (Fintype.card V)) := by
    by_cases hk : kM = km
    · have : D = 0 := by simp only [D, M, m, hk, sub_self]
      rw [this]; exact Real.sqrt_nonneg _
    · exact Real.le_sqrt_of_sq_le (spread_sq_le_Mn μ hn heig hsq htr kM km hk)
  -- termwise bound
  have hterm : ∀ k, (μ k - (M + m) / 2) * (p ⬝ᵥ ev hT k) * (q ⬝ᵥ ev hT k)  ≤ 
      D / 4 * ((p ⬝ᵥ ev hT k) ^ 2 + (q ⬝ᵥ ev hT k) ^ 2) := by
    intro k
    have h1 := hkM k (Finset.mem_univ _)
    have h2 := hkm k (Finset.mem_univ _)
    set a := p ⬝ᵥ ev hT k
    set b := q ⬝ᵥ ev hT k
    have e1 : 0  ≤  D / 2 - (μ k - (M + m) / 2) := by simp only [D]; linarith
    have e2 : 0  ≤  D / 2 + (μ k - (M + m) / 2) := by simp only [D]; linarith
    nlinarith [mul_nonneg e1 (sq_nonneg (a + b)), mul_nonneg e2 (sq_nonneg (a - b))]
  have hq := quad_expand hT p q
  have h0 := parseval hT p q
  have hp2 := parseval hT p p
  have hq2 := parseval hT q q
  have key : p ⬝ᵥ (T *ᵥ q) = ∑ k, (μ k - (M + m) / 2) * (p ⬝ᵥ ev hT k) * (q ⬝ᵥ ev hT k) := by
    have : ∑ k, (μ k - (M + m) / 2) * (p ⬝ᵥ ev hT k) * (q ⬝ᵥ ev hT k) =
        ∑ k, μ k * (p ⬝ᵥ ev hT k) * (q ⬝ᵥ ev hT k) -
          (M + m) / 2 * ∑ k, (p ⬝ᵥ ev hT k) * (q ⬝ᵥ ev hT k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [this, ← h0, hpq, hq]; ring
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm k
  rw [← key, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hpp : p ⬝ᵥ p = ∑ k, (p ⬝ᵥ ev hT k) ^ 2 := by rw [hp2]; simp [pow_two]
  have hqq : q ⬝ᵥ q = ∑ k, (q ⬝ᵥ ev hT k) ^ 2 := by rw [hq2]; simp [pow_two]
  rw [← hpp, ← hqq] at hsum
  have hnn : 0  ≤  p ⬝ᵥ p + q ⬝ᵥ q := by
    rw [hpp, hqq]; positivity
  nlinarith [mul_le_mul_of_nonneg_right hDK hnn]

end Spectral

section Threshold

/-- One step of the positivity invariant for the threshold eigen-equation. -/
lemma thr_step (lam ci cj P v v' : ℝ) (hci : ci = 1 ∨ ci = -1) (hcj : cj = 1 ∨ cj = -1)
    (hl : |lam| < 1) (hv : 0 < v) (hP : 0  ≤  P)
    (hd : (ci - cj) * P = (lam + cj) * (v - v')) :
    0 < v' ∧ 0  ≤  P + v ∧ 0 < (P + v) - cj * lam * v' := by
  have hl1 : -1 < lam := by linarith [neg_abs_le lam]
  have hl2 : lam < 1 := lt_of_le_of_lt (le_abs_self lam) hl
  rcases hci with rfl | rfl <;> rcases hcj with rfl | rfl
  · have : v' = v := by
      have : (lam + 1) * (v - v') = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    subst this
    refine ⟨hv, by linarith, by nlinarith⟩
  · -- ci = 1, cj = -1 : (1 - λ)(v' - v) = 2P
    have h : (1 - lam) * (v' - v) = 2 * P := by linarith
    have hv' : v  ≤  v' := by
      by_contra hc; push Not at hc
      nlinarith
    refine ⟨by linarith, by linarith, ?_⟩
    have : (1 - lam) * ((P + v) - (-1) * lam * v') = (1 + lam) * (P + (1 - lam) * v) := by
      nlinarith
    have hpos : 0 < (1 + lam) * (P + (1 - lam) * v) := by
      apply mul_pos; linarith; nlinarith
    rw [← this] at hpos
    exact pos_of_mul_pos_right hpos (by linarith)
  · -- ci = -1, cj = 1 : (1 + λ)(v' - v) = 2P
    have h : (1 + lam) * (v' - v) = 2 * P := by linarith
    have hv' : v  ≤  v' := by
      by_contra hc; push Not at hc
      nlinarith
    refine ⟨by linarith, by linarith, ?_⟩
    have : (1 + lam) * ((P + v) - 1 * lam * v') = (1 - lam) * (P + (1 + lam) * v) := by
      nlinarith
    have hpos : 0 < (1 - lam) * (P + (1 + lam) * v) := by
      apply mul_pos; linarith; nlinarith
    rw [← this] at hpos
    exact pos_of_mul_pos_right hpos (by linarith)
  · have : v' = v := by
      have : (lam + -1) * (v - v') = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    subst this
    refine ⟨hv, by linarith, by nlinarith⟩

/-- Row equations of a threshold Seidel matrix `T i j = c (max i j)` (`i ≠ j`), written on `ℕ`. -/
def ThrRows (n : ℕ) (c v : ℕ → ℝ) (lam : ℝ) : Prop :=
  ∀ i < n, c i * (∑ j ∈ Finset.range i, v j) + (∑ j ∈ Finset.Ico (i + 1) n, c j * v j) = lam * v i

lemma thr_diff {n : ℕ} {c v : ℕ → ℝ} {lam : ℝ} (h : ThrRows n c v lam) (i : ℕ) (hi : i + 1 < n) :
    (c i - c (i + 1)) * (∑ j ∈ Finset.range i, v j) = (lam + c (i + 1)) * (v i - v (i + 1)) := by
  have h1 := h i (by omega)
  have h2 := h (i + 1) hi
  rw [Finset.sum_range_succ] at h2
  rw [Finset.sum_eq_sum_Ico_succ_bot hi] at h1
  linarith

lemma thr_pos_absurd {n : ℕ} {c v : ℕ → ℝ} {lam : ℝ} (h : ThrRows n c v lam)
    (hc : ∀ j, c j = 1 ∨ c j = -1) (hl : |lam| < 1) (hn : 2  ≤  n) (hv0 : 0 < v 0) : False := by
  have inv : ∀ i, i < n → 0 < v i ∧ 0  ≤  ∑ j ∈ Finset.range i, v j ∧
      (1  ≤  i → 0 < (∑ j ∈ Finset.range i, v j) - c i * lam * v i) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hv0, by simp, fun h => absurd h (by norm_num)⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2, -⟩ := ih (by omega)
      have hd := thr_diff h i hi
      obtain ⟨a, b, d⟩ := thr_step lam (c i) (c (i + 1)) _ (v i) (v (i + 1)) (hc i) (hc (i + 1))
        hl h1 h2 hd
      rw [Finset.sum_range_succ]
      exact ⟨a, b, fun _ => d⟩
  obtain ⟨hv, -, hh⟩ := inv (n - 1) (by omega)
  have hh := hh (by omega)
  have hrow := h (n - 1) (by omega)
  have : Finset.Ico (n - 1 + 1) n = ∅ := by
    rw [Finset.Ico_eq_empty_iff]; omega
  rw [this, Finset.sum_empty, add_zero] at hrow
  have hc2 : c (n - 1) * c (n - 1) = 1 := by rcases hc (n - 1) with h | h <;> rw [h] <;> norm_num
  have : (∑ j ∈ Finset.range (n - 1), v j) = c (n - 1) * lam * v (n - 1) := by
    have := congrArg (fun t => c (n - 1) * t) hrow
    simp only [← mul_assoc, hc2, one_mul] at this
    rw [this]
  linarith

lemma thr_eig_zero {n : ℕ} {c v : ℕ → ℝ} {lam : ℝ} (h : ThrRows n c v lam)
    (hc : ∀ j, c j = 1 ∨ c j = -1) (hl : |lam| < 1) (hn : 2  ≤  n) : ∀ i < n, v i = 0 := by
  have hv0 : v 0 = 0 := by
    rcases lt_trichotomy (v 0) 0 with hneg | hz | hpos
    · exfalso
      have h' : ThrRows n c (fun j => -v j) lam := by
        intro i hi
        have := h i hi
        simp only [Finset.sum_neg_distrib, mul_neg]
        linarith
      exact thr_pos_absurd h' hc hl hn (by simpa using hneg)
    · exact hz
    · exact (thr_pos_absurd h hc hl hn hpos).elim
  have hl1 : -1 < lam := by linarith [neg_abs_le lam]
  have hl2 : lam < 1 := lt_of_le_of_lt (le_abs_self lam) hl
  have inv : ∀ i, i < n → v i = 0 ∧ ∑ j ∈ Finset.range i, v j = 0 := by
    intro i
    induction i with
    | zero => intro _; exact ⟨hv0, by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hd := thr_diff h i hi
      rw [h1, h2] at hd
      have hne : lam + c (i + 1) ≠ 0 := by
        rcases hc (i + 1) with h | h <;> rw [h] <;> intro h' <;> linarith
      have : v (i + 1) = 0 := by
        have : (lam + c (i + 1)) * v (i + 1) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hne
      refine ⟨this, ?_⟩
      rw [Finset.sum_range_succ, h1, h2]; simp
  exact fun i hi => (inv i hi).1

end Threshold

section ThresholdV

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A switched and relabelled threshold Seidel matrix: in the order given by `e`, the entry
between positions `k ≠ l` is `c (max k l)`, then conjugated by the signs `σ`. -/
def thrV {n : ℕ} (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ) : Matrix V V ℝ :=
  fun i j => if i = j then 0 else σ i * σ j * c (max (e.symm i).val (e.symm j).val)

omit [Fintype V] in
lemma thrV_symm {n : ℕ} (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ) (i j : V) :
    thrV e σ c i j = thrV e σ c j i := by
  unfold thrV
  by_cases h : i = j
  · subst h; rfl
  · have h' : j ≠ i := Ne.symm h
    simp only [h, h', ↓reduceIte, max_comm]; ring

omit [Fintype V] in
lemma thrV_isHermitian {n : ℕ} (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ) :
    (thrV e σ c).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, thrV_symm e σ c j i]

omit [Fintype V] in
lemma thrV_sq {n : ℕ} (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1) (i j : V) :
    thrV e σ c i j ^ 2 = if i = j then 0 else 1 := by
  unfold thrV
  split_ifs
  · norm_num
  · rcases hσ i with h1 | h1 <;> rcases hσ j with h2 | h2 <;>
      rcases hc (max (e.symm i).val (e.symm j).val) with h3 | h3 <;>
      rw [h1, h2, h3] <;> norm_num

lemma thrV_eig_zero {n : ℕ} (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1) (hn : 2  ≤  n)
    (v : V → ℝ) (lam : ℝ) (hl : |lam| < 1) (hv : thrV e σ c *ᵥ v = lam • v) : v = 0 := by
  set w : ℕ → ℝ := fun j => if h : j < n then σ (e ⟨j, h⟩) * v (e ⟨j, h⟩) else 0 with hw
  have hσ2 : ∀ x, σ x * σ x = 1 := fun x => by rcases hσ x with h | h <;> rw [h] <;> norm_num
  have rows : ThrRows n c w lam := by
    intro i hi
    set k : Fin n := ⟨i, hi⟩
    have h0 := congrFun hv (e k)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h0
    rw [← e.sum_comp] at h0
    have h1 : ∑ l : Fin n, (if k = l then (0:ℝ) else c (max i l.val)) * w l.val = lam * w i := by
      have := congrArg (fun t => σ (e k) * t) h0
      simp only [Finset.mul_sum] at this
      have hwi : w i = σ (e k) * v (e k) := by simp [hw, hi, k]
      rw [hwi]
      convert this using 1
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hwl : w l.val = σ (e l) * v (e l) := by simp [hw, l.isLt]
        rw [hwl]
        unfold thrV
        simp only [e.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
        split_ifs with hkl
        · simp
        · have : max i l.val = max k.val l.val := rfl
          rw [this]
          have := hσ2 (e k)
          linear_combination (-(c (max k.val l.val) * σ (e l) * v (e l))) * this
      · ring
    have h1' : ∑ l : Fin n, (if i = l.val then (0:ℝ) else c (max i l.val)) * w l.val
        = lam * w i := by
      rw [← h1]; refine Finset.sum_congr rfl fun l _ => ?_; simp [k, Fin.ext_iff]
    clear h1
    have h1 := h1'
    rw [Fin.sum_univ_eq_sum_range
      (fun j => (if i = j then (0:ℝ) else c (max i j)) * w j) n] at h1
    · rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hi), Finset.sum_eq_sum_Ico_succ_bot hi]
        at h1
      simp only [↓reduceIte, zero_mul, zero_add] at h1
      have hA : ∑ j ∈ Finset.range i, (if i = j then (0:ℝ) else c (max i j)) * w j =
          c i * ∑ j ∈ Finset.range i, w j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_range.mp hj
        simp only [show ¬ (i = j) by omega, ↓reduceIte]
        rw [max_eq_left (by omega)]
      have hB : ∑ j ∈ Finset.Ico (i + 1) n, (if i = j then (0:ℝ) else c (max i j)) * w j =
          ∑ j ∈ Finset.Ico (i + 1) n, c j * w j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj := Finset.mem_Ico.mp hj
        simp only [show ¬ (i = j) by omega, ↓reduceIte]
        rw [max_eq_right (by omega)]
      rw [hA, hB] at h1
      exact h1
  have hz := thr_eig_zero rows hc hl hn
  funext x
  have := hz (e.symm x).val (e.symm x).isLt
  simp only [hw, (e.symm x).isLt, dite_true, Fin.eta, e.apply_symm_apply] at this
  have hs := hσ2 x
  simp only [Pi.zero_apply]
  rcases mul_eq_zero.mp this with h | h
  · rw [h] at hs; norm_num at hs
  · exact h

lemma thrV_spread (e : Fin (Fintype.card V) ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1) (hn : 2  ≤  Fintype.card V)
    (p q : V → ℝ) (hpq : p ⬝ᵥ q = 0) :
    4 * (p ⬝ᵥ (thrV e σ c *ᵥ q))  ≤  Real.sqrt (Mn (Fintype.card V)) * (p ⬝ᵥ p + q ⬝ᵥ q) := by
  have hT := thrV_isHermitian e σ c
  apply four_quad_le_of_eig hT hn _ _ _ p q hpq
  · intro k
    by_contra hk
    push Not at hk
    have h0 := thrV_eig_zero e σ c hσ hc hn (ev hT k) (hT.eigenvalues k) hk (ev_mulVec hT k)
    have h1 := ev_orth hT k k
    rw [h0] at h1
    simp at h1
  · rw [sum_eigenvalues_sq hT]
    simp_rw [thrV_sq e σ c hσ hc]
    have : ∀ i : V, ∑ j : V, (if i = j then (0:ℝ) else 1) = (Fintype.card V : ℝ) - 1 := by
      intro i
      have : ∀ j : V, (if i = j then (0:ℝ) else 1) = 1 - (if i = j then 1 else 0) := by
        intro j; split_ifs <;> norm_num
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
      simp
    simp_rw [this]
    simp; ring
  · have := hT.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag, thrV, ↓reduceIte, Finset.sum_const_zero] at this
    simpa using this.symm

end ThresholdV

section Reduction

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma pair_nonneg (t s x : ℝ) (ht : t = 1 ∨ t = -1) (hs : |s|  ≤  1) (htx : 0  ≤  t * x) :
    0  ≤  (t - s) * x := by
  have := abs_le.mp hs
  rcases ht with rfl | rfl
  · nlinarith
  · nlinarith

lemma key_cross (a b a' b' : ℝ) (ha : 0  ≤  a) (hb : 0  ≤  b) (ha' : 0  ≤  a') (hb' : 0  ≤  b')
    (h : b / (a + b)  ≤  b' / (a' + b')) : a' * b  ≤  a * b' := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h1 | h1
  · have : a = 0 := by linarith
    have : b = 0 := by linarith
    subst_vars; simp
  rcases eq_or_lt_of_le (add_nonneg ha' hb') with h2 | h2
  · have : a' = 0 := by linarith
    have : b' = 0 := by linarith
    subst_vars; simp
  rw [div_le_div_iff₀ h1 h2] at h
  nlinarith

omit [DecidableEq V] in
lemma quad_nonneg_of_pairs (D : Matrix V V ℝ) (hD : ∀ i j, D i j = D j i) (p q : V → ℝ)
    (h : ∀ i j, 0  ≤  D i j * (p i * q j + p j * q i)) : 0  ≤  p ⬝ᵥ (D *ᵥ q) := by
  have e1 : p ⬝ᵥ (D *ᵥ q) = ∑ i, ∑ j, D i j * p i * q j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  have e2 : ∑ i, ∑ j, D i j * p j * q i = ∑ i, ∑ j, D i j * p i * q j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hD j i]
  have e3 : 2 * (p ⬝ᵥ (D *ᵥ q)) = ∑ i, ∑ j, D i j * (p i * q j + p j * q i) := by
    have : ∑ i, ∑ j, D i j * (p i * q j + p j * q i) =
        ∑ i, ∑ j, D i j * p i * q j + ∑ i, ∑ j, D i j * p j * q i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, e2, e1]; ring
  have : 0  ≤  ∑ i, ∑ j, D i j * (p i * q j + p j * q i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h i j
  linarith

/-- **Seidel quadratic-form spread bound.** For a symmetric real matrix with zero diagonal and
entries of absolute value at most one (in particular every Seidel matrix), and orthogonal
vectors `p, q`, `4 pᵀ S q  ≤  √M_n (|p|² + |q|²)` where `M_n = (n-2)² + 4⌊n²/4⌋`. -/
theorem seidel_bilinear_bound (S : Matrix V V ℝ) (hsym : ∀ i j, S i j = S j i)
    (hdiag : ∀ i, S i i = 0) (hbd : ∀ i j, |S i j|  ≤  1) (hn : 2  ≤  Fintype.card V)
    (p q : V → ℝ) (hpq : p ⬝ᵥ q = 0) :
    4 * (p ⬝ᵥ (S *ᵥ q))  ≤  Real.sqrt (Mn (Fintype.card V)) * (p ⬝ᵥ p + q ⬝ᵥ q) := by
  classical
  set n := Fintype.card V
  set σ : V → ℝ := fun i => if 0  ≤  p i then 1 else -1 with hσdef
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    simp only [hσdef]; split_ifs <;> simp
  have hσp : ∀ i, σ i * p i = |p i| := fun i => by
    simp only [hσdef]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hσq : ∀ i, |σ i * q i| = |q i| := fun i => by
    rw [abs_mul]; rcases hσ i with h | h <;> rw [h] <;> simp
  set key : V → ℝ := fun i => |q i| / (|p i| + |q i|) with hkey
  set e0 : Fin n ≃ V := (Fintype.equivFin V).symm
  set f : Fin n → ℝ := key ∘ e0
  set e : Fin n ≃ V := (Tuple.sort f).trans e0 with he
  have hmono : Monotone (fun k => key (e k)) := Tuple.monotone_sort f
  set c : ℕ → ℝ := fun l => if h : l < n then (if 0  ≤  σ (e ⟨l, h⟩) * q (e ⟨l, h⟩) then 1 else -1)
    else 1 with hcdef
  have hc : ∀ l, c l = 1 ∨ c l = -1 := fun l => by
    simp only [hcdef]; split_ifs <;> simp
  have hcq : ∀ l : Fin n, c l.val * (σ (e l) * q (e l)) = |q (e l)| := fun l => by
    simp only [hcdef, l.isLt, dite_true, Fin.eta]
    rw [← hσq (e l)]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  set T := thrV e σ c
  -- the pair inequality in the ordered case
  have hord : ∀ k l : Fin n, k < l →
      0  ≤  (T (e k) (e l) - S (e k) (e l)) * (p (e k) * q (e l) + p (e l) * q (e k)) := by
    intro k l hkl
    have hne : e k ≠ e l := fun h => (ne_of_lt hkl) (e.injective h)
    have hT : T (e k) (e l) = σ (e k) * σ (e l) * c l.val := by
      simp only [T, thrV, hne, ↓reduceIte, e.symm_apply_apply]
      rw [max_eq_right (le_of_lt (Fin.lt_def.mp hkl))]
    apply pair_nonneg
    · rw [hT]
      rcases hσ (e k) with h1 | h1 <;> rcases hσ (e l) with h2 | h2 <;>
        rcases hc l.val with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
    · exact hbd _ _
    · rw [hT]
      have hk := hmono (le_of_lt hkl)
      simp only [hkey] at hk
      have hcr := key_cross _ _ _ _ (abs_nonneg (p (e k))) (abs_nonneg (q (e k)))
        (abs_nonneg (p (e l))) (abs_nonneg (q (e l))) hk
      have h1 := hcq l
      have h2 : -|q (e k)|  ≤  c l.val * (σ (e k) * q (e k)) := by
        have : |c l.val * (σ (e k) * q (e k))| = |q (e k)| := by
          rw [abs_mul, hσq]; rcases hc l.val with h | h <;> rw [h] <;> simp
        rw [← this]; exact neg_abs_le _
      have hid : σ (e k) * σ (e l) * c l.val * (p (e k) * q (e l) + p (e l) * q (e k)) =
          (σ (e k) * p (e k)) * (c l.val * (σ (e l) * q (e l))) +
          (σ (e l) * p (e l)) * (c l.val * (σ (e k) * q (e k))) := by ring
      rw [hid, hσp, hσp, h1]
      nlinarith [abs_nonneg (p (e l))]
  have hpair : ∀ i j, 0  ≤  (T - S) i j * (p i * q j + p j * q i) := by
    intro i j
    rw [Matrix.sub_apply]
    obtain ⟨k, rfl⟩ := e.surjective i
    obtain ⟨l, rfl⟩ := e.surjective j
    rcases lt_trichotomy k l with h | h | h
    · exact hord k l h
    · subst h
      simp [T, thrV, hdiag]
    · have := hord l k h
      rw [show T (e l) (e k) = T (e k) (e l) from thrV_symm e σ c _ _, hsym (e l) (e k)] at this
      linarith
  have hDsym : ∀ i j, (T - S) i j = (T - S) j i := by
    intro i j; simp only [Matrix.sub_apply, T, thrV_symm e σ c i j, hsym i j]
  have hle := quad_nonneg_of_pairs (T - S) hDsym p q hpair
  rw [Matrix.sub_mulVec, dotProduct_sub] at hle
  have hTb := thrV_spread e σ c hσ hc hn p q hpq
  linarith

/-- Corollary: for unit vectors `w, z`, `wᵀ S w - zᵀ S z  ≤  √M_n`. -/
lemma seidel_quad_diff (S : Matrix V V ℝ) (hsym : ∀ i j, S i j = S j i)
    (hdiag : ∀ i, S i i = 0) (hbd : ∀ i j, |S i j|  ≤  1) (hn : 2  ≤  Fintype.card V)
    (w z : V → ℝ) (hw : w ⬝ᵥ w = 1) (hz : z ⬝ᵥ z = 1) :
    w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z)  ≤  Real.sqrt (Mn (Fintype.card V)) := by
  have hST : Sᵀ = S := by ext i j; simp [hsym j i]
  have hcomm : z ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (S *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hST, dotProduct_comm]
  have hpq : (w + z) ⬝ᵥ (w - z) = 0 := by
    simp only [add_dotProduct, dotProduct_sub, hw, hz, dotProduct_comm z w]; ring
  have h := seidel_bilinear_bound S hsym hdiag hbd hn (w + z) (w - z) hpq
  have e1 : (w + z) ⬝ᵥ (S *ᵥ (w - z)) = w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z) := by
    simp only [Matrix.mulVec_sub, add_dotProduct, dotProduct_sub, hcomm]; ring
  have e2 : (w + z) ⬝ᵥ (w + z) + (w - z) ⬝ᵥ (w - z) = 4 := by
    simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, hw, hz,
      dotProduct_comm z w]; ring
  rw [e1, e2] at h
  linarith

end Reduction

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A Seidel matrix: symmetric, zero diagonal, off-diagonal entries `±1`. -/
def IsSeidel (S : Matrix V V ℝ) : Prop :=
  (∀ i j, S i j = S j i) ∧ (∀ i, S i i = 0) ∧ (∀ i j, i ≠ j → S i j = 1 ∨ S i j = -1)

omit [Fintype V] in
lemma IsSeidel.abs_le {S : Matrix V V ℝ} (hS : IsSeidel S) (i j : V) : |S i j|  ≤  1 := by
  by_cases h : i = j
  · subst h; rw [hS.2.1]; simp
  · rcases hS.2.2 i j h with h' | h' <;> rw [h'] <;> simp

/-- **Sharp Seidel spread bound.** For every Seidel matrix of order `n  ≥  2`, the square of the
difference of any two eigenvalues (in particular of largest minus smallest) is at most
`M_n = (n-2)² + 4⌊n²/4⌋`. -/
theorem seidel_spread_sq_le {S : Matrix V V ℝ} (hS : IsSeidel S) (hH : S.IsHermitian)
    (hn : 2  ≤  Fintype.card V) (k l : V) :
    (hH.eigenvalues k - hH.eigenvalues l) ^ 2  ≤ 
      ((Fintype.card V : ℝ) - 2) ^ 2 + 4 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) := by
  have h := seidel_quad_diff S hS.1 hS.2.1 hS.abs_le hn (ev hH k) (ev hH l)
    (by simpa using ev_orth hH k k) (by simpa using ev_orth hH l l)
  have hq : ∀ m, ev hH m ⬝ᵥ (S *ᵥ ev hH m) = hH.eigenvalues m := fun m => by
    rw [ev_mulVec, dotProduct_smul, ev_orth]; simp
  rw [hq, hq] at h
  have h0 : 0  ≤  Mn (Fintype.card V) := by unfold Mn; positivity
  rcases le_or_gt 0 (hH.eigenvalues k - hH.eigenvalues l) with hp | hp
  · have := pow_le_pow_left₀ hp h 2
    rw [Real.sq_sqrt h0] at this
    exact this
  · -- swap roles
    have h' := seidel_quad_diff S hS.1 hS.2.1 hS.abs_le hn (ev hH l) (ev hH k)
      (by simpa using ev_orth hH l l) (by simpa using ev_orth hH k k)
    rw [hq, hq] at h'
    have := pow_le_pow_left₀ (by linarith) h' 2
    rw [Real.sq_sqrt h0] at this
    have e : (hH.eigenvalues k - hH.eigenvalues l) ^ 2 =
        (hH.eigenvalues l - hH.eigenvalues k) ^ 2 := by ring
    rw [e]; exact this

/-- **Seidel spread bound (form used for the conjecture).** For every Seidel matrix of order
`n  ≥  2`, the difference of any two eigenvalues is at most `√(2n² - 4n + 4)`. -/
theorem seidel_spread_le {S : Matrix V V ℝ} (hS : IsSeidel S) (hH : S.IsHermitian)
    (hn : 2  ≤  Fintype.card V) (k l : V) :
    hH.eigenvalues k - hH.eigenvalues l  ≤  Real.sqrt (2 * (Fintype.card V : ℝ) ^ 2
      - 4 * Fintype.card V + 4) := by
  have h := seidel_quad_diff S hS.1 hS.2.1 hS.abs_le hn (ev hH k) (ev hH l)
    (by simpa using ev_orth hH k k) (by simpa using ev_orth hH l l)
  have hq : ∀ m, ev hH m ⬝ᵥ (S *ᵥ ev hH m) = hH.eigenvalues m := fun m => by
    rw [ev_mulVec, dotProduct_smul, ev_orth]; simp
  rw [hq, hq] at h
  exact h.trans (Real.sqrt_le_sqrt (Mn_le_Kc _))

omit [Fintype V] [DecidableEq V] in
lemma adjMatrix_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]

/-- The second-largest adjacency eigenvalue `λ₂(G)` (counted with multiplicity) of a simple graph
on at least two vertices: Mathlib's `eigenvalues₀` lists the eigenvalues in nonincreasing order
(`Matrix.IsHermitian.eigenvalues₀_antitone`), and `λ₂` is the entry at index `1`. -/
noncomputable def lambda2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2  ≤  Fintype.card V) : ℝ :=
  (adjMatrix_isHermitian G).eigenvalues₀ ⟨1, h⟩

lemma lambda2_antitone_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2  ≤  Fintype.card V) :
    lambda2 G h  ≤  (adjMatrix_isHermitian G).eigenvalues₀ ⟨0, by omega⟩ ∧
      ∀ k : Fin (Fintype.card V), 1  ≤  k.val →
        (adjMatrix_isHermitian G).eigenvalues₀ k  ≤  lambda2 G h :=
  ⟨(adjMatrix_isHermitian G).eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)),
    fun k hk => (adjMatrix_isHermitian G).eigenvalues₀_antitone (Fin.le_def.mpr hk)⟩

/-- Courant–Fischer step: there is a unit vector orthogonal to any given vector whose Rayleigh
quotient is at least the second-largest eigenvalue. -/
lemma exists_unit_perp {A : Matrix V V ℝ} (hA : A.IsHermitian) (h : 2  ≤  Fintype.card V)
    (u : V → ℝ) :
    ∃ z : V → ℝ, z ⬝ᵥ z = 1 ∧ z ⬝ᵥ u = 0 ∧ hA.eigenvalues₀ ⟨1, h⟩  ≤  z ⬝ᵥ (A *ᵥ z) := by
  set E : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  set i0 := E ⟨0, by omega⟩
  set i1 := E ⟨1, h⟩
  have hμ0 : hA.eigenvalues i0 = hA.eigenvalues₀ ⟨0, by omega⟩ := by
    simp [Matrix.IsHermitian.eigenvalues, i0, E]
  have hμ1 : hA.eigenvalues i1 = hA.eigenvalues₀ ⟨1, h⟩ := by
    simp [Matrix.IsHermitian.eigenvalues, i1, E]
  have hle : hA.eigenvalues₀ ⟨1, h⟩  ≤  hA.eigenvalues₀ ⟨0, by omega⟩ :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
  have hne : i0 ≠ i1 := by
    intro h'; have := E.injective h'; simp [Fin.ext_iff] at this
  -- combination of two eigenvectors
  have comb : ∀ α β : ℝ, (α • ev hA i0 + β • ev hA i1) ⬝ᵥ (α • ev hA i0 + β • ev hA i1)
      = α ^ 2 + β ^ 2 ∧
      (α • ev hA i0 + β • ev hA i1) ⬝ᵥ (A *ᵥ (α • ev hA i0 + β • ev hA i1)) =
      α ^ 2 * hA.eigenvalues i0 + β ^ 2 * hA.eigenvalues i1 := by
    intro α β
    have o00 := ev_orth hA i0 i0
    have o11 := ev_orth hA i1 i1
    have o01 := ev_orth hA i0 i1
    have o10 := ev_orth hA i1 i0
    simp only [ite_true, hne, Ne.symm hne, ite_false] at o00 o11 o01 o10
    constructor
    · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, o00, o11,
        o01, o10, smul_eq_mul]; ring
    · simp only [Matrix.mulVec_add, Matrix.mulVec_smul, ev_mulVec, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, o00, o11, o01, o10, smul_eq_mul]
      ring
  set a0 := u ⬝ᵥ ev hA i0
  set a1 := u ⬝ᵥ ev hA i1
  by_cases hz : a0 = 0 ∧ a1 = 0
  · refine ⟨ev hA i1, by simpa using ev_orth hA i1 i1, by rw [dotProduct_comm]; exact hz.2, ?_⟩
    rw [ev_mulVec, dotProduct_smul, ev_orth]; simp [hμ1]
  · have hpos : 0 < a0 ^ 2 + a1 ^ 2 := by
      rcases not_and_or.mp hz with h' | h'
      · have := pow_pos (abs_pos.mpr h') 2; rw [sq_abs] at this; positivity
      · have := pow_pos (abs_pos.mpr h') 2; rw [sq_abs] at this; positivity
    set r := Real.sqrt (a0 ^ 2 + a1 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    have hr2 : r ^ 2 = a0 ^ 2 + a1 ^ 2 := Real.sq_sqrt hpos.le
    obtain ⟨c1, c2⟩ := comb (a1 / r) (-a0 / r)
    have hab : (a1 / r) ^ 2 + (-a0 / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, neg_sq, ← add_div, hr2]; field_simp; ring
    refine ⟨_, by rw [c1, hab], ?_, ?_⟩
    · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [dotProduct_comm (ev hA i0) u, dotProduct_comm (ev hA i1) u]
      field_simp; ring
    · rw [c2, hμ0, hμ1]
      have : (a1 / r) ^ 2 * hA.eigenvalues₀ ⟨0, by omega⟩ + (-a0 / r) ^ 2 *
          hA.eigenvalues₀ ⟨1, h⟩ - hA.eigenvalues₀ ⟨1, h⟩ =
          (a1 / r) ^ 2 * (hA.eigenvalues₀ ⟨0, by omega⟩ - hA.eigenvalues₀ ⟨1, h⟩) := by
        linear_combination (hA.eigenvalues₀ ⟨1, h⟩) * hab
      nlinarith [mul_nonneg (sq_nonneg (a1 / r)) (sub_nonneg.mpr hle)]


/-- Courant–Fischer, lower direction, in the form needed for the extremal graphs: if `v ⊥ 1` is a
nonzero eigenvector of `A` with eigenvalue `θ` and the Rayleigh quotient of the all-ones vector is
at least `θ`, then `θ  ≤  λ₂(A)`. -/
lemma le_eigenvalues₀_one_of_eigvec {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (h : 2  ≤  Fintype.card V) (v : V → ℝ) (θ : ℝ) (hv0 : v ≠ 0)
    (hv1 : v ⬝ᵥ (fun _ => (1:ℝ)) = 0) (hAv : A *ᵥ v = θ • v)
    (h1 : θ * Fintype.card V  ≤  (fun _ => (1:ℝ)) ⬝ᵥ (A *ᵥ (fun _ => (1:ℝ)))) :
    θ  ≤  hA.eigenvalues₀ ⟨1, h⟩ := by
  set one : V → ℝ := fun _ => 1
  set E : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  set i0 := E ⟨0, by omega⟩
  set lam := hA.eigenvalues₀ ⟨1, h⟩
  have hother : ∀ k, k ≠ i0 → hA.eigenvalues k  ≤  lam := by
    intro k hk
    have : hA.eigenvalues k = hA.eigenvalues₀ (E.symm k) := rfl
    rw [this]
    apply hA.eigenvalues₀_antitone
    rw [Fin.le_def]
    have : (E.symm k).val ≠ 0 := by
      intro h0
      apply hk
      have : E.symm k = ⟨0, by omega⟩ := Fin.ext h0
      simp only [i0, ← this, E.apply_symm_apply]
    simp only; omega
  have hST : Aᵀ = A := by
    ext i j; have := congrFun (congrFun hA j) i
    simp only [Matrix.conjTranspose_apply, star_trivial] at this
    simpa using this.symm
  have hcomm : ∀ x y : V → ℝ, x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
    intro x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hST, dotProduct_comm]
  have hvv : 0 < v ⬝ᵥ v := by
    rcases Function.ne_iff.mp hv0 with ⟨i, hi⟩
    have : 0 < v i * v i := mul_self_pos.mpr hi
    calc 0 < v i * v i := this
      _  ≤  v ⬝ᵥ v := by
        rw [dotProduct]
        exact Finset.single_le_sum (f := fun j => v j * v j)
          (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have hn : (0:ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have h11 : one ⬝ᵥ one = Fintype.card V := by simp [one, dotProduct]
  have h1v : one ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hv1
  have h1Av : one ⬝ᵥ (A *ᵥ v) = 0 := by rw [hAv, dotProduct_smul, h1v, smul_zero]
  have hvA1 : v ⬝ᵥ (A *ᵥ one) = 0 := by rw [hcomm, h1Av]
  have hvAv : v ⬝ᵥ (A *ᵥ v) = θ * (v ⬝ᵥ v) := by rw [hAv, dotProduct_smul, smul_eq_mul]
  -- choose the combination orthogonal to the top eigenvector
  obtain ⟨α, β, hab, horth⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      (α • one + β • v) ⬝ᵥ ev hA i0 = 0 := by
    by_cases hz : v ⬝ᵥ ev hA i0 = 0 ∧ one ⬝ᵥ ev hA i0 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hz.2]⟩
    · refine ⟨v ⬝ᵥ ev hA i0, -(one ⬝ᵥ ev hA i0), ?_, ?_⟩
      · rcases not_and_or.mp hz with h' | h'
        · exact Or.inl h'
        · exact Or.inr (neg_ne_zero.mpr h')
      · simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]; ring
  set z := α • one + β • v
  have hzz : z ⬝ᵥ z = α ^ 2 * Fintype.card V + β ^ 2 * (v ⬝ᵥ v) := by
    simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h11, h1v,
      dotProduct_comm v one, smul_eq_mul]; ring
  have hzpos : 0 < z ⬝ᵥ z := by
    rw [hzz]
    rcases hab with h' | h'
    · have := pow_pos (abs_pos.mpr h') 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h') 2; rw [sq_abs] at this; positivity
  have hzAz : z ⬝ᵥ (A *ᵥ z) = α ^ 2 * (one ⬝ᵥ (A *ᵥ one)) + β ^ 2 * (θ * (v ⬝ᵥ v)) := by
    simp only [z, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, h1Av, hvA1, hvAv, smul_eq_mul]; ring
  have hlow : θ * (z ⬝ᵥ z)  ≤  z ⬝ᵥ (A *ᵥ z) := by
    rw [hzz, hzAz]; nlinarith [sq_nonneg α]
  have hup : z ⬝ᵥ (A *ᵥ z)  ≤  lam * (z ⬝ᵥ z) := by
    rw [quad_expand hA z z, parseval hA z z, Finset.mul_sum]
    apply Finset.sum_le_sum; intro k _
    by_cases hk : k = i0
    · rw [hk, horth]; simp
    · have := hother k hk
      nlinarith [mul_self_nonneg (z ⬝ᵥ ev hA k)]
  have := le_trans hlow hup
  exact le_of_mul_le_mul_right this hzpos

/-- The Seidel matrix `J - I - 2A` of a graph. -/
def seidel (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  fun i j => if i = j then 0 else if G.Adj i j then -1 else 1

omit [Fintype V] in
lemma seidel_isSeidel (G : SimpleGraph V) [DecidableRel G.Adj] : IsSeidel (seidel G) := by
  refine ⟨fun i j => ?_, fun i => by simp [seidel], fun i j h => ?_⟩
  · unfold seidel
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h, G.adj_comm]
  · unfold seidel; simp only [h, ite_false]; split_ifs <;> simp

omit [DecidableEq V] in
lemma two_quad (B S : Matrix V V ℝ) (s : ℝ) [DecidableEq V]
    (hB : ∀ i j, 2 * B i j = 1 - (if i = j then 1 else 0) + s * S i j) (z : V → ℝ) :
    2 * (z ⬝ᵥ (B *ᵥ z)) = (∑ i, z i) ^ 2 - z ⬝ᵥ z + s * (z ⬝ᵥ (S *ᵥ z)) := by
  have e1 : 2 * (z ⬝ᵥ (B *ᵥ z)) = ∑ i, ∑ j, z i * (2 * B i j) * z j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e1]
  simp_rw [hB]
  have : ∀ i j, z i * (1 - (if i = j then (1:ℝ) else 0) + s * S i j) * z j =
      z i * z j - (if i = j then z i * z j else 0) + s * (z i * (S i j * z j)) := by
    intro i j; split_ifs <;> ring
  simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [sq, Finset.sum_mul_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

omit [Fintype V] in
lemma adj_entry (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    2 * G.adjMatrix ℝ i j = 1 - (if i = j then 1 else 0) + (-1) * seidel G i j := by
  simp only [SimpleGraph.adjMatrix_apply, seidel]
  by_cases h : i = j
  · subst h; simp
  · by_cases ha : G.Adj i j
    · simp [h, ha]; norm_num
    · simp [h, ha]

omit [Fintype V] in
lemma compl_adj_entry (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    2 * Gᶜ.adjMatrix ℝ i j = 1 - (if i = j then 1 else 0) + 1 * seidel G i j := by
  simp only [SimpleGraph.adjMatrix_apply, seidel, SimpleGraph.compl_adj]
  by_cases h : i = j
  · subst h; simp
  · by_cases ha : G.Adj i j
    · simp [h, ha]
    · simp [h, ha]; norm_num

/-- **Sharp form.** For every simple graph `G` on `n  ≥  2` vertices,
`λ₂(G) + λ₂(Gᶜ)  ≤  -1 + √M_n / 2` with `M_n = (n-2)² + 4⌊n²/4⌋`. -/
theorem lambda2_add_lambda2_compl_le_sharp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2  ≤  Fintype.card V) :
    lambda2 G hn + lambda2 Gᶜ hn  ≤  -1 + Real.sqrt
      (((Fintype.card V : ℝ) - 2) ^ 2 + 4 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ)) / 2 := by
  set one : V → ℝ := fun _ => 1
  obtain ⟨z, hz1, hz0, hzA⟩ := exists_unit_perp (adjMatrix_isHermitian G) hn one
  obtain ⟨w, hw1, hw0, hwA⟩ := exists_unit_perp (adjMatrix_isHermitian Gᶜ) hn one
  have hsz : ∑ i, z i = 0 := by rw [← hz0]; simp [dotProduct, one]
  have hsw : ∑ i, w i = 0 := by rw [← hw0]; simp [dotProduct, one]
  have h1 := two_quad _ _ _ (adj_entry G) z
  have h2 := two_quad _ _ _ (compl_adj_entry G) w
  rw [hsz, hz1] at h1
  rw [hsw, hw1] at h2
  have hS := seidel_isSeidel G
  have hd := seidel_quad_diff (seidel G) hS.1 hS.2.1 hS.abs_le hn w z hw1 hz1
  unfold lambda2
  simp only [Mn] at hd
  linarith

/-- **Main theorem (Conjecture 17 of Abreu–Brondani–de Lima–Oliveira).** For every simple graph
`G` on `n  ≥  2` vertices, `λ₂(G) + λ₂(Gᶜ)  ≤  -1 + √(n²/2 - n + 1)`. -/
theorem lambda2_add_lambda2_compl_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2  ≤  Fintype.card V) :
    lambda2 G hn + lambda2 Gᶜ hn  ≤ 
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
  have h := lambda2_add_lambda2_compl_le_sharp G hn
  have hK : Real.sqrt (Kc (Fintype.card V)) =
      2 * Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
    have : Kc (Fintype.card V) = 2 ^ 2 * ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
      simp only [Kc]; ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hle : Real.sqrt (Mn (Fintype.card V))  ≤  Real.sqrt (Kc (Fintype.card V)) :=
    Real.sqrt_le_sqrt (Mn_le_Kc _)
  simp only [Mn] at hle
  linarith

/-- **Partial necessity of the equality case.** Equality in the main theorem forces `n` to be
even (the sharp form is strictly smaller at odd orders). The full necessity statement
(`4 ∣ n` and `G` is the four-class path blow-up) is not formalized. -/
theorem even_of_equality (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2  ≤  Fintype.card V)
    (heq : lambda2 G hn + lambda2 Gᶜ hn =
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1)) :
    Even (Fintype.card V) := by
  by_contra hodd
  have ho := Nat.not_even_iff_odd.mp hodd
  have h := lambda2_add_lambda2_compl_le_sharp G hn
  have hM := Mn_odd ho
  simp only [Mn] at hM
  rw [hM] at h
  have hK : Real.sqrt (Kc (Fintype.card V)) =
      2 * Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
    have : Kc (Fintype.card V) = 2 ^ 2 * ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
      simp only [Kc]; ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hlt : Real.sqrt (Kc (Fintype.card V) - 1) < Real.sqrt (Kc (Fintype.card V)) := by
    apply Real.sqrt_lt_sqrt
    · simp only [Kc]; nlinarith [sq_nonneg ((Fintype.card V : ℝ) - 1)]
    · linarith
  linarith

section Extremal

/-! ### The extremal family (sufficiency of the equality case) -/

/-- The four-class path blow-up of order `4t`: classes `0,1,2,3` along a path, consecutive classes
completely joined, the end classes `0` and `3` cliques and the inner classes `1`, `2`
independent sets, each class of size `t`. -/
def pathBlowup (t : ℕ) : SimpleGraph (Fin 4 × Fin t) where
  Adj a b := a ≠ b ∧ ((a.1 = b.1 ∧ (a.1 = 0 ∨ a.1 = 3)) ∨
    a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val)
  symm := ⟨fun a b h => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨Ne.symm h1, ?_⟩
    rcases h2 with ⟨h3, h4⟩ | h3 | h3
    · exact Or.inl ⟨h3.symm, h3 ▸ h4⟩
    · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl h3)⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance (t : ℕ) : DecidableRel (pathBlowup t).Adj := fun a b => by
  unfold pathBlowup; infer_instance

/-- Class-level adjacency pattern. -/
def qpat (c d : Fin 4) : ℝ :=
  if (c = d ∧ (c = 0 ∨ c = 3)) ∨ c.val + 1 = d.val ∨ d.val + 1 = c.val then 1 else 0

lemma pb_entry (t : ℕ) (x y : Fin 4 × Fin t) :
    (pathBlowup t).adjMatrix ℝ x y = if x = y then 0 else qpat x.1 y.1 := by
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h : x = y
  · simp [h]
  · have hiff : (pathBlowup t).Adj x y ↔ ((x.1 = y.1 ∧ (x.1 = 0 ∨ x.1 = 3)) ∨
        x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) := by
      simp only [pathBlowup, ne_eq, h, not_false_eq_true, true_and]
    simp only [qpat, h, ↓reduceIte]
    by_cases hc : (x.1 = y.1 ∧ (x.1 = 0 ∨ x.1 = 3)) ∨ x.1.val + 1 = y.1.val ∨
        y.1.val + 1 = x.1.val
    · simp only [hiff.mpr hc, hc, ↓reduceIte]
    · have hn : ¬ (pathBlowup t).Adj x y := fun h' => hc (hiff.mp h')
      simp only [hn, hc, ↓reduceIte]

lemma pb_mulVec (t : ℕ) (w : Fin 4 → ℝ) (c : Fin 4) (i : Fin t) :
    ((pathBlowup t).adjMatrix ℝ *ᵥ fun x => w x.1) (c, i) =
      t * (qpat c 0 * w 0 + qpat c 1 * w 1 + qpat c 2 * w 2 + qpat c 3 * w 3) -
        qpat c c * w c := by
  simp only [Matrix.mulVec, dotProduct, pb_entry]
  have : ∀ y : Fin 4 × Fin t, (if (c, i) = y then (0:ℝ) else qpat (c, i).1 y.1) * w y.1 =
      qpat c y.1 * w y.1 - (if (c, i) = y then qpat c c * w c else 0) := by
    intro y; split_ifs with h
    · subst h; simp
    · simp
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_four]
  ring

lemma compl_mulVec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V → ℝ) :
    Gᶜ.adjMatrix ℝ *ᵥ v = (fun _ => ∑ j, v j) - v - G.adjMatrix ℝ *ᵥ v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply]
  have : ∀ j, Gᶜ.adjMatrix ℝ i j * v j = v j - (if i = j then v j else 0) -
      G.adjMatrix ℝ i j * v j := by
    intro j
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]
    by_cases h : i = j
    · subst h; simp
    · by_cases ha : G.Adj i j <;> simp [h, ha]
  simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The class vector `(t, b, -b, -t)` with `b = θ - t + 1`. -/
noncomputable def pbVec (t : ℕ) (θ : ℝ) : Fin 4 × Fin t → ℝ :=
  fun x => ![(t : ℝ), θ - t + 1, -(θ - t + 1), -(t : ℝ)] x.1

lemma pbVec_eig (t : ℕ) (θ : ℝ) (hθ : θ ^ 2 + θ = 2 * (t : ℝ) ^ 2 - t) :
    (pathBlowup t).adjMatrix ℝ *ᵥ pbVec t θ = θ • pbVec t θ := by
  funext ⟨c, i⟩
  have := pb_mulVec t ![(t : ℝ), θ - t + 1, -(θ - t + 1), -(t : ℝ)] c i
  rw [show pbVec t θ = fun x => ![(t : ℝ), θ - t + 1, -(θ - t + 1), -(t : ℝ)] x.1 from rfl]
  rw [Pi.smul_apply, this]
  fin_cases c <;> simp [qpat] <;>
    first | ring1 | linear_combination hθ | linear_combination (-1 : ℝ) * hθ

lemma pb_sum (t : ℕ) (w : Fin 4 → ℝ) :
    ∑ x : Fin 4 × Fin t, w x.1 = t * (w 0 + w 1 + w 2 + w 3) := by
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, Fin.sum_univ_four]; ring

lemma pb_card (t : ℕ) : Fintype.card (Fin 4 × Fin t) = 4 * t := by simp

lemma pb_ones (t : ℕ) :
    (fun _ => (1:ℝ)) ⬝ᵥ ((pathBlowup t).adjMatrix ℝ *ᵥ fun _ => (1:ℝ)) =
      8 * (t : ℝ) ^ 2 - 2 * t := by
  have h : ∀ x : Fin 4 × Fin t, ((pathBlowup t).adjMatrix ℝ *ᵥ fun _ => (1:ℝ)) x =
      (fun c : Fin 4 => t * (qpat c 0 + qpat c 1 + qpat c 2 + qpat c 3) - qpat c c) x.1 := by
    rintro ⟨c, i⟩
    have := pb_mulVec t (fun _ => 1) c i
    simpa using this
  simp only [dotProduct, one_mul]
  simp_rw [h]
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, qpat]; ring

/-- The path blow-up with `t  ≥  1` has at least two vertices. -/
lemma pb_two_le (t : ℕ) (ht : 1  ≤  t) : 2  ≤  Fintype.card (Fin 4 × Fin t) := by
  rw [pb_card]; omega

/-- Equality for the path blow-up, for an arbitrary proof of `2  ≤  n` (helper). -/
lemma pathBlowup_equality_aux (t : ℕ) (ht : 1  ≤  t)
    (hn : 2  ≤  Fintype.card (Fin 4 × Fin t)) :
    lambda2 (pathBlowup t) hn + lambda2 (pathBlowup t)ᶜ hn =
      -1 + Real.sqrt ((Fintype.card (Fin 4 × Fin t) : ℝ) ^ 2 / 2 -
        Fintype.card (Fin 4 × Fin t) + 1) := by
  apply le_antisymm (lambda2_add_lambda2_compl_le _ hn)
  rw [pb_card]
  push_cast
  have htR : (1:ℝ)  ≤  t := by exact_mod_cast ht
  set ρ := Real.sqrt (((4:ℝ) * t) ^ 2 / 2 - 4 * t + 1)
  have hρ2 : ρ ^ 2 = 8 * (t:ℝ) ^ 2 - 4 * t + 1 := by
    rw [Real.sq_sqrt (by nlinarith)]; ring
  have hρ0 : 0  ≤  ρ := Real.sqrt_nonneg _
  have hρle : ρ  ≤  4 * t := by nlinarith
  set θp := (ρ - 1) / 2
  set θm := -(ρ + 1) / 2
  have hθp : θp ^ 2 + θp = 2 * (t : ℝ) ^ 2 - t := by simp only [θp]; nlinarith
  have hθm : θm ^ 2 + θm = 2 * (t : ℝ) ^ 2 - t := by simp only [θm]; nlinarith
  have hne : ∀ θ, pbVec t θ ≠ 0 := by
    intro θ h0
    have := congrFun h0 (0, ⟨0, ht⟩)
    simp [pbVec] at this
    omega
  have hperp : ∀ θ, pbVec t θ ⬝ᵥ (fun _ => (1:ℝ)) = 0 := by
    intro θ
    simp only [dotProduct, mul_one]
    rw [show (∑ x : Fin 4 × Fin t, pbVec t θ x) =
      ∑ x : Fin 4 × Fin t, ![(t : ℝ), θ - t + 1, -(θ - t + 1), -(t : ℝ)] x.1 from rfl, pb_sum]
    simp only [Matrix.cons_val]
    ring
  have hcard : ((Fintype.card (Fin 4 × Fin t) : ℕ) : ℝ) = 4 * t := by rw [pb_card]; push_cast; ring
  -- lower bound for G
  have hG : θp  ≤  lambda2 (pathBlowup t) hn := by
    apply le_eigenvalues₀_one_of_eigvec _ hn (pbVec t θp) θp (hne θp) (hperp θp)
      (pbVec_eig t θp hθp)
    rw [pb_ones, hcard]; simp only [θp]; nlinarith
  -- lower bound for the complement
  have hGc : θp  ≤  lambda2 (pathBlowup t)ᶜ hn := by
    have hv : (pathBlowup t)ᶜ.adjMatrix ℝ *ᵥ pbVec t θm = θp • pbVec t θm := by
      rw [compl_mulVec, pbVec_eig t θm hθm]
      have hs : ∑ j, pbVec t θm j = 0 := by
        have := hperp θm; simpa [dotProduct] using this
      funext x
      simp only [hs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, θp, θm]
      ring
    apply le_eigenvalues₀_one_of_eigvec _ hn (pbVec t θm) θp (hne θm) (hperp θm) hv
    rw [compl_mulVec]
    simp only [dotProduct_sub]
    have h1 : (fun _ => (1:ℝ)) ⬝ᵥ (fun _ : Fin 4 × Fin t => ∑ j : Fin 4 × Fin t, (1:ℝ))
        = (4 * t) * (4 * t) := by
      simp [dotProduct]
    have h2 : (fun _ => (1:ℝ)) ⬝ᵥ (fun _ : Fin 4 × Fin t => (1:ℝ)) = 4 * t := by
      simp [dotProduct]
    rw [h1, h2, pb_ones, hcard]; simp only [θp]; nlinarith
  unfold lambda2 at hG hGc ⊢
  simp only [θp] at hG hGc
  linarith

end Extremal

section Attain

/-! ### Attainment of `M_n` -/

lemma rayleigh_bounds {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (kM km : V) (hM : ∀ k, hA.eigenvalues k  ≤  hA.eigenvalues kM)
    (hm : ∀ k, hA.eigenvalues km  ≤  hA.eigenvalues k) (x : V → ℝ) :
    hA.eigenvalues km * (x ⬝ᵥ x)  ≤  x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x)  ≤  hA.eigenvalues kM * (x ⬝ᵥ x) := by
  rw [quad_expand hA x x, parseval hA x x, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum; intro k _
    nlinarith [hm k, mul_self_nonneg (x ⬝ᵥ ev hA k)]
  · apply Finset.sum_le_sum; intro k _
    nlinarith [hM k, mul_self_nonneg (x ⬝ᵥ ev hA k)]


/-- **Sufficiency of the equality case.** For every `t  ≥  1`, the four-class path blow-up of order
`n = 4t` attains equality: `λ₂(G) + λ₂(Gᶜ) = -1 + √(n²/2 - n + 1)`. The hypothesis `2  ≤  n`
needed by `lambda2` is discharged by `pb_two_le`. -/
theorem pathBlowup_equality (t : ℕ) (ht : 1  ≤  t) :
    lambda2 (pathBlowup t) (pb_two_le t ht) + lambda2 (pathBlowup t)ᶜ (pb_two_le t ht) =
      -1 + Real.sqrt ((Fintype.card (Fin 4 × Fin t) : ℝ) ^ 2 / 2 -
        Fintype.card (Fin 4 × Fin t) + 1) :=
  pathBlowup_equality_aux t ht (pb_two_le t ht)

/-- The two-block Seidel matrix `[[J - I, J], [J, I - J]]`. -/
def blockSeidel (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  fun i j => if i = j then 0 else
    match i, j with
    | Sum.inr _, Sum.inr _ => -1
    | _, _ => 1

lemma blockSeidel_isSeidel (p q : ℕ) : IsSeidel (blockSeidel p q) := by
  refine ⟨fun i j => ?_, fun i => by simp [blockSeidel], fun i j h => ?_⟩
  · unfold blockSeidel
    by_cases h : i = j
    · subst h; rfl
    · simp only [h, Ne.symm h, ↓reduceIte]
      rcases i with i | i <;> rcases j with j | j <;> rfl
  · unfold blockSeidel
    simp only [h, ↓reduceIte]
    rcases i with i | i <;> rcases j with j | j <;> simp

lemma blockSeidel_isHermitian (p q : ℕ) : (blockSeidel p q).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, (blockSeidel_isSeidel p q).1 j i]

/-- Block vector: `α` on the first block, `β` on the second. -/
def blockVec (p q : ℕ) (α β : ℝ) : Fin p ⊕ Fin q → ℝ := Sum.elim (fun _ => α) (fun _ => β)

lemma bs_ll (p q : ℕ) (i j : Fin p) :
    blockSeidel p q (Sum.inl i) (Sum.inl j) = if i = j then 0 else 1 := by
  unfold blockSeidel; by_cases h : i = j <;> simp [h]

lemma bs_lr (p q : ℕ) (i : Fin p) (j : Fin q) : blockSeidel p q (Sum.inl i) (Sum.inr j) = 1 := by
  simp [blockSeidel]

lemma bs_rl (p q : ℕ) (i : Fin q) (j : Fin p) : blockSeidel p q (Sum.inr i) (Sum.inl j) = 1 := by
  simp [blockSeidel]

lemma bs_rr (p q : ℕ) (i j : Fin q) :
    blockSeidel p q (Sum.inr i) (Sum.inr j) = if i = j then 0 else -1 := by
  unfold blockSeidel; by_cases h : i = j <;> simp [h]

lemma blockSeidel_mulVec (p q : ℕ) (α β : ℝ) :
    blockSeidel p q *ᵥ blockVec p q α β =
      blockVec p q ((p - 1) * α + q * β) (p * α - (q - 1) * β) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, blockVec, Sum.elim_inl,
    Sum.elim_inr]
  rcases i with i | i
  · simp only [bs_ll, bs_lr, Sum.elim_inl]
    have : ∀ j : Fin p, (if i = j then (0:ℝ) else 1) * α = α - (if i = j then α else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp; ring
  · simp only [bs_rl, bs_rr, Sum.elim_inr]
    have : ∀ j : Fin q, (if i = j then (0:ℝ) else -1) * β = -β + (if i = j then β else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp; ring

lemma blockVec_dot (p q : ℕ) (α β : ℝ) :
    blockVec p q α β ⬝ᵥ blockVec p q α β = p * α ^ 2 + q * β ^ 2 := by
  simp [dotProduct, Fintype.sum_sum_type, blockVec]; ring

/-- **The maximum Seidel spread is attained.** For every `n  ≥  2` there is a Seidel matrix of order
`n` (two blocks of sizes `⌊n/2⌋` and `⌈n/2⌉`) whose largest and smallest eigenvalues differ by
exactly `√M_n`; together with `seidel_spread_sq_le` this shows that `M_n` is the exact maximum. -/
theorem seidel_spread_attained (n : ℕ) (hn : 2  ≤  n) :
    ∃ p q : ℕ, p + q = n ∧ ∃ kM km : Fin p ⊕ Fin q,
      (∀ k, (blockSeidel_isHermitian p q).eigenvalues k  ≤ 
        (blockSeidel_isHermitian p q).eigenvalues kM) ∧
      (∀ k, (blockSeidel_isHermitian p q).eigenvalues km  ≤ 
        (blockSeidel_isHermitian p q).eigenvalues k) ∧
      ((blockSeidel_isHermitian p q).eigenvalues kM -
        (blockSeidel_isHermitian p q).eigenvalues km) ^ 2 =
        ((n : ℝ) - 2) ^ 2 + 4 * ((n ^ 2 / 4 : ℕ) : ℝ) := by
  set p := n / 2
  set q := n - n / 2
  have hp1 : 1  ≤  p := by omega
  have hq1 : 1  ≤  q := by omega
  have hpq : p * q = n ^ 2 / 4 := by
    rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
    · have h1 : p = t := by omega
      have h2 : q = t := by omega
      rw [h1, h2, ht]
      have : (t + t) ^ 2 = 4 * (t * t) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
    · have h1 : p = t := by omega
      have h2 : q = t + 1 := by omega
      rw [h1, h2, ht]
      have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
      rw [this]; omega
  refine ⟨p, q, by omega, ?_⟩
  set hH := blockSeidel_isHermitian p q
  have hcard : 2  ≤  Fintype.card (Fin p ⊕ Fin q) := by simp; omega
  have hne : (Finset.univ : Finset (Fin p ⊕ Fin q)).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
  obtain ⟨kM, -, hkM⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues hne
  obtain ⟨km, -, hkm⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues hne
  have hM : ∀ k, hH.eigenvalues k  ≤  hH.eigenvalues kM := fun k => hkM k (Finset.mem_univ _)
  have hm : ∀ k, hH.eigenvalues km  ≤  hH.eigenvalues k := fun k => hkm k (Finset.mem_univ _)
  refine ⟨kM, km, hM, hm, ?_⟩
  set Mv : ℝ := ((n : ℝ) - 2) ^ 2 + 4 * ((n ^ 2 / 4 : ℕ) : ℝ)
  have hpR : (1:ℝ)  ≤  p := by exact_mod_cast hp1
  have hqR : (1:ℝ)  ≤  q := by exact_mod_cast hq1
  have hnR : (n : ℝ) = p + q := by
    have : n = p + q := by omega
    rw [this]; push_cast; ring
  have hMv : Mv = ((p : ℝ) - q) ^ 2 + 4 * (((p : ℝ) - 1) * (q - 1) + p * q) := by
    simp only [Mv]; rw [← hpq]; push_cast; rw [hnR]; ring
  have hMv0 : 0  ≤  Mv := by simp only [Mv]; positivity
  set r := Real.sqrt Mv
  have hr2 : r ^ 2 = Mv := Real.sq_sqrt hMv0
  have hr0 : 0  ≤  r := Real.sqrt_nonneg _
  -- eigenvectors for θ = ((p - q) ± r)/2
  have eig : ∀ θ : ℝ, (θ + q - 1) * (θ - p + 1) = p * q →
      blockSeidel p q *ᵥ blockVec p q q (θ - p + 1) = θ • blockVec p q q (θ - p + 1) := by
    intro θ hθ
    rw [blockSeidel_mulVec]
    funext i
    rcases i with i | i
    · simp [blockVec]; ring
    · simp [blockVec]; linear_combination (-1 : ℝ) * hθ
  have bound : ∀ θ : ℝ, (θ + q - 1) * (θ - p + 1) = p * q →
      hH.eigenvalues km  ≤  θ ∧ θ  ≤  hH.eigenvalues kM := by
    intro θ hθ
    set x := blockVec p q q (θ - p + 1)
    have hxx : 0 < x ⬝ᵥ x := by
      rw [blockVec_dot]; have : (0:ℝ) < p * (q:ℝ) ^ 2 := by positivity
      nlinarith [sq_nonneg (θ - p + 1)]
    have hq := (rayleigh_bounds hH kM km hM hm x)
    rw [eig θ hθ, dotProduct_smul, smul_eq_mul] at hq
    exact ⟨le_of_mul_le_mul_right hq.1 hxx, le_of_mul_le_mul_right hq.2 hxx⟩
  have hplus := (bound (((p : ℝ) - q + r) / 2) (by nlinarith)).2
  have hminus := (bound (((p : ℝ) - q - r) / 2) (by nlinarith)).1
  have hge : r  ≤  hH.eigenvalues kM - hH.eigenvalues km := by linarith
  have hlow : Mv  ≤  (hH.eigenvalues kM - hH.eigenvalues km) ^ 2 := by
    rw [← hr2]; exact pow_le_pow_left₀ hr0 hge 2
  have hup := seidel_spread_sq_le (blockSeidel_isSeidel p q) hH hcard kM km
  have hcardn : Fintype.card (Fin p ⊕ Fin q) = n := by simp; omega
  rw [hcardn] at hup
  exact le_antisymm hup hlow

end Attain

end Graphs



end AbreuBrondaniAdjacencyNG



/-!
# The equality case of the adjacency Nordhaus–Gaddum bound

Let `λ₂(G)` be the second-largest adjacency eigenvalue of `G`, counted with multiplicity.  The
module `Conjectures.AbreuBrondaniAdjacencyNG` proves `λ₂(G) + λ₂(Gᶜ)  ≤  -1 + √(n²/2 - n + 1)` for
every finite simple graph `G` on `n  ≥  2` vertices, the inequality of Conjecture 17 of Abreu,
Brondani, de Lima and Oliveira, and shows that every four-class path blow-up with classes of equal
size attains it.  This module proves that no other graph does.

* `equality_iff`: equality holds if and only if `n = 4t` for some `t  ≥  1` and `G` is isomorphic to
  `pathBlowup t`.
* `sharp_bound`: the inequality and its equality case for graphs on `Fin n`, with the path blow-up
  described by labels in `Fin 4`.
* `seidel_spread_sq_eq_iff`: the Seidel matrices of order `n  ≥  2` of maximum spread are exactly the
  two-block matrices whose block sizes differ by at most one.

## Outline of the proof

Let `S` be a Seidel matrix and let `w, z` be unit vectors.  Then `wᵀSw - zᵀSz` is the sum of
`S i j * (w i * w j - z i * z j)` over all `i, j`.  There is a switched threshold matrix `T` whose
off-diagonal entries have the signs of the nonzero coefficients `w i * w j - z i * z j`
(`exists_threshold`).  So `T` gives at least the value of `S`, and if the two values agree, then
`T = S` wherever the coefficient is nonzero (`comparison`).

Suppose that `S` has order `n  ≥  4` and that `wᵀSw - zᵀSz` is the maximum `√M_n`, where
`M_n = (n-2)² + 4⌊n²/4⌋`.  Then `T` attains it as well.  Since `T` has no eigenvalue in the open
interval `(-1, 1)`, its trace identities force all but two of its eigenvalues to be `±1`.  It
follows that `w` and `z` are eigenvectors of `T`, and that `T² - I` is a linear combination of `wwᵀ`
and `zzᵀ` (`spread_equality`).  So every `3 × 3` minor of `T² - I` is zero, which leaves at most two
blocks (`exists_twoBlock`).  The written proof takes this step from a classification theorem of
Haemers and Topcu.  On a two-block matrix no coefficient `w i * w j - z i * z j` with `i ≠ j`
vanishes (`quotient_algebra`), hence `S = T` (`twoBlock_of_extremal`).

If `G` attains equality in the adjacency bound, then its Seidel matrix attains the maximum for unit
vectors `w` and `z` that are orthogonal to the all-ones vector.  They span the same plane as the two
signed block indicators, so the switching signs sum to zero on each block
(`balanced_twoBlock_of_equality`).  The two signs on the two blocks give the four classes of the
path blow-up (`exists_labelling_of_twoBlock`).
-/


namespace AbreuBrondaniEqualityCase

open Prove2MeAdjacencyNordhausGaddum

open Matrix Finset AbreuBrondaniAdjacencyNG
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The threshold completion -/

/-- For any two real vectors `w, z` there is a switched threshold matrix `T = thrV e σ c` such that
`T i j * (w i * w j - z i * z j)  ≥  0` for all `i, j`.  The construction is the one inside the proof
of `AbreuBrondaniAdjacencyNG.seidel_bilinear_bound`, for `p = w + z` and `q = w - z`.  It is
repeated here because that theorem states only the resulting inequality. -/
lemma exists_threshold (w z : V → ℝ) :
    ∃ (e : Fin (Fintype.card V) ≃ V) (σ : V → ℝ) (c : ℕ → ℝ),
      (∀ i, σ i = 1 ∨ σ i = -1) ∧ (∀ k, c k = 1 ∨ c k = -1) ∧
      ∀ i j, 0  ≤  thrV e σ c i j * (w i * w j - z i * z j) := by
  classical
  set p : V → ℝ := fun i => w i + z i with hp
  set q : V → ℝ := fun i => w i - z i with hq
  set σ : V → ℝ := fun i => if 0  ≤  p i then 1 else -1 with hσdef
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    simp only [hσdef]; split_ifs <;> simp
  have hσp : ∀ i, σ i * p i = |p i| := fun i => by
    simp only [hσdef]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hσq : ∀ i, |σ i * q i| = |q i| := fun i => by
    rw [abs_mul]; rcases hσ i with h | h <;> rw [h] <;> simp
  set key : V → ℝ := fun i => |q i| / (|p i| + |q i|)
  set e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  set e : Fin (Fintype.card V) ≃ V := (Tuple.sort (key ∘ e0)).trans e0
  have hmono : Monotone (fun k => key (e k)) := Tuple.monotone_sort (key ∘ e0)
  set c : ℕ → ℝ := fun l => if h : l < Fintype.card V then
    (if 0  ≤  σ (e ⟨l, h⟩) * q (e ⟨l, h⟩) then 1 else -1) else 1 with hcdef
  have hc : ∀ l, c l = 1 ∨ c l = -1 := fun l => by
    simp only [hcdef]; split_ifs <;> simp
  have hcq : ∀ l : Fin (Fintype.card V), c l.val * (σ (e l) * q (e l)) = |q (e l)| := fun l => by
    simp only [hcdef, l.isLt, dite_true, Fin.eta]
    rw [← hσq (e l)]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  refine ⟨e, σ, c, hσ, hc, ?_⟩
  have hord : ∀ k l : Fin (Fintype.card V), k < l →
      0  ≤  thrV e σ c (e k) (e l) * (w (e k) * w (e l) - z (e k) * z (e l)) := by
    intro k l hkl
    have hT : thrV e σ c (e k) (e l) = σ (e k) * σ (e l) * c l.val := by
      simp only [thrV, e.injective.ne (ne_of_lt hkl), ↓reduceIte, e.symm_apply_apply]
      rw [max_eq_right (le_of_lt (Fin.lt_def.mp hkl))]
    have hcr := key_cross _ _ _ _ (abs_nonneg (p (e k))) (abs_nonneg (q (e k)))
      (abs_nonneg (p (e l))) (abs_nonneg (q (e l))) (hmono (le_of_lt hkl))
    have h2 : -|q (e k)|  ≤  c l.val * (σ (e k) * q (e k)) := by
      have : |c l.val * (σ (e k) * q (e k))| = |q (e k)| := by
        rw [abs_mul, hσq]; rcases hc l.val with h | h <;> rw [h] <;> simp
      rw [← this]; exact neg_abs_le _
    have hid : 2 * (σ (e k) * σ (e l) * c l.val * (w (e k) * w (e l) - z (e k) * z (e l))) =
        (σ (e k) * p (e k)) * (c l.val * (σ (e l) * q (e l))) +
        (σ (e l) * p (e l)) * (c l.val * (σ (e k) * q (e k))) := by
      simp only [hp, hq]; ring
    rw [hσp, hσp, hcq l] at hid
    rw [hT]
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (p (e l)))]
  intro i j
  obtain ⟨k, rfl⟩ := e.surjective i
  obtain ⟨l, rfl⟩ := e.surjective j
  rcases lt_trichotomy k l with h | h | h
  · exact hord k l h
  · subst h; simp [thrV]
  · have := hord l k h
    rwa [thrV_symm, mul_comm (w (e l)), mul_comm (z (e l))] at this

omit [DecidableEq V] in
/-- The difference of two quadratic forms of the same matrix, written entry by entry. -/
lemma quad_sub_eq_sum (D : Matrix V V ℝ) (w z : V → ℝ) :
    w ⬝ᵥ (D *ᵥ w) - z ⬝ᵥ (D *ᵥ z) = ∑ i, ∑ j, D i j * (w i * w j - z i * z j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq V] in
/-- Let `S` have entries of absolute value at most one, and let every entry of `T` be `±1` or equal
to the entry of `S`, with `T i j * (w i * w j - z i * z j)  ≥  0`.  Then
`wᵀSw - zᵀSz  ≤  wᵀTw - zᵀTz`, and if the two sides are equal, then `T i j = S i j` wherever
`w i * w j - z i * z j ≠ 0`. -/
lemma comparison {S T : Matrix V V ℝ} (hS : ∀ i j, |S i j|  ≤  1)
    (hT : ∀ i j, (T i j = 1 ∨ T i j = -1) ∨ T i j = S i j) (w z : V → ℝ)
    (hsign : ∀ i j, 0  ≤  T i j * (w i * w j - z i * z j)) :
    w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z)  ≤  w ⬝ᵥ (T *ᵥ w) - z ⬝ᵥ (T *ᵥ z) ∧
      (w ⬝ᵥ (T *ᵥ w) - z ⬝ᵥ (T *ᵥ z)  ≤  w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z) →
        ∀ i j, w i * w j - z i * z j ≠ 0 → T i j = S i j) := by
  have hnn : ∀ i j, 0  ≤  (T i j - S i j) * (w i * w j - z i * z j) := by
    intro i j
    rcases hT i j with h | h
    · exact pair_nonneg _ _ _ h (hS i j) (hsign i j)
    · rw [h, sub_self, zero_mul]
  have hsum : ∑ i, ∑ j, (T i j - S i j) * (w i * w j - z i * z j) =
      (w ⬝ᵥ (T *ᵥ w) - z ⬝ᵥ (T *ᵥ z)) - (w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z)) := by
    simp only [quad_sub_eq_sum, sub_mul, Finset.sum_sub_distrib]
  have hrow : ∀ i, 0  ≤  ∑ j, (T i j - S i j) * (w i * w j - z i * z j) := fun i =>
    Finset.sum_nonneg fun j _ => hnn i j
  have h0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hrow i
  refine ⟨by linarith, fun hle i j hij => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hrow i).mp
    (le_antisymm (by linarith) h0) i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).mp h1 j (Finset.mem_univ j)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hij)

/-! ## Equality in the spread estimate -/

/-- The equality case of `AbreuBrondaniAdjacencyNG.spread_sq_le_Mn`, by the argument of its proof.
Let `n  ≥  2` real numbers have absolute value at least one, sum zero and square sum `n(n-1)`.  If the
squared difference of two of them reaches `M_n`, then all the others are `±1`, and the sum of these
two has absolute value at most one. -/
lemma sq_eq_one_of_spread_eq (μ : V → ℝ) (hn : 2  ≤  Fintype.card V) (heig : ∀ k, 1  ≤  |μ k|)
    (hsq : ∑ k, μ k ^ 2 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (htr : ∑ k, μ k = 0) (kM km : V) (hk : kM ≠ km)
    (hmax : Mn (Fintype.card V)  ≤  (μ kM - μ km) ^ 2) :
    (∀ k, k ≠ kM → k ≠ km → μ k ^ 2 = 1) ∧ (μ kM + μ km) ^ 2  ≤  1 := by
  set n := Fintype.card V
  set F := (Finset.univ.erase kM).erase km
  have hkmF : km ∈ Finset.univ.erase kM := Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩
  have hcard : F.card = n - 2 := by
    rw [Finset.card_erase_of_mem hkmF, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]; omega
  have split : ∀ g : V → ℝ, ∑ k, g k = g kM + (g km + ∑ k ∈ F, g k) := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kM), ← Finset.add_sum_erase _ _ hkmF]
  -- `E` is the total excess of the other absolute values over one, and `δ` that of the squares
  set E := ∑ k ∈ F, (|μ k| - 1)
  set δ := ∑ k ∈ F, (μ k ^ 2 - 1) with hδ
  have hE0 : 0  ≤  E := Finset.sum_nonneg fun k _ => by linarith [heig k]
  have hEδ : 2 * E  ≤  δ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by nlinarith [sq_abs (μ k), heig k]
  have hsum : (μ kM + μ km) ^ 2 + 2 * δ  ≤  Kc n - Mn n := by
    have h1 : ∑ k ∈ F, μ k ^ 2 = ((n : ℝ) - 2) + δ := by
      rw [hδ, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
        Nat.cast_sub hn]
      push_cast; ring
    have h2 := hsq
    rw [split fun k => μ k ^ 2, h1] at h2
    simp only [Kc]
    nlinarith
  suffices hE : E  ≤  0 by
    refine ⟨fun k h1 h2 => ?_, ?_⟩
    · have hkF : k ∈ F := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by linarith [heig k]).mp
        (le_antisymm hE hE0) k hkF
      rw [← sq_abs, show |μ k| = 1 by linarith, one_pow]
    · have : Kc n - Mn n  ≤  1 := by
        rcases Nat.even_or_odd n with h | h
        · rw [Mn_even h]; norm_num
        · rw [Mn_odd h]; linarith
      linarith
  rcases Nat.even_or_odd n with he | ho
  · rw [Mn_even he] at hsum
    nlinarith [sq_nonneg (μ kM + μ km)]
  · -- odd order: there are an odd number of others, so their signs do not sum to zero
    rw [Mn_odd ho] at hsum
    set sg : V → ℝ := fun k => if 0  ≤  μ k then 1 else -1 with hsg
    have ha : 1  ≤  |∑ k ∈ F, sg k| := one_le_abs_sum_signs F μ (by
      rw [hcard]; obtain ⟨t, ht⟩ := ho; exact ⟨t - 1, by omega⟩)
    have hb : |∑ k ∈ F, sg k * (|μ k| - 1)|  ≤  E := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_of_nonneg (by linarith [heig k] : 0  ≤  |μ k| - 1)]
      simp only [hsg]; split_ifs <;> simp
    have hab : μ kM + μ km = -(∑ k ∈ F, sg k + ∑ k ∈ F, sg k * (|μ k| - 1)) := by
      have h1 : ∑ k ∈ F, μ k = ∑ k ∈ F, sg k + ∑ k ∈ F, sg k * (|μ k| - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hsg]; split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      have h2 := htr
      rw [split μ, h1] at h2
      linarith
    set a := ∑ k ∈ F, sg k
    set b := ∑ k ∈ F, sg k * (|μ k| - 1)
    by_contra hE
    push Not at hE
    by_cases hE1 : E  ≤  1
    · have h1 : 1 - E  ≤  |a + b| := by
        have := abs_sub_abs_le_abs_sub a (-b)
        rw [sub_neg_eq_add, abs_neg] at this
        linarith
      have h2 : (1 - E) ^ 2  ≤  (μ kM + μ km) ^ 2 := by
        rw [hab, neg_sq, ← sq_abs (a + b)]
        exact pow_le_pow_left₀ (by linarith) h1 2
      nlinarith
    · nlinarith [sq_nonneg (μ kM + μ km)]

/-- A unit vector whose Rayleigh quotient equals an eigenvalue that lies strictly above all the
others (`s = 1`) or strictly below all the others (`s = -1`) is, up to sign, the corresponding
vector of the eigenbasis. -/
lemma extreme_vec {T : Matrix V V ℝ} (hT : T.IsHermitian) (k₀ : V) (s : ℝ)
    (hsep : ∀ k, k ≠ k₀ → 0 < s * (hT.eigenvalues k₀ - hT.eigenvalues k)) (w : V → ℝ)
    (hw : w ⬝ᵥ w = 1) (hq : w ⬝ᵥ (T *ᵥ w) = hT.eigenvalues k₀) :
    T *ᵥ w = hT.eigenvalues k₀ • w ∧ ∀ i j, w i * w j = ev hT k₀ i * ev hT k₀ j := by
  have hsum : ∑ k, s * (hT.eigenvalues k₀ - hT.eigenvalues k) * (w ⬝ᵥ ev hT k) ^ 2 = 0 := by
    have h1 := parseval hT w w
    have h2 := quad_expand hT w w
    rw [hw] at h1
    rw [hq] at h2
    have h3 : ∑ k, s * (hT.eigenvalues k₀ - hT.eigenvalues k) * (w ⬝ᵥ ev hT k) ^ 2 =
        s * (hT.eigenvalues k₀ * ∑ k, (w ⬝ᵥ ev hT k) * (w ⬝ᵥ ev hT k) -
          ∑ k, hT.eigenvalues k * (w ⬝ᵥ ev hT k) * (w ⬝ᵥ ev hT k)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h3, ← h1, ← h2]; ring
  have hzero : ∀ k, k ≠ k₀ → w ⬝ᵥ ev hT k = 0 := by
    intro k hk
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ?_)).mp hsum k (Finset.mem_univ k)
    · have := (mul_eq_zero.mp h).resolve_left (ne_of_gt (hsep k hk))
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    · by_cases hk' : k = k₀
      · rw [hk']; simp
      · exact mul_nonneg (hsep k hk').le (sq_nonneg _)
  have hexp : w = (w ⬝ᵥ ev hT k₀) • ev hT k₀ := by
    have h := ev_expand hT w
    rwa [Finset.sum_eq_single k₀ (fun k _ hk => by rw [hzero k hk, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)] at h
  have hone : (w ⬝ᵥ ev hT k₀) * (w ⬝ᵥ ev hT k₀) = 1 := by
    have h := parseval hT w w
    rw [Finset.sum_eq_single k₀ (fun k _ hk => by rw [hzero k hk, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), hw] at h
    exact h.symm
  set a := w ⬝ᵥ ev hT k₀
  refine ⟨?_, fun i j => ?_⟩
  · rw [hexp, mulVec_smul, ev_mulVec, smul_comm]
  · rw [hexp]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (ev hT k₀ i * ev hT k₀ j) * hone

/-- The dot product of two rows of a real symmetric matrix, in terms of its eigenbasis. -/
lemma row_dot_row {T : Matrix V V ℝ} (hT : T.IsHermitian) (i j : V) :
    T i ⬝ᵥ T j = ∑ k, hT.eigenvalues k ^ 2 * (ev hT k i * ev hT k j) := by
  have h : ∀ i k, T i ⬝ᵥ ev hT k = hT.eigenvalues k * ev hT k i := fun i k => by
    simpa [Matrix.mulVec] using congrFun (ev_mulVec hT k) i
  rw [parseval hT]
  exact Finset.sum_congr rfl fun k _ => by rw [h, h]; ring

/-- **Equality in the spread bound.**  Let `T` be a real symmetric matrix of order `n  ≥  4` whose
eigenvalues have absolute value at least one, sum zero and square sum `n(n-1)`.  If two unit
vectors satisfy `wᵀTw - zᵀTz  ≥  √M_n`, then `w` and `z` are eigenvectors for eigenvalues `M > 1` and
`m < -1` with `|M + m|  ≤  1`, and `T² = I + (M² - 1) wwᵀ + (m² - 1) zzᵀ`. -/
lemma spread_equality {T : Matrix V V ℝ} (hT : T.IsHermitian)
    (heig : ∀ k, 1  ≤  |hT.eigenvalues k|)
    (hsq : ∑ k, hT.eigenvalues k ^ 2 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (htr : ∑ k, hT.eigenvalues k = 0) (hn : 4  ≤  Fintype.card V)
    (w z : V → ℝ) (hw : w ⬝ᵥ w = 1) (hz : z ⬝ᵥ z = 1)
    (hge : Real.sqrt (Mn (Fintype.card V))  ≤  w ⬝ᵥ (T *ᵥ w) - z ⬝ᵥ (T *ᵥ z)) :
    ∃ M m : ℝ, 1 < M ∧ m < -1 ∧ (M + m) ^ 2  ≤  1 ∧ T *ᵥ w = M • w ∧ T *ᵥ z = m • z ∧
      ∀ i j, T i ⬝ᵥ T j = (if i = j then 1 else 0) +
        ((M ^ 2 - 1) * (w i * w j) + (m ^ 2 - 1) * (z i * z j)) := by
  set μ := hT.eigenvalues with hμ
  have hnR : (4 : ℝ)  ≤  Fintype.card V := by exact_mod_cast hn
  -- `M_n > 16`, so the two extreme eigenvalues are far apart
  have hMn : 16 < Mn (Fintype.card V) := by
    rcases Nat.even_or_odd (Fintype.card V) with h | h
    · rw [Mn_even h, Kc]; nlinarith
    · rw [Mn_odd h, Kc]; nlinarith
  have hsqrt : 4 < Real.sqrt (Mn (Fintype.card V)) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
  obtain ⟨kM, -, hkM⟩ := Finset.exists_max_image Finset.univ μ hne
  obtain ⟨km, -, hkm⟩ := Finset.exists_min_image Finset.univ μ hne
  have hray := rayleigh_bounds hT kM km (fun k => hkM k (Finset.mem_univ _))
    (fun k => hkm k (Finset.mem_univ _))
  have hrw := (hray w).2
  have hrz := (hray z).1
  rw [hw, mul_one, ← hμ] at hrw
  rw [hz, mul_one, ← hμ] at hrz
  have hk : kM ≠ km := by
    intro h; rw [h] at hrw; linarith
  have hspread : Mn (Fintype.card V)  ≤  (μ kM - μ km) ^ 2 := by
    rw [← Real.sq_sqrt (by linarith : 0  ≤  Mn (Fintype.card V))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  obtain ⟨hone, hopp⟩ := sq_eq_one_of_spread_eq μ (by omega) heig hsq htr kM km hk hspread
  have hle := spread_sq_le_Mn μ (by omega) heig hsq htr kM km hk
  have hdiff : μ kM - μ km = Real.sqrt (Mn (Fintype.card V)) := by
    rw [← le_antisymm hle hspread, Real.sqrt_sq (by linarith)]
  have hsmall := abs_le.mp
    (abs_le_of_sq_le_sq (by linarith : (μ kM + μ km) ^ 2  ≤  1 ^ 2) zero_le_one)
  have hM1 : 1 < μ kM := by linarith [hsmall.1]
  have hm1 : μ km < -1 := by linarith [hsmall.2]
  have hmid : ∀ k, k ≠ kM → k ≠ km → μ k  ≤  1 ∧ -1  ≤  μ k := fun k h1 h2 => by
    have := hone k h1 h2
    constructor <;> nlinarith
  obtain ⟨hTw, hwij⟩ := extreme_vec hT kM 1 (fun k hk => by
    rw [← hμ]
    by_cases hk' : k = km
    · rw [hk']; linarith
    · linarith [(hmid k hk hk').1]) w hw (by rw [← hμ]; linarith)
  obtain ⟨hTz, hzij⟩ := extreme_vec hT km (-1) (fun k hk => by
    rw [← hμ]
    by_cases hk' : k = kM
    · rw [hk']; linarith
    · linarith [(hmid k hk' hk).2]) z hz (by rw [← hμ]; linarith)
  refine ⟨μ kM, μ km, hM1, hm1, hopp, hTw, hTz, fun i j => ?_⟩
  have h1 : ∑ k, (μ k ^ 2 - 1) * (ev hT k i * ev hT k j) =
      (μ kM ^ 2 - 1) * (ev hT kM i * ev hT kM j) + (μ km ^ 2 - 1) * (ev hT km i * ev hT km j) :=
    Fintype.sum_eq_add kM km hk fun k hk => by rw [hone k hk.1 hk.2, sub_self, zero_mul]
  have h2 : T i ⬝ᵥ T j = ∑ k, ev hT k i * ev hT k j +
      ∑ k, (μ k ^ 2 - 1) * (ev hT k i * ev hT k j) := by
    rw [row_dot_row hT, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, ev_rows hT i j, h1, hwij, hzij]

/-! ## The block structure of an extremal threshold matrix -/

/-- `S` is a two-block matrix: its diagonal is zero and, up to the switching signs `τ` and the
overall sign `ε`, its off-diagonal entries are `1` between two elements of `B` and `-1` otherwise.
For `τ = 1` and `ε = 1`, switching the complement of `B` changes the entries between `B` and its
complement to `1`.  This gives the matrix `T₀` of the written proof, which is
`AbreuBrondaniAdjacencyNG.blockSeidel p q` when `B` has `p` elements and its complement has `q`. -/
def IsTwoBlock (S : Matrix V V ℝ) (B : Finset V) (τ : V → ℝ) (ε : ℝ) : Prop :=
  (∀ i, τ i = 1 ∨ τ i = -1) ∧ (ε = 1 ∨ ε = -1) ∧ (∀ i, S i i = 0) ∧
    ∀ i j, i ≠ j → S i j = ε * (τ i * τ j) * (if i ∈ B ∧ j ∈ B then 1 else -1)

/-- The product of two rows of a switched threshold matrix.  The set `I` collects the positions,
other than `i` and `j`, at which the two unswitched rows have opposite signs. -/
lemma thrV_row_dot {n : ℕ} (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (i j : Fin n) (hij : i ≠ j) (I : Finset ℕ)
    (hI : I ⊆ Finset.range n) (hiI : i.val ∉ I) (hjI : j.val ∉ I)
    (h : ∀ l < n, l ≠ i.val → l ≠ j.val →
      c (max i.val l) * c (max j.val l) = if l ∈ I then -1 else 1) :
    thrV e σ c (e i) ⬝ᵥ thrV e σ c (e j) =
      σ (e i) * σ (e j) * ((n : ℝ) - 2 - 2 * (I.card : ℝ)) := by
  have hσ2 : ∀ x, σ x * σ x = 1 := fun x => by rcases hσ x with h | h <;> rw [h] <;> norm_num
  have hterm : ∀ l : Fin n, thrV e σ c (e i) (e l) * thrV e σ c (e j) (e l) =
      σ (e i) * σ (e j) * (1 - (if i.val = l.val then 1 else 0) -
        (if j.val = l.val then 1 else 0) - 2 * (if l.val ∈ I then 1 else 0)) := by
    intro l
    by_cases h1 : i = l
    · subst h1
      have : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [thrV, hiI, this]
    by_cases h2 : j = l
    · subst h2
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [thrV, hjI, this]
    have h1' : i.val ≠ l.val := fun h => h1 (Fin.ext h)
    have h2' : j.val ≠ l.val := fun h => h2 (Fin.ext h)
    have hl := h l.val l.isLt (Ne.symm h1') (Ne.symm h2')
    simp only [thrV, e.injective.ne h1, e.injective.ne h2, ↓reduceIte, e.symm_apply_apply, h1',
      h2', sub_zero]
    have : σ (e i) * σ (e l) * c (max i.val l.val) * (σ (e j) * σ (e l) * c (max j.val l.val)) =
        σ (e i) * σ (e j) * (c (max i.val l.val) * c (max j.val l.val)) := by
      linear_combination (σ (e i) * σ (e j) * (c (max i.val l.val) * c (max j.val l.val))) *
        hσ2 (e l)
    rw [this, hl]
    split_ifs <;> ring
  rw [dotProduct, ← e.sum_comp, Finset.sum_congr rfl fun l _ => hterm l, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) - (if i.val = k then 1 else 0) -
      (if j.val = k then 1 else 0) - 2 * (if k ∈ I then 1 else 0)) n]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hI]
  simp only [Finset.mem_range, i.isLt, j.isLt, ↓reduceIte, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  ring

/-- For a diagonal bilinear form on the plane, the Gram determinant of any three vectors is zero. -/
lemma plane_gram (a b w₁ z₁ w₂ z₂ w₃ z₃ : ℝ) :
    (a * (w₁ * w₁) + b * (z₁ * z₁)) * (a * (w₂ * w₂) + b * (z₂ * z₂)) *
        (a * (w₃ * w₃) + b * (z₃ * z₃)) +
      2 * (a * (w₁ * w₂) + b * (z₁ * z₂)) * (a * (w₁ * w₃) + b * (z₁ * z₃)) *
        (a * (w₂ * w₃) + b * (z₂ * z₃)) -
      (a * (w₁ * w₁) + b * (z₁ * z₁)) * (a * (w₂ * w₃) + b * (z₂ * z₃)) ^ 2 -
      (a * (w₂ * w₂) + b * (z₂ * z₂)) * (a * (w₁ * w₃) + b * (z₁ * z₃)) ^ 2 -
      (a * (w₃ * w₃) + b * (z₃ * z₃)) * (a * (w₁ * w₂) + b * (z₁ * z₂)) ^ 2 = 0 := by
  ring

/-- **A second sign change is at the last position.**  Let `T` be a switched threshold matrix of
order `n` for which `T² - I` has the form `κ₁ wwᵀ + κ₂ zzᵀ`.  If the sign sequence `c`, read from
position `1`, first changes at position `a` and changes again at position `r`, then `r = n - 1`.
Indeed, the determinant of `T² - I` on the positions `0, a, r` is `16 (a - 1) (r - a) (n - 1 - r)`,
and it is zero because `T² - I` has rank at most two. -/
lemma second_change_last {n : ℕ} (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ k, c k = 1 ∨ c k = -1) (κ₁ κ₂ : ℝ) (w z : V → ℝ)
    (hT2 : ∀ i j, thrV e σ c i ⬝ᵥ thrV e σ c j =
      (if i = j then 1 else 0) + (κ₁ * (w i * w j) + κ₂ * (z i * z j)))
    (hdiag : ∀ i, thrV e σ c i ⬝ᵥ thrV e σ c i = (n : ℝ) - 1)
    (a r : ℕ) (ha : 2  ≤  a) (har : a < r) (hr : r < n)
    (hc1 : ∀ k, 1  ≤  k → k < a → c k = c 1) (hc2 : ∀ k, a  ≤  k → k < r → c k = -c 1)
    (hc3 : c r = c 1) : r = n - 1 := by
  have hc11 : ∀ k, c k * c k = 1 := fun k => by rcases hc k with h | h <;> rw [h] <;> norm_num
  have hσ2 : ∀ x, σ x * σ x = 1 := fun x => by rcases hσ x with h | h <;> rw [h] <;> norm_num
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set ia : Fin n := ⟨a, by omega⟩ with hia
  set ir : Fin n := ⟨r, hr⟩ with hir
  have h0a : i0 ≠ ia := fun h => by simp [hi0, hia, Fin.ext_iff] at h; omega
  have h0r : i0 ≠ ir := fun h => by simp [hi0, hir, Fin.ext_iff] at h; omega
  have har' : ia ≠ ir := fun h => by simp [hia, hir, Fin.ext_iff] at h; omega
  -- the three row products
  have g0a := thrV_row_dot e σ c hσ i0 ia h0a (Finset.Ico 1 a)
    (fun k hk => by simp at hk ⊢; omega) (by simp [hi0]) (by simp [hia]) (by
      intro l hl h1 h2
      simp only [hi0, hia, Finset.mem_Ico] at h1 h2 ⊢
      rcases lt_or_gt_of_ne h2 with h | h
      · rw [max_eq_right (Nat.zero_le _), max_eq_left (by omega), hc1 l (by omega) h,
          hc2 a le_rfl har, if_pos ⟨by omega, h⟩, mul_neg, hc11]
      · rw [max_eq_right (Nat.zero_le _), max_eq_right (by omega), if_neg (by omega), hc11])
  have g0r := thrV_row_dot e σ c hσ i0 ir h0r (Finset.Ico a r)
    (fun k hk => by simp at hk ⊢; omega) (by simp [hi0]; omega) (by simp [hir]) (by
      intro l hl h1 h2
      simp only [hi0, hir, Finset.mem_Ico] at h1 h2 ⊢
      rcases lt_or_gt_of_ne h2 with h | h
      · rw [max_eq_right (Nat.zero_le _), max_eq_left (by omega), hc3]
        by_cases h3 : l < a
        · rw [hc1 l (by omega) h3, if_neg (by omega), hc11]
        · rw [hc2 l (by omega) h, if_pos ⟨by omega, h⟩, neg_mul, hc11]
      · rw [max_eq_right (Nat.zero_le _), max_eq_right (by omega), if_neg (by omega), hc11])
  have gar := thrV_row_dot e σ c hσ ia ir har' ((Finset.range r).erase a)
    (fun k hk => by simp at hk ⊢; omega) (by simp [hia]) (by simp [hir]) (by
      intro l hl h1 h2
      simp only [hia, hir, Finset.mem_erase, Finset.mem_range] at h1 h2 ⊢
      rcases lt_or_gt_of_ne h2 with h | h
      · rw [hc2 (max a l) (le_max_left _ _) (by omega), max_eq_left (by omega), hc3,
          if_pos ⟨h1, h⟩, neg_mul, hc11]
      · rw [max_eq_right (by omega), max_eq_right (by omega), if_neg (by omega), hc11])
  rw [Nat.card_Ico] at g0a g0r
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr har), Finset.card_range] at gar
  have hdiag' : ∀ i, κ₁ * (w i * w i) + κ₂ * (z i * z i) = (n : ℝ) - 2 := fun i => by
    have h1 := hT2 i i
    rw [hdiag, if_pos rfl] at h1
    linarith
  have hoff : ∀ i j, i ≠ j → κ₁ * (w i * w j) + κ₂ * (z i * z j) =
      thrV e σ c i ⬝ᵥ thrV e σ c j := fun i j h => by
    rw [hT2, if_neg h, zero_add]
  have hg := plane_gram κ₁ κ₂ (w (e i0)) (z (e i0)) (w (e ia)) (z (e ia)) (w (e ir)) (z (e ir))
  rw [hdiag', hdiag', hdiag', hoff _ _ (e.injective.ne h0a), hoff _ _ (e.injective.ne h0r),
    hoff _ _ (e.injective.ne har'), g0a, g0r, gar] at hg
  have ha1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hra : ((r - a : ℕ) : ℝ) = r - a := by rw [Nat.cast_sub (by omega)]
  rw [ha1, hr1, hra] at hg
  -- the switching signs cancel in the determinant
  have s0 := hσ2 (e i0)
  have sa := hσ2 (e ia)
  have sr := hσ2 (e ir)
  have hxyu : (σ (e i0) * σ (e ia)) * (σ (e i0) * σ (e ir)) * (σ (e ia) * σ (e ir)) = 1 := by
    linear_combination (σ (e ia) * σ (e ia) * (σ (e ir) * σ (e ir))) * s0 +
      (σ (e ir) * σ (e ir)) * sa + sr
  have hx2 : (σ (e i0) * σ (e ia)) ^ 2 = 1 := by
    linear_combination (σ (e ia) * σ (e ia)) * s0 + sa
  have hy2 : (σ (e i0) * σ (e ir)) ^ 2 = 1 := by
    linear_combination (σ (e ir) * σ (e ir)) * s0 + sr
  have hu2 : (σ (e ia) * σ (e ir)) ^ 2 = 1 := by
    linear_combination (σ (e ir) * σ (e ir)) * sa + sr
  have hfac : 16 * (((a : ℝ) - 1) * ((r : ℝ) - a)) * ((n : ℝ) - 1 - r) = 0 := by
    linear_combination hg -
      2 * ((n : ℝ) - 2 - 2 * (a - 1)) * (n - 2 - 2 * (r - a)) * (n - 2 - 2 * (r - 1)) * hxyu +
      ((n : ℝ) - 2) * (n - 2 - 2 * (r - 1)) ^ 2 * hu2 +
      ((n : ℝ) - 2) * (n - 2 - 2 * (r - a)) ^ 2 * hy2 +
      ((n : ℝ) - 2) * (n - 2 - 2 * (a - 1)) ^ 2 * hx2
  have haR : (2 : ℝ)  ≤  a := by exact_mod_cast ha
  have harR : (a : ℝ) < r := by exact_mod_cast har
  have hpos : 0 < 16 * (((a : ℝ) - 1) * ((r : ℝ) - a)) :=
    mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have hlast := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hpos)
  have hlast' : (n : ℝ) = ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
  have : n = r + 1 := by exact_mod_cast hlast'
  omega

/-- **Two-block form.**  A switched threshold matrix `T` of order `n  ≥  2` for which `T² - I` has
the form `κ₁ wwᵀ + κ₂ zzᵀ` is a two-block matrix.  In the proof `B` is the set of vertices before
the first sign change, or the set of all vertices if there is none.  A second sign change can only
occur at the last vertex, and is removed by reversing the switching sign of that vertex. -/
lemma exists_twoBlock {n : ℕ} (hn : 2  ≤  n) (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ k, c k = 1 ∨ c k = -1) (κ₁ κ₂ : ℝ) (w z : V → ℝ)
    (hT2 : ∀ i j, thrV e σ c i ⬝ᵥ thrV e σ c j =
      (if i = j then 1 else 0) + (κ₁ * (w i * w j) + κ₂ * (z i * z j)))
    (hdiag : ∀ i, thrV e σ c i ⬝ᵥ thrV e σ c i = (n : ℝ) - 1) :
    ∃ (B : Finset V) (τ : V → ℝ) (ε : ℝ), IsTwoBlock (thrV e σ c) B τ ε := by
  classical
  have hentry : ∀ i j, i ≠ j →
      thrV e σ c i j = σ i * σ j * c (max (e.symm i).val (e.symm j).val) := fun i j h => by
    simp only [thrV, h, ↓reduceIte]
  have hzero : ∀ i, thrV e σ c i i = 0 := fun i => by simp [thrV]
  have hne : ∀ i j, i ≠ j → (e.symm i).val ≠ (e.symm j).val := fun i j h h' =>
    h (e.symm.injective (Fin.ext h'))
  have hopp : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → x ≠ y → x = -y := by
    rintro x y (rfl | rfl) (rfl | rfl) h <;> simp_all
  by_cases h1 : ∃ k, 1  ≤  k ∧ k < n ∧ c k ≠ c 1
  · set a := Nat.find h1 with ha
    obtain ⟨ha1, han, hca⟩ := Nat.find_spec h1
    rw [← ha] at ha1 han hca
    have hc1 : ∀ k, 1  ≤  k → k < a → c k = c 1 := fun k hk hka => by
      by_contra hne
      exact Nat.find_min h1 hka ⟨hk, hka.trans han, hne⟩
    have ha2 : 2  ≤  a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · have : a = 1 := by omega
        exact absurd (by rw [this]) hca
      · exact h
    have hca' : c a = -c 1 := hopp _ _ (hc a) (hc 1) hca
    set B : Finset V := Finset.univ.filter fun i => (e.symm i).val < a with hB
    have hmem : ∀ i, i ∈ B ↔ (e.symm i).val < a := fun i => by simp [hB]
    by_cases h2 : ∃ k, a  ≤  k ∧ k < n ∧ c k ≠ c a
    · set r := Nat.find h2 with hr
      obtain ⟨har, hrn, hcr⟩ := Nat.find_spec h2
      rw [← hr] at har hrn hcr
      have hc2 : ∀ k, a  ≤  k → k < r → c k = -c 1 := fun k hk hkr => by
        by_contra hne
        exact Nat.find_min h2 hkr ⟨hk, hkr.trans hrn, fun h => hne (h.trans hca')⟩
      have har' : a < r := lt_of_le_of_ne har fun h => hcr (by rw [← h])
      have hc3 : c r = c 1 := by
        rw [hopp _ _ (hc r) (hc a) hcr, hca', neg_neg]
      have hlast := second_change_last e σ c hσ hc κ₁ κ₂ w z hT2 hdiag a r ha2 har' hrn hc1 hc2 hc3
      refine ⟨B, fun i => if (e.symm i).val = r then -σ i else σ i, c 1, fun i => ?_, hc 1,
        hzero, fun i j hij => ?_⟩
      · dsimp only
        split_ifs
        · rcases hσ i with h | h <;> rw [h] <;> simp
        · exact hσ i
      · have hpos := hne i j hij
        have hi := (e.symm i).isLt
        have hj := (e.symm j).isLt
        rw [hentry i j hij]
        simp only [hmem]
        by_cases hmax : max (e.symm i).val (e.symm j).val < a
        · rw [hc1 _ (by omega) hmax, if_neg (by omega), if_neg (by omega),
            if_pos (by omega)]
          ring
        · rw [if_neg (c := (e.symm i).val < a ∧ (e.symm j).val < a) (by omega)]
          by_cases hmr : max (e.symm i).val (e.symm j).val = r
          · rw [hmr, hc3]
            by_cases hir : (e.symm i).val = r
            · rw [if_pos hir, if_neg (by omega)]; ring
            · rw [if_neg hir, if_pos (by omega)]; ring
          · rw [hc2 _ (by omega) (by omega), if_neg (by omega), if_neg (by omega)]
            ring
    · have hc2 : ∀ k, a  ≤  k → k < n → c k = -c 1 := fun k hk hkn => by
        by_contra hne
        exact h2 ⟨k, hk, hkn, fun h => hne (h.trans hca')⟩
      refine ⟨B, σ, c 1, hσ, hc 1, hzero, fun i j hij => ?_⟩
      have hpos := hne i j hij
      have hi := (e.symm i).isLt
      have hj := (e.symm j).isLt
      rw [hentry i j hij]
      simp only [hmem]
      by_cases hmax : max (e.symm i).val (e.symm j).val < a
      · rw [hc1 _ (by omega) hmax, if_pos (by omega)]; ring
      · rw [hc2 _ (by omega) (by omega), if_neg (by omega)]; ring
  · refine ⟨Finset.univ, σ, c 1, hσ, hc 1, hzero, fun i j hij => ?_⟩
    have hpos := hne i j hij
    have hi := (e.symm i).isLt
    have hj := (e.symm j).isLt
    have hck : c (max (e.symm i).val (e.symm j).val) = c 1 := by
      by_contra h
      exact h1 ⟨_, by omega, by omega, h⟩
    rw [hentry i j hij, hck]
    simp only [Finset.mem_univ, and_self, ↓reduceIte]
    ring

/-! ## The quotient on the two blocks -/

/-- The vector with entries `τ i * α` on the block `B` and `τ i * β` on its complement. -/
def twoBlockVec (B : Finset V) (τ : V → ℝ) (α β : ℝ) : V → ℝ :=
  fun i => τ i * (if i ∈ B then α else β)

/-- The dot product of two such vectors. -/
lemma twoBlockVec_dot {B : Finset V} {τ : V → ℝ} (hτ : ∀ i, τ i = 1 ∨ τ i = -1)
    (α β γ δ : ℝ) :
    twoBlockVec B τ α β ⬝ᵥ twoBlockVec B τ γ δ =
      (B.card : ℝ) * (α * γ) + (Bᶜ.card : ℝ) * (β * δ) := by
  have hterm : ∀ i, twoBlockVec B τ α β i * twoBlockVec B τ γ δ i =
      if i ∈ B then α * γ else β * δ := fun i => by
    unfold twoBlockVec
    rcases hτ i with h | h <;> rw [h] <;> split_ifs <;> ring
  rw [dotProduct, ← Finset.sum_add_sum_compl B]
  congr 1
  · rw [Finset.sum_congr rfl fun i hi => (hterm i).trans (if_pos hi), Finset.sum_const,
      nsmul_eq_mul]
  · rw [Finset.sum_congr rfl fun i hi =>
      (hterm i).trans (if_neg (Finset.mem_compl.mp hi)), Finset.sum_const, nsmul_eq_mul]

/-- The sum of the entries, in terms of the sums of the switching signs on the two blocks. -/
lemma twoBlockVec_sum (B : Finset V) (τ : V → ℝ) (α β : ℝ) :
    ∑ i, twoBlockVec B τ α β i = (∑ i ∈ B, τ i) * α + (∑ i ∈ Bᶜ, τ i) * β := by
  rw [← Finset.sum_add_sum_compl B, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [twoBlockVec, if_pos hi]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [twoBlockVec, if_neg (Finset.mem_compl.mp hi)]

/-- The action of a two-block matrix on a vector, in terms of the two block sums. -/
lemma IsTwoBlock.mulVec_apply {S : Matrix V V ℝ} {B : Finset V} {τ : V → ℝ} {ε : ℝ}
    (h : IsTwoBlock S B τ ε) (w : V → ℝ) (i : V) :
    (S *ᵥ w) i = ε * τ i * (if i ∈ B then
      ∑ j ∈ B, τ j * w j - ∑ j ∈ Bᶜ, τ j * w j - τ i * w i else
      -(∑ j ∈ B, τ j * w j) - ∑ j ∈ Bᶜ, τ j * w j + τ i * w i) := by
  obtain ⟨hτ, -, hS0, hS⟩ := h
  have hterm : ∀ j, S i j * w j =
      ε * τ i * ((if i ∈ B ∧ j ∈ B then (1 : ℝ) else -1) * (τ j * w j)) -
        (if i = j then ε * τ i * ((if i ∈ B then 1 else -1) * (τ i * w i)) else 0) := by
    intro j
    by_cases h : i = j
    · subst h; simp [hS0]
    · rw [hS i j h, if_neg h]; ring
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, if_pos (Finset.mem_univ i), ← Finset.mul_sum,
    ← Finset.sum_add_sum_compl B]
  by_cases hi : i ∈ B
  · rw [Finset.sum_congr rfl fun j hj => show (if i ∈ B ∧ j ∈ B then (1 : ℝ) else -1) *
        (τ j * w j) = τ j * w j by simp [hi, hj],
      Finset.sum_congr (s₁ := Bᶜ) rfl fun j hj => show (if i ∈ B ∧ j ∈ B then (1 : ℝ) else -1) *
        (τ j * w j) = -(τ j * w j) by simp [Finset.mem_compl.mp hj],
      Finset.sum_neg_distrib, if_pos hi, if_pos hi]
    ring
  · simp only [hi, false_and, ↓reduceIte, neg_mul, one_mul, Finset.sum_neg_distrib]
    ring

/-- A two-block matrix with blocks of sizes `s` and `s'` acts on the vectors `twoBlockVec B τ α β`
as the quotient matrix `ε [[s - 1, -s'], [-s, 1 - s']]` acts on `(α, β)`. -/
lemma IsTwoBlock.mulVec_twoBlockVec {S : Matrix V V ℝ} {B : Finset V} {τ : V → ℝ} {ε : ℝ}
    (h : IsTwoBlock S B τ ε) (α β : ℝ) :
    S *ᵥ twoBlockVec B τ α β =
      twoBlockVec B τ (ε * (((B.card : ℝ) - 1) * α - (Bᶜ.card : ℝ) * β))
        (ε * (-((B.card : ℝ) * α) - ((Bᶜ.card : ℝ) - 1) * β)) := by
  have hv : ∀ i, τ i * twoBlockVec B τ α β i = if i ∈ B then α else β := fun i => by
    unfold twoBlockVec
    rcases h.1 i with h | h <;> rw [h] <;> ring
  funext i
  rw [h.mulVec_apply, Finset.sum_congr rfl fun j hj => (hv j).trans (if_pos hj),
    Finset.sum_congr (s₁ := Bᶜ) rfl fun j hj =>
      (hv j).trans (if_neg (Finset.mem_compl.mp hj)),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hv]
  unfold twoBlockVec
  split_ifs <;> ring

/-- An eigenvector of a two-block matrix for an eigenvalue `lam` with `lam² > 1` is constant on each
block up to the switching signs, and the two constants form an eigenvector of the quotient
matrix. -/
lemma IsTwoBlock.eigvec {S : Matrix V V ℝ} {B : Finset V} {τ : V → ℝ} {ε : ℝ}
    (h : IsTwoBlock S B τ ε) (lam : ℝ) (hlam : 1 < lam ^ 2) (w : V → ℝ)
    (hw : S *ᵥ w = lam • w) :
    ∃ α β : ℝ, w = twoBlockVec B τ α β ∧
      lam * α = ε * (((B.card : ℝ) - 1) * α - (Bᶜ.card : ℝ) * β) ∧
      lam * β = ε * (-((B.card : ℝ) * α) - ((Bᶜ.card : ℝ) - 1) * β) := by
  have hε := h.2.1
  have hτ2 : ∀ x, τ x * τ x = 1 := fun x => by rcases h.1 x with h | h <;> rw [h] <;> norm_num
  set A := ∑ j ∈ B, τ j * w j with hA
  set A' := ∑ j ∈ Bᶜ, τ j * w j with hA'
  have hrow : ∀ i, lam * w i = ε * τ i * (if i ∈ B then A - A' - τ i * w i else
      -A - A' + τ i * w i) := fun i => by
    rw [← h.mulVec_apply, hw, Pi.smul_apply, smul_eq_mul]
  have hne1 : lam + ε ≠ 0 := fun h => by
    rw [show lam = -ε by linarith] at hlam
    rcases hε with h | h <;> rw [h] at hlam <;> norm_num at hlam
  have hne2 : lam - ε ≠ 0 := fun h => by
    rw [show lam = ε by linarith] at hlam
    rcases hε with h | h <;> rw [h] at hlam <;> norm_num at hlam
  set α := ε * (A - A') / (lam + ε) with hα
  set β := ε * (-A - A') / (lam - ε) with hβ
  have hWα : ∀ i ∈ B, τ i * w i = α := fun i hi => by
    have h1 := hrow i
    rw [if_pos hi] at h1
    rw [hα, eq_div_iff hne1]
    linear_combination τ i * h1 + ε * (A - A' - τ i * w i) * hτ2 i
  have hWβ : ∀ i ∈ Bᶜ, τ i * w i = β := fun i hi => by
    have h1 := hrow i
    rw [if_neg (Finset.mem_compl.mp hi)] at h1
    rw [hβ, eq_div_iff hne2]
    linear_combination τ i * h1 + ε * (-A - A' + τ i * w i) * hτ2 i
  have hAα : A = (B.card : ℝ) * α := by
    rw [hA, Finset.sum_congr rfl hWα, Finset.sum_const, nsmul_eq_mul]
  have hAβ : A' = (Bᶜ.card : ℝ) * β := by
    rw [hA', Finset.sum_congr rfl hWβ, Finset.sum_const, nsmul_eq_mul]
  have hαeq : α * (lam + ε) = ε * (A - A') := by rw [hα, div_mul_cancel₀ _ hne1]
  have hβeq : β * (lam - ε) = ε * (-A - A') := by rw [hβ, div_mul_cancel₀ _ hne2]
  rw [hAα, hAβ] at hαeq hβeq
  refine ⟨α, β, ?_, by linear_combination hαeq, by linear_combination hβeq⟩
  funext i
  rw [twoBlockVec]
  split_ifs with hi
  · rw [← hWα i hi]
    linear_combination (-(w i)) * hτ2 i
  · rw [← hWβ i (Finset.mem_compl.mpr hi)]
    linear_combination (-(w i)) * hτ2 i

/-- The algebra of the quotient matrix.  Let `(α, β)` and `(γ, δ)` be eigenvectors of
`ε [[s - 1, -s'], [-s, 1 - s']]` for `M` and `m`, orthonormal with respect to the weights `s, s'`.
Then they are linearly independent, and the trace gives `s - s' = ε (M + m)`.  Unless `s + s' = 2`,
the numbers `α² - γ²`, `β² - δ²` and `αβ - γδ` are nonzero; up to sign these are the entries of
`wwᵀ - zzᵀ` for the corresponding vectors `w` and `z` of the two-block matrix. -/
lemma quotient_algebra {s s' α β γ δ M m ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h₁ : M * α = ε * ((s - 1) * α - s' * β)) (h₂ : M * β = ε * (-(s * α) - (s' - 1) * β))
    (h₃ : m * γ = ε * ((s - 1) * γ - s' * δ)) (h₄ : m * δ = ε * (-(s * γ) - (s' - 1) * δ))
    (hw : s * (α * α) + s' * (β * β) = 1) (hz : s * (γ * γ) + s' * (δ * δ) = 1)
    (hwz : s * (α * γ) + s' * (β * δ) = 0) :
    α * δ - β * γ ≠ 0 ∧ s - s' = ε * (M + m) ∧ (s + s' ≠ 2 →
      α * α - γ * γ ≠ 0 ∧ β * β - δ * δ ≠ 0 ∧ α * β - γ * δ ≠ 0) := by
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hdet : s * s' * (α * δ - β * γ) ^ 2 = 1 := by
    have : s * s' * (α * δ - β * γ) ^ 2 = (s * (α * α) + s' * (β * β)) *
        (s * (γ * γ) + s' * (δ * δ)) - (s * (α * γ) + s' * (β * δ)) ^ 2 := by ring
    rw [this, hw, hz, hwz]; norm_num
  have hD0 : α * δ - β * γ ≠ 0 := fun h => by rw [h] at hdet; norm_num at hdet
  have hs0 : s ≠ 0 := fun h => by rw [h] at hdet; norm_num at hdet
  -- the eigen-equations multiplied by `ε`
  have e₁ : (s - 1) * α - s' * β = ε * M * α := by
    linear_combination (-ε) * h₁ - ((s - 1) * α - s' * β) * hε2
  have e₂ : -(s * α) - (s' - 1) * β = ε * M * β := by
    linear_combination (-ε) * h₂ - (-(s * α) - (s' - 1) * β) * hε2
  have e₃ : (s - 1) * γ - s' * δ = ε * m * γ := by
    linear_combination (-ε) * h₃ - ((s - 1) * γ - s' * δ) * hε2
  have e₄ : -(s * γ) - (s' - 1) * δ = ε * m * δ := by
    linear_combination (-ε) * h₄ - (-(s * γ) - (s' - 1) * δ) * hε2
  have hts : s - s' = ε * (M + m) := mul_right_cancel₀ hD0 (by
    linear_combination δ * e₁ - γ * e₂ + α * e₄ - β * e₃)
  refine ⟨hD0, hts, fun hs => ?_⟩
  -- the columns are orthonormal as well
  have k₁ : s * (α * δ - β * γ) * α = δ := by linear_combination δ * hw - β * hwz
  have k₂ : s' * (α * δ - β * γ) * β = -γ := by linear_combination (-γ) * hw + α * hwz
  have k₃ : s * (α * δ - β * γ) * γ = -β := by linear_combination (-β) * hz + δ * hwz
  have k₄ : s' * (α * δ - β * γ) * δ = α := by linear_combination α * hz - γ * hwz
  have c₁ : s * (α * α + γ * γ) = 1 := mul_right_cancel₀ hD0 (by
    linear_combination α * k₁ + γ * k₃)
  have c₂ : s' * (β * β + δ * δ) = 1 := mul_right_cancel₀ hD0 (by
    linear_combination β * k₂ + δ * k₄)
  have c₃ : α * β + γ * δ = 0 := by
    have : (s * (α * δ - β * γ)) * (α * β + γ * δ) = 0 := by
      linear_combination β * k₁ + δ * k₃
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs0 hD0)
  refine ⟨fun h => hs ?_, fun h => hs ?_, fun h => one_ne_zero (α := ℝ) ?_⟩
  · linear_combination (-(2 * (s - 1) - ε * (M + m))) * c₁ + 2 * s * α * e₁ + 2 * s * γ * e₃ +
      2 * s * s' * c₃ + s * ε * (M - m) * h - hts
  · linear_combination (-2 * (s' - 1) - ε * (M + m)) * c₂ - 2 * s' * β * e₂ - 2 * s' * δ * e₄ -
      2 * s * s' * c₃ - s' * ε * (M - m) * h + hts
  · linear_combination (-1 : ℝ) * c₂ - β * e₁ - δ * e₃ + ((s - 1) - ε * (M + m) / 2) * c₃ -
      ε * (M - m) / 2 * h

/-! ## Seidel matrices of maximum spread -/

/-- The spectral data of a switched threshold matrix of order `n  ≥  2`: every eigenvalue has absolute
value at least one, the eigenvalues have sum zero and square sum `n(n-1)`, and every row has squared
length `n - 1`.  The statements on the eigenvalues occur inside the proof of
`AbreuBrondaniAdjacencyNG.thrV_spread`, which states only the resulting inequality. -/
lemma thrV_spectrum (e : Fin (Fintype.card V) ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1) (hn : 2  ≤  Fintype.card V) :
    (∀ k, 1  ≤  |(thrV_isHermitian e σ c).eigenvalues k|) ∧
      ∑ k, (thrV_isHermitian e σ c).eigenvalues k = 0 ∧
      ∑ k, (thrV_isHermitian e σ c).eigenvalues k ^ 2 =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ∧
      ∀ i, thrV e σ c i ⬝ᵥ thrV e σ c i = (Fintype.card V : ℝ) - 1 := by
  have hT := thrV_isHermitian e σ c
  have hrow : ∀ i, ∑ j, thrV e σ c i j ^ 2 = (Fintype.card V : ℝ) - 1 := by
    intro i
    have : ∀ j : V, thrV e σ c i j ^ 2 = 1 - (if i = j then 1 else 0) := by
      intro j; rw [thrV_sq e σ c hσ hc]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp
  refine ⟨fun k => ?_, ?_, ?_, fun i => ?_⟩
  · by_contra hk
    push Not at hk
    have h0 := thrV_eig_zero e σ c hσ hc hn (ev hT k) (hT.eigenvalues k) hk (ev_mulVec hT k)
    have h1 := ev_orth hT k k
    rw [h0] at h1
    simp at h1
  · have := hT.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag, thrV, ↓reduceIte, Finset.sum_const_zero] at this
    simpa using this.symm
  · rw [sum_eigenvalues_sq hT, Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
  · rw [← hrow i, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The bilinear form of a real symmetric matrix is symmetric. -/
lemma dot_mulVec_comm {T : Matrix V V ℝ} (hT : T.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ (T *ᵥ x) := by
  rw [quad_expand hT x y, quad_expand hT y x]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The extremal Seidel matrices.**  Let `S` be a Seidel matrix of order `n  ≥  4` and let `w, z` be
unit vectors for which `wᵀSw - zᵀSz` reaches `√M_n`, its largest possible value.  Then `S` is a
two-block matrix whose block sizes differ by at most one, and `w` and `z` are linearly independent
combinations of the two block indicators, up to the switching signs. -/
theorem twoBlock_of_extremal {S : Matrix V V ℝ} (hS : IsSeidel S) (hn : 4  ≤  Fintype.card V)
    (w z : V → ℝ) (hw : w ⬝ᵥ w = 1) (hz : z ⬝ᵥ z = 1)
    (hge : Real.sqrt (Mn (Fintype.card V))  ≤  w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z)) :
    ∃ (B : Finset V) (τ : V → ℝ) (ε α β γ δ : ℝ), IsTwoBlock S B τ ε ∧
      ((B.card : ℝ) - Bᶜ.card) ^ 2  ≤  1 ∧ w = twoBlockVec B τ α β ∧ z = twoBlockVec B τ γ δ ∧
      α * δ - β * γ ≠ 0 := by
  -- the threshold completion attains the same value
  obtain ⟨e, σ, c, hσ, hc, hsign⟩ := exists_threshold w z
  set T := thrV e σ c with hTdef
  have hT := thrV_isHermitian e σ c
  have hTpm : ∀ i j, i ≠ j → T i j = 1 ∨ T i j = -1 := fun i j h => by
    have := thrV_sq e σ c hσ hc i j
    rw [if_neg h, sq] at this
    exact mul_self_eq_one_iff.mp this
  have hTd : ∀ i, T i i = 0 := fun i => by simp [hTdef, thrV]
  have hTS : IsSeidel T := ⟨thrV_symm e σ c, hTd, hTpm⟩
  obtain ⟨hST, hback⟩ := comparison (S := S) (T := T) hS.abs_le (fun i j => by
    by_cases h : i = j
    · right; rw [h, hTd, hS.2.1]
    · exact Or.inl (hTpm i j h)) w z hsign
  have hTle := seidel_quad_diff T hTS.1 hTS.2.1 hTS.abs_le (by omega) w z hw hz
  have hagree := hback (hTle.trans hge)
  -- its spectral structure and its block form
  obtain ⟨heig, htr, hsq, hdiag⟩ := thrV_spectrum e σ c hσ hc (by omega)
  obtain ⟨M, m, hM, hm, hMm, hTw, hTz, hT2⟩ :=
    spread_equality hT heig hsq htr hn w z hw hz (hge.trans hST)
  obtain ⟨B, τ, ε, hB⟩ := exists_twoBlock (by omega) e σ c hσ hc _ _ w z hT2 hdiag
  obtain ⟨α, β, rfl, hα, hβ⟩ := hB.eigvec M (by nlinarith) w hTw
  obtain ⟨γ, δ, rfl, hγ, hδ⟩ := hB.eigvec m (by nlinarith) z hTz
  have hτ := hB.1
  have hwz : twoBlockVec B τ α β ⬝ᵥ twoBlockVec B τ γ δ = 0 := by
    have h := dot_mulVec_comm hT (twoBlockVec B τ α β) (twoBlockVec B τ γ δ)
    rw [← hTdef, hTw, hTz, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (twoBlockVec B τ γ δ)] at h
    have : (M - m) * (twoBlockVec B τ α β ⬝ᵥ twoBlockVec B τ γ δ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  rw [twoBlockVec_dot hτ] at hw hz hwz
  obtain ⟨hD, hs, hcoef⟩ := quotient_algebra hB.2.1 hα hβ hγ hδ hw hz hwz
  have hcard : (B.card : ℝ) + Bᶜ.card = Fintype.card V := by
    exact_mod_cast Finset.card_add_card_compl B
  have hnR : (4 : ℝ)  ≤  Fintype.card V := by exact_mod_cast hn
  obtain ⟨c1, c2, c3⟩ := hcoef (by rw [hcard]; linarith)
  refine ⟨B, τ, ε, α, β, γ, δ, ⟨hτ, hB.2.1, hS.2.1, fun i j hij => ?_⟩, ?_, rfl, rfl, hD⟩
  · -- no coefficient vanishes, so `S` is its own threshold completion
    rw [← hB.2.2.2 i j hij]
    refine (hagree i j ?_).symm
    have hττ : τ i * τ j ≠ 0 := by
      rcases hτ i with h | h <;> rcases hτ j with h' | h' <;> rw [h, h'] <;> norm_num
    have hfac : ∀ a b a' b' : ℝ, τ i * a * (τ j * b) - τ i * a' * (τ j * b') =
        τ i * τ j * (a * b - a' * b') := fun a b a' b' => by ring
    simp only [twoBlockVec, hfac]
    refine mul_ne_zero hττ ?_
    split_ifs
    · exact c1
    · exact c3
    · rwa [mul_comm β, mul_comm δ]
    · exact c2
  · rw [hs, mul_pow]
    rcases hB.2.1 with h | h <;> rw [h] <;> linarith

/-- Every Seidel matrix of order two or three is a two-block matrix whose block sizes differ by at
most one. -/
lemma twoBlock_of_card_le_three {S : Matrix V V ℝ} (hS : IsSeidel S)
    (h2 : 2  ≤  Fintype.card V) (h3 : Fintype.card V  ≤  3) :
    ∃ (B : Finset V) (τ : V → ℝ) (ε : ℝ), IsTwoBlock S B τ ε ∧
      B.card  ≤  Bᶜ.card + 1 ∧ Bᶜ.card  ≤  B.card + 1 := by
  obtain ⟨hsym, hdiag, hpm⟩ := hS
  rcases (by omega : Fintype.card V = 2 ∨ Fintype.card V = 3) with h | h
  · obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans h)
    have hmem : ∀ i, i = x ∨ i = y := fun i => by simpa [huniv] using Finset.mem_univ i
    have hcard : ({x} : Finset V)ᶜ.card = 1 := by
      rw [Finset.card_compl, h, Finset.card_singleton]
    refine ⟨{x}, fun _ => 1, -S x y, ⟨fun _ => Or.inl rfl, ?_, hdiag, fun i j hij => ?_⟩, ?_, ?_⟩
    · rcases hpm x y hxy with h | h <;> rw [h] <;> simp
    · rcases hmem i with hi | hi <;> rcases hmem j with hj | hj <;>
        first
        | exact absurd (hi.trans hj.symm) hij
        | rw [hi, hj]; simp [hsym y x, hxy.symm]
    all_goals have := Finset.card_singleton x; omega
  · obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp (Finset.card_univ.trans h)
    have hmem : ∀ i, i = x ∨ i = y ∨ i = z := fun i => by simpa [huniv] using Finset.mem_univ i
    have hcard : ({x, y} : Finset V)ᶜ.card = 1 := by
      rw [Finset.card_compl, h, Finset.card_pair hxy]
    refine ⟨{x, y}, fun i => if i = x then 1 else if i = y then S x z * S y z else -(S x y * S y z),
      S x y * S x z * S y z, ⟨fun i => ?_, ?_, hdiag, fun i j hij => ?_⟩, ?_, ?_⟩
    · beta_reduce
      rcases hpm x y hxy with h1 | h1 <;> rcases hpm x z hxz with h2 | h2 <;>
        rcases hpm y z hyz with h3 | h3 <;> rw [h1, h2, h3] <;> split_ifs <;> norm_num
    · rcases hpm x y hxy with h1 | h1 <;> rcases hpm x z hxz with h2 | h2 <;>
        rcases hpm y z hyz with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
    · rcases hmem i with hi | hi | hi <;> rcases hmem j with hj | hj | hj <;>
        first
        | exact absurd (hi.trans hj.symm) hij
        | rw [hi, hj]
          rcases hpm x y hxy with h1 | h1 <;> rcases hpm x z hxz with h2 | h2 <;>
            rcases hpm y z hyz with h3 | h3 <;>
            simp [hsym y x, hsym z x, hsym z y, h1, h2, h3, hxy.symm, hxz.symm, hyz.symm]
    all_goals have := Finset.card_pair hxy; omega

/-- `M_n` in terms of two block sizes that differ by at most one. -/
lemma Mn_of_balanced {s s' : ℕ} (h : s  ≤  s' + 1) (h' : s'  ≤  s + 1) :
    Mn (s + s') = ((s : ℝ) + s' - 2) ^ 2 + 4 * (s * s') := by
  have hdiv : (s + s') ^ 2 / 4 = s * s' := by
    rcases (by omega : s = s' ∨ s = s' + 1 ∨ s' = s + 1) with rfl | rfl | rfl
    · rw [show (s + s) ^ 2 = 4 * (s * s) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    · rw [show (s' + 1 + s') ^ 2 = 4 * ((s' + 1) * s') + 1 by ring]; omega
    · rw [show (s + (s + 1)) ^ 2 = 4 * (s * (s + 1)) + 1 by ring]; omega
  rw [Mn, hdiv]; push_cast; ring

/-- **Classification of the Seidel matrices of maximum spread.**  By
`AbreuBrondaniAdjacencyNG.seidel_spread_sq_le` the squared difference of any two eigenvalues of a
Seidel matrix of order `n  ≥  2` is at most `M_n = (n-2)² + 4⌊n²/4⌋`.  Two eigenvalues attain this
value if and only if the matrix is a two-block matrix whose block sizes differ by at most one.  This
holds for every `n  ≥  2`, even or odd; at orders two and three all Seidel matrices have this form. -/
theorem seidel_spread_sq_eq_iff {S : Matrix V V ℝ} (hS : IsSeidel S) (hH : S.IsHermitian)
    (hn : 2  ≤  Fintype.card V) :
    (∃ k l, (hH.eigenvalues k - hH.eigenvalues l) ^ 2 =
        ((Fintype.card V : ℝ) - 2) ^ 2 + 4 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ)) ↔
      ∃ (B : Finset V) (τ : V → ℝ) (ε : ℝ), IsTwoBlock S B τ ε ∧
        B.card  ≤  Bᶜ.card + 1 ∧ Bᶜ.card  ≤  B.card + 1 := by
  constructor
  · rintro ⟨k, l, hkl⟩
    rcases Nat.lt_or_ge (Fintype.card V) 4 with h4 | h4
    · exact twoBlock_of_card_le_three hS hn (by omega)
    -- choose the order of the two eigenvalues
    obtain ⟨k, l, hle, hkl⟩ : ∃ k l, hH.eigenvalues l  ≤  hH.eigenvalues k ∧
        (hH.eigenvalues k - hH.eigenvalues l) ^ 2 = Mn (Fintype.card V) := by
      rcases le_total (hH.eigenvalues l) (hH.eigenvalues k) with h | h
      · exact ⟨k, l, h, hkl⟩
      · exact ⟨l, k, h, by rw [← neg_sub, neg_sq]; exact hkl⟩
    have hunit : ∀ k, ev hH k ⬝ᵥ ev hH k = 1 := fun k => by simpa using ev_orth hH k k
    have hq : ∀ k, ev hH k ⬝ᵥ (S *ᵥ ev hH k) = hH.eigenvalues k := fun k => by
      rw [ev_mulVec, dotProduct_smul, hunit, smul_eq_mul, mul_one]
    obtain ⟨B, τ, ε, -, -, -, -, hB, hs, -⟩ :=
      twoBlock_of_extremal hS h4 (ev hH k) (ev hH l) (hunit k) (hunit l) (by
        rw [hq, hq, ← hkl, Real.sqrt_sq (by linarith)])
    have h := abs_le.mp (abs_le_of_sq_le_sq (by linarith :
      ((B.card : ℝ) - Bᶜ.card) ^ 2  ≤  1 ^ 2) zero_le_one)
    refine ⟨B, τ, ε, hB, ?_, ?_⟩
    · have : (B.card : ℝ)  ≤  ((Bᶜ.card + 1 : ℕ) : ℝ) := by push_cast; linarith [h.2]
      exact_mod_cast this
    · have : (Bᶜ.card : ℝ)  ≤  ((B.card + 1 : ℕ) : ℝ) := by push_cast; linarith [h.1]
      exact_mod_cast this
  · rintro ⟨B, τ, ε, hB, h, h'⟩
    have hcard := Finset.card_add_card_compl B
    have hMn := Mn_of_balanced h h'
    rw [hcard] at hMn
    have hsR : (1 : ℝ)  ≤  B.card := by exact_mod_cast (by omega : 1  ≤  B.card)
    have hsR' : (1 : ℝ)  ≤  Bᶜ.card := by exact_mod_cast (by omega : 1  ≤  Bᶜ.card)
    have hε2 : ε * ε = 1 := by rcases hB.2.1 with h | h <;> rw [h] <;> norm_num
    set s := (B.card : ℝ)
    set s' := (Bᶜ.card : ℝ)
    have hne : (Finset.univ : Finset V).Nonempty := by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
    obtain ⟨kM, -, hkM⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues hne
    obtain ⟨km, -, hkm⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues hne
    -- every root of the quotient lies between the extreme eigenvalues
    have hroot : ∀ θ : ℝ, (ε * θ - (s - 1)) * (ε * θ + (s' - 1)) = s * s' →
        hH.eigenvalues km  ≤  θ ∧ θ  ≤  hH.eigenvalues kM := by
      intro θ hθ
      set x := twoBlockVec B τ s' (s - 1 - ε * θ) with hx
      have hSx : S *ᵥ x = θ • x := by
        rw [hx, hB.mulVec_twoBlockVec]
        funext i
        simp only [twoBlockVec, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · linear_combination (τ i * θ * s') * hε2
        · linear_combination (ε * τ i) * hθ + (τ i * θ * (s - 1 - ε * θ)) * hε2
      have hxx : 0 < x ⬝ᵥ x := by
        rw [hx, twoBlockVec_dot hB.1]
        have h1 : 0 < s * (s' * s') := by positivity
        have h2 : 0  ≤  s' * ((s - 1 - ε * θ) * (s - 1 - ε * θ)) :=
          mul_nonneg (by linarith) (mul_self_nonneg _)
        linarith
      have hr := rayleigh_bounds hH kM km (fun k => hkM k (Finset.mem_univ _))
        (fun k => hkm k (Finset.mem_univ _)) x
      rw [hSx, dotProduct_smul, smul_eq_mul] at hr
      exact ⟨le_of_mul_le_mul_right hr.1 hxx, le_of_mul_le_mul_right hr.2 hxx⟩
    set ρ := Real.sqrt (Mn (Fintype.card V))
    have hMn0 : 0  ≤  Mn (Fintype.card V) := by unfold Mn; positivity
    have hρ2 : ρ ^ 2 = Mn (Fintype.card V) := Real.sq_sqrt hMn0
    have hup := (hroot ((ε * (s - s') + ρ) / 2) (by
      rw [hMn] at hρ2
      linear_combination hρ2 / 4 + ((s - s') ^ 2 / 4 * (ε * ε + 1) + (s - s') * ε * ρ / 2 +
        ρ ^ 2 / 4 - (s - s') ^ 2 / 2) * hε2)).2
    have hlow := (hroot ((ε * (s - s') - ρ) / 2) (by
      rw [hMn] at hρ2
      linear_combination hρ2 / 4 + ((s - s') ^ 2 / 4 * (ε * ε + 1) - (s - s') * ε * ρ / 2 +
        ρ ^ 2 / 4 - (s - s') ^ 2 / 2) * hε2)).1
    refine ⟨kM, km, le_antisymm (seidel_spread_sq_le hS hH hn kM km) ?_⟩
    change Mn (Fintype.card V)  ≤  _
    rw [← hρ2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2

/-! ## Equality in the adjacency bound -/

/-- On two vertices, two unit vectors orthogonal to the all-ones vector agree up to sign, so the
quadratic form of any matrix takes the same value on both. -/
lemma quad_eq_of_card_two (hn : Fintype.card V = 2) (S : Matrix V V ℝ) (w z : V → ℝ)
    (hw : w ⬝ᵥ w = 1) (hz : z ⬝ᵥ z = 1) (hw0 : ∑ i, w i = 0) (hz0 : ∑ i, z i = 0) :
    w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z) = 0 := by
  obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hn)
  have hprod : ∀ u : V → ℝ, u ⬝ᵥ u = 1 → ∑ i, u i = 0 →
      u x * u x = 1 / 2 ∧ u x * u y = -(1 / 2) ∧ u y * u y = 1 / 2 := by
    intro u h1 h2
    rw [dotProduct, huniv, Finset.sum_pair hxy] at h1
    rw [huniv, Finset.sum_pair hxy] at h2
    have h3 : u y = -u x := by linarith
    rw [h3] at h1 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨a1, a2, a3⟩ := hprod w hw hw0
  obtain ⟨b1, b2, b3⟩ := hprod z hz hz0
  rw [quad_sub_eq_sum, huniv, Finset.sum_pair hxy, Finset.sum_pair hxy, Finset.sum_pair hxy,
    mul_comm (w y) (w x), mul_comm (z y) (z x), a1, a2, a3, b1, b2, b3]
  ring

/-- **Equality forces a balanced two-block Seidel matrix.**  If a graph `G` on `n  ≥  2` vertices
satisfies `λ₂(G) + λ₂(Gᶜ) = -1 + √(n²/2 - n + 1)`, then its Seidel matrix is a two-block matrix, the
two blocks have the same size, and the switching signs sum to zero on each block. -/
theorem balanced_twoBlock_of_equality (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2  ≤  Fintype.card V)
    (heq : lambda2 G hn + lambda2 Gᶜ hn =
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1)) :
    ∃ (B : Finset V) (τ : V → ℝ) (ε : ℝ), IsTwoBlock (seidel G) B τ ε ∧
      B.card = Bᶜ.card ∧ ∑ i ∈ B, τ i = 0 ∧ ∑ i ∈ Bᶜ, τ i = 0 := by
  have heven := even_of_equality G hn heq
  have hnR : (2 : ℝ)  ≤  Fintype.card V := by exact_mod_cast hn
  have hKc : Real.sqrt (Mn (Fintype.card V)) =
      2 * Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
    rw [Mn_even heven, Kc, show 2 * (Fintype.card V : ℝ) ^ 2 - 4 * Fintype.card V + 4 =
      2 ^ 2 * ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  -- unit vectors orthogonal to `1` that bound the two second eigenvalues
  obtain ⟨z, hz1, hz0, hzA⟩ := exists_unit_perp (adjMatrix_isHermitian G) hn fun _ => 1
  obtain ⟨w, hw1, hw0, hwA⟩ := exists_unit_perp (adjMatrix_isHermitian Gᶜ) hn fun _ => 1
  have hsz : ∑ i, z i = 0 := by rw [← hz0]; simp [dotProduct]
  have hsw : ∑ i, w i = 0 := by rw [← hw0]; simp [dotProduct]
  have hge : Real.sqrt (Mn (Fintype.card V))  ≤ 
      w ⬝ᵥ (seidel G *ᵥ w) - z ⬝ᵥ (seidel G *ᵥ z) := by
    have h1 := two_quad _ _ _ (adj_entry G) z
    have h2 := two_quad _ _ _ (compl_adj_entry G) w
    rw [hsz, hz1] at h1
    rw [hsw, hw1] at h2
    unfold lambda2 at heq
    rw [hKc]
    linarith
  -- order two is impossible
  have hn2 : Fintype.card V ≠ 2 := fun h => by
    rw [quad_eq_of_card_two h _ w z hw1 hz1 hsw hsz, hKc, h] at hge
    norm_num at hge
  have hn4 : 4  ≤  Fintype.card V := by obtain ⟨k, hk⟩ := heven; omega
  obtain ⟨B, τ, ε, α, β, γ, δ, hB, hs, rfl, rfl, hD⟩ :=
    twoBlock_of_extremal (seidel_isSeidel G) hn4 w z hw1 hz1 hge
  rw [twoBlockVec_sum] at hsw hsz
  refine ⟨B, τ, ε, hB, ?_, ?_, ?_⟩
  · have h := abs_le.mp (abs_le_of_sq_le_sq (by linarith :
      ((B.card : ℝ) - Bᶜ.card) ^ 2  ≤  1 ^ 2) zero_le_one)
    have h1 : (B.card : ℝ)  ≤  ((Bᶜ.card + 1 : ℕ) : ℝ) := by push_cast; linarith [h.2]
    have h2 : (Bᶜ.card : ℝ)  ≤  ((B.card + 1 : ℕ) : ℝ) := by push_cast; linarith [h.1]
    have h1 : B.card  ≤  Bᶜ.card + 1 := by exact_mod_cast h1
    have h2 : Bᶜ.card  ≤  B.card + 1 := by exact_mod_cast h2
    have h3 := Finset.card_add_card_compl B
    obtain ⟨k, hk⟩ := heven
    omega
  · refine (mul_eq_zero.mp (?_ : (∑ i ∈ B, τ i) * (α * δ - β * γ) = 0)).resolve_right hD
    linear_combination δ * hsw - β * hsz
  · refine (mul_eq_zero.mp (?_ : (∑ i ∈ Bᶜ, τ i) * (α * δ - β * γ) = 0)).resolve_right hD
    linear_combination α * hsz - γ * hsw

/-! ## The four classes -/

/-- `lab` labels the vertices of `G` by the four positions of a path: every label is used exactly
`t` times, any two vertices with consecutive labels are adjacent, two distinct vertices that share
the label `0` or share the label `3` are adjacent, and there are no other edges. -/
def IsPathLabelling (G : SimpleGraph V) (t : ℕ) (lab : V → Fin 4) : Prop :=
  (∀ a, (Finset.univ.filter fun i => lab i = a).card = t) ∧
    ∀ i j, G.Adj i j ↔ i ≠ j ∧ ((lab i = lab j ∧ (lab i = 0 ∨ lab i = 3)) ∨
      (lab i).val + 1 = (lab j).val ∨ (lab j).val + 1 = (lab i).val)

omit [DecidableEq V] in
/-- A graph has a path labelling with classes of size `t` exactly when it is isomorphic to
`pathBlowup t`. -/
lemma exists_labelling_iff_iso (G : SimpleGraph V) (t : ℕ) :
    (∃ lab, IsPathLabelling G t lab) ↔ Nonempty (G ≃g pathBlowup t) := by
  constructor
  · rintro ⟨lab, hcard, hadj⟩
    have hfib : ∀ a, Fintype.card {i // lab i = a} = t := fun a => by
      rw [Fintype.card_subtype]; exact hcard a
    set f : V ≃ Fin 4 × Fin t := (Equiv.sigmaFiberEquiv lab).symm.trans
      (Equiv.sigmaEquivProdOfEquiv fun a => Fintype.equivFinOfCardEq (hfib a))
    have hfst : ∀ i, (f i).1 = lab i := fun i => rfl
    refine ⟨⟨f, fun {i j} => ?_⟩⟩
    rw [hadj]
    simp only [pathBlowup, hfst, ne_eq, f.injective.eq_iff]
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).1, fun a => ?_, fun i j => ?_⟩
    · have h1 : (Finset.univ.filter fun i => (f i).1 = a).card =
          (Finset.univ.filter fun x : Fin 4 × Fin t => x.1 = a).card :=
        Finset.card_bij (fun i _ => f i) (fun i hi => by simpa using hi)
          (fun i _ j _ h => f.injective h)
          (fun x hx => ⟨f.symm x, by simpa using hx, by simp⟩)
      have h2 : (Finset.univ.filter fun x : Fin 4 × Fin t => x.1 = a) =
          ({a} : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin t)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, and_true]
      rw [h1, h2, Finset.card_product]; simp
    · have hij : f i = f j ↔ i = j := f.injective.eq_iff
      rw [← f.map_adj_iff, ne_eq, ← hij]
      rfl

omit [Fintype V] in
/-- Two distinct vertices are adjacent exactly when their Seidel entry is `-1`. -/
lemma adj_iff_seidel (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (h : i ≠ j) :
    G.Adj i j ↔ seidel G i j = -1 := by
  unfold seidel
  by_cases ha : G.Adj i j
  · simp [h, ha]
  · simp only [h, ha, ↓reduceIte, false_iff]; norm_num

/-- **Reading off the path.**  If the Seidel matrix of `G` is a two-block matrix with blocks of
equal size and switching signs that sum to zero on each block, then `G` has a path labelling.
For `ε = 1` the path is `(Bᶜ, +), (B, +), (B, -), (Bᶜ, -)`; for `ε = -1` it is
`(B, +), (Bᶜ, -), (Bᶜ, +), (B, -)`. -/
lemma exists_labelling_of_twoBlock (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (τ : V → ℝ) (ε : ℝ) (hB : IsTwoBlock (seidel G) B τ ε) (hcard : B.card = Bᶜ.card)
    (h₁ : ∑ i ∈ B, τ i = 0) (h₂ : ∑ i ∈ Bᶜ, τ i = 0) :
    ∃ (t : ℕ) (lab : V → Fin 4), IsPathLabelling G t lab := by
  classical
  obtain ⟨hτ, hε, -, hS⟩ := hB
  -- in each block as many signs are `1` as `-1`
  have hsum : ∀ C : Finset V, ∑ i ∈ C, τ i = 0 →
      (C.filter fun i => τ i = 1).card = (C.filter fun i => ¬ τ i = 1).card := by
    intro C hC
    have h : ∑ i ∈ C, τ i = ∑ i ∈ C, (if τ i = 1 then (1 : ℝ) else -1) :=
      Finset.sum_congr rfl fun i _ => by
        rcases hτ i with h | h
        · simp [h]
        · rw [h]; norm_num
    rw [h, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hC
    have : ((C.filter fun i => τ i = 1).card : ℝ) = (C.filter fun i => ¬ τ i = 1).card := by
      linarith
    exact_mod_cast this
  have hB₁ := hsum B h₁
  have hB₂ := hsum Bᶜ h₂
  have cB₁ := Finset.card_filter_add_card_filter_not (s := B) (fun i => τ i = 1)
  have cB₂ := Finset.card_filter_add_card_filter_not (s := Bᶜ) (fun i => τ i = 1)
  refine ⟨(B.filter fun i => τ i = 1).card, fun i =>
    if ε = 1 then (if i ∈ B then (if τ i = 1 then 1 else 2) else (if τ i = 1 then 0 else 3))
    else (if i ∈ B then (if τ i = 1 then 0 else 3) else (if τ i = 1 then 2 else 1)), ?_, ?_⟩
  · -- the four classes have the same size
    have key : ∀ (C : Finset V) (P : V → Prop) [DecidablePred P] (g : V → Fin 4) (a : Fin 4),
        (∀ i, g i = a ↔ i ∈ C ∧ P i) →
        (Finset.univ.filter fun i => g i = a).card = (C.filter fun i => P i).card := by
      intro C P _ g a h
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
    intro a
    rcases hε with h | h
    · simp only [h, ↓reduceIte]
      fin_cases a
      · rw [key Bᶜ (fun i => τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key B (fun i => τ i = 1)]
        intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key B (fun i => ¬ τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key Bᶜ (fun i => ¬ τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
    · have h' : ¬ ε = 1 := by rw [h]; norm_num
      simp only [h', ↓reduceIte]
      fin_cases a
      · rw [key B (fun i => τ i = 1)]
        intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key Bᶜ (fun i => ¬ τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key Bᶜ (fun i => τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key B (fun i => ¬ τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
  · intro i j
    by_cases hij : i = j
    · subst hij; simp
    rw [adj_iff_seidel G hij, hS i j hij]
    have h1 : ¬ (-1 : ℝ) = 1 := by norm_num
    have h2 : ¬ (1 : ℝ) = -1 := by norm_num
    by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> rcases hτ i with hti | hti <;>
      rcases hτ j with htj | htj <;> rcases hε with h | h <;>
      simp [hij, hi, hj, hti, htj, h, h1, h2]

/-! ## Invariance under isomorphism -/

section Iso

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `lambda2` is invariant under graph isomorphism, because the two adjacency matrices have the same
characteristic polynomial and hence the same sorted list of eigenvalues.  The argument is that of
`NormalizedNordhausGaddum.lambda2_comap`, for normalized Laplacians, in this package. -/
lemma lambda2_congr {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : G ≃g H) (hV : 2  ≤  Fintype.card V) (hW : 2  ≤  Fintype.card W) :
    lambda2 G hV = lambda2 H hW := by
  have hcp : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
    rw [← f.reindex_adjMatrix ℝ]; exact (charpoly_reindex f.toEquiv _).symm
  have hL : List.ofFn (adjMatrix_isHermitian G).eigenvalues₀ =
      List.ofFn (adjMatrix_isHermitian H).eigenvalues₀ := by
    rw [← (adjMatrix_isHermitian G).sort_roots_charpoly_eq_eigenvalues₀,
      ← (adjMatrix_isHermitian H).sort_roots_charpoly_eq_eigenvalues₀, hcp]
  have h1 := congrArg (fun L : List ℝ => L[1]?) hL
  simpa [lambda2, List.getElem?_ofFn, show 1 < Fintype.card V from hV,
    show 1 < Fintype.card W from hW] using h1

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- An isomorphism of graphs is an isomorphism of their complements. -/
def complIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.compl_adj, f.map_adj_iff]

end Iso

/-! ## The equality case -/

omit [DecidableEq V] in
/-- A graph isomorphic to `pathBlowup t` has `4t` vertices. -/
lemma card_eq_of_iso {G : SimpleGraph V} {t : ℕ} (f : G ≃g pathBlowup t) :
    Fintype.card V = 4 * t := by
  rw [Fintype.card_congr f.toEquiv, pb_card]

/-- **Necessity of the equality case.**  If a graph `G` on `n  ≥  2` vertices satisfies
`λ₂(G) + λ₂(Gᶜ) = -1 + √(n²/2 - n + 1)`, then `n = 4t` for some `t  ≥  1` and `G` is isomorphic to the
four-class path blow-up with classes of size `t`. -/
theorem iso_pathBlowup_of_equality (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2  ≤  Fintype.card V)
    (heq : lambda2 G hn + lambda2 Gᶜ hn =
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1)) :
    ∃ t : ℕ, 1  ≤  t ∧ Fintype.card V = 4 * t ∧ Nonempty (G ≃g pathBlowup t) := by
  obtain ⟨B, τ, ε, hB, hcard, h₁, h₂⟩ := balanced_twoBlock_of_equality G hn heq
  obtain ⟨t, hlab⟩ := exists_labelling_of_twoBlock G B τ ε hB hcard h₁ h₂
  obtain ⟨f⟩ := (exists_labelling_iff_iso G t).mp hlab
  have h := card_eq_of_iso f
  exact ⟨t, by omega, h, ⟨f⟩⟩

/-- **Sufficiency of the equality case.**  Every graph on `n  ≥  2` vertices that is isomorphic to
`pathBlowup t` attains equality.  This is `AbreuBrondaniAdjacencyNG.pathBlowup_equality`,
transported along the isomorphism. -/
theorem equality_of_iso_pathBlowup (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2  ≤  Fintype.card V) (t : ℕ) (f : G ≃g pathBlowup t) :
    lambda2 G hn + lambda2 Gᶜ hn =
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
  have h := card_eq_of_iso f
  have ht : 1  ≤  t := by omega
  rw [lambda2_congr f hn (pb_two_le t ht), lambda2_congr (complIso f) hn (pb_two_le t ht),
    pathBlowup_equality t ht, Fintype.card_congr f.toEquiv]

/-- **The equality case of Conjecture 17 of Abreu–Brondani–de Lima–Oliveira.**  For every finite
simple graph `G` on `n  ≥  2` vertices, `λ₂(G) + λ₂(Gᶜ) = -1 + √(n²/2 - n + 1)` if and only if
`n = 4t` for some `t  ≥  1` and `G` is isomorphic to `pathBlowup t`: the path on four vertices with
each end vertex replaced by a clique of size `t`, each inner vertex by an independent set of size
`t`, and consecutive classes completely joined. -/
theorem equality_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2  ≤  Fintype.card V) :
    lambda2 G hn + lambda2 Gᶜ hn =
        -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) ↔
      ∃ t : ℕ, 1  ≤  t ∧ Fintype.card V = 4 * t ∧ Nonempty (G ≃g pathBlowup t) :=
  ⟨iso_pathBlowup_of_equality G hn, fun ⟨t, _, _, ⟨f⟩⟩ => equality_of_iso_pathBlowup G hn t f⟩

/-! ## The statement with labels in `Fin 4`

The definitions `adjacency`, `secondLargest`, `target` and `BalancedPathBlowup` and the statement of
`sharp_bound` are those of the prove2.me mission for this theorem
(`integrations/prove2me/missions/abreu-brondani-adjacency-nordhaus-gaddum/goal.lean`), restated in
this namespace. -/

/-- For graphs on `Fin n`, `secondLargest` is `AbreuBrondaniAdjacencyNG.lambda2`. -/
lemma secondLargest_eq {n : ℕ} (hn : 2  ≤  n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    secondLargest hn G = lambda2 G (by simpa using hn) := by
  have hcongr : ∀ {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → hA.eigenvalues₀ = hB.eigenvalues₀ := by
    rintro A B hA hB rfl; rfl
  have h : adjacency G = G.adjMatrix ℝ := by
    ext i j
    by_cases ha : G.Adj i j <;> simp [adjacency, SimpleGraph.adjMatrix_apply, ha]
  unfold secondLargest lambda2
  rw [hcongr (adjacencyHermitian G) (adjMatrix_isHermitian G) h]

/-- The labelling condition says that `n = 4t` for some `t` and that `G` is isomorphic to
`pathBlowup t`. -/
lemma balancedPathBlowup_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    BalancedPathBlowup G ↔ ∃ t : ℕ, n = 4 * t ∧ Nonempty (G ≃g pathBlowup t) := by
  have hdist : ∀ a b : ℕ, Nat.dist a b = 1 ↔ a + 1 = b ∨ b + 1 = a := fun a b => by
    unfold Nat.dist; omega
  have hadj : ∀ (lab : Fin n → Fin 4) (i j : Fin n),
      (Nat.dist (lab i).val (lab j).val = 1 ∨
        (i ≠ j ∧ lab i = lab j ∧ (lab i = 0 ∨ lab i = 3))) ↔
      i ≠ j ∧ ((lab i = lab j ∧ (lab i = 0 ∨ lab i = 3)) ∨
        (lab i).val + 1 = (lab j).val ∨ (lab j).val + 1 = (lab i).val) := by
    intro lab i j
    rw [hdist]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [ne_eq, hij, not_false_eq_true, true_and]; tauto
  have hcard : ∀ (lab : Fin n → Fin 4) (a : Fin 4),
      Nat.card {i // lab i = a} = (Finset.univ.filter fun i => lab i = a).card := fun lab a => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · rintro ⟨⟨t, rfl⟩, lab, h1, h2⟩
    refine ⟨t, rfl, (exists_labelling_iff_iso G t).mp ⟨lab, fun a => ?_, fun i j => ?_⟩⟩
    · rw [← hcard, h1, Nat.mul_div_cancel_left _ (by norm_num)]
    · rw [h2, hadj]
  · rintro ⟨t, rfl, hf⟩
    obtain ⟨lab, h1, h2⟩ := (exists_labelling_iff_iso G t).mpr hf
    refine ⟨⟨t, rfl⟩, lab, fun a => ?_, fun i j => ?_⟩
    · rw [hcard, h1, Nat.mul_div_cancel_left _ (by norm_num)]
    · rw [h2, hadj]

/-- **Conjecture 17 of Abreu–Brondani–de Lima–Oliveira: the bound and its equality case.**  For
every simple graph `G` on `Fin n`, `n  ≥  2`, the second-largest adjacency eigenvalues of `G` and `Gᶜ`
sum to at most `-1 + √(n²/2 - n + 1)`, with equality exactly when `4 ∣ n` and `G` is the four-class
path blow-up with classes of size `n / 4`. -/
theorem sharp_bound (n : ℕ) (hn : 2  ≤  n) (G : SimpleGraph (Fin n)) :
    secondLargest hn G + secondLargest hn Gᶜ  ≤  target n ∧
    (secondLargest hn G + secondLargest hn Gᶜ = target n ↔ BalancedPathBlowup G) := by
  classical
  have hn' : 2  ≤  Fintype.card (Fin n) := by simpa using hn
  have htarget : target n =
      -1 + Real.sqrt ((Fintype.card (Fin n) : ℝ) ^ 2 / 2 - Fintype.card (Fin n) + 1) := by
    rw [target, Fintype.card_fin]
  rw [secondLargest_eq hn G, secondLargest_eq hn Gᶜ, htarget, balancedPathBlowup_iff]
  refine ⟨lambda2_add_lambda2_compl_le G hn', (equality_iff G hn').trans ?_⟩
  rw [Fintype.card_fin]
  exact ⟨fun ⟨t, _, h, hf⟩ => ⟨t, h, hf⟩, fun ⟨t, h, hf⟩ => ⟨t, by omega, h, hf⟩⟩

end AbreuBrondaniEqualityCase

theorem solution (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    Prove2MeAdjacencyNordhausGaddum.secondLargest hn G +
      Prove2MeAdjacencyNordhausGaddum.secondLargest hn Gᶜ ≤
        Prove2MeAdjacencyNordhausGaddum.target n ∧
    (Prove2MeAdjacencyNordhausGaddum.secondLargest hn G +
      Prove2MeAdjacencyNordhausGaddum.secondLargest hn Gᶜ =
        Prove2MeAdjacencyNordhausGaddum.target n ↔
      Prove2MeAdjacencyNordhausGaddum.BalancedPathBlowup G) :=
  AbreuBrondaniEqualityCase.sharp_bound n hn G
