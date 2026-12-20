module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Tactic

@[expose] public section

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

lemma Mn_le_Kc (n : ℕ) : Mn n ≤ Kc n := by
  rcases Nat.even_or_odd n with h | h
  · rw [Mn_even h]
  · rw [Mn_odd h]; linarith

/-- Sum of an odd number of signs `±1` has absolute value at least one. -/
lemma one_le_abs_sum_signs {ι : Type*} (F : Finset ι) (μ : ι → ℝ) (hF : Odd F.card) :
    1 ≤ |∑ k ∈ F, (if 0 ≤ μ k then (1:ℝ) else -1)| := by
  classical
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc := Finset.card_filter_add_card_filter_not (s := F) (fun k => 0 ≤ μ k)
  set a := (F.filter (fun k => 0 ≤ μ k)).card
  set b := (F.filter (fun k => ¬ 0 ≤ μ k)).card
  have hodd : (a : ℤ) - b ≠ 0 := by
    intro h0
    have : a = b := by omega
    rw [this] at hc
    rw [← hc] at hF
    exact (Nat.not_even_iff_odd.mpr hF) ⟨b, rfl⟩
  have h1 : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs hodd
  have h2 : ((|(a : ℤ) - b| : ℤ) : ℝ) = |(a : ℝ) * 1 + (b : ℝ) * (-1)| := by
    push_cast; ring_nf
  have h3 : (1 : ℝ) ≤ ((|(a : ℤ) - b| : ℤ) : ℝ) := by exact_mod_cast h1
  linarith

/-- The sharp eigenvalue-spread estimate: if all eigenvalues have absolute value at least one,
sum to zero, and their squares sum to `n(n-1)`, then `(max - min)² ≤ M_n`. -/
lemma spread_sq_le_Mn {V : Type*} [Fintype V] [DecidableEq V] (μ : V → ℝ)
    (hn : 2 ≤ Fintype.card V) (heig : ∀ k, 1 ≤ |μ k|)
    (hsq : ∑ k, μ k ^ 2 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (htr : ∑ k, μ k = 0) (kM km : V) (hk : kM ≠ km) :
    (μ kM - μ km) ^ 2 ≤ Mn (Fintype.card V) := by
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
  have hδ0 : 0 ≤ δ := by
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
    -- odd order: (M + m)² + 2δ ≥ 1
    have hFodd : Odd F.card := by
      rw [hcard]; obtain ⟨t, ht⟩ := ho; exact ⟨t - 1, by omega⟩
    set sg : V → ℝ := fun k => if 0 ≤ μ k then 1 else -1
    set ε : V → ℝ := fun k => |μ k| - 1
    have hsgn : ∀ k, μ k = sg k * (1 + ε k) := by
      intro k; simp only [sg, ε]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    have hε0 : ∀ k, 0 ≤ ε k := fun k => by simp only [ε]; linarith [heig k]
    have hεδ : ∀ k, 2 * ε k ≤ μ k ^ 2 - 1 := by
      intro k; simp only [ε]; nlinarith [sq_abs (μ k), heig k]
    set a := ∑ k ∈ F, sg k
    set b := ∑ k ∈ F, sg k * ε k
    set E := ∑ k ∈ F, ε k
    have ha : 1 ≤ |a| := one_le_abs_sum_signs F μ hFodd
    have hb : |b| ≤ E := by
      calc |b| ≤ ∑ k ∈ F, |sg k * ε k| := Finset.abs_sum_le_sum_abs _ _
        _ = E := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (hε0 k)]
          simp only [sg]; split_ifs <;> simp
    have hE : 2 * E ≤ δ := by
      simp only [E, δ, Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hεδ k
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => hε0 k
    have hsum : ∑ k ∈ F, μ k = a + b := by
      simp only [a, b, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [hsgn k]; ring
    have hMm : M + m = -(a + b) := by linarith
    have key : 1 ≤ (M + m) ^ 2 + 2 * δ := by
      rw [hMm, neg_sq]
      by_cases hE1 : E ≤ 1
      · have h1 : 1 - E ≤ |a + b| := by
          have := abs_sub_abs_le_abs_sub a (-b)
          rw [sub_neg_eq_add, abs_neg] at this
          linarith
        have h2 : (1 - E) ^ 2 ≤ (a + b) ^ 2 := by
          rw [← sq_abs (a + b)]
          exact pow_le_pow_left₀ (by linarith) h1 2
        nlinarith
      · nlinarith [sq_nonneg (a + b)]
    linarith

/-- Spread bound for a symmetric matrix whose eigenvalues all have absolute value at least one
and whose squared eigenvalues sum to `n(n-1)`. -/
lemma four_quad_le_of_eig {T : Matrix V V ℝ} (hT : T.IsHermitian) (hn : 2 ≤ Fintype.card V)
    (heig : ∀ k, 1 ≤ |hT.eigenvalues k|)
    (hsq : ∑ k, hT.eigenvalues k ^ 2 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (htr : ∑ k, hT.eigenvalues k = 0)
    (p q : V → ℝ) (hpq : p ⬝ᵥ q = 0) :
    4 * (p ⬝ᵥ (T *ᵥ q)) ≤ Real.sqrt (Mn (Fintype.card V)) * (p ⬝ᵥ p + q ⬝ᵥ q) := by
  set μ := hT.eigenvalues
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
  obtain ⟨kM, -, hkM⟩ := Finset.exists_max_image Finset.univ μ hne
  obtain ⟨km, -, hkm⟩ := Finset.exists_min_image Finset.univ μ hne
  set M := μ kM
  set m := μ km
  set D := M - m
  have hD0 : 0 ≤ D := by have := hkM km (Finset.mem_univ _); simp only [D]; linarith
  -- the spread is at most sqrt K
  have hDK : D ≤ Real.sqrt (Mn (Fintype.card V)) := by
    by_cases hk : kM = km
    · have : D = 0 := by simp only [D, M, m, hk, sub_self]
      rw [this]; exact Real.sqrt_nonneg _
    · exact Real.le_sqrt_of_sq_le (spread_sq_le_Mn μ hn heig hsq htr kM km hk)
  -- termwise bound
  have hterm : ∀ k, (μ k - (M + m) / 2) * (p ⬝ᵥ ev hT k) * (q ⬝ᵥ ev hT k) ≤
      D / 4 * ((p ⬝ᵥ ev hT k) ^ 2 + (q ⬝ᵥ ev hT k) ^ 2) := by
    intro k
    have h1 := hkM k (Finset.mem_univ _)
    have h2 := hkm k (Finset.mem_univ _)
    set a := p ⬝ᵥ ev hT k
    set b := q ⬝ᵥ ev hT k
    have e1 : 0 ≤ D / 2 - (μ k - (M + m) / 2) := by simp only [D]; linarith
    have e2 : 0 ≤ D / 2 + (μ k - (M + m) / 2) := by simp only [D]; linarith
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
  have hnn : 0 ≤ p ⬝ᵥ p + q ⬝ᵥ q := by
    rw [hpp, hqq]; positivity
  nlinarith [mul_le_mul_of_nonneg_right hDK hnn]

end Spectral

section Threshold

/-- One step of the positivity invariant for the threshold eigen-equation. -/
lemma thr_step (lam ci cj P v v' : ℝ) (hci : ci = 1 ∨ ci = -1) (hcj : cj = 1 ∨ cj = -1)
    (hl : |lam| < 1) (hv : 0 < v) (hP : 0 ≤ P)
    (hd : (ci - cj) * P = (lam + cj) * (v - v')) :
    0 < v' ∧ 0 ≤ P + v ∧ 0 < (P + v) - cj * lam * v' := by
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
    have hv' : v ≤ v' := by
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
    have hv' : v ≤ v' := by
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
    (hc : ∀ j, c j = 1 ∨ c j = -1) (hl : |lam| < 1) (hn : 2 ≤ n) (hv0 : 0 < v 0) : False := by
  have inv : ∀ i, i < n → 0 < v i ∧ 0 ≤ ∑ j ∈ Finset.range i, v j ∧
      (1 ≤ i → 0 < (∑ j ∈ Finset.range i, v j) - c i * lam * v i) := by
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
    (hc : ∀ j, c j = 1 ∨ c j = -1) (hl : |lam| < 1) (hn : 2 ≤ n) : ∀ i < n, v i = 0 := by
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
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1) (hn : 2 ≤ n)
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
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1) (hn : 2 ≤ Fintype.card V)
    (p q : V → ℝ) (hpq : p ⬝ᵥ q = 0) :
    4 * (p ⬝ᵥ (thrV e σ c *ᵥ q)) ≤ Real.sqrt (Mn (Fintype.card V)) * (p ⬝ᵥ p + q ⬝ᵥ q) := by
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

lemma pair_nonneg (t s x : ℝ) (ht : t = 1 ∨ t = -1) (hs : |s| ≤ 1) (htx : 0 ≤ t * x) :
    0 ≤ (t - s) * x := by
  have := abs_le.mp hs
  rcases ht with rfl | rfl
  · nlinarith
  · nlinarith

lemma key_cross (a b a' b' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a') (hb' : 0 ≤ b')
    (h : b / (a + b) ≤ b' / (a' + b')) : a' * b ≤ a * b' := by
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
    (h : ∀ i j, 0 ≤ D i j * (p i * q j + p j * q i)) : 0 ≤ p ⬝ᵥ (D *ᵥ q) := by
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
  have : 0 ≤ ∑ i, ∑ j, D i j * (p i * q j + p j * q i) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => h i j
  linarith

/-- **Seidel quadratic-form spread bound.** For a symmetric real matrix with zero diagonal and
entries of absolute value at most one (in particular every Seidel matrix), and orthogonal
vectors `p, q`, `4 pᵀ S q ≤ √M_n (|p|² + |q|²)` where `M_n = (n-2)² + 4⌊n²/4⌋`. -/
theorem seidel_bilinear_bound (S : Matrix V V ℝ) (hsym : ∀ i j, S i j = S j i)
    (hdiag : ∀ i, S i i = 0) (hbd : ∀ i j, |S i j| ≤ 1) (hn : 2 ≤ Fintype.card V)
    (p q : V → ℝ) (hpq : p ⬝ᵥ q = 0) :
    4 * (p ⬝ᵥ (S *ᵥ q)) ≤ Real.sqrt (Mn (Fintype.card V)) * (p ⬝ᵥ p + q ⬝ᵥ q) := by
  classical
  set n := Fintype.card V
  set σ : V → ℝ := fun i => if 0 ≤ p i then 1 else -1 with hσdef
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
  set c : ℕ → ℝ := fun l => if h : l < n then (if 0 ≤ σ (e ⟨l, h⟩) * q (e ⟨l, h⟩) then 1 else -1)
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
      0 ≤ (T (e k) (e l) - S (e k) (e l)) * (p (e k) * q (e l) + p (e l) * q (e k)) := by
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
      have h2 : -|q (e k)| ≤ c l.val * (σ (e k) * q (e k)) := by
        have : |c l.val * (σ (e k) * q (e k))| = |q (e k)| := by
          rw [abs_mul, hσq]; rcases hc l.val with h | h <;> rw [h] <;> simp
        rw [← this]; exact neg_abs_le _
      have hid : σ (e k) * σ (e l) * c l.val * (p (e k) * q (e l) + p (e l) * q (e k)) =
          (σ (e k) * p (e k)) * (c l.val * (σ (e l) * q (e l))) +
          (σ (e l) * p (e l)) * (c l.val * (σ (e k) * q (e k))) := by ring
      rw [hid, hσp, hσp, h1]
      nlinarith [abs_nonneg (p (e l))]
  have hpair : ∀ i j, 0 ≤ (T - S) i j * (p i * q j + p j * q i) := by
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

/-- Corollary: for unit vectors `w, z`, `wᵀ S w - zᵀ S z ≤ √M_n`. -/
lemma seidel_quad_diff (S : Matrix V V ℝ) (hsym : ∀ i j, S i j = S j i)
    (hdiag : ∀ i, S i i = 0) (hbd : ∀ i j, |S i j| ≤ 1) (hn : 2 ≤ Fintype.card V)
    (w z : V → ℝ) (hw : w ⬝ᵥ w = 1) (hz : z ⬝ᵥ z = 1) :
    w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z) ≤ Real.sqrt (Mn (Fintype.card V)) := by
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
lemma IsSeidel.abs_le {S : Matrix V V ℝ} (hS : IsSeidel S) (i j : V) : |S i j| ≤ 1 := by
  by_cases h : i = j
  · subst h; rw [hS.2.1]; simp
  · rcases hS.2.2 i j h with h' | h' <;> rw [h'] <;> simp

/-- **Sharp Seidel spread bound.** For every Seidel matrix of order `n ≥ 2`, the square of the
difference of any two eigenvalues (in particular of largest minus smallest) is at most
`M_n = (n-2)² + 4⌊n²/4⌋`. -/
theorem seidel_spread_sq_le {S : Matrix V V ℝ} (hS : IsSeidel S) (hH : S.IsHermitian)
    (hn : 2 ≤ Fintype.card V) (k l : V) :
    (hH.eigenvalues k - hH.eigenvalues l) ^ 2 ≤
      ((Fintype.card V : ℝ) - 2) ^ 2 + 4 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ) := by
  have h := seidel_quad_diff S hS.1 hS.2.1 hS.abs_le hn (ev hH k) (ev hH l)
    (by simpa using ev_orth hH k k) (by simpa using ev_orth hH l l)
  have hq : ∀ m, ev hH m ⬝ᵥ (S *ᵥ ev hH m) = hH.eigenvalues m := fun m => by
    rw [ev_mulVec, dotProduct_smul, ev_orth]; simp
  rw [hq, hq] at h
  have h0 : 0 ≤ Mn (Fintype.card V) := by unfold Mn; positivity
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
`n ≥ 2`, the difference of any two eigenvalues is at most `√(2n² - 4n + 4)`. -/
theorem seidel_spread_le {S : Matrix V V ℝ} (hS : IsSeidel S) (hH : S.IsHermitian)
    (hn : 2 ≤ Fintype.card V) (k l : V) :
    hH.eigenvalues k - hH.eigenvalues l ≤ Real.sqrt (2 * (Fintype.card V : ℝ) ^ 2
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
    (h : 2 ≤ Fintype.card V) : ℝ :=
  (adjMatrix_isHermitian G).eigenvalues₀ ⟨1, h⟩

lemma lambda2_antitone_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 ≤ Fintype.card V) :
    lambda2 G h ≤ (adjMatrix_isHermitian G).eigenvalues₀ ⟨0, by omega⟩ ∧
      ∀ k : Fin (Fintype.card V), 1 ≤ k.val →
        (adjMatrix_isHermitian G).eigenvalues₀ k ≤ lambda2 G h :=
  ⟨(adjMatrix_isHermitian G).eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega)),
    fun k hk => (adjMatrix_isHermitian G).eigenvalues₀_antitone (Fin.le_def.mpr hk)⟩

/-- Courant–Fischer step: there is a unit vector orthogonal to any given vector whose Rayleigh
quotient is at least the second-largest eigenvalue. -/
lemma exists_unit_perp {A : Matrix V V ℝ} (hA : A.IsHermitian) (h : 2 ≤ Fintype.card V)
    (u : V → ℝ) :
    ∃ z : V → ℝ, z ⬝ᵥ z = 1 ∧ z ⬝ᵥ u = 0 ∧ hA.eigenvalues₀ ⟨1, h⟩ ≤ z ⬝ᵥ (A *ᵥ z) := by
  set E : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  set i0 := E ⟨0, by omega⟩
  set i1 := E ⟨1, h⟩
  have hμ0 : hA.eigenvalues i0 = hA.eigenvalues₀ ⟨0, by omega⟩ := by
    simp [Matrix.IsHermitian.eigenvalues, i0, E]
  have hμ1 : hA.eigenvalues i1 = hA.eigenvalues₀ ⟨1, h⟩ := by
    simp [Matrix.IsHermitian.eigenvalues, i1, E]
  have hle : hA.eigenvalues₀ ⟨1, h⟩ ≤ hA.eigenvalues₀ ⟨0, by omega⟩ :=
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
at least `θ`, then `θ ≤ λ₂(A)`. -/
lemma le_eigenvalues₀_one_of_eigvec {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (h : 2 ≤ Fintype.card V) (v : V → ℝ) (θ : ℝ) (hv0 : v ≠ 0)
    (hv1 : v ⬝ᵥ (fun _ => (1:ℝ)) = 0) (hAv : A *ᵥ v = θ • v)
    (h1 : θ * Fintype.card V ≤ (fun _ => (1:ℝ)) ⬝ᵥ (A *ᵥ (fun _ => (1:ℝ)))) :
    θ ≤ hA.eigenvalues₀ ⟨1, h⟩ := by
  set one : V → ℝ := fun _ => 1
  set E : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  set i0 := E ⟨0, by omega⟩
  set lam := hA.eigenvalues₀ ⟨1, h⟩
  have hother : ∀ k, k ≠ i0 → hA.eigenvalues k ≤ lam := by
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
      _ ≤ v ⬝ᵥ v := by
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
  have hlow : θ * (z ⬝ᵥ z) ≤ z ⬝ᵥ (A *ᵥ z) := by
    rw [hzz, hzAz]; nlinarith [sq_nonneg α]
  have hup : z ⬝ᵥ (A *ᵥ z) ≤ lam * (z ⬝ᵥ z) := by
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

/-- **Sharp form.** For every simple graph `G` on `n ≥ 2` vertices,
`λ₂(G) + λ₂(Gᶜ) ≤ -1 + √M_n / 2` with `M_n = (n-2)² + 4⌊n²/4⌋`. -/
theorem lambda2_add_lambda2_compl_le_sharp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    lambda2 G hn + lambda2 Gᶜ hn ≤ -1 + Real.sqrt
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
`G` on `n ≥ 2` vertices, `λ₂(G) + λ₂(Gᶜ) ≤ -1 + √(n²/2 - n + 1)`. -/
theorem lambda2_add_lambda2_compl_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) :
    lambda2 G hn + lambda2 Gᶜ hn ≤
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
  have h := lambda2_add_lambda2_compl_le_sharp G hn
  have hK : Real.sqrt (Kc (Fintype.card V)) =
      2 * Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
    have : Kc (Fintype.card V) = 2 ^ 2 * ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
      simp only [Kc]; ring
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hle : Real.sqrt (Mn (Fintype.card V)) ≤ Real.sqrt (Kc (Fintype.card V)) :=
    Real.sqrt_le_sqrt (Mn_le_Kc _)
  simp only [Mn] at hle
  linarith

/-- **Partial necessity of the equality case.** Equality in the main theorem forces `n` to be
even (the sharp form is strictly smaller at odd orders). The full necessity statement
(`4 ∣ n` and `G` is the four-class path blow-up) is not formalized. -/
theorem even_of_equality (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V)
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

/-- The path blow-up with `t ≥ 1` has at least two vertices. -/
lemma pb_two_le (t : ℕ) (ht : 1 ≤ t) : 2 ≤ Fintype.card (Fin 4 × Fin t) := by
  rw [pb_card]; omega

/-- Equality for the path blow-up, for an arbitrary proof of `2 ≤ n` (helper). -/
lemma pathBlowup_equality_aux (t : ℕ) (ht : 1 ≤ t)
    (hn : 2 ≤ Fintype.card (Fin 4 × Fin t)) :
    lambda2 (pathBlowup t) hn + lambda2 (pathBlowup t)ᶜ hn =
      -1 + Real.sqrt ((Fintype.card (Fin 4 × Fin t) : ℝ) ^ 2 / 2 -
        Fintype.card (Fin 4 × Fin t) + 1) := by
  apply le_antisymm (lambda2_add_lambda2_compl_le _ hn)
  rw [pb_card]
  push_cast
  have htR : (1:ℝ) ≤ t := by exact_mod_cast ht
  set ρ := Real.sqrt (((4:ℝ) * t) ^ 2 / 2 - 4 * t + 1)
  have hρ2 : ρ ^ 2 = 8 * (t:ℝ) ^ 2 - 4 * t + 1 := by
    rw [Real.sq_sqrt (by nlinarith)]; ring
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρle : ρ ≤ 4 * t := by nlinarith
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
  have hG : θp ≤ lambda2 (pathBlowup t) hn := by
    apply le_eigenvalues₀_one_of_eigvec _ hn (pbVec t θp) θp (hne θp) (hperp θp)
      (pbVec_eig t θp hθp)
    rw [pb_ones, hcard]; simp only [θp]; nlinarith
  -- lower bound for the complement
  have hGc : θp ≤ lambda2 (pathBlowup t)ᶜ hn := by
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
    (hA : A.IsHermitian) (kM km : V) (hM : ∀ k, hA.eigenvalues k ≤ hA.eigenvalues kM)
    (hm : ∀ k, hA.eigenvalues km ≤ hA.eigenvalues k) (x : V → ℝ) :
    hA.eigenvalues km * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ∧
      x ⬝ᵥ (A *ᵥ x) ≤ hA.eigenvalues kM * (x ⬝ᵥ x) := by
  rw [quad_expand hA x x, parseval hA x x, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum; intro k _
    nlinarith [hm k, mul_self_nonneg (x ⬝ᵥ ev hA k)]
  · apply Finset.sum_le_sum; intro k _
    nlinarith [hM k, mul_self_nonneg (x ⬝ᵥ ev hA k)]


/-- **Sufficiency of the equality case.** For every `t ≥ 1`, the four-class path blow-up of order
`n = 4t` attains equality: `λ₂(G) + λ₂(Gᶜ) = -1 + √(n²/2 - n + 1)`. The hypothesis `2 ≤ n`
needed by `lambda2` is discharged by `pb_two_le`. -/
theorem pathBlowup_equality (t : ℕ) (ht : 1 ≤ t) :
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

/-- **The maximum Seidel spread is attained.** For every `n ≥ 2` there is a Seidel matrix of order
`n` (two blocks of sizes `⌊n/2⌋` and `⌈n/2⌉`) whose largest and smallest eigenvalues differ by
exactly `√M_n`; together with `seidel_spread_sq_le` this shows that `M_n` is the exact maximum. -/
theorem seidel_spread_attained (n : ℕ) (hn : 2 ≤ n) :
    ∃ p q : ℕ, p + q = n ∧ ∃ kM km : Fin p ⊕ Fin q,
      (∀ k, (blockSeidel_isHermitian p q).eigenvalues k ≤
        (blockSeidel_isHermitian p q).eigenvalues kM) ∧
      (∀ k, (blockSeidel_isHermitian p q).eigenvalues km ≤
        (blockSeidel_isHermitian p q).eigenvalues k) ∧
      ((blockSeidel_isHermitian p q).eigenvalues kM -
        (blockSeidel_isHermitian p q).eigenvalues km) ^ 2 =
        ((n : ℝ) - 2) ^ 2 + 4 * ((n ^ 2 / 4 : ℕ) : ℝ) := by
  set p := n / 2
  set q := n - n / 2
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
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
  have hcard : 2 ≤ Fintype.card (Fin p ⊕ Fin q) := by simp; omega
  have hne : (Finset.univ : Finset (Fin p ⊕ Fin q)).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
  obtain ⟨kM, -, hkM⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues hne
  obtain ⟨km, -, hkm⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues hne
  have hM : ∀ k, hH.eigenvalues k ≤ hH.eigenvalues kM := fun k => hkM k (Finset.mem_univ _)
  have hm : ∀ k, hH.eigenvalues km ≤ hH.eigenvalues k := fun k => hkm k (Finset.mem_univ _)
  refine ⟨kM, km, hM, hm, ?_⟩
  set Mv : ℝ := ((n : ℝ) - 2) ^ 2 + 4 * ((n ^ 2 / 4 : ℕ) : ℝ)
  have hpR : (1:ℝ) ≤ p := by exact_mod_cast hp1
  have hqR : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hnR : (n : ℝ) = p + q := by
    have : n = p + q := by omega
    rw [this]; push_cast; ring
  have hMv : Mv = ((p : ℝ) - q) ^ 2 + 4 * (((p : ℝ) - 1) * (q - 1) + p * q) := by
    simp only [Mv]; rw [← hpq]; push_cast; rw [hnR]; ring
  have hMv0 : 0 ≤ Mv := by simp only [Mv]; positivity
  set r := Real.sqrt Mv
  have hr2 : r ^ 2 = Mv := Real.sq_sqrt hMv0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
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
      hH.eigenvalues km ≤ θ ∧ θ ≤ hH.eigenvalues kM := by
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
  have hge : r ≤ hH.eigenvalues kM - hH.eigenvalues km := by linarith
  have hlow : Mv ≤ (hH.eigenvalues kM - hH.eigenvalues km) ^ 2 := by
    rw [← hr2]; exact pow_le_pow_left₀ hr0 hge 2
  have hup := seidel_spread_sq_le (blockSeidel_isSeidel p q) hH hcard kM km
  have hcardn : Fintype.card (Fin p ⊕ Fin q) = n := by simp; omega
  rw [hcardn] at hup
  exact le_antisymm hup hlow

end Attain

end Graphs



end AbreuBrondaniAdjacencyNG
