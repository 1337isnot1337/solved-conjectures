import Conjectures.BukhGraphMultiplicity.Interlacing

/-!
# The interlacing obstruction

If `f' / d` is not in the convex hull of the interlacing polynomials, the deficit has order
exactly `n / log n`.
-/

namespace BukhGraphMultiplicity

open Matrix Finset Polynomial

theorem continuous_nd : Continuous nd := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
  have key : ∀ a b : ℝ, nd a ≤ |a - b| + nd b := fun a b => by
    have h1 := nd_sub_le (a - b) (-b)
    rw [nd_neg, sub_neg_eq_add, sub_add_cancel] at h1
    have h2 := nd_le (a - b) 0
    rw [Int.cast_zero, sub_zero] at h2
    linarith
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
  have h1 := key a b
  have h2 := key b a
  rw [abs_sub_comm] at h2
  constructor <;> linarith

variable {e : ℕ} {μ : ℝ} {r : Fin (e + 1) → ℝ}

/-- The failure of a vector of weights to be in `Weights r`. -/
noncomputable def defect (r w : Fin (e + 1) → ℝ) : ℝ :=
  1 - ∑ j, w j + ∑ k ∈ range (e + 1), nd (∑ j, w j * r j ^ k) ^ 2

/-- Separation of a point from the convex hull, extended to all weights by a penalty. -/
theorem exists_penalty (hr : Function.Injective r) {u : Fin (e + 1) → ℝ}
    (hu : u ∉ convexHull ℝ (Weights r)) :
    ∃ (ℓ : (Fin (e + 1) → ℝ) →L[ℝ] ℝ) (α M : ℝ), ℓ u < α ∧ 0 ≤ M ∧
      ∀ w, (∀ j, 0 ≤ w j) → ∑ j, w j ≤ 1 → α ≤ ℓ w + M * defect r w := by
  obtain ⟨ℓ, α, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (Weights r))
    ((weights_finite hr).isClosed_convexHull ℝ) hu
  have hdc : Continuous (defect r) := by
    unfold defect
    have : ∀ k, Continuous fun w : Fin (e + 1) → ℝ => nd (∑ j, w j * r j ^ k) := fun k =>
      continuous_nd.comp (by fun_prop)
    fun_prop
  have hd0 : ∀ w : Fin (e + 1) → ℝ, ∑ j, w j ≤ 1 → 0 ≤ defect r w := fun w hw =>
    add_nonneg (sub_nonneg.2 hw) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set K : Set (Fin (e + 1) → ℝ) := {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 ∧ ℓ w ≤ α} with hK
  have hKc : IsCompact K := by
    refine (isCompact_univ_pi fun _ : Fin (e + 1) => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun w hw j _ => ⟨hw.1 j, (Finset.single_le_sum (fun i _ => hw.1 i) (mem_univ j)).trans hw.2.1⟩
    refine IsClosed.and ?_ (IsClosed.and ?_ ?_)
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le ℓ.continuous continuous_const
  have hpos : ∀ w ∈ K, 0 < defect r w := fun w hw => by
    refine lt_of_le_of_ne (hd0 w hw.2.1) fun h0 => ?_
    have hs := Finset.sum_nonneg (s := range (e + 1)) (f := fun k => nd (∑ j, w j * r j ^ k) ^ 2)
      fun _ _ => sq_nonneg _
    have hw1 := sub_nonneg.2 hw.2.1
    unfold defect at h0
    have h3 : ∑ k ∈ range (e + 1), nd (∑ j, w j * r j ^ k) ^ 2 = 0 := by linarith
    refine absurd (h2 w (subset_convexHull ℝ _ ⟨hw.1, by linarith, fun k hk => ?_⟩))
      (not_lt.2 hw.2.2)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h3 k
      (mem_range.2 (by omega))
    have h5 : nd (∑ j, w j * r j ^ k) = 0 := by simpa using h4
    exact ⟨_, sub_eq_zero.1 (abs_eq_zero.1 h5)⟩
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨ℓ, α, 0, h1, le_rfl, fun w hw0 hw1 => ?_⟩
    by_contra hcon
    have : w ∈ K := ⟨hw0, hw1, by linarith⟩
    rw [hKe] at this; exact this
  · obtain ⟨w₁, hw₁, hmin⟩ := hKc.exists_isMinOn hKne hdc.continuousOn
    obtain ⟨w₂, hw₂, hmin₂⟩ := hKc.exists_isMinOn hKne ℓ.continuous.continuousOn
    have hd1 := hpos w₁ hw₁
    refine ⟨ℓ, α, (α - ℓ w₂) / defect r w₁, h1,
      div_nonneg (sub_nonneg.2 hw₂.2.2) hd1.le, fun w hw0 hw1 => ?_⟩
    have hM : 0 ≤ (α - ℓ w₂) / defect r w₁ := div_nonneg (sub_nonneg.2 hw₂.2.2) hd1.le
    by_cases hw : ℓ w ≤ α
    · have hwK : w ∈ K := ⟨hw0, hw1, hw⟩
      have h3 : defect r w₁ ≤ defect r w := hmin hwK
      have h4 : ℓ w₂ ≤ ℓ w := hmin₂ hwK
      have h5 := mul_le_mul_of_nonneg_left h3 hM
      rw [div_mul_cancel₀ _ hd1.ne'] at h5
      linarith
    · have := mul_nonneg hM (hd0 w hw1)
      linarith

theorem cast_pow {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (k : ℕ) :
    (A ^ k).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) ^ k := by
  induction k with
  | zero => simp [Matrix.map_one]
  | succ k ih => rw [pow_succ, pow_succ, cast_mul, ih]

/-- Entries bound eigenvalues. -/
theorem abs_ev_le {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) {ev : Fin n → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A = fcal U ev) {H : ℝ} (hH : ∀ i j, |A i j| ≤ H)
    (k : Fin n) : |ev k| ≤ n * H := by
  have h1 : Uᵀ * A * U = diagonal ev := by
    rw [hA, fcal, Matrix.mul_assoc U, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul,
      Matrix.mul_assoc, hU, Matrix.mul_one]
  have hcol : ∑ i, U i k ^ 2 = 1 := by
    have := congrFun (congrFun hU k) k
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [transpose_apply]; ring
  have h2 : ev k = ∑ j, ∑ i, U i k * A i j * U j k := by
    have := congrFun (congrFun h1 k) k
    rw [diagonal_apply_eq, Matrix.mul_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.mul_apply, Finset.sum_mul]; rfl
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH k k)
  rw [h2]
  calc |∑ j, ∑ i, U i k * A i j * U j k| ≤ ∑ j, ∑ i, H * ((U i k ^ 2 + U j k ^ 2) / 2) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
        rw [show U i k * A i j * U j k = A i j * (U i k * U j k) by ring, abs_mul]
        refine mul_le_mul (hH i j) ?_ (abs_nonneg _) hH0
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (U i k + U j k), sq_nonneg (U i k - U j k)]
    _ = n * H := by
        simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, hcol]
        simp [← Finset.mul_sum, hcol]; ring

theorem log_bound (e : ℕ) {n H : ℝ} (hnR : 1 ≤ n) (hH : 1 ≤ H) :
    Real.log (2 * n * (n * H) ^ e + 3) ≤ (e + 5) * Real.log (2 + n * H) := by
  have hnH : 1 ≤ n * H := by nlinarith
  have h2 : (2 * n * (n * H) ^ e + 3 : ℝ) ≤ (2 + n * H) ^ (e + 5) := by
    have h0 : 2 * n * (n * H) ^ e ≤ 2 * n ^ 2 * (n * H) ^ e := by gcongr; nlinarith
    refine (add_le_add_left h0 3).trans ?_
    set y := n * H
    have hny : n ≤ 2 + y := by nlinarith
    have h3 : y ^ e ≤ (2 + y) ^ e := pow_le_pow_left₀ (by linarith) (by linarith) e
    have h4 : (1 : ℝ) ≤ (2 + y) ^ e := one_le_pow₀ (by linarith)
    have h5 : n ^ 2 ≤ (2 + y) ^ 2 := pow_le_pow_left₀ (by linarith) hny 2
    have h6 : (27 : ℝ) ≤ (2 + y) ^ 3 := by
      calc (27 : ℝ) = 3 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have h7 : (1 : ℝ) ≤ (2 + y) ^ 2 := one_le_pow₀ (by linarith)
    calc 2 * n ^ 2 * y ^ e + 3 ≤ 2 * (2 + y) ^ 2 * (2 + y) ^ e + 3 * (2 + y) ^ 2 * (2 + y) ^ e := by
          have h8 : (1 : ℝ) ≤ (2 + y) ^ 2 * (2 + y) ^ e := one_le_mul_of_one_le_of_one_le h7 h4
          have h9 : n ^ 2 * y ^ e ≤ (2 + y) ^ 2 * (2 + y) ^ e := by gcongr
          nlinarith
      _ = 5 * ((2 + y) ^ 2 * (2 + y) ^ e) := by ring
      _ ≤ (2 + y) ^ 3 * ((2 + y) ^ 2 * (2 + y) ^ e) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (2 + y) ^ (e + 5) := by ring
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  exact_mod_cast h3

/-- The averaged inequality for one matrix. -/
theorem Conj.exceptional_ineq (h : Conj μ e r) (hu : (fun _ => (deg μ : ℝ)⁻¹) ∉ convexHull ℝ (Weights r)) :
    ∃ c D : ℝ, 0 < c ∧ 0 < D ∧ ∀ (n : ℕ) (H : ℝ) (A : Matrix (Fin n) (Fin n) ℤ), 0 < n → 1 ≤ H →
      A.IsSymm → (∀ i j, |(A i j : ℝ)| ≤ H) →
      ∃ a : ℝ, 0 ≤ a ∧
        a ^ 2 ≤ D * n * ((n - deg μ * mult (A.map (Int.cast : ℤ → ℝ)) μ) * Real.log (2 + n * H)) ∧
        c * n ≤ (n - deg μ * mult (A.map (Int.cast : ℤ → ℝ)) μ) + D * (1 + a) := by
  classical
  obtain ⟨ℓ, α, M, hℓ, hM, hpen⟩ := exists_penalty h.mono.injective hu
  set u : Fin (e + 1) → ℝ := fun _ => (deg μ : ℝ)⁻¹ with hudef
  have hdR : (0 : ℝ) < deg μ := by rw [h.deg_eq]; positivity
  set L := 1 + ∑ j, |r j| with hL
  have hL1 : 1 ≤ L := by
    have : 0 ≤ ∑ j, |r j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hrL : ∀ j, |r j| ≤ L := fun j => by
    have := Finset.single_le_sum (f := fun j => |r j|) (fun _ _ => abs_nonneg _) (mem_univ j)
    linarith
  set C := L ^ e with hC
  have hC1 : 1 ≤ C := one_le_pow₀ hL1
  set M' := M + |ℓ u| + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  set D : ℝ := (e + 1) * (8 + 8 * C ^ 2) + (e + 5) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨(α - ℓ u) / M', D, div_pos (by linarith) hM'0, hD0, fun n H A hn hH hA hAH => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnH : 1 ≤ n * H := by nlinarith
  obtain ⟨U, ev, hU, hU', hAU, hev, -⟩ := exists_spectral (isSymm_cast hA)
  set m := mult (A.map (Int.cast : ℤ → ℝ)) μ with hm
  have hcard := h.card_exceptional hA hev
  rw [Fintype.card_fin, ← hm] at hcard
  set S : Finset (Fin n) := univ.filter fun k => ¬ ∃ j, r j = ev k with hS
  have hs : (n : ℝ) - deg μ * m = #S := by
    have : (#S : ℝ) + deg μ * m = n := by exact_mod_cast hcard
    linarith
  rw [hs]
  have hevb : ∀ k, |ev k| ≤ n * H := abs_ev_le hU hAU fun i j => by
    exact hAH i j
  set lg := Real.log (2 + n * H) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (by linarith)
  -- the matrices `G k`
  let φ : ℕ → Fin n → ℝ := fun k l => if ∃ j, r j = ev l then ev l ^ k else 0
  let ψ : ℕ → Fin n → ℝ := fun k l => if ∃ j, r j = ev l then 0 else ev l ^ k
  have hround : ∀ k ∈ range (e + 1), ∃ a : ℝ, 0 ≤ a ∧
      a ^ 2 ≤ (e + 5) * n * (#S * lg) ∧
      ∑ i, nd (fcal U (φ k) i i) ^ 2 ≤ 8 + 8 * C ^ 2 * a := fun k hk => by
    have hke : k ≤ e := by have := mem_range.1 hk; omega
    have hdec : (A ^ k).map (Int.cast : ℤ → ℝ) = fcal U (φ k) + fcal U (ψ k) := by
      rw [cast_pow, hAU, fcal_pow hU hU', ← fcal_add]
      congr 1
      funext l
      simp only [φ, ψ, Pi.pow_apply, Pi.add_apply]
      split_ifs <;> simp
    have hφ : ∀ l, |φ k l| ≤ C := fun l => by
      simp only [φ]
      split_ifs with hl
      · obtain ⟨j, hj⟩ := hl
        rw [← hj, abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hrL j) k).trans (pow_le_pow_right₀ hL1 hke)
      · rw [abs_zero]; positivity
    have hψ : ∀ l, |ψ k l| ≤ (n * H) ^ e := fun l => by
      simp only [ψ]
      split_ifs with hl
      · rw [abs_zero]; positivity
      · rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hevb l) k).trans (pow_le_pow_right₀ hnH hke)
    -- only the eigenvectors with index in `S` contribute to the second matrix
    let V : Matrix (Fin n) S ℝ := Matrix.of fun i l => U i l
    let W : Matrix S (Fin n) ℝ := Matrix.of fun l i => ψ k l * U i l
    have hV : Vᵀ * V = 1 := by
      ext l l'
      have := congrFun (congrFun hU l) l'
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [Matrix.mul_apply, Matrix.one_apply]
      refine Eq.trans rfl (this.trans ?_)
      by_cases hl : l = l'
      · rw [ite_eq_left hl, ite_eq_left (congrArg Subtype.val hl)]
      · rw [ite_eq_right hl, ite_eq_right fun h => hl (Subtype.ext h)]
    have hVW : fcal U (ψ k) = V * W := by
      ext i j
      rw [fcal_apply, Matrix.mul_apply]
      refine Eq.trans ?_ (Finset.sum_coe_sort S fun l => U i l * (ψ k l * U j l)).symm
      refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl => ?_).symm.trans
        (Finset.sum_congr rfl fun l _ => by ring)
      simp only [hS, mem_filter, mem_univ, true_and, not_not] at hl
      simp only [ψ, ite_eq_left hl, zero_mul]
    have hW : ∀ x l, |(W *ᵥ bv x) l| ≤ (n * H) ^ e * √n := fun x l => by
      have h1 : (W *ᵥ bv x) l = ψ k l * (Uᵀ *ᵥ bv x) l := by
        simp only [W, mulVec, dotProduct, Matrix.of_apply, transpose_apply, Finset.mul_sum, mul_assoc]
      rw [h1, abs_mul]
      refine mul_le_mul (hψ l) (Real.abs_le_sqrt ?_) (abs_nonneg _) (by positivity)
      refine le_trans ?_ (sum_sq_bv_le x)
      rw [← sum_sq_mulVec (V := Uᵀ) (by rwa [transpose_transpose]) (bv x)]
      exact Finset.single_le_sum (f := fun l => (Uᵀ *ᵥ bv x) l ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ _)
    obtain ⟨a, ha0, ha1, ha2⟩ := rounding hn hV (hdec.trans (congrArg (fcal U (φ k) + ·) hVW))
      (sum_sq_mulVec_fcal hU hU' hφ) (by positivity) hW
    rw [Fintype.card_coe] at ha1
    refine ⟨a, ha0, ?_, ha2⟩
    have hlog := log_bound e hnR hH
    have hSn : (0 : ℝ) ≤ n * #S := by positivity
    have := mul_le_mul_of_nonneg_left hlog hSn
    nlinarith [sq_nonneg a]
  choose! a ha0 ha1 ha2 using hround
  set b := √((e + 5) * n * (#S * lg)) with hb
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hab : ∀ k ∈ range (e + 1), a k ≤ b := fun k hk => Real.le_sqrt_of_sq_le (ha1 k hk)
  refine ⟨b, hb0, ?_, ?_⟩
  · rw [hb, Real.sq_sqrt (by positivity)]
    have h1 : (e + 5 : ℝ) ≤ D := by rw [hD]; linarith [show (0 : ℝ) ≤ (e + 1) * (8 + 8 * C ^ 2) by positivity]
    gcongr
  -- the weights of the rows
  let w : Fin n → Fin (e + 1) → ℝ := fun i j => ∑ l, if ev l = r j then U i l ^ 2 else 0
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j => Finset.sum_nonneg fun l _ => by
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hmom : ∀ i k, ∑ j, w i j * r j ^ k = fcal U (φ k) i i := fun i k => by
    simp only [w, Finset.sum_mul]
    rw [Finset.sum_comm, fcal_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [φ]
    split_ifs with hl
    · obtain ⟨j, hj⟩ := hl
      rw [Finset.sum_eq_single_of_mem j (mem_univ j), ite_eq_left hj.symm, hj]
      · ring
      · intro j' _ hj'
        rw [ite_eq_right fun h' => hj' (h.mono.injective (by rw [← h', hj])), zero_mul]
    · push Not at hl
      rw [zero_mul]
      exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (hl j).symm, zero_mul]
  have hwsum : ∀ i, ∑ j, w i j = 1 - ∑ l ∈ S, U i l ^ 2 := fun i => by
    have h1 := hmom i 0
    simp only [pow_zero, mul_one] at h1
    rw [h1, fcal_apply, ← row_sq hU' i, hS, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [φ]; split_ifs <;> simp [pow_two]
  have hcol : ∀ l, ∑ i, U i l ^ 2 = 1 := fun l => by
    have := congrFun (congrFun hU l) l
    rw [Matrix.mul_apply, one_apply_eq] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [transpose_apply]; ring
  have hwm : ∑ i, w i = (deg μ * m : ℝ) • u := by
    funext j
    rw [Finset.sum_apply, Pi.smul_apply, hudef, smul_eq_mul, mul_comm (deg μ : ℝ), mul_assoc,
      mul_inv_cancel₀ hdR.ne', mul_one]
    simp only [w]
    rw [Finset.sum_comm]
    have h1 : ∀ l, ∑ i, (if ev l = r j then U i l ^ 2 else 0) = if ev l = r j then 1 else 0 :=
      fun l => by split_ifs <;> simp [hcol]
    simp only [h1]
    rw [Finset.sum_boole, hev, mult_conj hA h.integral ((h.iff _).2 ⟨j, rfl⟩)]
  have hsumdef : ∑ i, defect r (w i) ≤ #S + (e + 1) * (8 + 8 * C ^ 2 * b) := by
    unfold defect
    rw [Finset.sum_add_distrib]
    refine add_le_add (le_of_eq ?_) ?_
    · simp only [hwsum, sub_sub_cancel]
      rw [Finset.sum_comm]
      simp [hcol]
    · rw [Finset.sum_comm]
      calc ∑ k ∈ range (e + 1), ∑ i, nd (∑ j, w i j * r j ^ k) ^ 2 ≤
          ∑ _k ∈ range (e + 1), (8 + 8 * C ^ 2 * b) := by
            refine Finset.sum_le_sum fun k hk => ?_
            simp only [hmom]
            refine (ha2 k hk).trans ?_
            have := mul_le_mul_of_nonneg_left (hab k hk) (by positivity : 0 ≤ 8 * C ^ 2)
            linarith
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
  have hfin : n * α ≤ (deg μ * m : ℝ) * ℓ u + M * (#S + (e + 1) * (8 + 8 * C ^ 2 * b)) := by
    have h1 : ∑ _i : Fin n, α ≤ ∑ i, (ℓ (w i) + M * defect r (w i)) := by
      refine Finset.sum_le_sum fun i _ => hpen (w i) (hw0 i) ?_
      rw [hwsum]
      linarith [Finset.sum_nonneg (s := S) (f := fun l => U i l ^ 2) fun _ _ => sq_nonneg _]
    rw [Finset.sum_add_distrib, ← map_sum, hwm, map_smul, ← Finset.mul_sum, smul_eq_mul] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [mul_le_mul_of_nonneg_left hsumdef hM]
  rw [div_mul_eq_mul_div, div_le_iff₀ hM'0]
  have hdm : (deg μ * m : ℝ) = n - #S := by linarith
  rw [hdm] at hfin
  have hS0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have h1 : -(#S * ℓ u) ≤ #S * |ℓ u| := by nlinarith [neg_abs_le (ℓ u)]
  have h2 : (e + 1) * (8 + 8 * C ^ 2 * b) ≤ D * (1 + b) := by
    rw [hD]
    have : (0 : ℝ) ≤ (e + 1) * (8 * b + 8 * C ^ 2) + (e + 5) * (1 + b) := by positivity
    nlinarith
  have h3 : 0 ≤ D * (1 + b) := by positivity
  have h4 : M * (#S + (e + 1) * (8 + 8 * C ^ 2 * b)) ≤ M * (#S + D * (1 + b)) := by gcongr
  have h5 : 0 ≤ |ℓ u| := abs_nonneg _
  have h6 : 0 ≤ |ℓ u| * (D * (1 + b)) := mul_nonneg h5 h3
  rw [hM', show ((#S : ℝ) + D * (1 + b)) * (M + |ℓ u| + 1) = M * (#S + D * (1 + b)) + #S * |ℓ u| +
    (#S + |ℓ u| * (D * (1 + b)) + D * (1 + b)) by ring]
  linarith

/-- **The interlacing obstruction for integer matrices.** If `f' / d` is not in the convex hull of
the interlacing polynomials, every symmetric integer matrix of large order `n`, with entries at most
`H` in absolute value and multiplicity `m` at `μ`, satisfies `(n - d m) log (2 + n H) ≥ c n`. -/
theorem exceptional_lower (h : TotallyRealInt μ)
    (hI : meanDeriv μ ∉ convexHull ℝ ((fun g : ℤ[X] => g.map (Int.castRingHom ℝ)) '' Interlacers μ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ H : ℝ, 1 ≤ H →
      ∀ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm → (∀ i j, |(A i j : ℝ)| ≤ H) →
      c * n ≤ (n - deg μ * mult (A.map (Int.cast : ℤ → ℝ)) μ) * Real.log (2 + n * H) := by
  obtain ⟨e, r, hr⟩ := h.exists_conj
  obtain ⟨c, D, hc, hD, hineq⟩ := hr.exceptional_ineq (hr.not_mem_hull h hI)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (2 * D / c)
  set c' := min (c / 8) (c ^ 2 / (64 * D ^ 3)) with hc'
  have hc'0 : 0 < c' := by positivity
  refine ⟨c', hc'0, max n₁ 1, fun n hn H hH A hA hAH => ?_⟩
  have hn1 : 0 < n := (le_max_right n₁ 1).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2 : 2 * D ≤ c * n := by
    have : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left n₁ 1).trans hn
    have := hn₁.trans this
    rw [div_le_iff₀ hc] at this; linarith
  obtain ⟨a, ha0, ha1, ha2⟩ := hineq n H A hn1 hH hA hAH
  set s : ℝ := n - deg μ * mult (A.map (Int.cast : ℤ → ℝ)) μ with hs
  have hs0 : 0 ≤ s := by
    have := deg_mul_mult_le hA h.isIntegral_rat
    rw [Fintype.card_fin] at this
    have : (deg μ * mult (A.map (Int.cast : ℤ → ℝ)) μ : ℝ) ≤ n := by exact_mod_cast this
    linarith
  set lg := Real.log (2 + n * H)
  have hlg : 1 / 2 ≤ lg := by
    have h1 : Real.log 2 ≤ lg := Real.log_le_log (by norm_num) (by nlinarith)
    have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    linarith
  have hslg : s ≤ 2 * (s * lg) := by nlinarith
  by_cases hcase : c * n ≤ 4 * s
  · have h1 : c' * n ≤ c / 8 * n := by gcongr; exact min_le_left _ _
    linarith
  · push Not at hcase
    have h1 : c * n ≤ 4 * (D * a) := by nlinarith
    have h2 : (c * n) ^ 2 ≤ (4 * (D * a)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (c * n) ^ 2 ≤ 16 * D ^ 3 * n * (s * lg) := by
      calc (c * n) ^ 2 ≤ 16 * D ^ 2 * a ^ 2 := by rw [show 16 * D ^ 2 * a ^ 2 = (4 * (D * a)) ^ 2 by ring]; exact h2
        _ ≤ 16 * D ^ 2 * (D * n * (s * lg)) := by gcongr
        _ = _ := by ring
    have h4 : c ^ 2 * n ≤ 16 * D ^ 3 * (s * lg) := by
      refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < n)
      calc c ^ 2 * n * n = (c * n) ^ 2 := by ring
        _ ≤ _ := h3
        _ = _ := by ring
    calc c' * n ≤ c ^ 2 / (64 * D ^ 3) * n := by gcongr; exact min_le_right _ _
      _ = c ^ 2 * n / (64 * D ^ 3) := by ring
      _ ≤ s * lg := by
          rw [div_le_iff₀ (by positivity)]
          have : 0 ≤ D ^ 3 * (s * lg) := by positivity
          linarith

/-- With a bounded number `s` of exceptional eigenvalues, the largest entry grows exponentially. -/
theorem exponential_entries (h : TotallyRealInt μ)
    (hI : meanDeriv μ ∉ convexHull ℝ ((fun g : ℤ[X] => g.map (Int.castRingHom ℝ)) '' Interlacers μ))
    (s : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ H : ℝ, 1 ≤ H →
      ∀ A : Matrix (Fin n) (Fin n) ℤ, A.IsSymm → (∀ i j, |(A i j : ℝ)| ≤ H) →
      n ≤ deg μ * mult (A.map (Int.cast : ℤ → ℝ)) μ + s → Real.exp (c * n) ≤ 2 + n * H := by
  obtain ⟨c, hc, n₀, hcn⟩ := exceptional_lower h hI
  refine ⟨c / (s + 1), by positivity, n₀, fun n hn H hH A hA hAH hs => ?_⟩
  have h1 := hcn n hn H hH A hA hAH
  have h2 : (n : ℝ) ≤ deg μ * mult (A.map (Int.cast : ℤ → ℝ)) μ + s := by exact_mod_cast hs
  have hpos : (0 : ℝ) < 2 + n * H := by positivity
  have hlog : 0 ≤ Real.log (2 + n * H) := Real.log_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  rw [← Real.le_log_iff_exp_le hpos, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (Real.log _)]
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hlog)

/-- **Theorem 1 of the deficit note.** If `f' / d` is not in the convex hull of the interlacing
polynomials, the deficit has order exactly `n / log n`. -/
theorem deficit_isTheta_log (h : TotallyRealInt μ)
    (hI : meanDeriv μ ∉ convexHull ℝ ((fun g : ℤ[X] => g.map (Int.castRingHom ℝ)) '' Interlacers μ)) :
    deficit μ =Θ[Filter.atTop] fun n : ℕ => (n : ℝ) / Real.log n := by
  have hd : (0 : ℝ) < deg μ := by exact_mod_cast h.deg_pos
  constructor
  · obtain ⟨C, hC, hCn⟩ := Es_lower h
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [Real.norm_of_nonneg (deficit_nonneg h n), Real.norm_of_nonneg (by positivity)]
    have := hCn n hn
    unfold deficit; linarith
  · obtain ⟨c, hc, n₀, hcn⟩ := exceptional_lower h hI
    refine Asymptotics.IsBigO.of_bound (2 * deg μ / c) ?_
    filter_upwards [Filter.eventually_ge_atTop n₀, Filter.eventually_ge_atTop 2] with n hn hn2
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hlog : 0 < Real.log n := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg (deficit_nonneg h n), Real.norm_of_nonneg (by positivity)]
    obtain ⟨G, hG⟩ := exists_graph_Es n μ
    classical
    have h1 := hcn n hn 1 le_rfl (G.adjMatrix ℤ) (G.isSymm_adjMatrix) fun i j => by
      rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp
    have h0 : mult ((G.adjMatrix ℤ).map (Int.cast : ℤ → ℝ)) μ = Es n μ := by
      rw [← hG, graphMult_eq_int]; congr!
    rw [h0, mul_one] at h1
    have h2 : Real.log (2 + n) ≤ 2 * Real.log n := by
      rw [← Real.log_rpow (by linarith)]
      refine Real.log_le_log (by positivity) ?_
      rw [Real.rpow_two]; nlinarith
    have h3 : (n : ℝ) - deg μ * Es n μ = deg μ * deficit μ n := by
      unfold deficit; field_simp
    rw [h3] at h1
    have h4 : 0 ≤ deg μ * deficit μ n := mul_nonneg hd.le (deficit_nonneg h n)
    have h5 := h1.trans (mul_le_mul_of_nonneg_left h2 h4)
    rw [div_le_iff₀ hlog, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith

/-- The case of no interlacing polynomials. -/
theorem deficit_isTheta_log_of_empty (h : TotallyRealInt μ) (hI : Interlacers μ = ∅) :
    deficit μ =Θ[Filter.atTop] fun n : ℕ => (n : ℝ) / Real.log n :=
  deficit_isTheta_log h (by simp [hI])

end BukhGraphMultiplicity
