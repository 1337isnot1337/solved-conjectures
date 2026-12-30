import Conjectures.ContinuedFractionPatternsMultiples.Rigid
import Mathlib.Topology.Order.Compact

/-!
# Magnifying a deviation at the prime two

Section 6 of the proof, for an abstract family of pairs. A sequence of pairs for multipliers
eventually divisible by every positive integer cannot converge to a pair with real matrix the
identity: at the prime two we magnify the lower-left residue entry together with the upper-right
real entry, and the lemma of Section 4 gives a contradiction.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix

variable {Q : ℕ → Set Pair}

/-- The prime two. -/
def two : Nat.Primes := ⟨2, Nat.prime_two⟩

theorem two_coe : (two : ℕ) = 2 := rfl

/-- Limits of pairs for multipliers eventually divisible by every positive integer lie in the
limiting set. -/
theorem mem_Zset_of_tendsto {f : ℕ → Pair} {n : ℕ → ℕ} {w : Pair} (hn : ∀ j, 0 < n j)
    (hf : ∀ j, f j ∈ Q (n j)) (hdiv : ∀ N : ℕ, 0 < N → ∀ᶠ j in atTop, N ∣ n j)
    (hw : Tendsto f atTop (𝓝 w)) : w ∈ Zset Q := fun N hN =>
  mem_closure_of_tendsto hw ((hdiv N hN).mono fun j hj => ⟨n j, hn j, hj, hf j⟩)

/-- A cluster point of a sequence eventually in a closed set lies in that set. -/
theorem cluster_mem_closed {f : ℕ → Pair} {w : Pair} (hw : MapClusterPt w atTop f) {S : Set Pair}
    (hS : IsClosed S) (h : ∀ᶠ j in atTop, f j ∈ S) : w ∈ S :=
  hS.closure_subset (mem_closure_iff_clusterPt.2 (hw.clusterPt.mono (le_principal_iff.2 h)))

/-- A continuous real function of a cluster point is the limit of its values, if they converge. -/
theorem cluster_tendsto {φ : Pair → ℝ} (hφ : Continuous φ) {f : ℕ → Pair} {w : Pair}
    (hw : MapClusterPt w atTop f) {c : ℝ} (h : Tendsto (φ ∘ f) atTop (𝓝 c)) : φ w = c := by
  have h1 : ClusterPt (φ w) (𝓝 c) := (hw.continuousAt_comp hφ.continuousAt).clusterPt.mono h
  by_contra hne
  exact h1.ne (disjoint_nhds_nhds.2 hne).eq_bot

theorem isCompact_box : IsCompact {g : RM | ∀ i j, |g i j| ≤ 2} := by
  have : {g : RM | ∀ i j, |g i j| ≤ 2} =
      Set.pi Set.univ fun (_ : Fin 2) => Set.pi Set.univ fun (_ : Fin 2) => Icc (-2 : ℝ) 2 := by
    ext g
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h i _ j _; exact abs_le.1 (h i j)
    · intro h i j; exact abs_le.2 (h i trivial j trivial)
  rw [this]
  exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

theorem continuous_entryR (i j : Fin 2) : Continuous fun w : Pair => w.1 i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)

theorem continuous_entryP (p : Nat.Primes) (i j : Fin 2) : Continuous fun w : Pair => w.2 p i j :=
  (continuous_apply j).comp ((continuous_apply i).comp ((continuous_apply p).comp continuous_snd))

/-- The real part of the magnification (10). -/
theorem opR_magnify (A : ℕ) (hA : 0 < A) (g : RM) :
    opR A 1 0 !![((1 : ℕ) : ℤ), 0; 0, (A : ℤ)] g = !![g 0 0, g 0 1 * A; g 1 0 / A, g 1 1] := by
  have hA' : (A : ℝ) ≠ 0 := by positivity
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [opR, toR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] <;>
    field_simp

/-- The least `k` with `1/8 ≤ 2^k |b|` or `‖u‖ > 2^{-(k+1)}`; it is the minimum in (9). -/
theorem exists_magnify {b : ℝ} (hb : b ≠ 0) (u : ℚ_[two]) :
    ∃ k : ℕ, 1 / 8 ≤ 2 ^ k * |b| ∨ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖u‖ := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / 8 / |b|) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k, Or.inl ?_⟩
  have := abs_pos.2 hb
  rw [div_lt_iff₀ this] at hk
  exact hk.le

theorem norm_two_pow (k : ℕ) : ‖(((two : ℕ) ^ k : ℕ) : ℚ_[two])‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [norm_prime_pow]; rfl

/-- A `2`-adic number strictly between `2^{-(k+1)}` and `2^{-k}` in norm has norm `2^{-k}`. -/
theorem norm_eq_of_between {u : ℚ_[two]} {k : ℕ} (h1 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖u‖)
    (h2 : ‖u‖ ≤ (2 : ℝ) ^ (-(k : ℤ))) : ‖u‖ = (2 : ℝ) ^ (-(k : ℤ)) := by
  have hu : u ≠ 0 := by
    rintro rfl; rw [norm_zero] at h1; exact (zpow_pos (by norm_num) _).not_ge h1.le
  have hv := Padic.norm_eq_zpow_neg_valuation hu
  rw [hv] at h1 h2 ⊢
  have e : ((two : ℕ) : ℝ) = 2 := by norm_num [two_coe]
  rw [e] at h1 h2 ⊢
  have a1 := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  have a2 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
  congr 1
  push_cast at a1
  omega

/-- **Section 6, magnification.** Pairs `z j` for multipliers `n j` eventually divisible by every
positive integer cannot converge to a pair `(1, C)` whose residue at two has a unit upper-left
entry. -/
theorem magnify (hQ : Ops Q) (hav : Avoid Q) {z : ℕ → Pair} {n : ℕ → ℕ} (hn : ∀ j, 0 < n j)
    (hz : ∀ j, z j ∈ Q (n j)) (hdiv : ∀ N : ℕ, 0 < N → ∀ᶠ j in atTop, N ∣ n j) {C : PM}
    (hlim : Tendsto z atTop (𝓝 (1, C))) (hC : ‖C two 0 0‖ = 1) : False := by
  classical
  -- the entries
  set b : ℕ → ℝ := fun j => (z j).1 0 1
  set u : ℕ → ℚ_[two] := fun j => (z j).2 two 1 0
  have hb0 : ∀ j, b j ≠ 0 := fun j => (hQ.offdiag _ _ (hn j) (hz j)).1
  have hint : ∀ j, Integral (z j).2 := fun j => hQ.integral _ _ (hn j) (hz j)
  have hlimR : ∀ i l, Tendsto (fun j => (z j).1 i l) atTop (𝓝 ((1 : RM) i l)) := fun i l =>
    ((continuous_entryR i l).tendsto _).comp hlim
  have hlimP : Tendsto (fun j => (z j).2 two 0 0) atTop (𝓝 (C two 0 0)) :=
    ((continuous_entryP two 0 0).tendsto _).comp hlim
  -- the exponents (9)
  set P : ℕ → ℕ → Prop := fun j k =>
    1 / 8 ≤ 2 ^ k * |b j| ∨ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖u j‖
  have hP : ∀ j, ∃ k, P j k := fun j => exists_magnify (hb0 j) (u j)
  set k : ℕ → ℕ := fun j => Nat.find (hP j)
  have kspec1 : ∀ j, ‖u j‖ ≤ (2 : ℝ) ^ (-(k j : ℤ)) := by
    intro j
    rcases Nat.eq_zero_or_pos (k j) with h0 | hpos
    · rw [h0]; simpa using (hint j two).1 1 0
    · have := Nat.find_min (hP j) (Nat.sub_lt hpos one_pos)
      simp only [P, not_or, not_le, not_lt] at this
      have e : k j - 1 + 1 = k j := Nat.sub_add_cancel hpos
      rw [e] at this
      exact this.2
  have kspec2 : ∀ j, |b j| < 1 / 8 → 2 ^ k j * |b j| ≤ 1 / 4 := by
    intro j hj
    rcases Nat.eq_zero_or_pos (k j) with h0 | hpos
    · rw [h0]; simp only [pow_zero, one_mul]; linarith
    · have := Nat.find_min (hP j) (Nat.sub_lt hpos one_pos)
      simp only [P, not_or, not_le, not_lt] at this
      have e : (2 : ℝ) ^ k j = 2 * 2 ^ (k j - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]; nlinarith [this.1]
  have kspec3 : ∀ j, 2 ^ k j * |b j| < 1 / 8 → ‖u j‖ = (2 : ℝ) ^ (-(k j : ℤ)) := by
    intro j hj
    have := Nat.find_spec (hP j)
    rcases this with h | h
    · exact absurd h (not_le.2 hj)
    · exact norm_eq_of_between h (kspec1 j)
  -- the magnified pairs (10)
  set A : ℕ → ℕ := fun j => (two : ℕ) ^ k j
  have hA : ∀ j, 0 < A j := fun j => pow_pos two.2.pos _
  have hAr : ∀ j, ((A j : ℕ) : ℝ) = 2 ^ k j := fun j => by simp [A, two_coe]
  set R : ℕ → ZM := fun j => !![((1 : ℕ) : ℤ), 0; 0, ((A j : ℕ) : ℤ)]
  set f : ℕ → Pair := fun j => op (A j) 1 0 (R j) (z j)
  have hcond : ∀ j, Cond (z j).2 (A j) 1 (R j) := by
    intro j q i l
    rw [mul_diag_apply]
    by_cases hq : q = two
    · subst hq
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, norm_one]
        exact norm_mul_le_of_le ((hint j two).1 _ _) 1 (by
          fin_cases l <;> exact norm_natCast_le_one _ _)
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [norm_two_pow]
        fin_cases l
        · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, mul_one]
          exact kspec1 j
        · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          rw [norm_mul, norm_two_pow]
          exact mul_le_of_le_one_left (zpow_pos (by norm_num) _).le ((hint j two).1 _ _)
    · rw [norm_dv_eq_one (by rw [mul_one]; exact not_dvd_prime_pow hq _)]
      rw [← mul_diag_apply]
      exact norm_mul_toP_le (hint j q).1 _ i l
  have hf : ∀ j, f j ∈ Q (n j * A j / 1) := fun j =>
    hQ.op _ _ (hn j) (hz j) (A j) 1 (hA j) one_pos (one_dvd _) (R j)
      (Or.inl (by simp [R, det_fin_two_of])) (hcond j) 0
  have hnA : ∀ j, 0 < n j * A j / 1 := fun j => by
    rw [Nat.div_one]; exact Nat.mul_pos (hn j) (hA j)
  have hfR : ∀ j, (f j).1 = !![(z j).1 0 0, b j * A j; (z j).1 1 0 / A j, (z j).1 1 1] :=
    fun j => opR_magnify (A j) (hA j) _
  have hfP : ∀ j i, (f j).2 two i 0 = ((![1, A j] i : ℕ) : ℚ_[two])⁻¹ * (z j).2 two i 0 := by
    intro j i
    show opP (A j) 1 (R j) (z j).2 two i 0 = _
    rw [opP_apply, mul_diag_apply]
    simp
  -- eventual bounds
  have hb_small : ∀ᶠ j in atTop, |b j| < 1 / 8 := by
    have := (hlimR 0 1)
    simp only [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at this
    exact (this.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 8)))
  have hev00 : ∀ᶠ j in atTop, |(z j).1 0 0| ≤ 2 := by
    have := (hlimR 0 0).abs
    simp only [Matrix.one_apply_eq, abs_one] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hev11 : ∀ᶠ j in atTop, |(z j).1 1 1| ≤ 2 := by
    have := (hlimR 1 1).abs
    simp only [Matrix.one_apply_eq, abs_one] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hev10 : ∀ᶠ j in atTop, |(z j).1 1 0| ≤ 2 := by
    have := (hlimR 1 0).abs
    simp only [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), abs_zero] at this
    exact this.eventually (ge_mem_nhds (by norm_num))
  have hdivA : ∀ j, |(z j).1 1 0 / A j| ≤ |(z j).1 1 0| := fun j => by
    rw [abs_div, Nat.abs_cast]
    exact div_le_self (abs_nonneg _) (by exact_mod_cast hA j)
  set K : Set Pair := {g : RM | ∀ i j, |g i j| ≤ 2} ×ˢ {C : PM | ∀ p i j, ‖C p i j‖ ≤ 1}
  have hK : IsCompact K := isCompact_box.prod isCompact_ball
  have hfK : ∀ᶠ j in atTop, f j ∈ K := by
    filter_upwards [hb_small, hev00, hev11, hev10] with j h1 h2 h3 h4
    refine ⟨?_, fun p i l => ((hQ.integral _ _ (hnA j) (hf j)) p).1 i l⟩
    · intro i l
      rw [hfR]
      fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one]
      · exact h2
      · rw [abs_mul, Nat.abs_cast, hAr, mul_comm]
        linarith [kspec2 j h1]
      · exact (hdivA j).trans h4
      · exact h3
  -- a cluster point
  obtain ⟨w, -, hw⟩ := hK.exists_mapClusterPt (f := atTop) (le_principal_iff.2 hfK)
  have hwZ : w ∈ Zset Q := fun N hN => cluster_mem_closed hw isClosed_closure
    ((hdiv N hN).mono fun j hj => subset_closure
      ⟨n j * A j / 1, hnA j, by rw [Nat.div_one]; exact hj.mul_right _, hf j⟩)
  have e00 : ∀ j, (f j).1 0 0 = (z j).1 0 0 := fun j => by rw [hfR]; simp
  have e01 : ∀ j, (f j).1 0 1 = b j * A j := fun j => by rw [hfR]; simp
  have e10 : ∀ j, (f j).1 1 0 = (z j).1 1 0 / A j := fun j => by rw [hfR]; simp
  have e11 : ∀ j, (f j).1 1 1 = (z j).1 1 1 := fun j => by rw [hfR]; simp
  have w00 : w.1 0 0 = 1 := cluster_tendsto (continuous_entryR 0 0) hw (by
    show Tendsto (fun j => (f j).1 0 0) atTop _
    simp only [e00]; simpa using hlimR 0 0)
  have w11 : w.1 1 1 = 1 := cluster_tendsto (continuous_entryR 1 1) hw (by
    show Tendsto (fun j => (f j).1 1 1) atTop _
    simp only [e11]; simpa using hlimR 1 1)
  have w10 : w.1 1 0 = 0 := cluster_tendsto (continuous_entryR 1 0) hw (by
    show Tendsto (fun j => (f j).1 1 0) atTop _
    simp only [e10]
    have h0 : Tendsto (fun j => ‖(z j).1 1 0‖) atTop (𝓝 0) := by
      simpa using (hlimR 1 0).norm
    exact squeeze_zero_norm (fun j => by simp only [Real.norm_eq_abs]; exact hdivA j) h0)
  have w01 : |w.1 0 1| ≤ 1 / 4 :=
    cluster_mem_closed (S := {x : Pair | |x.1 0 1| ≤ 1 / 4}) hw
      (isClosed_le (continuous_abs.comp (continuous_entryR 0 1)) continuous_const)
      (hb_small.mono fun j hj => by
        show |(f j).1 0 1| ≤ 1 / 4
        rw [e01, abs_mul, Nat.abs_cast, hAr, mul_comm]
        exact kspec2 _ hj)
  have hwU : w = (U (w.1 0 1), w.2) := by
    refine Prod.ext ?_ rfl
    ext i l; fin_cases i <;> fin_cases l <;> simp [U, w00, w11, w10]
  have hz' : (U (w.1 0 1), w.2) ∈ Zset Q := hwU ▸ hwZ
  obtain ⟨b', hb', -⟩ := rigid hQ hav hz'
  have hy : w.1 0 1 = 0 := by
    have h1 : |(b' : ℝ)| ≤ 1 / 4 := by
      rw [show (b' : ℝ) = -w.1 0 1 by linarith, abs_neg]; exact w01
    have h2 : |b'| < 1 := by
      have : ((|b'| : ℤ) : ℝ) < 1 := by rw [Int.cast_abs]; linarith
      exact_mod_cast this
    have := Int.abs_lt_one_iff.1 h2
    subst this
    simpa using hb'
  -- along the pairs near the cluster point the magnified first column consists of units
  have ev_r : ∀ᶠ j in atTop, ‖(f j).2 two 0 0‖ = 1 := by
    have : ∀ᶠ j in atTop, (z j).2 two 0 0 ∈ Metric.ball (C two 0 0) 1 :=
      hlimP (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [this] with j hj
    simp only [Metric.mem_ball, dist_eq_norm] at hj
    rw [hfP]
    simp only [Fin.isValue, Matrix.cons_val_zero, Nat.cast_one, inv_one, one_mul]
    rw [← hC]
    exact norm_eq_of_lt (by rwa [hC])
  have ev_u : ∀ j, |(f j).1 0 1| < 1 / 8 → ‖(f j).2 two 1 0‖ = 1 := by
    intro j hj
    rw [e01, abs_mul, Nat.abs_cast, hAr, mul_comm] at hj
    have hu := kspec3 _ hj
    rw [hfP]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [norm_mul, norm_inv, norm_two_pow]
    change _ * ‖u j‖ = 1
    rw [hu]
    exact inv_mul_cancel₀ (zpow_pos (by norm_num) _).ne'
  set S : Set Pair := {x | ‖x.2 two 0 0‖ = 1 ∧ ‖x.2 two 1 0‖ = 1}
  have hS : IsClosed S :=
    (isClosed_eq (continuous_norm.comp (continuous_entryP two 0 0)) continuous_const).inter
      (isClosed_eq (continuous_norm.comp (continuous_entryP two 1 0)) continuous_const)
  have hwS : w ∈ S := by
    refine hS.closure_subset (mem_closure_iff_nhds.2 fun t ht => ?_)
    have hW : {x : Pair | |x.1 0 1| < 1 / 8} ∈ 𝓝 w :=
      (isOpen_lt (continuous_abs.comp (continuous_entryR 0 1)) continuous_const).mem_nhds
        (by show |w.1 0 1| < 1 / 8; rw [hy, abs_zero]; norm_num)
    obtain ⟨j, ⟨h1, h2⟩, h3⟩ := ((hw.frequently (inter_mem ht hW)).and_eventually ev_r).exists
    exact ⟨f j, h1, h3, ev_u j h2⟩
  exact not_both_units hQ hav hz' two hwS

/-- **Section 6.** If a family and its image under the interchange of axes both avoid an open
set as in Section 1, no sequence of pairs for multipliers eventually divisible by every positive
integer converges to a pair with real matrix the identity. -/
theorem no_identity_limit (hQ : Ops Q) (hav : Avoid Q) (havW : Avoid (swapQ Q)) {z : ℕ → Pair}
    {n : ℕ → ℕ} (hn : ∀ j, 0 < n j) (hz : ∀ j, z j ∈ Q (n j))
    (hdiv : ∀ N : ℕ, 0 < N → ∀ᶠ j in atTop, N ∣ n j) {C : PM}
    (hlim : Tendsto z atTop (𝓝 (1, C))) : False := by
  by_cases h : ‖C two 0 0‖ = 1
  · exact magnify hQ hav hn hz hdiv hlim h
  have hZ : (U 0, C) ∈ Zset Q := by rw [U_zero]; exact mem_Zset_of_tendsto hn hz hdiv hlim
  obtain ⟨b, hb, hax⟩ := rigid hQ hav hZ
  have hb0 : b = 0 := by exact_mod_cast (zero_add (b : ℝ)) ▸ hb
  subst hb0
  have hone : ∀ p : Nat.Primes, toP (UZ 0) p = 1 := fun p => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [toP, UZ]
  simp only [hone, Matrix.mul_one] at hax
  have hch : defaultCh C two = 1 := by rw [defaultCh_apply, ite_eq_right_of_eq_false _ _ (eq_false h)]
  have h01 : ‖C two 0 1‖ = 1 := ((hax two 0).2 (by rw [hch]; decide)).2
  refine magnify hQ.swapQ havW (z := swap ∘ z) hn (fun j => ⟨z j, hz j, rfl⟩) hdiv
    (C := fun p => C p * WP p) ?_ ?_
  · have e : swap (1, C) = (1, fun p => C p * WP p) := by
      simp [swap, WR_mul_WR]
    rw [← e]
    exact (continuous_swap.tendsto _).comp hlim
  · show ‖(C two * WP two) 0 0‖ = 1
    rw [WP_entry]; exact h01

end ContinuedFractionPatternsMultiples
