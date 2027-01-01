import Conjectures.ExcursionCoverage.Moment

/-! # A failure has positive probability when the weights are large -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

lemma pb_sum {x c : ℝ} (hc : 0 < c) {f : ℕ → ℕ} {E : Finset ℕ} (hE : Sep f E)
    (hf : ∀ n ∈ E, 1 ≤ f n) {n : ℕ} (hn : n ∈ E) :
    ∑ m ∈ E, pb x c (f n) (f m) n m ≤ 2 * (∑' q, psi c q) * w x (f n) := by
  set k := f n with hk
  have hk1 := hf n hn
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkp : (0 : ℝ) < k := by linarith
  have hw := w_pos x hk1
  have hs := psi_summable hc
  have hF : ∀ q ∈ E.image f, 1 ≤ q := fun q hq => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hq; exact hf m hm
  have a1 := rank_sum hE (fun q => Real.exp (-(c * q))) (fun q => c / q) (fun q => (Real.exp_pos _).le)
    (fun q hq => div_pos hc (by exact_mod_cast hq)) hf n
  have a2 := rank_sum hE (fun q => if k ≤ q then Real.exp (-(c * (q - k : ℕ))) else 0)
    (fun q => c * k / q) (fun q => by split_ifs <;> positivity)
    (fun q hq => div_pos (by positivity) (by exact_mod_cast hq)) hf n
  have b1 : ∑ q ∈ E.image f, Real.exp (-(c * q)) * (2 * Real.exp (c / q) * (1 + 1 / (c / q))) ≤
      ∑' q, psi c q := by
    refine le_trans (Finset.sum_le_sum fun q hq => ?_) (hs.sum_le_tsum _ fun q _ => psi_nonneg hc q)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hF q hq
    have e1 : c / q ≤ c := div_le_self hc.le hq1
    have e2 : 1 + 1 / (c / q) ≤ 1 + (1 + q) / c := by rw [one_div_div]; gcongr; linarith
    have e3 : 0 ≤ 1 + 1 / (c / (q : ℝ)) := by positivity
    rw [psi, mul_comm]; gcongr
  have b2 : ∑ q ∈ E.image f, (if k ≤ q then Real.exp (-(c * (q - k : ℕ))) else 0) *
      (2 * Real.exp (c * k / q) * (1 + 1 / (c * k / q))) ≤ ∑' q, psi c q := by
    have e0 : ∀ q ∈ E.image f, (if k ≤ q then Real.exp (-(c * (q - k : ℕ))) else 0) *
        (2 * Real.exp (c * k / q) * (1 + 1 / (c * k / q))) ≤ if k ≤ q then psi c (q - k) else 0 := by
      intro q hq
      split_ifs with h
      · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hF q hq
        have hkq : (k : ℝ) ≤ q := by exact_mod_cast h
        have e1 : c * k / q ≤ c := by rw [div_le_iff₀ (by linarith)]; gcongr
        have e2 : 1 + 1 / (c * k / q) ≤ 1 + (1 + (q - k : ℕ)) / c := by
          rw [one_div_div, Nat.cast_sub h]
          have : (q : ℝ) / (c * k) ≤ (1 + (q - k)) / c := by
            rw [div_le_div_iff₀ (by positivity) hc]
            have e5 : 0 ≤ ((k : ℝ) - 1) * (q - k) := mul_nonneg (by linarith) (by linarith)
            have e6 : (q : ℝ) ≤ (1 + (q - k)) * k := by nlinarith
            calc _ ≤ (1 + ((q : ℝ) - k)) * k * c := by gcongr
              _ = _ := by ring
          linarith
        have e3 : 0 ≤ 1 + 1 / (c * k / (q : ℝ)) := by positivity
        rw [psi, mul_comm]; gcongr
      · rw [zero_mul]
    refine (Finset.sum_le_sum e0).trans ?_
    rw [← Finset.sum_filter]
    have hinj : Set.InjOn (fun q => q - k) (((E.image f).filter fun q => k ≤ q : Finset ℕ) : Set ℕ) := by
      intro a ha b hb h
      have h1 := (Finset.mem_filter.1 ha).2; have h2 := (Finset.mem_filter.1 hb).2
      dsimp only at h; omega
    rw [← Finset.sum_image (f := psi c) hinj]
    exact hs.sum_le_tsum _ fun q _ => psi_nonneg hc q
  calc _ = w x k * (∑ m ∈ E, Real.exp (-(c * f m)) *
          Real.exp (-(c / f m * |(f m : ℝ) * Real.log m - (f m : ℝ) * Real.log n|))) +
        w x k * ∑ m ∈ E, (if k ≤ f m then Real.exp (-(c * (f m - k : ℕ))) else 0) *
          Real.exp (-(c * k / f m * |(f m : ℝ) * Real.log m - (f m : ℝ) * Real.log n|)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; rfl
    _ ≤ w x k * (∑' q, psi c q) + w x k * (∑' q, psi c q) :=
        add_le_add (mul_le_mul_of_nonneg_left (a1.trans b1) hw.le)
          (mul_le_mul_of_nonneg_left (a2.trans b2) hw.le)
    _ = _ := by ring

/-- An elementary form of the second moment method. -/
lemma union_lower {ι : Type*} (E : Finset ι) (A : ι → Set (ℕ → ℤ)) (hA : ∀ i, MeasurableSet (A i)) (t : ℝ) :
    2 * t * ∑ i ∈ E, W.real (A i) - t ^ 2 * ∑ i ∈ E, ∑ j ∈ E, W.real (A i ∩ A j) ≤
      W.real (⋃ i ∈ E, A i) := by
  have hi : ∀ B : Set (ℕ → ℤ), MeasurableSet B → Integrable (B.indicator fun _ => (1 : ℝ)) W :=
    fun B hB => (integrable_const 1).indicator hB
  have hv : ∀ B : Set (ℕ → ℤ), MeasurableSet B → ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂W = W.real B :=
    fun B hB => by rw [integral_indicator_const _ hB]; simp
  have hU : MeasurableSet (⋃ i ∈ E, A i) := Finset.measurableSet_biUnion _ fun i _ => hA i
  rw [← hv _ hU]
  have e1 : ∑ i ∈ E, W.real (A i) = ∫ ω, ∑ i ∈ E, (A i).indicator (fun _ => (1 : ℝ)) ω ∂W := by
    rw [integral_finsetSum _ fun i _ => hi _ (hA i)]
    exact Finset.sum_congr rfl fun i _ => (hv _ (hA i)).symm
  have e2 : ∑ i ∈ E, ∑ j ∈ E, W.real (A i ∩ A j) =
      ∫ ω, ∑ i ∈ E, ∑ j ∈ E, (A i ∩ A j).indicator (fun _ => (1 : ℝ)) ω ∂W := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi _ ((hA i).inter (hA j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi _ ((hA i).inter (hA j))]
    exact Finset.sum_congr rfl fun j _ => (hv _ ((hA i).inter (hA j))).symm
  have i1 : Integrable (fun ω => ∑ i ∈ E, (A i).indicator (fun _ => (1 : ℝ)) ω) W :=
    integrable_finsetSum _ fun i _ => hi _ (hA i)
  have i2 : Integrable (fun ω => ∑ i ∈ E, ∑ j ∈ E, (A i ∩ A j).indicator (fun _ => (1 : ℝ)) ω) W :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi _ ((hA i).inter (hA j))
  rw [e1, e2, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i1.const_mul _) (i2.const_mul _)]
  refine integral_mono ((i1.const_mul _).sub (i2.const_mul _)) (hi _ hU) fun ω => ?_
  dsimp only
  set Z := ∑ i ∈ E, (A i).indicator (fun _ => (1 : ℝ)) ω with hZ
  have e3 : ∑ i ∈ E, ∑ j ∈ E, (A i ∩ A j).indicator (fun _ => (1 : ℝ)) ω = Z * Z := by
    rw [hZ, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [inter_indicator_mul (fun _ => (1 : ℝ)) (fun _ => 1) ω |>.symm]; simp
  rw [e3]
  by_cases h : ω ∈ ⋃ i ∈ E, A i
  · rw [indicator_of_mem h]; nlinarith [sq_nonneg (t * Z - 1)]
  · have : Z = 0 := Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun h' => h (mem_biUnion hi h')) _
    rw [this, indicator_of_notMem h]; simp

/-- One-time lower bound with the threshold raised by `√n`. -/
lemma one_lower_sqrt {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∃ c > 0, ∃ K : ℝ, 1 ≤ K ∧
    ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, K * k ^ 4 ≤ n →
      c * w x k ≤ W.real (Ev k n (x * n + √n)) := by
  have hx2 : (1 + x) / 2 < 1 := by linarith
  have h01 : x ≤ (1 + x) / 2 := by linarith
  obtain ⟨c, hc, K, hK, hlow⟩ := one_lower h0 h01 hx2
  obtain ⟨C, hC, hsh⟩ := w_shift h0 h01 hx2 1
  refine ⟨c / C, by positivity, max K ((2 / (1 - x)) ^ 2), hK.trans (le_max_left _ _), fun k hk n hn => ?_⟩
  have h1x : 0 < 1 - x := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1
  have hnK : K * k ^ 4 ≤ n := le_trans (by gcongr; exact le_max_left _ _) hn
  have hnp : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnK
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnp
  have hs1 : (k : ℝ) ≤ √n := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (k : ℝ) ^ 2 ≤ k ^ 4 := pow_le_pow_right₀ hk1 (by norm_num)
      _ ≤ _ := le_trans (le_mul_of_one_le_left (by positivity) hK) hnK
  have hs2 : 2 / (1 - x) ≤ √n := by
    refine Real.le_sqrt_of_sq_le ?_
    refine le_trans ?_ hn
    exact (le_max_right _ _).trans (le_mul_of_one_le_right
      (le_trans (by positivity) (le_max_right K ((2 / (1 - x)) ^ 2))) hk4)
  set y := x + 1 / √n with hy
  have hy1 : 1 / √(n : ℝ) ≤ (1 - x) / 2 := by
    rw [one_div_le hsn (by positivity), one_div_div]; exact hs2
  have hyI : y ∈ Icc x ((1 + x) / 2) := ⟨by rw [hy]; linarith [one_div_pos.2 hsn], by rw [hy]; linarith⟩
  have h3 := hlow y hyI k hk n hnK
  have h4 := hsh x ⟨le_rfl, h01⟩ y hyI k hk (by
    rw [hy, show x - (x + 1 / √(n : ℝ)) = -(1 / √n) by ring, abs_neg, abs_of_pos (by positivity)]
    gcongr)
  have hyn : y * n = x * n + √n := by
    rw [hy, add_mul, one_div_mul_eq_div, Real.div_sqrt]
  rw [hyn] at h3
  have h5 : c * w y k ≤ W.real (Ev k n (x * n + √n)) := by
    rw [measureReal_def, ← ENNReal.toReal_ofReal (mul_nonneg hc.le (w_pos y hk).le)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) h3
  refine le_trans ?_ h5
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_assoc]
  gcongr; rw [mul_comm]; exact h4

/-- **The consequence of the second moment estimate (13).** Separated good times of total weight at
least one see a failure with probability bounded below. -/
lemma positive_prob {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∃ δ > 0, ∃ K : ℝ, 1 ≤ K ∧
    ∀ (f : ℕ → ℕ) (E : Finset ℕ), Sep f E → (∀ n ∈ E, 1 ≤ f n ∧ K * f n ^ 5 ≤ n) →
      1 ≤ ∑ n ∈ E, w x (f n) → δ ≤ W.real (⋃ n ∈ E, Ev (f n) n (x * n + √n)) := by
  obtain ⟨c0, hc0, K0, hK0, hlow⟩ := one_lower_sqrt h0 h1
  obtain ⟨C, hC, c, hc, K, hK, hpair⟩ := pair_bound h0 h1
  set A := ∑' q, psi c q with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun q => psi_nonneg hc q
  set D := C * (1 + 4 * A) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨c0 ^ 2 / D, by positivity, max K0 K, hK0.trans (le_max_left _ _), fun f E hE hf hQ => ?_⟩
  set Q := ∑ n ∈ E, w x (f n) with hQd
  have hf1 : ∀ n ∈ E, 1 ≤ f n := fun n hn => (hf n hn).1
  have hfK : ∀ n ∈ E, K * f n ^ 5 ≤ n := fun n hn =>
    le_trans (by gcongr; exact le_max_right _ _) (hf n hn).2
  have hfK0 : ∀ n ∈ E, K0 * f n ^ 4 ≤ n := fun n hn => by
    have h2 : (1 : ℝ) ≤ f n := by exact_mod_cast hf1 n hn
    refine le_trans ?_ (hf n hn).2
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ h2 (by norm_num)) (by positivity)
      (le_trans (by linarith) (le_max_left K0 K))
  have hone : c0 * Q ≤ ∑ n ∈ E, W.real (Ev (f n) n (x * n + √n)) := by
    rw [hQd, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn => hlow (f n) (hf1 n hn) n (hfK0 n hn)
  have htwo : ∑ n ∈ E, ∑ m ∈ E, W.real (Ev (f n) n (x * n + √n) ∩ Ev (f m) m (x * m + √m)) ≤ D * Q ^ 2 := by
    have hp : ∀ n ∈ E, ∀ m ∈ E, W.real (Ev (f n) n (x * n + √n) ∩ Ev (f m) m (x * m + √m)) ≤
        C * (w x (f n) * w x (f m) + pb x c (f n) (f m) n m + pb x c (f m) (f n) m n) := by
      intro n hn m hm
      have h3 := w_pos x (hf1 n hn); have h4 := w_pos x (hf1 m hm)
      have h5 := pb_nonneg x c (hf1 n hn) (f m) n m
      have h6 := pb_nonneg x c (hf1 m hm) (f n) m n
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine (measure_mono (inter_subset_inter ?_ ?_)).trans
        (hpair (f n) (f m) n m (hf1 n hn) (hf1 m hm) (hfK n hn) (hfK m hm))
      · exact Ev_mono le_rfl le_rfl (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      · exact Ev_mono le_rfl le_rfl (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have hs : ∑ n ∈ E, ∑ m ∈ E, pb x c (f n) (f m) n m ≤ 2 * A * Q := by
      rw [hQd, Finset.mul_sum]
      exact Finset.sum_le_sum fun n hn => pb_sum hc hE hf1 hn
    calc _ ≤ ∑ n ∈ E, ∑ m ∈ E,
          C * (w x (f n) * w x (f m) + pb x c (f n) (f m) n m + pb x c (f m) (f n) m n) :=
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm => hp n hn m hm
      _ = C * (Q * Q + ∑ n ∈ E, ∑ m ∈ E, pb x c (f n) (f m) n m +
          ∑ n ∈ E, ∑ m ∈ E, pb x c (f n) (f m) n m) := by
          conv_rhs => rw [Finset.sum_comm (s := E) (t := E) (f := fun n m => pb x c (f n) (f m) n m)]
          rw [hQd, Finset.sum_mul_sum]
          simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 2
          rw [Finset.sum_comm (s := E) (t := E) (f := fun n m => pb x c (f n) (f m) n m)]
      _ ≤ C * (Q * Q + 2 * A * Q + 2 * A * Q) := by gcongr
      _ ≤ C * (Q * Q + 2 * A * (Q * Q) + 2 * A * (Q * Q)) := by
          have : Q ≤ Q * Q := le_mul_of_one_le_left (by linarith) hQ
          gcongr
      _ = _ := by rw [hD]; ring
  have hQp : 0 < Q := by linarith
  refine le_trans ?_ (union_lower E (fun n => Ev (f n) n (x * n + √n)) (fun n => meas_Ev _ _ _)
    (c0 / (D * Q)))
  have h7 : 2 * (c0 / (D * Q)) * (c0 * Q) = 2 * (c0 ^ 2 / D) := by field_simp
  have h8 : (c0 / (D * Q)) ^ 2 * (D * Q ^ 2) = c0 ^ 2 / D := by field_simp
  have h9 := mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ 2 * (c0 / (D * Q)))
  have h10 := mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ (c0 / (D * Q)) ^ 2)
  linarith

end ExcursionCoverage
