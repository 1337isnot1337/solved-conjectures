import Conjectures.LocRamUpper
import Conjectures.LocallyRamseyShortLemmaTwo

/-!
# Lower bounds for locally Ramsey graphs

The estimate for graphs on `2^k` vertices with target order `k` comes from the
proof of Balogh, Bucić, Luo and Methuku, formalized by Methuku. Restricting to a
subset of size `2^k` gives a bound for every target order `⌈a log n⌉`.
This implies the bound of the written proof and its fixed-power consequence.
-/

open Filter Real

namespace LocRam

open _root_.LocallyRamsey (threshold target IsLocallyRamsey threshold_le_iff
  exists_graph_at_threshold threshold_mono_vertices)

theorem locallyRamsey_iff {n m r : ℕ} {G : SimpleGraph (Fin n)} :
    LocallyRamsey G m r ↔ IsLocallyRamsey G m r := by
  constructor
  · intro h A hA
    obtain ⟨hK, I, hI, hi⟩ := h A hA.ge
    exact ⟨hK, I, hI, (SimpleGraph.isNClique_compl ..).mpr hi⟩
  · intro h S hS
    obtain ⟨hK, I, hI, hi⟩ := h.mono hS S rfl
    exact ⟨hK, I, hI, (SimpleGraph.isNClique_compl ..).mp hi⟩

/-- A larger target order cannot lower the threshold. -/
theorem threshold_mono_order {n r s : ℕ} (hrs : r ≤ s) : threshold n r ≤ threshold n s := by
  obtain ⟨G, hG⟩ := exists_graph_at_threshold n s
  refine threshold_le_iff.mpr ⟨G, fun A hA => ?_⟩
  have shrink (H : SimpleGraph (Fin n)) (h : ∃ K ⊆ A, H.IsNClique s K) :
      ∃ K ⊆ A, H.IsNClique r K := by
    obtain ⟨K, hK, hk⟩ := h
    obtain ⟨L, hL, hl⟩ := Finset.exists_subset_card_eq (s := K) (hk.card_eq.symm ▸ hrs)
    exact ⟨L, hL.trans hK, hk.isClique.subset (Finset.coe_subset.mpr hL), hl⟩
  exact ⟨shrink G (hG A hA).1, shrink Gᶜ (hG A hA).2⟩

theorem target_eq_clog (n : ℕ) : target n = Nat.clog 2 n := by
  unfold target
  exact_mod_cast Real.natCeil_logb_natCast 2 n

/-- The bound of Balogh, Bucić, Luo and Methuku on `2^k` vertices. -/
theorem threshold_two_pow : ∀ᶠ k : ℕ in atTop,
    log k^2/(4*10^8*log (log k)) ≤ log (threshold (2^k) k) := by
  have hp : Tendsto (fun k : ℕ => 2^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually _root_.LocallyRamsey.Short.distribution_lemma,
    hp.eventually (_root_.LocallyRamsey.Short.order_grows.eventually
      _root_.LocallyRamsey.Short.large_eventually),
    hp.eventually (hg.eventually_ge_atTop 1)] with k hd hl hn
  have ht : target (2^k) = k := by rw [target_eq_clog, Nat.clog_pow _ _ one_lt_two]
  have hpos := hn.trans (_root_.LocallyRamsey.Short.order_bounds hn).1
  have h := hl.finite_lower hn (exp_log (by linarith)) hd
  rwa [_root_.LocallyRamsey.Short.orderLog, ht] at h

theorem tendsto_order {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => ⌈a*log n⌉₊) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)

/-- For every fixed `a > 0`, a graph on `n` vertices with a clique and an independent
set of order `r = ⌈a log n⌉` in every `m` vertices has `log m` at least a constant
times `(log r)² / log log r`. The constant does not depend on `a`. -/
theorem lower_bound_strong {a : ℝ} (ha : 0 < a) : ∀ᶠ n : ℕ in atTop,
    ∀ (G : SimpleGraph (Fin n)) (m : ℕ), LocallyRamsey G m ⌈a*log n⌉₊ →
      log ⌈a*log n⌉₊^2/(16*10^8*log (log ⌈a*log n⌉₊)) ≤ log m := by
  have hr := tendsto_order ha
  have hlog : Tendsto (Nat.log 2) atTop atTop :=
    tendsto_atTop.mpr fun b => (eventually_ge_atTop (2^b)).mono fun n hn =>
      Nat.le_log_of_pow_le one_lt_two hn
  have hk : Tendsto (fun n : ℕ => min ⌈a*log n⌉₊ (Nat.log 2 n)) atTop atTop :=
    tendsto_atTop.mpr fun b => by
      filter_upwards [hr.eventually_ge_atTop b, hlog.eventually_ge_atTop b] with n h1 h2
      exact le_min h1 h2
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hk.eventually threshold_two_pow, (hg.comp hk).eventually_ge_atTop 2,
    (hg.comp hr).eventually_ge_atTop (2*log (2*a+1)), eventually_ge_atTop 2,
    hk.eventually_ge_atTop 1] with n h hv hu hn hk1 G m hG
  simp only [Function.comp_apply] at hv hu
  set r := ⌈a*log n⌉₊
  set k := min r (Nat.log 2 n)
  have hkr : k ≤ r := min_le_left _ _
  have k0 : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have r0 : (1:ℝ) ≤ r := k0.trans (by exact_mod_cast hkr)
  have hrk : (r:ℝ) ≤ (2*a+1)*k := by
    rcases min_choice r (Nat.log 2 n) with e | e
    · have : (r:ℝ) = k := by exact_mod_cast e.symm
      rw [this]; nlinarith
    · have e' : (k:ℝ) = Nat.log 2 n := by exact_mod_cast e
      have h1 : log (n:ℝ) ≤ k+1 := by
        have h2 : (n:ℝ) ≤ 2^(Nat.log 2 n+1) := by
          exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two n).le
        have h3 := log_le_log (by positivity) h2
        rw [log_pow] at h3
        push_cast at h3
        rw [← e'] at h3
        nlinarith [log_two_lt_d9, log_two_gt_d9]
      have h4 : (r:ℝ) < a*log n+1 :=
        Nat.ceil_lt_add_one (mul_nonneg ha.le (log_natCast_nonneg n))
      nlinarith
  have hvu : log (k:ℝ) ≤ log r := log_le_log (by linarith) (by exact_mod_cast hkr)
  have huv : log (r:ℝ) ≤ 2*log k := by
    have h1 := log_le_log (by linarith) hrk
    rw [log_mul (by positivity) (by positivity)] at h1
    linarith
  have hlv : 0 < log (log (k:ℝ)) := log_pos (by linarith)
  have hll : log (log (k:ℝ)) ≤ log (log r) := log_le_log (by linarith) hvu
  have hm : threshold (2^k) k ≤ m := by
    have h1 : 2^k ≤ n := (Nat.pow_le_pow_right two_pos (min_le_right _ _)).trans
      (Nat.pow_log_le_self 2 (by omega))
    exact (threshold_mono_vertices h1).trans ((threshold_mono_order hkr).trans
      (threshold_le_iff.mpr ⟨G, locallyRamsey_iff.mp hG⟩))
  have hlm : log (threshold (2^k) k : ℝ) ≤ log m := by
    rcases Nat.eq_zero_or_pos (threshold (2^k) k) with e | e
    · rw [e]; simpa using log_natCast_nonneg m
    · exact log_le_log (by exact_mod_cast e) (by exact_mod_cast hm)
  refine le_trans ?_ (h.trans hlm)
  have hsq : log (r:ℝ)^2 ≤ 4*log (k:ℝ)^2 := by nlinarith
  calc
    _ ≤ 4*log (k:ℝ)^2/(16*10^8*log (log k)) := by gcongr
    _ = _ := by field_simp; norm_num

/-- The bound of the written proof, for a target order `⌈a log n⌉`. -/
theorem lower_bound {a : ℝ} (ha : 0 < a) : ∀ᶠ n : ℕ in atTop,
    ∀ (G : SimpleGraph (Fin n)) (m : ℕ), LocallyRamsey G m ⌈a*log n⌉₊ →
      log ⌈a*log n⌉₊^(3/2:ℝ)/(32*√(log (log ⌈a*log n⌉₊))) ≤ log m := by
  have hg : Tendsto (fun n : ℕ => log (⌈a*log n⌉₊ : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_order ha))
  have hs := isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/(5*10^7)^2 by norm_num)
  filter_upwards [lower_bound_strong ha, hg.eventually hs, hg.eventually_ge_atTop 3]
    with n h hb hu G m hG
  refine le_trans ?_ (h G m hG)
  set u := log (⌈a*log n⌉₊ : ℝ)
  have hL : 0 < log u := log_pos (by linarith)
  have u0 : 0 < u := by linarith
  simp only [id, norm_eq_abs, abs_of_pos hL, abs_of_pos u0] at hb
  have h1 : 5*10^7*√(log u) ≤ √u := by
    rw [show (5*10^7:ℝ) = √((5*10^7)^2) by rw [sqrt_sq (by norm_num)],
      ← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    linarith
  have he : u^(3/2:ℝ) = u*√u := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num, rpow_add u0, rpow_one, sqrt_eq_rpow]
  have sL := sqrt_pos.mpr hL
  have su := sqrt_pos.mpr u0
  have eL := mul_self_sqrt hL.le
  have eu := mul_self_sqrt u0.le
  rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    u*√u*(16*10^8*log u) = 32*u*√u*√(log u)*(5*10^7*√(log u)) := by
      linear_combination (-(16*10^8)*u*√u)*eL
    _ ≤ 32*u*√u*√(log u)*√u := by gcongr
    _ = u^2*(32*√(log u)) := by linear_combination (32*u*√(log u))*eu

/-- The threshold exceeds every fixed power of `log n`, for every fixed positive
constant in the target order. -/
theorem above_every_power {a : ℝ} (ha : 0 < a) (p : ℝ) : ∀ᶠ n : ℕ in atTop,
    ∀ (G : SimpleGraph (Fin n)) (m : ℕ), LocallyRamsey G m ⌈a*log n⌉₊ → log n^p < m := by
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => log (⌈a*log n⌉₊ : ℝ)) atTop atTop :=
    hg.comp (tendsto_order ha)
  have hs := isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/(32*10^8*(|p|+1)) by positivity)
  filter_upwards [lower_bound_strong ha, hu.eventually hs, hu.eventually_ge_atTop (|log a|+3),
    (tendsto_log_atTop.comp hg).eventually_ge_atTop 0, hg.eventually_ge_atTop 1]
    with n h hb hv hn hn1 G m hG
  have h1 := h G m hG
  simp only [Function.comp_apply] at hn
  have hll : log a+log (log n) ≤ log (⌈a*log n⌉₊ : ℝ) := by
    rw [← log_mul ha.ne' (by linarith)]
    exact log_le_log (by positivity) (Nat.le_ceil _)
  set u := log (⌈a*log n⌉₊ : ℝ)
  have hA := abs_nonneg (log a)
  have hA' := neg_abs_le (log a)
  have hL : 0 < log u := log_pos (by linarith)
  have u0 : 0 < u := by linarith
  simp only [id, norm_eq_abs, abs_of_pos hL, abs_of_pos u0] at hb
  have hP := abs_nonneg p
  have h2 : 2*(|p|+1)*u ≤ u^2/(16*10^8*log u) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 32*10^8*(|p|+1)*u*log u := by ring
      _ ≤ 32*10^8*(|p|+1)*u*(1/(32*10^8*(|p|+1))*u) := by gcongr
      _ = u^2 := by field_simp
  have h3 : p*log (log n) < log m := by
    have h4 : p*log (log n) ≤ |p| * log (log n) := mul_le_mul_of_nonneg_right (le_abs_self p) hn
    have h5 : |p| * log (log n) ≤ |p| * (2*u) := mul_le_mul_of_nonneg_left (by linarith) hP
    nlinarith
  have m0 : (0:ℝ) < m := by
    rcases Nat.eq_zero_or_pos m with e | e
    · rw [e, Nat.cast_zero, log_zero] at h1
      have : 0 < 2*(|p|+1)*u := by positivity
      linarith
    · exact_mod_cast e
  rw [rpow_def_of_pos (by linarith), mul_comm, ← lt_log_iff_exp_lt m0]
  exact h3

theorem clog_eq_order (n : ℕ) : Nat.clog 2 n = ⌈(log 2)⁻¹*log n⌉₊ := by
  rw [← target_eq_clog, target, logb, div_eq_inv_mul]

/-- Both bounds of the paper on the least order `m(n)` of a local set. -/
theorem threshold_bounds {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    log (Nat.clog 2 n)^(3/2:ℝ)/(32*√(log (log (Nat.clog 2 n)))) ≤
        log (threshold n (Nat.clog 2 n)) ∧
      logb 2 (threshold n (Nat.clog 2 n)) ≤ (65/24+ε)*logb 2 (Nat.clog 2 n)^2 := by
  have ha : 0 < (log 2)⁻¹ := inv_pos.mpr (log_pos one_lt_two)
  filter_upwards [lower_bound ha, exists_locallyRamsey hε] with n h ⟨G, m, m0, hm, hG⟩
  constructor
  · obtain ⟨H, hH⟩ := exists_graph_at_threshold n (Nat.clog 2 n)
    rw [← clog_eq_order] at h
    exact h H _ (locallyRamsey_iff.mpr hH)
  · refine le_trans ?_ hm
    have h1 := threshold_le_iff.mpr ⟨G, locallyRamsey_iff.mp hG⟩
    rcases Nat.eq_zero_or_pos (threshold n (Nat.clog 2 n)) with e | e
    · rw [e, Nat.cast_zero, logb_zero]
      exact logb_nonneg one_lt_two (by exact_mod_cast m0)
    · exact logb_le_logb_of_le one_lt_two (by exact_mod_cast e) (by exact_mod_cast h1)

/-- The fixed-power question of Alon, Bucić and Sudakov. For every `p`, no graph on
`n` large vertices has a clique and an independent set of order `⌈log₂ n⌉` in every
`⌈(log₂ n)^p⌉` vertices. -/
theorem fixed_power (p : ℝ) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    ¬ LocallyRamsey G ⌈logb 2 n^p⌉₊ (Nat.clog 2 n) := by
  have ha : 0 < (log 2)⁻¹ := inv_pos.mpr (log_pos one_lt_two)
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [above_every_power ha (|p|+1), hg.eventually_ge_atTop (2^(|p|+1)*2),
    hg.eventually_ge_atTop 2] with n h hn hn2 G hG
  rw [← clog_eq_order] at h
  have h1 := h G _ hG
  have l2 : 1/2 < log 2 := by linarith [log_two_gt_d9]
  have hb1 : 1 ≤ logb 2 (n:ℝ) := by
    rw [logb, le_div_iff₀ (by linarith)]; linarith [log_two_lt_d9]
  have hb2 : logb 2 (n:ℝ) ≤ 2*log n := by
    rw [logb, div_le_iff₀ (by linarith)]; nlinarith
  have hP := abs_nonneg p
  have h2 : logb 2 (n:ℝ)^p ≤ 2^(|p|+1)*log n^|p| := calc
    _ ≤ logb 2 (n:ℝ)^|p| := rpow_le_rpow_of_exponent_le hb1 (le_abs_self p)
    _ ≤ (2*log n)^|p| := rpow_le_rpow (by linarith) hb2 hP
    _ = 2^|p| * log n^|p| := mul_rpow two_pos.le (by linarith)
    _ ≤ _ := by gcongr <;> linarith
  have h3 : 1 ≤ log (n:ℝ)^|p| := one_le_rpow (by linarith) hP
  have h4 : (1:ℝ) ≤ 2^(|p|+1) := one_le_rpow one_le_two (by linarith)
  have h5 := Nat.ceil_lt_add_one (show 0 ≤ logb 2 (n:ℝ)^p by positivity)
  rw [rpow_add (by linarith), rpow_one] at h1
  have h6 : (1:ℝ) ≤ 2^(|p|+1)*log n^|p| := one_le_mul_of_one_le_of_one_le h4 h3
  nlinarith [mul_le_mul_of_nonneg_left hn (zero_le_one.trans h3)]

/-- The power-100 question of Alon and Sudakov, with natural logarithms. -/
theorem power_hundred : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    ¬ LocallyRamsey G ⌈log n^100⌉₊ ⌈log n⌉₊ := by
  have hg : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [above_every_power one_pos 101, hg.eventually_ge_atTop 2] with n h hn G hG
  rw [one_mul] at h
  have h1 := h G _ hG
  have h2 : (1:ℝ) ≤ log n^100 := one_le_pow₀ (by linarith)
  have h3 := Nat.ceil_lt_add_one (show 0 ≤ log (n:ℝ)^100 by positivity)
  rw [show (101:ℝ) = (101:ℕ) by norm_num, rpow_natCast, pow_succ] at h1
  nlinarith

end LocRam
