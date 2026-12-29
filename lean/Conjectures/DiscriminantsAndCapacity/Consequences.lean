import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Conjectures.DiscriminantsAndCapacity.LowerBound
import Conjectures.DiscriminantsAndCapacity.UpperBound

/-!
# Discs, stars, the maximum `n`-th diameter and the approximants of the capacity

The remaining statements of the written proof: the capacity is the limit of the diameters `d_n`,
Theorem 1 is an equality for discs, the constant `16` cannot be replaced by a number below `4`,
the bounds for the maximum `n`-th diameter, the remarks on the misprint, and the consequence for
Pommerenke's approximants of the capacity.
-/

open Finset Filter Topology
open scoped Pointwise

namespace DiscriminantsAndCapacity

noncomputable section

/-! ### The capacity as a limit -/

/-- `d_{n+1}(E) ≤ d_n(E)`. -/
theorem diameter_succ_le {E : Set ℂ} (hE : IsCompact E) {n : ℕ} (hn : 2 ≤ n) :
    diameter E (n + 1) ≤ diameter E n := by
  rcases (discriminant_nonneg E (n + 1)).eq_or_lt with h0 | hpos
  · have hexp : 1 / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1)) ≠ 0 := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      push_cast
      rw [add_sub_cancel_right]
      positivity
    have : diameter E (n + 1) = 0 := by
      unfold diameter
      rw [← h0, Real.zero_rpow hexp]
    rw [this]; exact diameter_nonneg E n
  have hne : E.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    exact absurd (discriminant_le (E := ∅) le_rfl fun w hw => absurd (hw 0) (by simp))
      (not_le.2 hpos)
  obtain ⟨y, hy, hmax⟩ := exists_pairProduct_eq hE hne (n + 1)
  have hsplit : ∀ i : Fin (n + 1), discriminant E (n + 1) =
      (∏ k, ‖y i - y (i.succAbove k)‖) ^ 2 * pairProduct (fun k => y (i.succAbove k)) := by
    intro i
    rw [← pairProduct_insertNth, ← hmax]
    congr 1
    exact (Fin.insertNth_self_removeNth i y).symm
  have hprod : discriminant E (n + 1) ^ (n + 1) = discriminant E (n + 1) ^ 2 *
      ∏ i : Fin (n + 1), pairProduct (fun k => y (i.succAbove k)) := by
    have h1 : ∏ _i : Fin (n + 1), discriminant E (n + 1) = discriminant E (n + 1) ^ (n + 1) := by
      simp
    rw [← h1, Finset.prod_congr rfl fun i _ => hsplit i, Finset.prod_mul_distrib, Finset.prod_pow]
    congr 2
    rw [← hmax]
    exact (Finset.prod_congr rfl fun i _ => (prod_erase_eq i y).symm)
  have h2 : discriminant E (n + 1) ^ (n - 1) ≤ discriminant E n ^ (n + 1) := by
    have h3 : discriminant E (n + 1) ^ (n + 1) =
        discriminant E (n + 1) ^ 2 * discriminant E (n + 1) ^ (n - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [h3] at hprod
    rw [mul_left_cancel₀ (by positivity) hprod]
    calc _ ≤ ∏ _i : Fin (n + 1), discriminant E n :=
          Finset.prod_le_prod₀ (fun _ _ => pairProduct_nonneg _)
            fun i _ => pairProduct_le hE _ fun k => hy _
      _ = _ := by simp
  rw [← diameter_pow E hn, ← diameter_pow E (n := n + 1) (by omega), ← pow_mul, ← pow_mul] at h2
  rw [show (n + 1) * (n + 1 - 1) * (n - 1) = n * (n - 1) * (n + 1) by
    rw [Nat.add_sub_cancel]; ring] at h2
  refine le_of_pow_le_pow_left₀ ?_ (diameter_nonneg E n) h2
  exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)

/-- The capacity is the limit of the diameters `d_n(E)`, so it is the transfinite diameter. -/
theorem tendsto_diameter {E : Set ℂ} (hE : IsCompact E) :
    Tendsto (diameter E) atTop (𝓝 (capacity E)) := by
  have hanti : ∀ {a b : ℕ}, 2 ≤ a → a ≤ b → diameter E b ≤ diameter E a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih => exact (diameter_succ_le hE (ha.trans hb)).trans ih
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact ha.trans_le (capacity_le_diameter E hn)
  · intro a ha
    obtain ⟨N, hN, hlt⟩ := exists_diameter_lt E ha
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hanti hN hn).trans_lt hlt

/-! ### Discs -/

lemma pairProduct_add {n : ℕ} (a : ℂ) (w : Fin n → ℂ) :
    pairProduct (fun i => a + w i) = pairProduct w := by
  simp [pairProduct]

/-- Theorem 1 is an equality for closed discs: `Δ_n = n ^ n * r ^ (n (n - 1))`. -/
theorem discriminant_closedBall (a : ℂ) {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    discriminant (Metric.closedBall a r) n = (n : ℝ) ^ n * r ^ (n * (n - 1)) := by
  apply le_antisymm
  · refine discriminant_le (by positivity) fun w hw => ?_
    have hw' : pairProduct w = pairProduct fun i => w i - a := by
      rw [← pairProduct_add a fun i => w i - a]; simp
    rw [hw', pairProduct_eq_vandermonde, ← Matrix.det_transpose]
    refine (norm_det_sq_le_of_le _ (fun k : Fin n => n * r ^ (2 * (k : ℕ))) fun k => ?_).trans
      (le_of_eq ?_)
    · calc _ ≤ ∑ _j : Fin n, r ^ (2 * (k : ℕ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Matrix.transpose_apply, Matrix.vandermonde_apply, norm_pow, ← pow_mul, mul_comm]
            exact pow_le_pow_left₀ (norm_nonneg _) (by
              have := hw j
              rwa [mem_closedBall_iff_norm] at this) _
        _ = _ := by simp
    · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun k => k) n, mul_comm 2, Finset.sum_range_id_mul_two]
      simp
  · obtain ⟨c, hc, -, hcp⟩ := pairProduct_roots hn
    have h := pairProduct_le (isCompact_closedBall a r) (fun i => a + (r : ℂ) * c i) fun i => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, hc, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr]
    rw [pairProduct_add a fun i => (r : ℂ) * c i, pairProduct_smul, hcp, Complex.norm_real,
      Real.norm_of_nonneg hr] at h
    linarith

/-- The capacity of a closed disc is its radius. -/
theorem capacity_closedBall (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    capacity (Metric.closedBall a r) = r := by
  apply le_antisymm
  · have h := capacity_pow_le_of_monic (isCompact_closedBall a r) (Polynomial.monic_X_sub_C a) hr
      (fun z hz => by simpa [dist_eq_norm] using hz) ⟨a, Metric.mem_closedBall_self hr⟩
    simpa using h
  · refine le_csInf ⟨_, 2, le_rfl, rfl⟩ ?_
    rintro x ⟨n, hn, rfl⟩
    have h1 := diameter_pow (Metric.closedBall a r) hn
    rw [discriminant_closedBall a hr (by omega)] at h1
    refine le_of_pow_le_pow_left₀ (Nat.mul_ne_zero (by omega) (by omega) : n * (n - 1) ≠ 0)
      (diameter_nonneg _ _) ?_
    rw [h1]
    refine le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_)
    exact_mod_cast (by omega : 1 ≤ n)

/-! ### The normalization `capacity E = 1` -/

/-- Theorem 1 in terms of `d_n`: if `capacity E = 1`, then `d_n(E) ^ (n - 1) ≥ n`. -/
theorem le_diameter_pow {E : Set ℂ} (hE : IsCompact E) (hκ : capacity E = 1) {n : ℕ}
    (hn : 2 ≤ n) : (n : ℝ) ≤ diameter E n ^ (n - 1) := by
  have h := theorem_one hE hn
  rw [hκ, one_pow, mul_one, ← diameter_pow E hn, mul_comm n, pow_mul] at h
  exact le_of_pow_le_pow_left₀ (by omega) (pow_nonneg (diameter_nonneg _ _) _) h

/-- Theorem 2 in terms of `d_n`: if `E` is connected and `capacity E = 1`, then
`d_n(E) ^ (n - 1) ≤ 16 n`. -/
theorem diameter_pow_le {E : Set ℂ} (hE : IsCompact E) (hEc : IsConnected E)
    (hκ : capacity E = 1) {n : ℕ} (hn : 2 ≤ n) : diameter E n ^ (n - 1) ≤ 16 * n := by
  have h := theorem_two hE hEc hn
  rw [hκ, one_pow, mul_one, ← diameter_pow E hn, mul_comm n, pow_mul, ← mul_pow] at h
  exact le_of_pow_le_pow_left₀ (by omega) (by positivity) h

/-- The first inequality as printed in Problem 7.1, `d_n(E) ≥ n ^ (2 / (n - 1))`, is false for the
closed unit disc and every `n ≥ 2`. -/
theorem printed_lower_false {n : ℕ} (hn : 2 ≤ n) :
    diameter (Metric.closedBall 0 1) n < (n : ℝ) ^ (2 / ((n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have h : diameter (Metric.closedBall 0 1) n = (n : ℝ) ^ (1 / ((n : ℝ) - 1)) := by
    unfold diameter
    rw [discriminant_closedBall 0 zero_le_one (by omega), one_pow, mul_one, ← Real.rpow_natCast,
      ← Real.rpow_mul hn0.le]
    congr 1; field_simp
  rw [h]
  exact Real.rpow_lt_rpow_of_exponent_lt hn1 (div_lt_div_of_pos_right (by norm_num) h1)

/-- The second inequality as printed in Problem 7.1, `d_n(E) ^ ((n - 1) / 2) ≤ K n`, holds with
`K = 4` for connected sets of capacity `1`. -/
theorem printed_upper {E : Set ℂ} (hE : IsCompact E) (hEc : IsConnected E)
    (hκ : capacity E = 1) {n : ℕ} (hn : 2 ≤ n) :
    diameter E n ^ (((n : ℝ) - 1) / 2) ≤ 4 * n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h := diameter_pow_le hE hEc hκ hn
  have h1 : (diameter E n ^ (((n : ℝ) - 1) / 2)) ^ 2 = diameter E n ^ (n - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (diameter_nonneg _ _), ← Real.rpow_natCast,
      Nat.cast_sub (by omega)]
    congr 1; push_cast; ring
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [h1]
  nlinarith

/-! ### Scaling -/

lemma discriminant_smul (E : Set ℂ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    discriminant ((fun z : ℂ => (t : ℂ) * z) '' E) n = t ^ (n * (n - 1)) * discriminant E n := by
  have hset : {x : ℝ | ∃ w : Fin n → ℂ, (∀ i, w i ∈ (fun z : ℂ => (t : ℂ) * z) '' E) ∧
      x = pairProduct w} = t ^ (n * (n - 1)) •
      {x : ℝ | ∃ w : Fin n → ℂ, (∀ i, w i ∈ E) ∧ x = pairProduct w} := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      choose v hv hvw using hw
      refine ⟨pairProduct v, ⟨v, hv, rfl⟩, ?_⟩
      have : w = fun i => (t : ℂ) * v i := funext fun i => (hvw i).symm
      rw [this, pairProduct_smul, Complex.norm_real, Real.norm_of_nonneg ht]
      rfl
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨fun i => (t : ℂ) * v i, fun i => ⟨_, hv i, rfl⟩, ?_⟩
      rw [pairProduct_smul, Complex.norm_real, Real.norm_of_nonneg ht]
      rfl
  unfold discriminant
  rw [hset, Real.sSup_smul_of_nonneg (by positivity), smul_eq_mul]

lemma diameter_smul (E : Set ℂ) {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 2 ≤ n) :
    diameter ((fun z : ℂ => (t : ℂ) * z) '' E) n = t * diameter E n := by
  have h0 : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine (pow_left_inj₀ (diameter_nonneg _ _) (mul_nonneg ht (diameter_nonneg _ _)) h0).1 ?_
  rw [diameter_pow _ hn, mul_pow, diameter_pow _ hn, discriminant_smul E ht]

/-- `capacity (t E) = t * capacity E` for `t ≥ 0`. -/
theorem capacity_smul (E : Set ℂ) {t : ℝ} (ht : 0 ≤ t) :
    capacity ((fun z : ℂ => (t : ℂ) * z) '' E) = t * capacity E := by
  have hset : {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = diameter ((fun z : ℂ => (t : ℂ) * z) '' E) n} =
      t • {x : ℝ | ∃ n : ℕ, 2 ≤ n ∧ x = diameter E n} := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨_, ⟨n, hn, rfl⟩, (diameter_smul E ht hn).symm⟩
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨n, hn, (diameter_smul E ht hn).symm⟩
  unfold capacity
  rw [hset, Real.sInf_smul_of_nonneg ht, smul_eq_mul]

/-! ### Pommerenke's stars -/

/-- The star of all `z` with `z ^ n ∈ [0, 4]`. -/
def star (n : ℕ) : Set ℂ := {z | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 4 ∧ z ^ n = t}

lemma isCompact_star {n : ℕ} (hn : 1 ≤ n) : IsCompact (star n) := by
  have h : star n = (fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Set.Icc 0 4) := by
    ext z
    constructor
    · rintro ⟨t, h0, h4, h⟩
      exact ⟨t, ⟨h0, h4⟩, h.symm⟩
    · rintro ⟨t, ⟨h0, h4⟩, h⟩
      exact ⟨t, h0, h4, h.symm⟩
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [h]
    exact ((isCompact_Icc.image Complex.continuous_ofReal).isClosed).preimage (continuous_pow n)
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 4)).subset ?_
    rintro z ⟨t, h0, h4, h⟩
    rw [mem_closedBall_zero_iff]
    by_contra hz
    push Not at hz
    have h1 : ‖z‖ ≤ ‖z‖ ^ n := le_self_pow₀ (by linarith) (by omega)
    rw [← norm_pow, h, Complex.norm_real, Real.norm_of_nonneg h0] at h1
    linarith

lemma isConnected_star {n : ℕ} (hn : 1 ≤ n) : IsConnected (star n) := by
  have h0 : (0 : ℂ) ∈ star n := ⟨0, le_rfl, by norm_num, by simp [show n ≠ 0 by omega]⟩
  have hs : StarConvex ℝ (0 : ℂ) (star n) := by
    rw [starConvex_zero_iff]
    rintro z ⟨t, ht0, ht4, ht⟩ a ha0 ha1
    refine ⟨a ^ n * t, by positivity, ?_, ?_⟩
    · calc a ^ n * t ≤ 1 * t := mul_le_mul_of_nonneg_right (pow_le_one₀ ha0 ha1) ht0
        _ ≤ 4 := by linarith
    · rw [Complex.real_smul, mul_pow, ht]; push_cast; rfl
  exact (hs.isPathConnected h0).isConnected

/-- The iterates of `t ↦ (t - 2) ^ 2`, which maps `[0, 4]` to itself. -/
private lemma exists_small_polynomial {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∃ p : Polynomial ℂ, p.Monic ∧ p.natDegree = n * 2 ^ j ∧
      ∀ z ∈ star n, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 4 ∧ p.eval z = t := by
  induction j with
  | zero => exact ⟨Polynomial.X ^ n, Polynomial.monic_X_pow n, by simp,
      fun z hz => by simpa [star] using hz⟩
  | succ j ih =>
    obtain ⟨p, hp, hd, hs⟩ := ih
    have hpos : 0 < n * 2 ^ j := by positivity
    have hdeg : (Polynomial.C (2 : ℂ)).degree < p.degree :=
      Polynomial.degree_C_le.trans_lt (Polynomial.natDegree_pos_iff_degree_pos.1 (hd ▸ hpos))
    have hm : (p - Polynomial.C 2).Monic := hp.sub_of_left hdeg
    refine ⟨(p - Polynomial.C 2) ^ 2, hm.pow 2, ?_, fun z hz => ?_⟩
    · rw [hm.natDegree_pow, Polynomial.natDegree_sub_C, hd]; ring
    · obtain ⟨t, h0, h4, h⟩ := hs z hz
      exact ⟨(t - 2) ^ 2, by positivity, by nlinarith, by simp [h]⟩

lemma capacity_star_le {n : ℕ} (hn : 1 ≤ n) : capacity (star n) ≤ 1 := by
  by_contra hcon
  push Not at hcon
  have h : ∀ j : ℕ, capacity (star n) ^ (n * 2 ^ j) ≤ 4 := by
    intro j
    obtain ⟨p, hp, hd, hs⟩ := exists_small_polynomial hn j
    rw [← hd]
    refine capacity_pow_le_of_monic (isCompact_star hn) hp (by norm_num) (fun z hz => ?_)
      (isConnected_star hn).nonempty
    obtain ⟨t, h0, h4, ht⟩ := hs z hz
    rwa [ht, Complex.norm_real, Real.norm_of_nonneg h0]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt 4 hcon
  have h1 : N ≤ n * 2 ^ N := (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ hn)
  exact absurd ((pow_le_pow_right₀ hcon.le h1).trans (h N)) (not_le.2 hN)

lemma le_discriminant_star {n : ℕ} (hn : 1 ≤ n) :
    4 ^ (n - 1) * (n : ℝ) ^ n ≤ discriminant (star n) n := by
  obtain ⟨c, -, hcn, hcp⟩ := pairProduct_roots hn
  set s : ℝ := (4 : ℝ) ^ ((n : ℝ)⁻¹) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsn : s ^ n = 4 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have h := pairProduct_le (isCompact_star hn) (fun i => (s : ℂ) * c i) fun i =>
    ⟨4, by norm_num, le_rfl, by rw [mul_pow, hcn, mul_one, ← Complex.ofReal_pow, hsn]⟩
  rwa [pairProduct_smul, hcp, Complex.norm_real, Real.norm_of_nonneg hs0, pow_mul, hsn] at h

/-- **Pommerenke's examples.** For every `n ≥ 2` there is a connected compact set with capacity `1`
and `Δ_n(E) ≥ 4 ^ (n - 1) * n ^ n`. -/
theorem exists_connected_large {n : ℕ} (hn : 2 ≤ n) :
    ∃ E : Set ℂ, IsCompact E ∧ IsConnected E ∧ capacity E = 1 ∧
      4 ^ (n - 1) * (n : ℝ) ^ n ≤ discriminant E n := by
  have hn1 : 1 ≤ n := by omega
  have hΔ := le_discriminant_star hn1
  have hκ : 0 < capacity (star n) := by
    refine lt_of_le_of_ne (capacity_nonneg _) fun h => ?_
    have h2 := theorem_two (isCompact_star hn1) (isConnected_star hn1) hn
    rw [← h, zero_pow (Nat.mul_ne_zero (by omega) (by omega)), mul_zero] at h2
    have : (0 : ℝ) < 4 ^ (n - 1) * (n : ℝ) ^ n := by
      have : (0 : ℝ) < n := by exact_mod_cast hn1
      positivity
    linarith
  set t := (capacity (star n))⁻¹ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 1 ≤ t := (one_le_inv₀ hκ).2 (capacity_star_le hn1)
  have hcont : Continuous fun z : ℂ => (t : ℂ) * z := continuous_const.mul continuous_id
  refine ⟨_, (isCompact_star hn1).image hcont, (isConnected_star hn1).image _ hcont.continuousOn,
    ?_, ?_⟩
  · rw [capacity_smul _ ht0, ht, inv_mul_cancel₀ hκ.ne']
  · rw [discriminant_smul _ ht0]
    exact hΔ.trans (le_mul_of_one_le_left (discriminant_nonneg _ _) (one_le_pow₀ ht1))

/-- The constant `16` in Theorem 2 cannot be replaced by a number `c < 4`. -/
theorem constant_ge_four {c : ℝ}
    (h : ∀ E : Set ℂ, IsCompact E → IsConnected E → ∀ n : ℕ, 2 ≤ n →
      discriminant E n ≤ c ^ n * (n : ℝ) ^ n * capacity E ^ (n * (n - 1))) : 4 ≤ c := by
  by_contra hcon
  push Not at hcon
  have key : ∀ n : ℕ, 2 ≤ n → (4 : ℝ) ^ n ≤ 4 * |c| ^ n := by
    intro n hn
    obtain ⟨E, hE, hEc, hκ, hΔ⟩ := exists_connected_large hn
    have h1 := hΔ.trans (h E hE hEc n hn)
    rw [hκ, one_pow, mul_one] at h1
    have hn0 : (0 : ℝ) < (n : ℝ) ^ n := by
      have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have h2 := le_of_mul_le_mul_right h1 hn0
    have h3 : (4 : ℝ) ^ n = 4 * 4 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    have h4 : c ^ n ≤ |c| ^ n := by rw [← abs_pow]; exact le_abs_self _
    linarith
  -- `c` is not negative, by the case `n = 3`
  have hc0 : 0 ≤ c := by
    by_contra hneg
    push Not at hneg
    obtain ⟨E, hE, hEc, hκ, hΔ⟩ := exists_connected_large (n := 3) (by norm_num)
    have h1 := hΔ.trans (h E hE hEc 3 (by norm_num))
    rw [hκ, one_pow, mul_one] at h1
    have h2 : c ^ 3 < 0 := Odd.pow_neg (by decide) hneg
    norm_num at h1
    linarith
  rw [abs_of_nonneg hc0] at key
  have hq : Tendsto (fun n : ℕ => 4 * (c / 4) ^ n) atTop (𝓝 (4 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by norm_num)).2 hcon)).const_mul 4
  rw [mul_zero] at hq
  have : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto hq (Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩)
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact key n hn
  linarith

/-! ### The maximum `n`-th diameter -/

/-- `D_n`, the supremum of `d_n(E)` over the connected compact sets of capacity `1`. -/
def maxDiameter (n : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ E : Set ℂ, IsCompact E ∧ IsConnected E ∧ capacity E = 1 ∧ x = diameter E n}

/-- The bounds `4 ^ (1/n) * n ^ (1/(n-1)) ≤ D_n ≤ (16 n) ^ (1/(n-1))`. -/
theorem maxDiameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    (4 : ℝ) ^ (1 / (n : ℝ)) * (n : ℝ) ^ (1 / ((n : ℝ) - 1)) ≤ maxDiameter n ∧
      maxDiameter n ≤ (16 * n : ℝ) ^ (1 / ((n : ℝ) - 1)) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : (0 : ℝ) < n - 1 := by linarith
  have hup : ∀ E : Set ℂ, IsCompact E → IsConnected E → capacity E = 1 →
      diameter E n ≤ (16 * n : ℝ) ^ (1 / ((n : ℝ) - 1)) := by
    intro E hE hEc hκ
    have h := diameter_pow_le hE hEc hκ hn
    have h2 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [one_div, ← h2]
    calc diameter E n = (diameter E n ^ (n - 1)) ^ (((n - 1 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (diameter_nonneg _ _) (by omega)).symm
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (diameter_nonneg _ _) _) h (by positivity)
  obtain ⟨E, hE, hEc, hκ, hΔ⟩ := exists_connected_large hn
  constructor
  · refine le_trans ?_ (le_csSup ⟨(16 * n : ℝ) ^ (1 / ((n : ℝ) - 1)), ?_⟩ ⟨E, hE, hEc, hκ, rfl⟩)
    · unfold diameter
      refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) hΔ (by positivity))
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hn0.le, Nat.cast_sub (by omega),
        Nat.cast_one]
      congr 2 <;> field_simp
    · rintro x ⟨E, hE, hEc, hκ, rfl⟩
      exact hup E hE hEc hκ
  · refine csSup_le ⟨_, E, hE, hEc, hκ, rfl⟩ ?_
    rintro x ⟨E, hE, hEc, hκ, rfl⟩
    exact hup E hE hEc hκ

/-! ### Pommerenke's approximants of the capacity -/

/-- `κ_n(E) = ((1/n) Δ_n(E) ^ (1/n)) ^ (1/(n-1))`. -/
def approximant (E : Set ℂ) (n : ℕ) : ℝ :=
  (1 / (n : ℝ) * discriminant E n ^ (1 / (n : ℝ))) ^ (1 / ((n : ℝ) - 1))

lemma approximant_nonneg (E : Set ℂ) (n : ℕ) : 0 ≤ approximant E n :=
  Real.rpow_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (discriminant_nonneg _ _) _)) _

lemma approximant_pow (E : Set ℂ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ n * approximant E n ^ (n * (n - 1)) = discriminant E n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h2 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  unfold approximant
  rw [h2, one_div ((n - 1 : ℕ) : ℝ), mul_comm n, pow_mul, Real.rpow_inv_natCast_pow
    (mul_nonneg (by positivity) (Real.rpow_nonneg (discriminant_nonneg _ _) _)) (by omega),
    mul_pow, one_div (n : ℝ), Real.rpow_inv_natCast_pow (discriminant_nonneg _ _) (by omega),
    ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn0, one_pow, one_mul]

/-- `capacity E ≤ κ_n(E)` for every compact set. -/
theorem capacity_le_approximant {E : Set ℂ} (hE : IsCompact E) {n : ℕ} (hn : 2 ≤ n) :
    capacity E ≤ approximant E n := by
  have h := theorem_one hE hn
  rw [← approximant_pow E hn] at h
  have hn0 : (0 : ℝ) < (n : ℝ) ^ n := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact le_of_pow_le_pow_left₀ (Nat.mul_ne_zero (by omega) (by omega)) (approximant_nonneg E n)
    (le_of_mul_le_mul_left h hn0)

/-- `16 ^ (-1/(n-1)) * κ_n(E) ≤ capacity E` for every connected compact set. -/
theorem approximant_le {E : Set ℂ} (hE : IsCompact E) (hEc : IsConnected E) {n : ℕ}
    (hn : 2 ≤ n) : (16 : ℝ) ^ (-(1 / ((n : ℝ) - 1))) * approximant E n ≤ capacity E := by
  have h := theorem_two hE hEc hn
  rw [← approximant_pow E hn] at h
  have hn0 : (0 : ℝ) < (n : ℝ) ^ n := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have h3 : approximant E n ^ (n * (n - 1)) ≤ 16 ^ n * capacity E ^ (n * (n - 1)) := by
    refine le_of_mul_le_mul_left (le_trans h (le_of_eq (by ring))) hn0
  have h2 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  refine le_of_pow_le_pow_left₀ (Nat.mul_ne_zero (by omega) (by omega) : n * (n - 1) ≠ 0)
    (capacity_nonneg E) ?_
  have h4 : ((16 : ℝ) ^ (-(1 / ((n : ℝ) - 1)))) ^ (n * (n - 1)) = (16 ^ n)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), inv_pow, mul_comm n, pow_mul, h2, one_div,
      Real.rpow_inv_natCast_pow (by norm_num) (by omega)]
  rw [mul_pow, h4, inv_mul_le_iff₀ (by positivity)]
  exact h3

/-- For every fixed connected compact set, `κ_n(E) = capacity E + O(1/n)`. -/
theorem approximant_sub_capacity_le {E : Set ℂ} (hE : IsCompact E) (hEc : IsConnected E) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → |approximant E n - capacity E| ≤ C / n := by
  refine ⟨30 * capacity E, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hκ := capacity_nonneg E
  have h1 := capacity_le_approximant hE hn
  have h2 := approximant_le hE hEc hn
  rw [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity)] at h2
  have h3 : (16 : ℝ) ^ (1 / ((n : ℝ) - 1)) ≤ 1 + 1 / ((n : ℝ) - 1) * 15 := by
    have h := rpow_one_add_le_one_add_mul_self (s := 15) (by norm_num)
      (p := 1 / ((n : ℝ) - 1)) (by
        have : (0 : ℝ) < n - 1 := by linarith
        positivity) ((div_le_one (by linarith)).2 (by linarith))
    norm_num at h ⊢
    exact h
  have h4 : 1 / ((n : ℝ) - 1) ≤ 2 / n := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  rw [abs_of_nonneg (by linarith)]
  calc approximant E n - capacity E ≤ (1 + 2 / n * 15) * capacity E - capacity E := by
        have : (16 : ℝ) ^ (1 / ((n : ℝ) - 1)) * capacity E ≤ (1 + 2 / n * 15) * capacity E :=
          mul_le_mul_of_nonneg_right (by linarith) hκ
        linarith
    _ = _ := by ring

end

end DiscriminantsAndCapacity
