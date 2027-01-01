import Conjectures.BerndtssonZeros.Sharp
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log

/-!
# Divergent series from the shells
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BerndtssonZeros

variable {n : ℕ} {K' : Set (Fin n → ℝ)}

/-- The sequence `1/(n (log₂ n + 1)²)`. -/
noncomputable def ls (m : ℕ) : ℝ := ((m : ℝ) * ((Nat.log 2 m : ℝ) + 1) ^ 2)⁻¹

lemma ls_nonneg (m : ℕ) : 0 ≤ ls m := by unfold ls; positivity

lemma ls_pos (j : ℕ) : 0 < ls (j + 1) := by unfold ls; positivity

lemma ls_anti ⦃m k : ℕ⦄ (hm : 0 < m) (h : m ≤ k) : ls k ≤ ls m := by
  have h1 : (Nat.log 2 m : ℝ) ≤ Nat.log 2 k := by exact_mod_cast Nat.log_mono_right h
  have h2 : (m : ℝ) ≤ k := by exact_mod_cast h
  unfold ls
  gcongr

lemma ls_pow (k : ℕ) : ls (2 ^ k) = ((2:ℝ) ^ k * ((k : ℝ) + 1) ^ 2)⁻¹ := by
  rw [ls, Nat.log_pow one_lt_two]; push_cast; rfl

/-- There is a sequence in `ℓ²` that is in no `ℓᵖ` with `p < 2`. -/
theorem exists_seq : ∃ κ : ℕ → ℝ, (∀ j, 0 < κ j) ∧ (Summable fun j => κ j ^ 2) ∧
    ∀ p : ℝ, 0 < p → p < 2 → ¬ Summable fun j => κ j ^ p := by
  refine ⟨fun j => √(ls (j + 1)), fun j => Real.sqrt_pos.2 (ls_pos j), ?_, fun p hp hp2 hs => ?_⟩
  · simp_rw [Real.sq_sqrt (ls_nonneg _)]
    refine (summable_nat_add_iff 1).2 ?_
    rw [← summable_condensed_iff_of_nonneg ls_nonneg ls_anti]
    have h : Summable fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    refine h.congr fun k => ?_
    rw [ls_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]; push_cast; rfl
  · have h1 : Summable fun m => ls m ^ (p / 2) := by
      refine (summable_nat_add_iff 1).1 (hs.congr fun j => ?_)
      change √(ls (j + 1)) ^ p = _
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (ls_nonneg _)]; congr 1; ring
    rw [← summable_condensed_iff_of_nonneg (fun m => Real.rpow_nonneg (ls_nonneg m) _)
      fun m k hm h => Real.rpow_le_rpow (ls_nonneg _) (ls_anti hm h) (by positivity)] at h1
    have t := h1.tendsto_atTop_zero
    set b : ℝ := 2 ^ (1 - p / 2) with hb
    have hb1 : 1 < b := Real.one_lt_rpow one_lt_two (by linarith)
    have t2 := (tendsto_pow_const_div_const_pow_of_one_lt 2 hb1).comp (tendsto_add_atTop_nat 1)
    have low : ∀ k : ℕ, b ^ k / ((k : ℝ) + 1) ^ 2 ≤ 2 ^ k * ls (2 ^ k) ^ (p / 2) := fun k => by
      have hk : (1:ℝ) ≤ (k:ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      have e1 : (2:ℝ) ^ k * ls (2 ^ k) ^ (p / 2) = b ^ k / (((k:ℝ) + 1) ^ 2) ^ (p / 2) := by
        rw [ls_pow, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity),
          hb, ← Real.rpow_natCast (2 ^ (1 - p / 2)), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast 2 k, ← Real.rpow_mul two_pos.le, mul_inv, ← mul_assoc,
          ← div_eq_mul_inv, ← div_eq_mul_inv, ← Real.rpow_sub two_pos]
        congr 2; ring
      rw [e1]
      gcongr
      exact (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hk) (by linarith : p / 2 ≤ 1)).trans
        (by rw [Real.rpow_one])
    have t3 : Tendsto (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2 / b ^ (k + 1)) * (b ^ k / ((k : ℝ) + 1) ^ 2))
        atTop (𝓝 (0 * 0)) :=
      t2.mul (squeeze_zero (fun k => by positivity) low t)
    have e : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2 / b ^ (k + 1)) * (b ^ k / ((k : ℝ) + 1) ^ 2) = b⁻¹ :=
      fun k => by
      have : 0 < b := by linarith
      rw [pow_succ b]; push_cast; field_simp
    simp_rw [e, mul_zero] at t3
    have := tendsto_nhds_unique t3 tendsto_const_nhds
    have : 0 < b⁻¹ := by positivity
    linarith

/-- The harmonic sequence. -/
lemma harmonic_seq : (∀ j : ℕ, 0 < 1 / ((j:ℝ) + 1)) ∧ (Summable fun j : ℕ => (1 / ((j:ℝ) + 1)) ^ 2) ∧
    ¬ Summable fun j : ℕ => 1 / ((j:ℝ) + 1) := by
  refine ⟨fun j => by positivity, ?_, fun h => ?_⟩
  · refine ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).congr fun k => ?_
    push_cast; rw [one_div, inv_pow]
  · refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (h.congr fun j => ?_))
    push_cast; rfl

/-- Divergence of the sum of powers of the densities. -/
lemma not_summable_shells {f : ℕ → ℝ} {κ : ℕ → ℝ} {c p : ℝ}
    (hκ : ∀ j, 0 < κ j) (hc : 0 < c) (hp : 0 < p) {k : ℕ → ℕ} (hk : StrictMono k)
    (h : ∀ j, c * κ j ≤ f (k j)) (hd : ¬ Summable fun j => κ j ^ p) :
    ¬ Summable fun k => f k ^ p := fun hs => hd <| by
  have h1 := (hs.comp_injective hk.injective).mul_left ((c ^ p)⁻¹)
  refine h1.of_nonneg_of_le (fun j => Real.rpow_nonneg (hκ j).le _) fun j => ?_
  rw [inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hc _), mul_comm,
    ← Real.mul_rpow hc.le (hκ j).le]
  have := hκ j
  exact Real.rpow_le_rpow (by positivity) (h j) hp.le

/-- The same for the parts `s_k` of the integral. -/
lemma tsum_shell_top {μ : Measure (Fin n → ℂ)} {t : ℝ → ℝ} {κ : ℕ → ℝ} {c p : ℝ}
    (hκ : ∀ j, 0 < κ j) (hc : 0 < c) (hp : 0 < p) {k : ℕ → ℕ} (hk : StrictMono k)
    (h : ∀ᶠ j in atTop, ENNReal.ofReal (c * κ j) ≤ shell μ K' t (k j))
    (hd : ¬ Summable fun j => κ j ^ p) : ∑' k, shell μ K' t k ^ p = ⊤ := by
  by_contra hne
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  refine hd ((summable_nat_add_iff J).1 ?_)
  have h1 : ∑' j, ENNReal.ofReal ((c * κ (j + J)) ^ p) ≤ ∑' k, shell μ K' t k ^ p := by
    refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun j => k (j + J)) (hk.injective.comp (add_left_injective J)) _)
    have := hκ (j + J)
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
    exact ENNReal.rpow_le_rpow (hJ _ (by omega)) hp.le
  have h2 := ENNReal.summable_toReal (ne_top_of_le_ne_top hne h1)
  refine (h2.mul_left ((c ^ p)⁻¹)).congr fun j => ?_
  have := hκ (j + J)
  rw [ENNReal.toReal_ofReal (by positivity), Real.mul_rpow hc.le this.le, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hc p).ne', one_mul]

/-- The shells are parts of the integral (1). -/
lemma tsum_shell_le {μ : Measure (Fin n → ℂ)} {t : ℝ → ℝ} (hK' : IsOpen K')
    (ht : MonotoneOn t (Ici 1)) : ∑' k, shell μ K' t k ≤ convIntegral μ K' t := by
  have hd : Pairwise (Function.onFun Disjoint fun k => shellSet K' t k) := by
    intro i j hij
    refine Set.disjoint_left.2 fun z h1 h2 => hij ?_
    have a := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (h1.2.1.trans_lt h2.2.2.1)
    have b := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (h2.2.1.trans_lt h1.2.2.1)
    omega
  have h1 : ∑' k, shell μ K' t k = ∫⁻ z in ⋃ k, shellSet K' t k, weight t z ∂μ :=
    (lintegral_iUnion (fun k => measurableSet_shell hK' ht k) hd _).symm
  rw [h1]
  refine lintegral_mono_set (iUnion_subset fun k z hz => ⟨hz.1, ?_, hz.2.2.2⟩)
  exact (one_le_pow₀ one_le_two).trans hz.2.1

/-- Divergence of `∑ |a|⁻ⁿ`. -/
lemma not_summable_points {E : Set (Fin n → ℝ)}
    (hfin : ∀ k : ℕ, {a ∈ E | 2 ^ k ≤ euc a ∧ euc a < 2 ^ (k + 1)}.Finite) {κ : ℕ → ℝ} {c : ℝ}
    (hκ : ∀ j, 0 < κ j) (hc : 0 < c) {k : ℕ → ℕ} (hk : StrictMono k)
    (h : ∀ j, c * κ j ≤ shellCount E (k j) / 2 ^ (k j * n)) (hd : ¬ Summable κ) :
    ¬ Summable fun a : E => (euc (a : Fin n → ℝ) ^ n)⁻¹ := by
  classical
  intro hs
  have hs' : Summable (E.indicator fun a => (euc a ^ n)⁻¹) := summable_subtype_iff_indicator.1 hs
  refine hd ?_
  have hnn : ∀ a, 0 ≤ E.indicator (fun a => (euc a ^ n)⁻¹) a := fun a =>
    indicator_nonneg (fun a _ => inv_nonneg.2 (pow_nonneg (euc_nonneg a) n)) a
  refine summable_of_sum_range_le (c := (∑' a, E.indicator (fun a => (euc a ^ n)⁻¹) a) * 2 ^ n / c)
    (fun j => (hκ j).le) fun J => ?_
  rw [le_div_iff₀ hc, ← div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ n)]
  have disj : (Finset.range J : Set ℕ).PairwiseDisjoint fun j => (hfin (k j)).toFinset := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 fun a h1 h2 => hij (hk.injective ?_)
    have h1' := ((hfin _).mem_toFinset.1 h1).2; have h2' := ((hfin _).mem_toFinset.1 h2).2
    have a := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (h1'.1.trans_lt h2'.2)
    have b := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 (h2'.1.trans_lt h1'.2)
    omega
  refine le_trans ?_ (hs'.sum_le_tsum ((Finset.range J).biUnion fun j => (hfin (k j)).toFinset)
    fun a _ => hnn a)
  rw [Finset.sum_biUnion disj, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : ((hfin (k j)).toFinset.card : ℝ) * (((2:ℝ) ^ (k j + 1)) ^ n)⁻¹ ≤
      ∑ a ∈ (hfin (k j)).toFinset, E.indicator (fun a => (euc a ^ n)⁻¹) a := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun a ha => ?_
    have h1 := (hfin _).mem_toFinset.1 ha
    rw [indicator_of_mem h1.1]
    have : 0 < euc a := lt_of_lt_of_le (by positivity) h1.2.1
    have := h1.2.2.le
    gcongr
  refine le_trans ?_ e
  rw [← Set.ncard_eq_toFinset_card _ (hfin _)]
  change _ ≤ (shellCount E (k j) : ℝ) * _
  calc κ j * c / 2 ^ n ≤ (shellCount E (k j) / 2 ^ (k j * n)) / 2 ^ n := by
        gcongr; rw [mul_comm]; exact h j
    _ = _ := by rw [← pow_mul, add_mul, one_mul, pow_add]; field_simp

end BerndtssonZeros
