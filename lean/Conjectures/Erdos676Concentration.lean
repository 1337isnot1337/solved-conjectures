import Conjectures.Erdos676SquareDensity
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.Periodic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Tactic

/-!
# Concentration and strong laws for hits at square moduli

Formalization of Theorem 2, Corollary 3 and Corollary 4 of
`results/erdos-676-square-density/proof.md`. The definitions `Hit`, `HitR` and `dens`, and the
counting lemmas for one base and for a pair of bases, come from `Conjectures.Erdos676SquareDensity`,
which proves Theorem 1.

* `erdos676_concentration` is Theorem 2: the estimate (2), with a constant that depends only on
  `a0`. `erdos676_concentration_cutoff` replaces the last error term by `Y ^ 4 / X`.
* `strong_law_uniformResidues` is Corollary 3 for every measure space with measurable, consistent
  and uniform residues modulo all `h ≥ 1` (`UniformResidues`).
* `ProfiniteInt` is the compact group of consistent residue families and `ProfiniteInt.haar` its
  normalized Haar measure. `ProfiniteInt.uniformResidues` shows that its reductions are uniform,
  and `erdos676_strong_law_profinite` is Corollary 3 for this model.
* `erdos676_metric` is Corollary 4, for Lebesgue almost every real number.

The second moment (`second_moment_uniform`) is the written estimate (7) with explicit constants.
The maximal inequality (`maximal_inequality`) uses dyadic blocks of bins (`dyadic_chain`). It is
applied to integers `1 ≤ n ≤ X`. Letting `X → ∞` gives the finite estimate for the residue tests
modulo a common multiple of the squares (`residue_maximal`), so no truncation is needed for the
residues themselves. Both corollaries follow from it by `strong_law_of_maximal`.
-/

open Filter Topology MeasureTheory
open Finset hiding dens
open Erdos676SquareDensity

noncomputable section
open scoped Classical

namespace Erdos676Concentration

/-! ### Pairs forced to have the same offset -/

/-- The bound `d_m / v ^ 2`, `v = l / gcd(m, l)`, for the probability of two truncated hits with a
common offset, `m < l`. It is zero unless `v ≤ R`. -/
def sameErr (w : ℕ → ℕ) (R m l : ℕ) : ℝ :=
  if m < l ∧ l / Nat.gcd m l ≤ R then dens w m / ((l / Nat.gcd m l : ℕ) : ℝ) ^ 2 else 0

lemma sameErr_nonneg (w : ℕ → ℕ) (R m l : ℕ) : 0 ≤ sameErr w R m l := by
  unfold sameErr; split_ifs
  · exact div_nonneg (dens_nonneg _ _) (by positivity)
  · exact le_rfl

/-- If both widths are at most `gcd(m, l) ^ 2`, two hits share their offset `b`, and
`(l / gcd(m, l)) ^ 2` divides the quotient at base `m`. -/
lemma hit_pair_common {w : ℕ → ℕ} {a0 n m l : ℕ} (hm : 0 < m)
    (hwm : w m ≤ (Nat.gcd m l) ^ 2) (hwl : w l ≤ (Nat.gcd m l) ^ 2)
    {a b : ℕ} (hn : n = a * m ^ 2 + b) (hb : b < w m) (h2 : Hit w a0 n l) :
    (l / Nat.gcd m l) ^ 2 ∣ a := by
  set g := Nat.gcd m l with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  set u := m / g with hu
  set v := l / g with hv
  have hmu : m = g * u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m l)).symm
  have hlv : l = g * v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)).symm
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hgpos
  obtain ⟨a', b', hn', -, hb'⟩ := h2
  have hbG : b < g ^ 2 := lt_of_lt_of_le hb hwm
  have hbG' : b' < g ^ 2 := lt_of_lt_of_le hb' hwl
  have e1 : n % g ^ 2 = b := by
    rw [hn, hmu, mul_pow, show a * (g ^ 2 * u ^ 2) = g ^ 2 * (a * u ^ 2) by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hbG]
  have e2 : n % g ^ 2 = b' := by
    rw [hn', hlv, mul_pow, show a' * (g ^ 2 * v ^ 2) = g ^ 2 * (a' * v ^ 2) by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hbG']
  have hbb : b = b' := e1.symm.trans e2
  subst hbb
  have e3 : a * m ^ 2 = a' * l ^ 2 := by omega
  rw [hmu, hlv, mul_pow, mul_pow] at e3
  have e4 : g ^ 2 * (a * u ^ 2) = g ^ 2 * (a' * v ^ 2) := by linarith [e3]
  have e5 : a * u ^ 2 = a' * v ^ 2 := Nat.eq_of_mul_eq_mul_left (by positivity) e4
  have hcop2 : Nat.Coprime (u ^ 2) (v ^ 2) := Nat.Coprime.pow 2 2 hcop
  have : v ^ 2 ∣ a * u ^ 2 := ⟨a', by rw [e5]; ring⟩
  exact hcop2.symm.dvd_of_dvd_mul_right this

lemma count_same_le (w : ℕ → ℕ) {a0 R m l : ℕ} (ha0 : 1 ≤ a0) (hm : 0 < m) (hml : m < l)
    (hwm : w m ≤ (Nat.gcd m l) ^ 2) (hwl : w l ≤ (Nat.gcd m l) ^ 2) (X : ℕ) :
    (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
      X * sameErr w R m l := by
  set v := l / Nat.gcd m l with hv
  have hl : 0 < l := by omega
  have hvpos : 0 < v :=
    Nat.div_pos (Nat.gcd_le_right (m := m) (n := l) hl) (Nat.gcd_pos_of_pos_left _ hm)
  by_cases hvR : v ≤ R
  · have hs : sameErr w R m l = dens w m / (v : ℝ) ^ 2 := by
      unfold sameErr; simp only [← hv, hml, hvR, and_self, ite_true]
    rw [hs]
    have hsub : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) ⊆
        ((Icc 1 (X / (m ^ 2 * v ^ 2))) ×ˢ range (w m)).image
          (fun p : ℕ × ℕ => p.1 * (m ^ 2 * v ^ 2) + p.2) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      obtain ⟨⟨-, hnX⟩, ⟨a, b, hnab, ha, hb, -⟩, h2⟩ := hn
      obtain ⟨c, hc⟩ := hit_pair_common hm hwm hwl hnab hb h2.hit
      rw [← hv] at hc
      have hc1 : 1 ≤ c := by
        rcases c with _ | c
        · simp at hc; omega
        · omega
      have e : n = c * (m ^ 2 * v ^ 2) + b := by rw [hnab, hc]; ring
      simp only [mem_image, mem_product, mem_Icc, mem_range, Prod.exists]
      exact ⟨c, b, ⟨⟨hc1, (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)⟩, hb⟩, e.symm⟩
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_product] at h1
    simp only [Nat.card_Icc, add_tsub_cancel_right, card_range] at h1
    have h2 : ((X / (m ^ 2 * v ^ 2) : ℕ) : ℝ) ≤ (X : ℝ) / ((m : ℝ) ^ 2 * (v : ℝ) ^ 2) := by
      have := Nat.cast_div_le (α := ℝ) (m := X) (n := m ^ 2 * v ^ 2)
      simpa using this
    calc _ ≤ ((X / (m ^ 2 * v ^ 2) * w m : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ((X / (m ^ 2 * v ^ 2) : ℕ) : ℝ) * w m := by push_cast; ring
      _ ≤ (X : ℝ) / ((m : ℝ) ^ 2 * (v : ℝ) ^ 2) * w m := by gcongr
      _ = _ := by unfold dens; field_simp
  · have hempty : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) = ∅ := by
      apply Finset.filter_false_of_mem
      intro n _ hn
      exact hvR (hitR_pair_small hm hwm hwl hn.1 hn.2).2
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) (sameErr_nonneg _ _ _ _)

/-- The inner sum in (6): each reduced base `v ≤ R` occurs with at most `v` values of `u`. -/
lemma sum_sameErr_le (w : ℕ → ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, 2 ≤ m) {R : ℕ} :
    ∑ m ∈ I, ∑ l ∈ I, sameErr w R m l ≤ (1 + Real.log R) * ∑ m ∈ I, dens w m := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hmI
  have hm : 0 < m := by have := hI m hmI; omega
  unfold sameErr
  rw [← Finset.sum_filter]
  set T := I.filter (fun l => m < l ∧ l / Nat.gcd m l ≤ R) with hT
  set φ : ℕ → (_ : ℕ) × ℕ := fun l => ⟨l / Nat.gcd m l, m / Nat.gcd m l⟩ with hφ
  have hinj : Set.InjOn φ (T : Set ℕ) := by
    intro l _ l' _ h
    simp only [hφ, Sigma.mk.injEq, heq_eq_eq] at h
    have hg : Nat.gcd m l = Nat.gcd m l' := by
      rw [← Nat.div_div_self (Nat.gcd_dvd_left m l) hm.ne',
        ← Nat.div_div_self (Nat.gcd_dvd_left m l') hm.ne', h.2]
    calc l = Nat.gcd m l * (l / Nat.gcd m l) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m l)).symm
      _ = Nat.gcd m l' * (l' / Nat.gcd m l') := by rw [h.1, hg]
      _ = l' := Nat.mul_div_cancel' (Nat.gcd_dvd_right m l')
  have himage : T.image φ ⊆ (Icc 1 R).sigma (fun v => range v) := by
    intro p hp
    simp only [mem_image] at hp
    obtain ⟨l, hl, rfl⟩ := hp
    simp only [hT, mem_filter] at hl
    have hgp : 0 < Nat.gcd m l := Nat.gcd_pos_of_pos_left _ hm
    simp only [hφ, mem_sigma, mem_Icc, mem_range]
    refine ⟨⟨Nat.div_pos (Nat.gcd_le_right (m := m) (n := l) (by omega)) hgp, hl.2.2⟩, ?_⟩
    exact Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right m l) hl.2.1
  have hd := dens_nonneg w m
  calc ∑ l ∈ T, dens w m / ((l / Nat.gcd m l : ℕ) : ℝ) ^ 2
      = ∑ p ∈ T.image φ, dens w m / (p.1 : ℝ) ^ 2 := (Finset.sum_image
          (f := fun p : (_ : ℕ) × ℕ => dens w m / (p.1 : ℝ) ^ 2) hinj).symm
    _ ≤ ∑ p ∈ (Icc 1 R).sigma (fun v => range v), dens w m / (p.1 : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg himage (fun p _ _ => by positivity)
    _ = ∑ v ∈ Icc 1 R, dens w m * (v : ℝ)⁻¹ := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro v hv
        have : (0 : ℝ) < v := by
          simp only [mem_Icc] at hv; exact_mod_cast (show 0 < v by omega)
        simp only [sum_const, card_range, nsmul_eq_mul]
        field_simp
    _ = dens w m * ((harmonic R : ℚ) : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ dens w m * (1 + Real.log R) := by
        gcongr; exact harmonic_le_one_add_log R
    _ = _ := by ring

/-! ### Pairs with room for different offsets -/

/-- The error `d_m d_l G / F` in (4), restricted to pairs with `G = gcd(m, l) ^ 2` at most
`F = max (w m) (w l)`. -/
def roomErr (w : ℕ → ℕ) (m l : ℕ) : ℝ :=
  if (Nat.gcd m l) ^ 2 ≤ max (w m) (w l) then pairErr w m l else 0

/-- A number in `[0, 1]` is bounded by the dyadic thresholds that it exceeds. -/
lemma dyadic_threshold {ρ : ℝ} (h1 : ρ ≤ 1) (K : ℕ) :
    ρ ≤ (1 / 2) ^ K +
      ∑ k ∈ range K, (if (1 / 2 : ℝ) ^ (k + 1) ≤ ρ then (1 / 2 : ℝ) ^ (k + 1) else 0) := by
  induction K with
  | zero => simpa using h1
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hs : 0 ≤ ∑ k ∈ range K,
        (if (1 / 2 : ℝ) ^ (k + 1) ≤ ρ then (1 / 2 : ℝ) ^ (k + 1) else 0) :=
      Finset.sum_nonneg (fun k _ => by split_ifs <;> positivity)
    split_ifs with h
    · have e : (1 / 2 : ℝ) ^ K = (1 / 2) ^ (K + 1) + (1 / 2) ^ (K + 1) := by ring
      linarith
    · push Not at h; linarith

lemma roomErr_le (w : ℕ → ℕ) {m l : ℕ} (hm : 0 < m) (hl : 0 < l) (K : ℕ) :
    roomErr w m l ≤ (1 / 2) ^ K * (dens w m * dens w l) +
      ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * c4 w ((1 / 2) ^ (k + 1)) m l := by
  have hdd : 0 ≤ dens w m * dens w l := mul_nonneg (dens_nonneg _ _) (dens_nonneg _ _)
  unfold roomErr
  split_ifs with h
  swap
  · exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (c4_nonneg _ _ _ _))
  set F := max (w m) (w l) with hF
  set g := Nat.gcd m l with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hFpos : 0 < F := lt_of_lt_of_le (by positivity) h
  have hFr : (0 : ℝ) < F := by exact_mod_cast hFpos
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlr : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  set ρ : ℝ := (g : ℝ) ^ 2 / F with hρ
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hFr]; exact_mod_cast h
  have hmm : ((min (w m) (w l) : ℕ) : ℝ) * (F : ℝ) = (w m : ℝ) * w l := by
    exact_mod_cast min_mul_max (w m) (w l)
  have he : pairErr w m l = ρ * (dens w m * dens w l) := by
    unfold pairErr dens
    rw [← hg, hρ, div_mul_div_comm, ← hmm]
    field_simp
  rw [he]
  calc ρ * (dens w m * dens w l) ≤ ((1 / 2) ^ K +
      ∑ k ∈ range K, (if (1 / 2 : ℝ) ^ (k + 1) ≤ ρ then (1 / 2 : ℝ) ^ (k + 1) else 0)) *
        (dens w m * dens w l) := by gcongr; exact dyadic_threshold hρ1 K
    _ = _ := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      unfold c4
      rw [← hF, ← hg]
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ ρ ↔ (1 / 2 : ℝ) ^ (k + 1) * (F : ℝ) ≤ (g : ℝ) ^ 2 := by
        rw [hρ, le_div_iff₀ hFr]
      simp only [this]
      split_ifs <;> simp

/-- The estimate (5), with explicit constants. -/
lemma sum_roomErr_le (w : ℕ → ℕ) (I : Finset ℕ) (hI : ∀ m ∈ I, 2 ≤ m) :
    ∑ m ∈ I, ∑ l ∈ I, roomErr w m l ≤
      20 * (∑ m ∈ I, dens w m) * Real.log (2 + ∑ m ∈ I, dens w m) := by
  set M := ∑ m ∈ I, dens w m with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun m _ => dens_nonneg w m)
  set N := ⌊M⌋₊ + 1 with hN
  set K := Nat.log 2 N + 1 with hK
  have hNM : M < N := by rw [hN]; push_cast; exact Nat.lt_floor_add_one M
  have hNM' : (N : ℝ) ≤ M + 1 := by
    rw [hN]; push_cast; linarith [Nat.floor_le hM0]
  have h2K : M ≤ (2 : ℝ) ^ K := by
    have : N < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) N
    have : (N : ℝ) < 2 ^ K := by exact_mod_cast this
    linarith
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2 : Real.log 2 ≤ Real.log (2 + M) := Real.log_le_log (by norm_num) (by linarith)
  have hKlog : (K : ℝ) ≤ 3 * Real.log (2 + M) := by
    have h1 : 2 ^ (K - 1) ≤ N := by
      rw [hK, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℝ) ^ (K - 1) ≤ 1 + M := by
      have : ((2 ^ (K - 1) : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
      push_cast at this; linarith
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : Real.log (1 + M) ≤ Real.log (2 + M) := Real.log_le_log (by linarith) (by linarith)
    have h5 : ((K - 1 : ℕ) : ℝ) = K - 1 := by rw [hK]; push_cast; ring
    rw [h5] at h3
    have hK0 : (0 : ℝ) ≤ K := by positivity
    nlinarith
  have hpow : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ (k + 1) := fun k => by positivity
  calc ∑ m ∈ I, ∑ l ∈ I, roomErr w m l
      ≤ ∑ m ∈ I, ∑ l ∈ I, ((1 / 2) ^ K * (dens w m * dens w l) +
          ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) * c4 w ((1 / 2) ^ (k + 1)) m l) := by
        apply Finset.sum_le_sum; intro m hm
        apply Finset.sum_le_sum; intro l hl
        exact roomErr_le w (by have := hI m hm; omega) (by have := hI l hl; omega) K
    _ = (1 / 2) ^ K * M ^ 2 + ∑ k ∈ range K, (1 / 2 : ℝ) ^ (k + 1) *
          ∑ m ∈ I, ∑ l ∈ I, c4 w ((1 / 2) ^ (k + 1)) m l := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · rw [hM, sq, Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _; rw [Finset.mul_sum]
        · simp only [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    _ ≤ (1 / 2) ^ K * M ^ 2 + ∑ k ∈ range K, 6 * M := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        have := sum_c4_le w I hI (hpow k)
        calc _ ≤ (1 / 2 : ℝ) ^ (k + 1) * (6 * M / (1 / 2) ^ (k + 1)) :=
                mul_le_mul_of_nonneg_left this (hpow k).le
          _ = 6 * M := by field_simp
    _ ≤ M + 6 * M * K := by
        have : (1 / 2 : ℝ) ^ K * M ^ 2 ≤ M := by
          rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
          nlinarith
        simp only [sum_const, card_range, nsmul_eq_mul]
        linarith
    _ ≤ _ := by nlinarith

/-! ### The second moment -/

lemma pair_count (w : ℕ → ℕ) {a0 R m l : ℕ} (ha0 : 1 ≤ a0) (hm : 0 < m) (hl : 0 < l) (hml : m ≠ l)
    (hwm : w m ≤ m ^ 2) (hwl : w l ≤ l ^ 2) (X : ℕ) :
    (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
      X * (dens w m * dens w l + roomErr w m l + sameErr w R m l + sameErr w R l m) +
        4 * (w m * w l) := by
  have hdd : 0 ≤ dens w m * dens w l := mul_nonneg (dens_nonneg _ _) (dens_nonneg _ _)
  have h1 := sameErr_nonneg w R m l
  have h2 := sameErr_nonneg w R l m
  have hX : (0 : ℝ) ≤ X := by positivity
  have hww : (0 : ℝ) ≤ 4 * (w m * w l) := by positivity
  by_cases hroom : (Nat.gcd m l) ^ 2 ≤ max (w m) (w l)
  · have hr : roomErr w m l = pairErr w m l := by unfold roomErr; simp only [hroom, ite_true]
    rw [hr]
    have hp : 0 ≤ pairErr w m l := by unfold pairErr; positivity
    by_cases hz : w m = 0 ∨ w l = 0
    · have hempty : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) = ∅ := by
        apply Finset.filter_false_of_mem
        rintro n _ ⟨⟨_, _, _, _, hb, _⟩, ⟨_, _, _, _, hb', _⟩⟩
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · push Not at hz
      have hsub : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) ⊆
          (Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l) := by
        intro n hn
        simp only [mem_filter] at hn ⊢
        exact ⟨hn.1, hn.2.1.hit, hn.2.2.hit⟩
      have a := count_pair_le w a0 hm hl hwm hwl X
      have b : (((Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l)).card : ℝ) ≤
          (((Icc 1 X).filter (fun n => Hit w a0 n m ∧ Hit w a0 n l)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
      have c1 : (1 : ℝ) ≤ w m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz.1
      have c2 : (1 : ℝ) ≤ w l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hz.2
      have c3 : ((w m : ℝ) + 1) * (w l + 1) ≤ 4 * (w m * w l) := by nlinarith
      have c4 : 0 ≤ X * (sameErr w R m l + sameErr w R l m) := by positivity
      nlinarith
  · push Not at hroom
    have hr : roomErr w m l = 0 := by
      unfold roomErr; simp only [not_le.2 hroom, ite_false]
    rw [hr]
    have b1 : w m ≤ (Nat.gcd m l) ^ 2 := (le_max_left _ _).trans hroom.le
    have b2 : w l ≤ (Nat.gcd m l) ^ 2 := (le_max_right _ _).trans hroom.le
    rcases lt_or_gt_of_ne hml with h | h
    · have := count_same_le w (R := R) ha0 hm h b1 b2 X
      have : 0 ≤ X * (dens w m * dens w l + sameErr w R l m) := by positivity
      linarith
    · have := count_same_le w (R := R) ha0 hl h (by rwa [Nat.gcd_comm]) (by rwa [Nat.gcd_comm]) X
      have hf : (Icc 1 X).filter (fun n => HitR w a0 R n m ∧ HitR w a0 R n l) =
          (Icc 1 X).filter (fun n => HitR w a0 R n l ∧ HitR w a0 R n m) :=
        Finset.filter_congr (fun n _ => and_comm)
      rw [hf]
      have : 0 ≤ X * (dens w m * dens w l + sameErr w R m l) := by positivity
      linarith

/-- The number of hits discarded by the truncation, summed over the family: the second part
of (3). -/
lemma sum_loss_le (w : ℕ → ℕ) {a0 R : ℕ} (ha0 : 1 ≤ a0) (hR : 1 ≤ R) (I : Finset ℕ)
    (hI : ∀ m ∈ I, 2 ≤ m) (X : ℕ) :
    ∑ n ∈ Icc 1 X, ∑ m ∈ I, ((if Hit w a0 n m then (1 : ℝ) else 0) - zI w a0 R m n) ≤
      2 * (∑ m ∈ I, dens w m) * X / R := by
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_le_sum
  intro m hm
  refine le_trans (le_of_eq ?_) (count_loss_le w ha0 (by have := hI m hm; omega) hR X (a0 := a0))
  rw [← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro n _
  unfold zI
  by_cases h1 : HitR w a0 R n m
  · simp [h1, h1.hit]
  · simp [h1]

/-- The estimate (7), as a sum over `1 ≤ n ≤ X`, with explicit constants. -/
theorem second_moment_uniform (w : ℕ → ℕ) {a0 : ℕ} (ha0 : 1 ≤ a0) (I : Finset ℕ)
    (hI : ∀ m ∈ I, 2 ≤ m) (hw : ∀ m ∈ I, w m ≤ m ^ 2) {R : ℕ} (hR : 1 ≤ R) (X : ℕ) :
    ∑ n ∈ Icc 1 X, (∑ m ∈ I, zI w a0 R m n - ∑ m ∈ I, dens w m) ^ 2 ≤
      X * ((∑ m ∈ I, dens w m) * (3 + 20 * Real.log (2 + ∑ m ∈ I, dens w m) + 2 * Real.log R) +
          4 * (∑ m ∈ I, dens w m) ^ 2 / R) + (2 * a0 + 8) * (∑ m ∈ I, (w m : ℝ)) ^ 2 := by
  set M := ∑ m ∈ I, dens w m with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun m _ => dens_nonneg w m)
  set W : ℝ := ∑ m ∈ I, (w m : ℝ) with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg (fun m _ => by positivity)
  have hMW : M ≤ W := by
    apply Finset.sum_le_sum
    intro m hm
    unfold dens
    apply div_le_self (by positivity)
    have : (2 : ℝ) ≤ m := by exact_mod_cast hI m hm
    nlinarith
  have hXr : (0 : ℝ) ≤ X := by positivity
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  set z := zI w a0 R with hz
  have h1 : ∀ m ∈ I, ∑ n ∈ Icc 1 X, z m n ≤ dens w m * X := by
    intro m hmI
    have hm : 0 < m := by have := hI m hmI; omega
    rw [hz, sum_zI]
    have hsub : (Icc 1 X).filter (fun n => HitR w a0 R n m) ⊆
        (Icc 1 X).filter (fun n => Hit w a0 n m) := by
      intro n hn; simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.hit⟩
    have a := count_hit_le w ha0 hm X
    have b : (((Icc 1 X).filter (fun n => HitR w a0 R n m)).card : ℝ) ≤
        (((Icc 1 X).filter (fun n => Hit w a0 n m)).card : ℝ) := by exact_mod_cast card_le_card hsub
    have e : (w m : ℝ) * X / (m : ℝ) ^ 2 = dens w m * X := by unfold dens; ring
    linarith
  have hsum : X * M - (a0 + 2) * W - 2 * M * X / R ≤ ∑ n ∈ Icc 1 X, ∑ m ∈ I, z m n := by
    have hl := sum_loss_le w ha0 hR I hI X
    simp only [Finset.sum_sub_distrib] at hl
    have hh : X * M - (a0 + 2) * W ≤
        ∑ n ∈ Icc 1 X, ∑ m ∈ I, (if Hit w a0 n m then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm, hM, hW, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro m hmI
      rw [Finset.sum_boole]
      have := count_hit_ge w ha0 (by have := hI m hmI; omega) (hw m hmI) X
      linarith
    linarith
  have h3 : ∀ m ∈ I, ∀ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n ≤
      (if m = l then dens w m * X else 0) +
        X * (dens w m * dens w l + roomErr w m l + sameErr w R m l + sameErr w R l m) +
          4 * ((w m : ℝ) * (w l : ℝ)) := by
    intro m hmI l hlI
    have hm : 0 < m := by have := hI m hmI; omega
    have hl : 0 < l := by have := hI l hlI; omega
    by_cases hml : m = l
    · subst hml
      simp only [ite_true]
      have : ∑ n ∈ Icc 1 X, z m n * z m n = ∑ n ∈ Icc 1 X, z m n := by
        apply Finset.sum_congr rfl; intro n _; rw [hz]; unfold zI; split_ifs <;> simp
      rw [this]
      have := h1 m hmI
      have h5 := sameErr_nonneg w R m m
      have h6 : 0 ≤ roomErr w m m := by unfold roomErr pairErr; split_ifs <;> positivity
      have h7 := dens_nonneg w m
      have : 0 ≤ X * (dens w m * dens w m + roomErr w m m + sameErr w R m m + sameErr w R m m) := by
        positivity
      have : (0 : ℝ) ≤ 4 * ((w m : ℝ) * (w m : ℝ)) := by positivity
      linarith
    · simp only [hml, ite_false, zero_add]
      rw [hz, sum_zI_mul]
      exact pair_count w ha0 hm hl hml (hw m hmI) (hw l hlI) X
  have hsq : ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n) ^ 2 =
      ∑ m ∈ I, ∑ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.sum_comm]
  have hsqle : ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n) ^ 2 ≤
      X * M + X * (M ^ 2 + 20 * M * Real.log (2 + M) + 2 * ((1 + Real.log R) * M)) +
        4 * W ^ 2 := by
    rw [hsq]
    have hr := sum_roomErr_le w I hI
    have hs := sum_sameErr_le w I hI (R := R)
    have hs' : ∑ m ∈ I, ∑ l ∈ I, sameErr w R l m = ∑ m ∈ I, ∑ l ∈ I, sameErr w R m l :=
      Finset.sum_comm
    have e1 : ∑ m ∈ I, ∑ l ∈ I, (if m = l then dens w m * X else 0) = X * M := by
      rw [hM, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.sum_ite_eq]
      simp only [hm, ite_true]
      ring
    calc ∑ m ∈ I, ∑ l ∈ I, ∑ n ∈ Icc 1 X, z m n * z l n
        ≤ ∑ m ∈ I, ∑ l ∈ I, ((if m = l then dens w m * X else 0) +
          X * (dens w m * dens w l + roomErr w m l + sameErr w R m l + sameErr w R l m) +
          4 * ((w m : ℝ) * (w l : ℝ))) :=
          Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun l hl => h3 m hm l hl))
      _ = X * M + X * (M ^ 2 + ∑ m ∈ I, ∑ l ∈ I, roomErr w m l +
            2 * ∑ m ∈ I, ∑ l ∈ I, sameErr w R m l) + 4 * W ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [e1, hs', ← Finset.sum_mul, ← Finset.sum_mul, ← hM, ← hW]; ring
      _ ≤ _ := by gcongr
  have hexp : ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n - M) ^ 2 =
      ∑ n ∈ Icc 1 X, (∑ m ∈ I, z m n) ^ 2 - 2 * M * ∑ n ∈ Icc 1 X, ∑ m ∈ I, z m n +
        X * M ^ 2 := by
    have e : ∀ n, (∑ m ∈ I, z m n - M) ^ 2 =
        (∑ m ∈ I, z m n) ^ 2 - 2 * M * (∑ m ∈ I, z m n) + M ^ 2 := fun n => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hexp]
  have hprod := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * M)
  have e4 : 2 * M * (2 * M * X / R) = X * (4 * M ^ 2 / R) := by ring
  have e5 : 2 * M * ((a0 + 2) * W) ≤ (2 * a0 + 4) * W ^ 2 := by
    have : M * W ≤ W * W := by gcongr
    have h0 : (0 : ℝ) ≤ 2 * a0 + 4 := by positivity
    nlinarith
  nlinarith

/-! ### Theorem 2 -/

/-- `C_I(n)`: the number of bases `m ∈ I` with a hit (1). -/
def hitCount (w : ℕ → ℕ) (a0 : ℕ) (I : Finset ℕ) (n : ℕ) : ℕ :=
  (I.filter (fun m => Hit w a0 n m)).card

/-- Markov's inequality for the counting measure on a finite set. -/
lemma card_filter_mul_le {ι : Type*} (Ω : Finset ι) (f : ι → ℝ) (hf : ∀ n ∈ Ω, 0 ≤ f n) (h : ℝ) :
    ((Ω.filter (fun n => h ≤ f n)).card : ℝ) * h ≤ ∑ n ∈ Ω, f n := by
  calc ((Ω.filter (fun n => h ≤ f n)).card : ℝ) * h
      = ∑ n ∈ Ω.filter (fun n => h ≤ f n), h := by simp
    _ ≤ ∑ n ∈ Ω.filter (fun n => h ≤ f n), f n :=
        Finset.sum_le_sum (fun n hn => (mem_filter.1 hn).2)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n hn _ => hf n hn)

lemma zI_nonneg (w : ℕ → ℕ) (a0 R m n : ℕ) : 0 ≤ zI w a0 R m n := by
  unfold zI; split_ifs <;> norm_num

lemma zI_le_hit (w : ℕ → ℕ) (a0 R m n : ℕ) :
    zI w a0 R m n ≤ if Hit w a0 n m then (1 : ℝ) else 0 := by
  unfold zI
  by_cases h : HitR w a0 R n m
  · simp [h, h.hit]
  · simp only [h, ite_false]; split_ifs <;> norm_num

/-- **Theorem 2**, the estimate (2) multiplied by `X`. The constant depends only on `a0`. -/
theorem erdos676_concentration (a0 : ℕ) (ha0 : 1 ≤ a0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℕ) (I : Finset ℕ) (w : ℕ → ℕ) (η : ℝ),
      1 ≤ X → I ⊆ Icc 2 Y → (∀ m ∈ I, w m ≤ m ^ 2) → 1 ≤ ∑ m ∈ I, dens w m →
      0 < η → η ≤ 1 →
      (((Icc 1 X).filter (fun n =>
          η * ∑ m ∈ I, dens w m ≤ |(hitCount w a0 I n : ℝ) - ∑ m ∈ I, dens w m|)).card : ℝ) ≤
        C * X / η ^ 2 * (Real.log (2 + ∑ m ∈ I, dens w m) / (∑ m ∈ I, dens w m) +
          (∑ m ∈ I, (w m : ℝ)) ^ 2 / (X * (∑ m ∈ I, dens w m) ^ 2)) := by
  refine ⟨8 * a0 + 152, by positivity, ?_⟩
  intro X Y I w η hX hIY hw hM1 hη hη1
  have hI : ∀ m ∈ I, 2 ≤ m := fun m hm => (mem_Icc.1 (hIY hm)).1
  set M := ∑ m ∈ I, dens w m with hM
  set W : ℝ := ∑ m ∈ I, (w m : ℝ) with hW
  set ℓ := Real.log (2 + M) with hℓ
  have hMpos : 0 < M := by linarith
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  set R := ⌈M⌉₊ with hR
  have hRM : M ≤ R := Nat.le_ceil M
  have hRr : (0 : ℝ) < R := by linarith
  have hR1 : 1 ≤ R := by exact_mod_cast hRr
  have hlogR : Real.log R ≤ ℓ :=
    Real.log_le_log hRr (by linarith [Nat.ceil_lt_add_one hMpos.le])
  set Z : ℕ → ℝ := fun n => ∑ m ∈ I, zI w a0 R m n with hZ
  have hC : ∀ n, (hitCount w a0 I n : ℝ) = ∑ m ∈ I, (if Hit w a0 n m then (1 : ℝ) else 0) := by
    intro n; unfold hitCount; rw [Finset.sum_boole]
  have hCZ : ∀ n, Z n ≤ hitCount w a0 I n := by
    intro n; rw [hC]; exact Finset.sum_le_sum (fun m _ => zI_le_hit w a0 R m n)
  have h2 : ∑ n ∈ Icc 1 X, (Z n - M) ^ 2 ≤ 29 * X * M * ℓ + (2 * a0 + 8) * W ^ 2 := by
    refine (second_moment_uniform w ha0 I hI hw hR1 X).trans ?_
    rw [← hM, ← hW, ← hℓ]
    have e1 : 4 * M ^ 2 / R ≤ 4 * M := by
      rw [div_le_iff₀ hRr]; nlinarith
    have e2 : M * (3 + 20 * ℓ + 2 * Real.log R) + 4 * M ^ 2 / R ≤ 29 * M * ℓ := by nlinarith
    have := mul_le_mul_of_nonneg_left e2 hXr.le
    linarith
  have h1 : ∑ n ∈ Icc 1 X, ((hitCount w a0 I n : ℝ) - Z n) ≤ 2 * X := by
    have := sum_loss_le w ha0 hR1 I hI X
    simp only [Finset.sum_sub_distrib] at this ⊢
    simp only [hC]
    refine this.trans ?_
    rw [← hM, div_le_iff₀ hRr]
    nlinarith
  have hsub : (Icc 1 X).filter (fun n => η * M ≤ |(hitCount w a0 I n : ℝ) - M|) ⊆
      (Icc 1 X).filter (fun n => (η * M / 2) ^ 2 ≤ (Z n - M) ^ 2) ∪
        (Icc 1 X).filter (fun n => η * M / 2 ≤ (hitCount w a0 I n : ℝ) - Z n) := by
    intro n hn
    simp only [mem_filter, mem_union] at hn ⊢
    by_cases hc : η * M / 2 ≤ (hitCount w a0 I n : ℝ) - Z n
    · exact Or.inr ⟨hn.1, hc⟩
    · refine Or.inl ⟨hn.1, ?_⟩
      push Not at hc
      rw [sq_le_sq, abs_of_pos (by positivity : 0 < η * M / 2)]
      have t1 := abs_add_le (Z n - M) ((hitCount w a0 I n : ℝ) - Z n)
      rw [abs_of_nonneg (sub_nonneg.2 (hCZ n)),
        show Z n - M + ((hitCount w a0 I n : ℝ) - Z n) = hitCount w a0 I n - M by ring] at t1
      linarith [hn.2]
  have hcard : (((Icc 1 X).filter (fun n => η * M ≤ |(hitCount w a0 I n : ℝ) - M|)).card : ℝ) ≤
      (((Icc 1 X).filter (fun n => (η * M / 2) ^ 2 ≤ (Z n - M) ^ 2)).card : ℝ) +
        (((Icc 1 X).filter (fun n => η * M / 2 ≤ (hitCount w a0 I n : ℝ) - Z n)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have a1 := (card_filter_mul_le (Icc 1 X) (fun n => (Z n - M) ^ 2) (fun n _ => sq_nonneg _)
    ((η * M / 2) ^ 2)).trans h2
  have a2 := (card_filter_mul_le (Icc 1 X) (fun n => (hitCount w a0 I n : ℝ) - Z n)
    (fun n _ => sub_nonneg.2 (hCZ n)) (η * M / 2)).trans h1
  rw [← le_div_iff₀ (by positivity)] at a1 a2
  refine (hcard.trans (add_le_add a1 a2)).trans ?_
  have e1 : (29 * X * M * ℓ + (2 * a0 + 8) * W ^ 2) / (η * M / 2) ^ 2 =
      1 / η ^ 2 * (116 * (X * ℓ / M) + (8 * a0 + 32) * (W ^ 2 / M ^ 2)) := by
    field_simp; ring
  have e2 : 2 * X / (η * M / 2) ≤ 1 / η ^ 2 * (4 * (X * ℓ / M)) := by
    have : 2 * X / (η * M / 2) = 1 / η ^ 2 * (4 * (X * η / M)) := by field_simp; ring
    rw [this]
    gcongr
    linarith
  have e3 : (8 * a0 + 152) * X / η ^ 2 * (ℓ / M + W ^ 2 / (X * M ^ 2)) =
      1 / η ^ 2 * ((8 * a0 + 152) * (X * ℓ / M) + (8 * a0 + 152) * (W ^ 2 / M ^ 2)) := by
    field_simp
  rw [e1, e3]
  refine (add_le_add le_rfl e2).trans ?_
  rw [← mul_add]
  have p1 : 0 ≤ X * ℓ / M := by positivity
  have p2 : 0 ≤ W ^ 2 / M ^ 2 := by positivity
  have p3 : (0 : ℝ) ≤ a0 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_nonneg p3 p1]

/-- Theorem 2 with `W ≤ Y ^ 2 M` inserted: the last error term becomes `Y ^ 4 / X`. -/
theorem erdos676_concentration_cutoff (a0 : ℕ) (ha0 : 1 ≤ a0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X Y : ℕ) (I : Finset ℕ) (w : ℕ → ℕ) (η : ℝ),
      1 ≤ X → I ⊆ Icc 2 Y → (∀ m ∈ I, w m ≤ m ^ 2) → 1 ≤ ∑ m ∈ I, dens w m →
      0 < η → η ≤ 1 →
      (((Icc 1 X).filter (fun n =>
          η * ∑ m ∈ I, dens w m ≤ |(hitCount w a0 I n : ℝ) - ∑ m ∈ I, dens w m|)).card : ℝ) ≤
        C * X / η ^ 2 * (Real.log (2 + ∑ m ∈ I, dens w m) / (∑ m ∈ I, dens w m) +
          (Y : ℝ) ^ 4 / X) := by
  obtain ⟨C, hC, h⟩ := erdos676_concentration a0 ha0
  refine ⟨C, hC, ?_⟩
  intro X Y I w η hX hIY hw hM1 hη hη1
  refine (h X Y I w η hX hIY hw hM1 hη hη1).trans ?_
  set M := ∑ m ∈ I, dens w m with hM
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hW : ∑ m ∈ I, (w m : ℝ) ≤ (Y : ℝ) ^ 2 * M := by
    rw [hM, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    obtain ⟨h2, hY⟩ := mem_Icc.1 (hIY hm)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmY : (m : ℝ) ≤ Y := by exact_mod_cast hY
    unfold dens
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
    gcongr
  have hW0 : 0 ≤ ∑ m ∈ I, (w m : ℝ) := Finset.sum_nonneg (fun m _ => by positivity)
  gcongr C * X / η ^ 2 * (_ + ?_)
  rw [div_le_div_iff₀ (by positivity) hXr]
  calc (∑ m ∈ I, (w m : ℝ)) ^ 2 * X ≤ ((Y : ℝ) ^ 2 * M) ^ 2 * X := by gcongr
    _ = _ := by ring

/-! ### The maximal inequality -/

/-- Dyadic chaining: the increment of `F` over `[0, t)`, `t ≤ 2 ^ J`, is a sum of at most `J + 1`
increments over dyadic blocks. -/
lemma dyadic_chain (F : ℕ → ℝ) {J t : ℕ} (ht : t ≤ 2 ^ J) :
    (F t - F 0) ^ 2 ≤ (J + 1) * ∑ l ∈ range (J + 1), ∑ q ∈ range (2 ^ (J - l)),
      (F ((q + 1) * 2 ^ l) - F (q * 2 ^ l)) ^ 2 := by
  set G : ℕ → ℝ := fun l => F (t / 2 ^ l * 2 ^ l) with hG
  have htel : F t - F 0 = ∑ l ∈ range (J + 1), (G l - G (l + 1)) := by
    rw [Finset.sum_range_sub', hG]
    have : t / 2 ^ (J + 1) = 0 := by
      apply Nat.div_eq_of_lt
      have : 2 ^ J < 2 ^ (J + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    simp [this]
  rw [htel]
  have hcs := sq_sum_le_card_mul_sum_sq (s := range (J + 1)) (f := fun l => G l - G (l + 1))
  rw [card_range] at hcs
  push_cast at hcs
  refine hcs.trans ?_
  gcongr with l hl
  have hlJ : l ≤ J := by simp only [mem_range] at hl; omega
  have hnn : ∀ q ∈ range (2 ^ (J - l)), 0 ≤ (F ((q + 1) * 2 ^ l) - F (q * 2 ^ l)) ^ 2 :=
    fun q _ => sq_nonneg _
  have hdiv : t / 2 ^ (l + 1) = t / 2 ^ l / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have hle : t / 2 ^ l ≤ 2 ^ (J - l) := by
    apply Nat.div_le_of_le_mul
    rwa [← pow_add, Nat.add_sub_cancel' hlJ]
  simp only [hG]
  rw [hdiv]
  set s := t / 2 ^ l with hs
  rcases Nat.even_or_odd' s with ⟨q, hq | hq⟩
  · have e : s / 2 * 2 ^ (l + 1) = s * 2 ^ l := by
      rw [show s / 2 = q by omega, hq]; ring
    rw [e, sub_self]
    simpa using Finset.sum_nonneg hnn
  · have e : s / 2 * 2 ^ (l + 1) = (2 * q) * 2 ^ l := by
      rw [show s / 2 = q by omega]; ring
    rw [e, hq]
    exact Finset.single_le_sum hnn (mem_range.2 (by omega))

/-- The maximal inequality. The terms `i < N` have means `d i ∈ [0, 1]` of total mass at most
`2 ^ j`, and every consecutive block has second moment at most `V` times its mass plus `E`. -/
lemma maximal_inequality {ι : Type*} (Ω : Finset ι) (z : ℕ → ι → ℝ) (d : ℕ → ℝ) {N j : ℕ}
    {V E H : ℝ} (hz : ∀ i n, 0 ≤ z i n) (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i < N, d i ≤ 1)
    (hmass : ∑ i ∈ range N, d i ≤ 2 ^ j) (hV : 0 ≤ V) (hE : 0 ≤ E) (hH : 0 < H)
    (hblock : ∀ a b, a ≤ b → b ≤ N →
      ∑ n ∈ Ω, (∑ i ∈ Ico a b, z i n - ∑ i ∈ Ico a b, d i) ^ 2 ≤ V * ∑ i ∈ Ico a b, d i + E) :
    ((Ω.filter (fun n => ∃ k ≤ N,
        H + 2 ≤ |∑ i ∈ range k, z i n - ∑ i ∈ range k, d i|)).card : ℝ) * H ^ 2 ≤
      (j + 2) ^ 2 * (V * 2 ^ j + 2 ^ (j + 1) * E) := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ range k, d i with hS
  have hSmono : Monotone S := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono hab) (fun i _ _ => hd0 i)
  have hS0 : S 0 = 0 := by simp [hS]
  have hSnn : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg (fun i _ => hd0 i)
  -- `p t` is the first cutoff at which bin `t` starts
  have hex : ∀ t : ℕ, ∃ k, N ≤ k ∨ (t : ℝ) ≤ S k := fun t => ⟨N, Or.inl le_rfl⟩
  set p : ℕ → ℕ := fun t => Nat.find (hex t) with hp
  have hpN : ∀ t, p t ≤ N := fun t => Nat.find_min' (hex t) (Or.inl le_rfl)
  have hpspec : ∀ t, N ≤ p t ∨ (t : ℝ) ≤ S (p t) := fun t => Nat.find_spec (hex t)
  have hpmono : Monotone p := by
    intro s t hst
    apply Nat.find_min' (hex s)
    rcases hpspec t with h | h
    · exact Or.inl h
    · right
      have : (s : ℝ) ≤ t := by exact_mod_cast hst
      linarith
  have hp0 : p 0 = 0 := by
    have : p 0 ≤ 0 := Nat.find_min' (hex 0) (Or.inr (by simp [hS0]))
    omega
  set J := j + 1 with hJ
  set F : ι → ℕ → ℝ := fun n t => ∑ i ∈ range (p t), z i n - S (p t) with hF
  have hF0 : ∀ n, F n 0 = 0 := by intro n; simp [hF, hp0, hS0]
  set Q : ι → ℝ := fun n => (J + 1) * ∑ l ∈ range (J + 1), ∑ q ∈ range (2 ^ (J - l)),
      (F n ((q + 1) * 2 ^ l) - F n (q * 2 ^ l)) ^ 2 with hQ
  have hQ0 : ∀ n, 0 ≤ Q n := by
    intro n
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun q _ => sq_nonneg _)
  have hchain : ∀ n t, t ≤ 2 ^ J → (F n t) ^ 2 ≤ Q n := by
    intro n t ht
    have := dyadic_chain (F n) ht
    rwa [hF0, sub_zero] at this
  -- a large discrepancy forces a large value at a bin boundary
  have hsub : Ω.filter (fun n => ∃ k ≤ N, H + 2 ≤ |∑ i ∈ range k, z i n - ∑ i ∈ range k, d i|) ⊆
      Ω.filter (fun n => H ^ 2 ≤ Q n) := by
    intro n hn
    simp only [mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨k, hkN, hk⟩ := hn.2
    by_contra hcon
    push Not at hcon
    have hsmall : ∀ t ≤ 2 ^ J, |F n t| < H := by
      intro t ht
      exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt (hchain n t ht) hcon) hH.le
    set t := ⌊S k⌋₊ with ht
    have htk : (t : ℝ) ≤ S k := Nat.floor_le (hSnn k)
    have hkt : S k < t + 1 := Nat.lt_floor_add_one (S k)
    have hSk : S k ≤ 2 ^ j := (hSmono hkN).trans hmass
    have htj : t ≤ 2 ^ j := by
      have : (t : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hJ2 : 2 ^ J = 2 * 2 ^ j := by rw [hJ, pow_succ]; ring
    have h1 := hsmall t (by omega)
    have h2 := hsmall (t + 1) (by omega)
    have hpk : p t ≤ k := Nat.find_min' (hex t) (Or.inr htk)
    have hkp : k ≤ p (t + 1) := by
      by_contra hc
      push Not at hc
      rcases hpspec (t + 1) with h | h
      · omega
      · have := hSmono hc.le
        push_cast at h
        linarith
    have hlow : (t : ℝ) ≤ S (p t) := by
      rcases hpspec t with h | h
      · have : p t = k := by omega
        rw [this]; exact htk
      · exact h
    have hup : S (p (t + 1)) ≤ t + 2 := by
      rcases Nat.eq_zero_or_pos (p (t + 1)) with h | h
      · rw [h, hS0]; positivity
      · have hm := Nat.find_min (hex (t + 1)) (m := p (t + 1) - 1) (by
          change p (t + 1) - 1 < p (t + 1); omega)
        push Not at hm
        have hs : S (p (t + 1)) = S (p (t + 1) - 1) + d (p (t + 1) - 1) := by
          conv_lhs => rw [show p (t + 1) = p (t + 1) - 1 + 1 by omega]
          simp only [hS]; rw [Finset.sum_range_succ]
        have := hd1 _ hm.1
        have h3 := hm.2
        push_cast at h3
        linarith
    have z1 : ∑ i ∈ range (p t), z i n ≤ ∑ i ∈ range k, z i n :=
      Finset.sum_le_sum_of_subset_of_nonneg (range_mono hpk) (fun i _ _ => hz i n)
    have z2 : ∑ i ∈ range k, z i n ≤ ∑ i ∈ range (p (t + 1)), z i n :=
      Finset.sum_le_sum_of_subset_of_nonneg (range_mono hkp) (fun i _ _ => hz i n)
    rw [abs_lt] at h1 h2
    simp only [hF] at h1 h2
    have : |∑ i ∈ range k, z i n - S k| < H + 2 := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h2.2]
    exact absurd hk (not_le.2 this)
  have hinc : ∀ n, ∀ s t, s ≤ t → F n t - F n s =
      ∑ i ∈ Ico (p s) (p t), z i n - ∑ i ∈ Ico (p s) (p t), d i := by
    intro n s t hst
    rw [Finset.sum_Ico_eq_sub _ (hpmono hst), Finset.sum_Ico_eq_sub _ (hpmono hst)]
    simp only [hF, hS]; ring
  have hlevel : ∀ l ∈ range (J + 1), ∑ q ∈ range (2 ^ (J - l)),
      ∑ n ∈ Ω, (F n ((q + 1) * 2 ^ l) - F n (q * 2 ^ l)) ^ 2 ≤ V * 2 ^ j + 2 ^ J * E := by
    intro l _
    have hq : ∀ q, q * 2 ^ l ≤ (q + 1) * 2 ^ l := fun q => Nat.mul_le_mul_right _ (by omega)
    calc _ ≤ ∑ q ∈ range (2 ^ (J - l)),
          (V * (S (p ((q + 1) * 2 ^ l)) - S (p (q * 2 ^ l))) + E) := by
          apply Finset.sum_le_sum
          intro q _
          simp only [hinc _ _ _ (hq q)]
          have := hblock _ _ (hpmono (hq q)) (hpN _)
          rw [Finset.sum_Ico_eq_sub d (hpmono (hq q))] at this ⊢
          exact this
      _ = V * S (p (2 ^ (J - l) * 2 ^ l)) + 2 ^ (J - l) * E := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_range_sub (fun q => S (p (q * 2 ^ l)))]
          simp [hp0, hS0]
      _ ≤ _ := by
          have a1 : S (p (2 ^ (J - l) * 2 ^ l)) ≤ 2 ^ j := (hSmono (hpN _)).trans hmass
          have a2 : (2 : ℝ) ^ (J - l) ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
          gcongr
  have hsumQ : ∑ n ∈ Ω, Q n ≤ (j + 2) ^ 2 * (V * 2 ^ j + 2 ^ J * E) := by
    calc ∑ n ∈ Ω, Q n = (J + 1) * ∑ l ∈ range (J + 1), ∑ q ∈ range (2 ^ (J - l)),
          ∑ n ∈ Ω, (F n ((q + 1) * 2 ^ l) - F n (q * 2 ^ l)) ^ 2 := by
          simp only [hQ]
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ ≤ (J + 1) * ∑ l ∈ range (J + 1), (V * 2 ^ j + 2 ^ J * E) := by
          gcongr with l hl
          exact hlevel l hl
      _ = _ := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, hJ]; push_cast; ring
  calc _ ≤ ((Ω.filter (fun n => H ^ 2 ≤ Q n)).card : ℝ) * H ^ 2 := by
        gcongr
    _ ≤ ∑ n ∈ Ω, Q n := card_filter_mul_le Ω Q (fun n _ => hQ0 n) _
    _ ≤ _ := hsumQ

/-! ### The finite maximal estimate for the hits -/

/-- The bound for the discrepancy along a finite prefix of an arbitrary sequence of distinct
bases, counted over `1 ≤ n ≤ X`. The last term does not depend on `X`. -/
lemma prefix_count_le (w b : ℕ → ℕ) {N j : ℕ} {H : ℝ} (hb : Set.InjOn b (range N : Finset ℕ))
    (hb2 : ∀ i < N, 2 ≤ b i) (hw : ∀ i < N, w (b i) ≤ b i ^ 2)
    (hmass : ∑ i ∈ range N, dens w (b i) ≤ 2 ^ j) (hH : 0 < H) :
    ∃ K : ℝ, ∀ X : ℕ, (((Icc 1 X).filter (fun n => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, dens w (b i)|)).card : ℝ) ≤
      X * (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H) + K := by
  set R := 2 ^ j with hR
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have hRr : (R : ℝ) = 2 ^ j := by rw [hR]; push_cast; rfl
  have hRpos : (0 : ℝ) < R := by exact_mod_cast hR1
  set W : ℝ := ∑ i ∈ range N, (w (b i) : ℝ) with hW
  refine ⟨(j + 2) ^ 2 * (2 ^ (j + 1) * (10 * W ^ 2)) / H ^ 2, fun X => ?_⟩
  have hXr : (0 : ℝ) ≤ X := by positivity
  have hd0 : ∀ i, 0 ≤ dens w (b i) := fun i => dens_nonneg _ _
  have hd1 : ∀ i < N, dens w (b i) ≤ 1 := by
    intro i hi
    have : 0 < b i := by have := hb2 i hi; omega
    unfold dens
    rw [div_le_one (by positivity)]
    exact_mod_cast hw i hi
  have hblock : ∀ s t, s ≤ t → t ≤ N →
      ∑ n ∈ Icc 1 X, (∑ i ∈ Ico s t, zI w 1 R (b i) n - ∑ i ∈ Ico s t, dens w (b i)) ^ 2 ≤
        (64 * (j + 1) * X) * ∑ i ∈ Ico s t, dens w (b i) + 10 * W ^ 2 := by
    intro s t _ htN
    have hsubN : Ico s t ⊆ range N := fun i hi => by
      simp only [mem_Ico, mem_range] at hi ⊢; omega
    have hinj : Set.InjOn b (Ico s t : Finset ℕ) := hb.mono (by exact_mod_cast hsubN)
    have hIm : ∀ m ∈ (Ico s t).image b, 2 ≤ m ∧ w m ≤ m ^ 2 := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
      have := mem_range.1 (hsubN hi)
      exact ⟨hb2 i this, hw i this⟩
    have h := second_moment_uniform w le_rfl ((Ico s t).image b) (fun m hm => (hIm m hm).1)
      (fun m hm => (hIm m hm).2) hR1 X
    simp only [Finset.sum_image hinj] at h
    refine h.trans ?_
    set B := ∑ i ∈ Ico s t, dens w (b i) with hB
    have hB0 : 0 ≤ B := Finset.sum_nonneg (fun i _ => hd0 i)
    have hBR : B ≤ R := by
      rw [hRr]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsubN (fun i _ _ => hd0 i)).trans hmass
    have hWle : ∑ i ∈ Ico s t, (w (b i) : ℝ) ≤ W :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubN (fun i _ _ => by positivity)
    have hW0 : 0 ≤ ∑ i ∈ Ico s t, (w (b i) : ℝ) := Finset.sum_nonneg (fun i _ => by positivity)
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlR : Real.log R ≤ j := by
      rw [hRr, Real.log_pow]
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    have hlB : Real.log (2 + B) ≤ j + 2 := by
      have h1 : 2 + B ≤ 2 ^ (j + 2) := by
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        rw [hRr] at hBR
        rw [pow_add]; linarith
      have h2 := Real.log_le_log (by linarith) h1
      rw [Real.log_pow] at h2
      push_cast at h2
      have : (0 : ℝ) ≤ j := by positivity
      nlinarith
    have e1 : 4 * B ^ 2 / R ≤ 4 * B := by
      rw [div_le_iff₀ hRpos]; nlinarith
    have e2 : B * (3 + 20 * Real.log (2 + B) + 2 * Real.log R) + 4 * B ^ 2 / R ≤
        64 * (j + 1) * B := by
      have hj : (0 : ℝ) ≤ j := by positivity
      have : B * (3 + 20 * Real.log (2 + B) + 2 * Real.log R) ≤
          B * (3 + 20 * (j + 2) + 2 * j) := by gcongr
      nlinarith [mul_nonneg hB0 hj]
    calc _ ≤ X * (64 * (j + 1) * B) + (2 * (1 : ℕ) + 8) * W ^ 2 := by gcongr
      _ = _ := by push_cast; ring
  have hmaxi := maximal_inequality (Icc 1 X) (fun i n => zI w 1 R (b i) n)
    (fun i => dens w (b i)) (fun i n => zI_nonneg _ _ _ _ _) hd0 hd1 hmass
    (V := 64 * (j + 1) * X) (E := 10 * W ^ 2) (by positivity) (by positivity) hH hblock
  -- the discarded hits
  set loss : ℕ → ℝ := fun n =>
    ∑ i ∈ range N, ((if Hit w 1 n (b i) then (1 : ℝ) else 0) - zI w 1 R (b i) n) with hloss
  have hloss0 : ∀ n, 0 ≤ loss n := fun n =>
    Finset.sum_nonneg (fun i _ => sub_nonneg.2 (zI_le_hit _ _ _ _ _))
  have hlossX : ∑ n ∈ Icc 1 X, loss n ≤ 2 * X := by
    have h := sum_loss_le w (a0 := 1) le_rfl hR1 ((range N).image b) (by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
      exact hb2 i (mem_range.1 hi)) X
    simp only [Finset.sum_image hb] at h
    refine h.trans ?_
    rw [div_le_iff₀ hRpos, hRr]
    have := mul_le_mul_of_nonneg_right hmass hXr
    linarith
  have hmark := (card_filter_mul_le (Icc 1 X) loss (fun n _ => hloss0 n) H).trans hlossX
  have hsub : (Icc 1 X).filter (fun n => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, dens w (b i)|) ⊆
      (Icc 1 X).filter (fun n => ∃ k ≤ N, H + 2 ≤
        |∑ i ∈ range k, zI w 1 R (b i) n - ∑ i ∈ range k, dens w (b i)|) ∪
      (Icc 1 X).filter (fun n => H ≤ loss n) := by
    intro n hn
    simp only [mem_filter, mem_union] at hn ⊢
    obtain ⟨hnX, k, hkN, hk⟩ := hn
    by_cases hc : H ≤ loss n
    · exact Or.inr ⟨hnX, hc⟩
    · refine Or.inl ⟨hnX, k, hkN, ?_⟩
      push Not at hc
      set l := ∑ i ∈ range k, ((if Hit w 1 n (b i) then (1 : ℝ) else 0) - zI w 1 R (b i) n) with hl
      have hl0 : 0 ≤ l := Finset.sum_nonneg (fun i _ => sub_nonneg.2 (zI_le_hit _ _ _ _ _))
      have hll : l ≤ loss n := Finset.sum_le_sum_of_subset_of_nonneg (range_mono hkN)
        (fun i _ _ => sub_nonneg.2 (zI_le_hit _ _ _ _ _))
      have e : ∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
          ∑ i ∈ range k, dens w (b i) =
          (∑ i ∈ range k, zI w 1 R (b i) n - ∑ i ∈ range k, dens w (b i)) + l := by
        rw [hl, Finset.sum_sub_distrib]; ring
      rw [e] at hk
      have := hk.trans (abs_add_le _ _)
      rw [abs_of_nonneg hl0] at this
      linarith
  have hcard : (((Icc 1 X).filter (fun n => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, dens w (b i)|)).card : ℝ) ≤
      (((Icc 1 X).filter (fun n => ∃ k ≤ N, H + 2 ≤
        |∑ i ∈ range k, zI w 1 R (b i) n - ∑ i ∈ range k, dens w (b i)|)).card : ℝ) +
      (((Icc 1 X).filter (fun n => H ≤ loss n)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  rw [← le_div_iff₀ (by positivity)] at hmaxi hmark
  refine (hcard.trans (add_le_add hmaxi hmark)).trans ?_
  have hj2 : ((j : ℝ) + 2) ^ 2 ≤ 4 * (j + 1) ^ 2 := by
    have : (0 : ℝ) ≤ j := by positivity
    nlinarith
  calc (j + 2) ^ 2 * (64 * (j + 1) * X * 2 ^ j + 2 ^ (j + 1) * (10 * W ^ 2)) / H ^ 2 + 2 * X / H
      = ((j : ℝ) + 2) ^ 2 * (64 * (j + 1) * X * 2 ^ j / H ^ 2) + 2 * X / H +
          (j + 2) ^ 2 * (2 ^ (j + 1) * (10 * W ^ 2)) / H ^ 2 := by ring
    _ ≤ 4 * (j + 1) ^ 2 * (64 * (j + 1) * X * 2 ^ j / H ^ 2) + 2 * X / H +
          (j + 2) ^ 2 * (2 ^ (j + 1) * (10 * W ^ 2)) / H ^ 2 := by gcongr
    _ = _ := by ring

/-- A periodic predicate has `Q` times its number of solutions modulo `L` in `1, …, L * Q`. -/
lemma card_periodic (P : ℕ → Prop) [DecidablePred P] {L : ℕ} (hP : Function.Periodic P L) (Q : ℕ) :
    ((Icc 1 (L * Q)).filter P).card = Q * ((range L).filter P).card := by
  have e : ∀ n, Icc 1 n = Ico 1 (1 + n) := fun n => by ext; simp only [mem_Icc, mem_Ico]; omega
  rw [e]
  induction Q with
  | zero => simp
  | succ Q ih =>
    have hu : Ico 1 (1 + L * (Q + 1)) = Ico 1 (1 + L * Q) ∪ Ico (1 + L * Q) (1 + L * Q + L) := by
      rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]; congr 1; ring
    rw [hu, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_Ico_card_eq_of_periodic _ _ _ hP, Nat.count_eq_card_filter_range]
    ring

/-- The finite maximal estimate for the residue tests `r mod (b i) ^ 2 < w (b i)`, for `r` uniform
modulo any common multiple `L` of the squares. -/
theorem residue_maximal (w b : ℕ → ℕ) {N j L : ℕ} {H : ℝ}
    (hb : Set.InjOn b (range N : Finset ℕ))
    (hb2 : ∀ i < N, 2 ≤ b i) (hw : ∀ i < N, w (b i) ≤ b i ^ 2)
    (hmass : ∑ i ∈ range N, dens w (b i) ≤ 2 ^ j) (hH : 0 < H) (hL : 0 < L)
    (hdvd : ∀ i < N, b i ^ 2 ∣ L) :
    (((range L).filter (fun r => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, dens w (b i)|)).card : ℝ) ≤
      L * (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H) := by
  set P : ℕ → Prop := fun r => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, dens w (b i)| with hPdef
  set c := 256 * ((j : ℝ) + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H with hc
  obtain ⟨K, hK⟩ := prefix_count_le w b hb hb2 hw hmass hH
  have hper : Function.Periodic P L := by
    intro r
    simp only [hPdef]
    apply propext
    refine exists_congr fun k => and_congr_right fun hk => ?_
    have : ∀ i ∈ range k, (if (r + L) % b i ^ 2 < w (b i) then (1 : ℝ) else 0) =
        if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0 := by
      intro i hi
      obtain ⟨q, hq⟩ := hdvd i (by have := mem_range.1 hi; omega)
      rw [hq, Nat.add_mul_mod_self_left]
    rw [Finset.sum_congr rfl this]
  have hQ : ∀ Q : ℕ, (Q : ℝ) * ((range L).filter P).card ≤ Q * (L * c) + (K + L) := by
    intro Q
    have hsub : (Icc 1 (L * Q)).filter P ⊆ (Icc 1 (L * Q)).filter (fun n => ∃ k ≤ N, 2 * H + 2 ≤
        |∑ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) -
          ∑ i ∈ range k, dens w (b i)|) ∪ range L := by
      intro n hn
      simp only [mem_filter, mem_union, mem_range] at hn ⊢
      by_cases hnL : n < L
      · exact Or.inr hnL
      · refine Or.inl ⟨hn.1, ?_⟩
        obtain ⟨k, hkN, hk⟩ := hn.2
        refine ⟨k, hkN, ?_⟩
        have : ∀ i ∈ range k, (if Hit w 1 n (b i) then (1 : ℝ) else 0) =
            if n % b i ^ 2 < w (b i) then (1 : ℝ) else 0 := by
          intro i hi
          have hiN : i < N := by have := mem_range.1 hi; omega
          have h1 := Nat.le_of_dvd hL (hdvd i hiN)
          simp only [hit_iff_mod (a0 := 1) (by have := hb2 i hiN; omega) (hw i hiN)
            (by omega : 1 * b i ^ 2 ≤ n)]
        rw [Finset.sum_congr rfl this]
        exact hk
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_periodic P hper Q, card_range] at h1
    have h2 := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h2
    have h3 := hK (L * Q)
    push_cast at h3
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, hQ'⟩ := exists_nat_gt ((K + L) / ((((range L).filter P).card : ℝ) - L * c))
  rw [div_lt_iff₀ (by linarith)] at hQ'
  have := hQ Q
  linarith

/-! ### The Borel–Cantelli step -/

/-- An eventual bound becomes a bound for every index if the two sides vanish together. -/
lemma exists_bound_all {f g : ℕ → ℝ} {K₁ : ℝ} (hK : 0 ≤ K₁) (hf : ∀ n, 0 ≤ f n)
    (hg : ∀ n, 0 ≤ g n) (hfg : ∀ n, g n = 0 → f n = 0) (h : ∀ᶠ n in atTop, f n ≤ K₁ * g n) :
    ∃ K, ∀ n, f n ≤ K * g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hs : 0 ≤ ∑ i ∈ range N, f i / g i :=
    Finset.sum_nonneg fun i _ => div_nonneg (hf i) (hg i)
  refine ⟨K₁ + ∑ i ∈ range N, f i / g i, fun n => ?_⟩
  rcases (hg n).eq_or_lt with h0 | h0
  · rw [hfg n h0.symm, ← h0]; simp
  by_cases hn : N ≤ n
  · have := hN n hn
    nlinarith
  · have h1 : f n / g n ≤ ∑ i ∈ range N, f i / g i :=
      Finset.single_le_sum (f := fun i => f i / g i)
        (fun i _ => div_nonneg (hf i) (hg i)) (mem_range.2 (by omega))
    rw [div_le_iff₀ h0] at h1
    nlinarith

/-- The strong law from the maximal estimate over prefixes of mass at most `2 ^ j`. -/
theorem strong_law_of_maximal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : ℕ → Ω → Prop)
    [∀ i, DecidablePred (A i)] (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (hA : ∀ i, d i = 0 → ∀ ω, ¬ A i ω)
    (hS : Tendsto (fun N => ∑ i ∈ range N, d i) atTop atTop)
    (hmax : ∀ (j N : ℕ) (H : ℝ), 0 < H → ∑ i ∈ range N, d i ≤ 2 ^ j →
      μ {ω | ∃ k ≤ N, 2 * H + 3 ≤
        |∑ i ∈ range k, (if A i ω then (1 : ℝ) else 0) - ∑ i ∈ range k, d i|} ≤
        ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 3 / H))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ N : ℕ,
      |∑ i ∈ range N, (if A i ω then (1 : ℝ) else 0) - ∑ i ∈ range N, d i| ≤
        K * (√(∑ i ∈ range N, d i) * Real.log (2 + ∑ i ∈ range N, d i) ^ (2 + ε)) := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ range k, d i with hSdef
  have hSmono : Monotone S := fun a b hab =>
    Finset.sum_le_sum_of_subset_of_nonneg (range_mono hab) (fun i _ _ => hd i)
  have hSnn : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg (fun i _ => hd i)
  have hpre : ∀ j : ℕ, ∃ N, S N ≤ 2 ^ j ∧ ∀ n, S n ≤ 2 ^ j → n ≤ N := by
    intro j
    obtain ⟨N0, hN0⟩ := (hS.eventually_gt_atTop ((2 : ℝ) ^ j)).exists
    have hle : ∀ n, S n ≤ 2 ^ j → n ≤ N0 := by
      intro n hn
      by_contra hc
      push Not at hc
      have := hSmono hc.le
      simp only [hSdef] at this hn
      linarith
    refine ⟨Nat.findGreatest (fun n => S n ≤ 2 ^ j) N0, ?_, ?_⟩
    · exact Nat.findGreatest_spec (P := fun n => S n ≤ 2 ^ j) (Nat.zero_le N0) (by simp [hSdef])
    · intro n hn
      exact Nat.le_findGreatest (hle n hn) hn
  choose T hT1 hT2 using hpre
  set H : ℕ → ℝ := fun j => √(2 ^ j) * ((j : ℝ) + 1) ^ (2 + ε) with hHdef
  have hH1 : ∀ j, 1 ≤ H j := by
    intro j
    have a : 1 ≤ √((2 : ℝ) ^ j) := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
    have b : 1 ≤ ((j : ℝ) + 1) ^ (2 + ε) :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) (by linarith)
    exact one_le_mul_of_one_le_of_one_le a b
  set Bad : ℕ → Set Ω := fun j => {ω | ∃ k ≤ T j, 2 * H j + 3 ≤
        |∑ i ∈ range k, (if A i ω then (1 : ℝ) else 0) - ∑ i ∈ range k, d i|} with hBad
  set g : ℕ → ℝ := fun j =>
    256 * (((j + 1 : ℕ) : ℝ) ^ (1 + 2 * ε))⁻¹ + 3 * (((j + 1 : ℕ) : ℝ) ^ (2 + ε))⁻¹ with hg
  have hgs : Summable g := by
    have a := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow_inv.2 (by linarith : (1 : ℝ) < 1 + 2 * ε))
    have b := (summable_nat_add_iff 1).2
      (Real.summable_nat_rpow_inv.2 (by linarith : (1 : ℝ) < 2 + ε))
    exact (a.mul_left 256).add (b.mul_left 3)
  have hbound : ∀ j, μ (Bad j) ≤ ENNReal.ofReal (g j) := by
    intro j
    refine (hmax j (T j) (H j) (by linarith [hH1 j]) (hT1 j)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    have e1 : H j ^ 2 = 2 ^ j * ((j : ℝ) + 1) ^ (4 + 2 * ε) := by
      simp only [hHdef]
      rw [mul_pow, Real.sq_sqrt h2.le, ← Real.rpow_natCast (((j : ℝ) + 1) ^ (2 + ε)) 2,
        ← Real.rpow_mul hj.le]
      congr 2; push_cast; ring
    have e2 : ((j : ℝ) + 1) ^ (4 + 2 * ε) = ((j : ℝ) + 1) ^ 3 * ((j : ℝ) + 1) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_natCast ((j : ℝ) + 1) 3, ← Real.rpow_add hj]
      congr 1; push_cast; ring
    have hp : 0 < ((j : ℝ) + 1) ^ (1 + 2 * ε) := Real.rpow_pos_of_pos hj _
    have hp2 : 0 < ((j : ℝ) + 1) ^ (2 + ε) := Real.rpow_pos_of_pos hj _
    have e3 : 256 * ((j : ℝ) + 1) ^ 3 * 2 ^ j / H j ^ 2 =
        256 * (((j : ℝ) + 1) ^ (1 + 2 * ε))⁻¹ := by
      rw [e1, e2]; field_simp
    have e4 : 3 / H j ≤ 3 * (((j : ℝ) + 1) ^ (2 + ε))⁻¹ := by
      rw [div_eq_mul_inv]
      gcongr
      have : 1 ≤ √((2 : ℝ) ^ j) := Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num))
      simp only [hHdef]
      nlinarith
    simp only [hg]
    push_cast
    rw [e3]
    linarith
  have hsum : ∑' j, μ (Bad j) ≠ ⊤ :=
    ne_top_of_le_ne_top hgs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hω
  apply exists_bound_all (K₁ := 5 * √2 * 3 ^ (2 + ε)) (by positivity) (fun _ => abs_nonneg _)
  · intro N
    exact mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith [hSnn N])) _)
  · intro N h0
    have hl : 0 < Real.log (2 + S N) := Real.log_pos (by linarith [hSnn N])
    have hSN : S N = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact (Real.sqrt_eq_zero (hSnn N)).1 h
      · exact absurd h (Real.rpow_pos_of_pos hl _).ne'
    have hdi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).1 hSN
    have : ∑ i ∈ range N, (if A i ω then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [hA i (hdi i hi) ω]
    rw [this]
    change |0 - S N| = 0
    rw [hSN]; simp
  · filter_upwards [hS.eventually_gt_atTop ((2 : ℝ) ^ J)] with N hN
    change (2 : ℝ) ^ J < S N at hN
    change |_ - S N| ≤ _ * (√(S N) * Real.log (2 + S N) ^ (2 + ε))
    have hSN1 : 1 ≤ S N := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hN.le
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hSN1 (by norm_num : (1 : ℝ) < 2)
    have hJn : J < n + 1 := by
      by_contra hc
      push Not at hc
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc
      linarith
    have hnot := hJ (n + 1) hJn.le
    have hlt : |∑ i ∈ range N, (if A i ω then (1 : ℝ) else 0) - S N| < 2 * H (n + 1) + 3 := by
      by_contra hc
      push Not at hc
      exact hnot ⟨N, hT2 (n + 1) N hn2.le, hc⟩
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hℓ : ((n + 1 : ℕ) : ℝ) + 1 ≤ 3 * Real.log (2 + S N) := by
      have h1 : (2 : ℝ) ^ (n + 2) ≤ (2 + S N) ^ 2 := by
        rw [pow_add]; nlinarith [sq_nonneg (S N - 2), sq_nonneg (S N)]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2 ⊢
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have hsq : √((2 : ℝ) ^ (n + 1)) ≤ √2 * √(S N) := by
      rw [← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt
      rw [pow_succ]; linarith
    have hHle : H (n + 1) ≤ √2 * √(S N) * (3 ^ (2 + ε) * Real.log (2 + S N) ^ (2 + ε)) := by
      rw [← Real.mul_rpow (by norm_num) (Real.log_nonneg (by linarith))]
      simp only [hHdef]
      gcongr
    calc _ ≤ 5 * H (n + 1) := by linarith [hH1 (n + 1)]
      _ ≤ 5 * (√2 * √(S N) * (3 ^ (2 + ε) * Real.log (2 + S N) ^ (2 + ε))) := by gcongr
      _ = _ := by ring

/-! ### Corollary 3: consistent uniform residues -/

/-- `z h` is a random residue modulo `h`, for every `h ≥ 1`: each `z h` is measurable and uniform
on `ZMod h`, and the residues are consistent under divisibility. The value `z 0` plays no role. -/
structure UniformResidues {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (z : (h : ℕ) → Ω → ZMod h) : Prop where
  measurable : ∀ h, 1 ≤ h → ∀ a : ZMod h, MeasurableSet {ω | z h ω = a}
  uniform : ∀ h, 1 ≤ h → ∀ a : ZMod h, μ {ω | z h ω = a} = (h : ENNReal)⁻¹
  consistent : ∀ h k (hk : h ∣ k), 1 ≤ h → 1 ≤ k → ∀ ω, ZMod.castHom hk (ZMod h) (z k ω) = z h ω

lemma UniformResidues.val_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : (h : ℕ) → Ω → ZMod h} (hz : UniformResidues μ z) {h k : ℕ} (hk : h ∣ k) (h1 : 1 ≤ h)
    (k1 : 1 ≤ k) (ω : Ω) : (z h ω).val = (z k ω).val % h := by
  have : NeZero k := ⟨by omega⟩
  rw [← hz.consistent h k hk h1 k1 ω]
  conv_lhs => rw [← ZMod.natCast_zmod_val (z k ω)]
  rw [map_natCast, ZMod.val_natCast]

lemma UniformResidues.maximal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : (h : ℕ) → Ω → ZMod h} (hz : UniformResidues μ z) (w b : ℕ → ℕ) {N j : ℕ} {H : ℝ}
    (hb : Set.InjOn b (range N : Finset ℕ))
    (hb2 : ∀ i < N, 2 ≤ b i) (hw : ∀ i < N, w (b i) ≤ b i ^ 2)
    (hmass : ∑ i ∈ range N, dens w (b i) ≤ 2 ^ j) (hH : 0 < H) :
    μ {ω | ∃ k ≤ N, 2 * H + 3 ≤
      |∑ i ∈ range k, (if (z (b i ^ 2) ω).val < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, dens w (b i)|} ≤
      ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 3 / H) := by
  set L := ∏ i ∈ range N, b i ^ 2 with hLdef
  have hL : 0 < L := Finset.prod_pos fun i hi => by
    have := hb2 i (mem_range.1 hi); positivity
  have hdvd : ∀ i < N, b i ^ 2 ∣ L := fun i hi =>
    Finset.dvd_prod_of_mem (fun i => b i ^ 2) (mem_range.2 hi)
  have hres := residue_maximal w b hb hb2 hw hmass hH hL hdvd
  set B := (range L).filter (fun r => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, dens w (b i)|) with hB
  have : NeZero L := ⟨hL.ne'⟩
  have hsub : {ω | ∃ k ≤ N, 2 * H + 3 ≤
      |∑ i ∈ range k, (if (z (b i ^ 2) ω).val < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, dens w (b i)|} ⊆ ⋃ r ∈ B, {ω | z L ω = (r : ZMod L)} := by
    rintro ω ⟨k, hkN, hk⟩
    simp only [Set.mem_iUnion]
    refine ⟨(z L ω).val, ?_, (ZMod.natCast_zmod_val _).symm⟩
    rw [hB, mem_filter, mem_range]
    refine ⟨ZMod.val_lt _, k, hkN, ?_⟩
    have : ∀ i ∈ range k,
        (if (z (b i ^ 2) ω).val < w (b i) then (1 : ℝ) else 0) =
          if (z L ω).val % b i ^ 2 < w (b i) then (1 : ℝ) else 0 := by
      intro i hi
      have hiN : i < N := by have := mem_range.1 hi; omega
      have h1 : 1 ≤ b i ^ 2 := Nat.one_le_pow _ _ (by have := hb2 i hiN; omega)
      simp only [hz.val_eq (hdvd i hiN) h1 hL ω]
    rw [Finset.sum_congr rfl this] at hk
    linarith
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  calc _ ≤ μ (⋃ r ∈ B, {ω | z L ω = (r : ZMod L)}) := measure_mono hsub
    _ ≤ ∑ r ∈ B, μ {ω | z L ω = (r : ZMod L)} := measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal (B.card * (L : ℝ)⁻¹) := by
        simp only [hz.uniform L hL, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hLr,
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [← div_eq_mul_inv, div_le_iff₀ hLr]
        refine hres.trans ?_
        rw [mul_comm]
        gcongr
        norm_num

lemma sum_Icc_two (f : ℕ → ℝ) (Y : ℕ) : ∑ m ∈ Icc 2 Y, f m = ∑ i ∈ range (Y - 1), f (i + 2) := by
  have : Icc 2 Y = Ico 2 (Y + 1) := by ext; simp only [mem_Icc, mem_Ico]; omega
  rw [this, Finset.sum_Ico_eq_sum_range, show Y + 1 - 2 = Y - 1 by omega]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

/-- **Corollary 3** for every probability space with consistent uniform residues. The bound holds
for every cutoff `Y`, with one `K` depending on the sample point and on `ε`. -/
theorem strong_law_uniformResidues {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : (h : ℕ) → Ω → ZMod h} (hz : UniformResidues μ z) (w : ℕ → ℕ)
    (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (hM : Tendsto (fun Y => ∑ m ∈ Icc 2 Y, dens w m) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ K : ℝ, ∀ Y : ℕ,
      |(((Icc 2 Y).filter (fun m => (z (m ^ 2) ω).val < w m)).card : ℝ) -
          ∑ m ∈ Icc 2 Y, dens w m| ≤
        K * (√(∑ m ∈ Icc 2 Y, dens w m) *
          Real.log (2 + ∑ m ∈ Icc 2 Y, dens w m) ^ (2 + ε)) := by
  have hS : Tendsto (fun N => ∑ i ∈ range N, dens w (i + 2)) atTop atTop := by
    have := hM.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp only [Function.comp]
    rw [sum_Icc_two, Nat.add_sub_cancel]
  have hmax := fun (j N : ℕ) (H : ℝ) (hH : 0 < H) hmass =>
    hz.maximal w (fun i => i + 2) (N := N) (j := j)
      (fun a _ b _ hab => Nat.add_right_cancel hab) (fun i _ => Nat.le_add_left 2 i)
      (fun i _ => hw _ (Nat.le_add_left 2 i)) hmass hH
  have hempty : ∀ i, dens w (i + 2) = 0 →
      ∀ ω, ¬ (z ((i + 2) ^ 2) ω).val < w (i + 2) := by
    intro i hi ω
    have : w (i + 2) = 0 := by
      unfold dens at hi
      have h0 : ((i + 2 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      exact_mod_cast (div_eq_zero_iff.1 hi).resolve_right h0
    simp [this]
  have h := strong_law_of_maximal μ (fun i ω => (z ((i + 2) ^ 2) ω).val < w (i + 2))
    (fun i => dens w (i + 2)) (fun i => dens_nonneg _ _) hempty hS hmax hε
  filter_upwards [h] with ω hω
  obtain ⟨K, hK⟩ := hω
  refine ⟨K, fun Y => ?_⟩
  rw [← Finset.sum_boole, sum_Icc_two, sum_Icc_two]
  exact hK (Y - 1)

/-! ### Profinite integers with Haar measure -/

/-- The consistent families of residues, as a subgroup of `∏ h ≥ 1, ZMod h`. -/
def consistentResidues : AddSubgroup ((h : ℕ+) → ZMod h) where
  carrier := {x | ∀ (h k : ℕ+) (hk : (h : ℕ) ∣ k), ZMod.castHom hk (ZMod h) (x k) = x h}
  zero_mem' := fun h k hk => by simp only [Pi.zero_apply, map_zero]
  add_mem' := fun {x y} hx hy h k hk => by
    simp only [Pi.add_apply, map_add, hx h k hk, hy h k hk]
  neg_mem' := fun {x} hx h k hk => by simp only [Pi.neg_apply, map_neg, hx h k hk]

/-- The profinite integers: consistent families of residues modulo all `h ≥ 1`. The topology is
induced by the product of the discrete spaces `ZMod h`. -/
def ProfiniteInt : Type := consistentResidues

namespace ProfiniteInt

instance : AddCommGroup ProfiniteInt := inferInstanceAs (AddCommGroup consistentResidues)
instance : TopologicalSpace ProfiniteInt := inferInstanceAs (TopologicalSpace consistentResidues)
instance : IsTopologicalAddGroup ProfiniteInt :=
  inferInstanceAs (IsTopologicalAddGroup consistentResidues)
instance : T2Space ProfiniteInt := inferInstanceAs (T2Space consistentResidues)

instance : CompactSpace ProfiniteInt := by
  have hclosed : IsClosed (consistentResidues : Set ((h : ℕ+) → ZMod h)) := by
    have : (consistentResidues : Set ((h : ℕ+) → ZMod h)) =
        ⋂ (h : ℕ+) (k : ℕ+) (hk : (h : ℕ) ∣ k),
          {x | ZMod.castHom hk (ZMod h) (x k) = x h} := by
      ext x; simp only [Set.mem_iInter]; rfl
    rw [this]
    refine isClosed_iInter fun h => isClosed_iInter fun k => isClosed_iInter fun hk => ?_
    exact isClosed_eq (continuous_of_discreteTopology.comp (continuous_apply k))
      (continuous_apply h)
  exact isCompact_iff_compactSpace.1 hclosed.isCompact

instance : MeasurableSpace ProfiniteInt := borel ProfiniteInt
instance : BorelSpace ProfiniteInt := ⟨rfl⟩

/-- The coordinate of `x` at `h ≥ 1`. -/
def coord (x : ProfiniteInt) (h : ℕ+) : ZMod h := Subtype.val (p := (· ∈ consistentResidues)) x h

lemma coord_consistent (x : ProfiniteInt) (h k : ℕ+) (hk : (h : ℕ) ∣ k) :
    ZMod.castHom hk (ZMod h) (x.coord k) = x.coord h :=
  Subtype.property (p := (· ∈ consistentResidues)) x h k hk

lemma coord_add (x y : ProfiniteInt) (h : ℕ+) : (x + y).coord h = x.coord h + y.coord h := rfl

lemma continuous_coord (h : ℕ+) : Continuous fun x : ProfiniteInt => x.coord h :=
  (continuous_apply h).comp
    (continuous_subtype_val (p := (· ∈ consistentResidues)))

/-- Reduction modulo `h`, for `h ≥ 1`. (The value at `h = 0` is the junk value `0`.) -/
def residue (h : ℕ) (x : ProfiniteInt) : ZMod h :=
  if hh : 0 < h then x.coord (h.toPNat hh) else 0

lemma residue_eq {h : ℕ} (hh : 1 ≤ h) (x : ProfiniteInt) : residue h x = x.coord (h.toPNat hh) :=
  dite_eq_left hh

/-- The image of an integer in the profinite integers. -/
def ofInt (n : ℤ) : ProfiniteInt :=
  Subtype.mk (p := (· ∈ consistentResidues)) (fun _ => (n : ZMod _)) fun _ _ _ => map_intCast _ n

lemma coord_ofInt (n : ℤ) (h : ℕ+) : (ofInt n).coord h = n := rfl

/-- The normalized Haar measure. -/
def haar : Measure ProfiniteInt := Measure.addHaarMeasure ⊤

instance : haar.IsAddLeftInvariant := inferInstanceAs (Measure.addHaarMeasure ⊤).IsAddLeftInvariant

instance : IsProbabilityMeasure haar :=
  ⟨Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts ProfiniteInt))⟩

lemma residue_add {h : ℕ} (hh : 1 ≤ h) (x y : ProfiniteInt) :
    residue h (x + y) = residue h x + residue h y := by
  rw [residue_eq hh, residue_eq hh, residue_eq hh, coord_add]
  rfl

lemma residue_ofInt {h : ℕ} (hh : 1 ≤ h) (n : ℤ) : residue h (ofInt n) = n := by
  rw [residue_eq hh, coord_ofInt]
  rfl

lemma measurableSet_residue {h : ℕ} (hh : 1 ≤ h) (a : ZMod h) :
    MeasurableSet {x | residue h x = a} := by
  have hcont : Continuous (residue h) := by
    rw [show residue h = fun x => x.coord (h.toPNat hh) from funext (residue_eq hh)]
    exact continuous_coord _
  exact ((isOpen_discrete {a}).preimage hcont).measurableSet

/-- Haar measure gives every residue class modulo `h ≥ 1` the mass `1 / h`. -/
theorem haar_residue {h : ℕ} (hh : 1 ≤ h) (a : ZMod h) :
    haar {x | residue h x = a} = (h : ENNReal)⁻¹ := by
  have : NeZero h := ⟨by omega⟩
  have htrans : ∀ a : ZMod h, haar {x | residue h x = a} = haar {x | residue h x = 0} := by
    intro a
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    rw [← measure_preimage_add haar (ofInt n)]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, residue_add hh, residue_ofInt hh,
      add_eq_left]
  have hsum : ∑ a : ZMod h, haar {x | residue h x = a} = 1 := by
    rw [← measure_univ (μ := haar), ← measure_biUnion_finset]
    · congr 1; ext x; simp
    · intro a _ b _ hab
      refine Set.disjoint_left.2 fun x hx hy => hab ?_
      exact hx.symm.trans hy
    · exact fun a _ => measurableSet_residue hh a
  rw [htrans a]
  simp only [htrans, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- The reductions of a Haar-random profinite integer are consistent uniform residues. -/
theorem uniformResidues : UniformResidues haar residue where
  measurable := fun _ hh a => measurableSet_residue hh a
  uniform := fun _ hh a => haar_residue hh a
  consistent := fun h k hk h1 k1 x => by
    rw [residue_eq h1, residue_eq k1]
    exact x.coord_consistent (h.toPNat h1) (k.toPNat k1) hk

end ProfiniteInt

/-- **Corollary 3**: the strong law (8) for almost every profinite integer. -/
theorem erdos676_strong_law_profinite (w : ℕ → ℕ) (hw : ∀ m, 2 ≤ m → w m ≤ m ^ 2)
    (hM : Tendsto (fun Y => ∑ m ∈ Icc 2 Y, dens w m) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ z ∂ProfiniteInt.haar, ∃ K : ℝ, ∀ Y : ℕ,
      |(((Icc 2 Y).filter (fun m => (z.residue (m ^ 2)).val < w m)).card : ℝ) -
          ∑ m ∈ Icc 2 Y, dens w m| ≤
        K * (√(∑ m ∈ Icc 2 Y, dens w m) *
          Real.log (2 + ∑ m ∈ Icc 2 Y, dens w m) ^ (2 + ε)) :=
  strong_law_uniformResidues ProfiniteInt.uniformResidues w hw hM hε

/-! ### Corollary 4: Lebesgue almost every real number -/

/-- For `y ≥ 0`, the fractional part of `y / q` is below `v / q` exactly when `⌊y⌋ mod q < v`. -/
lemma fract_div_lt_iff {y : ℝ} (hy : 0 ≤ y) {q : ℕ} (hq : 0 < q) (v : ℕ) :
    Int.fract (y / q) < (v : ℝ) / q ↔ ⌊y⌋₊ % q < v := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : ((⌊y / q⌋ : ℤ) : ℝ) = ((⌊y⌋₊ / q : ℕ) : ℝ) := by
    rw [← Nat.floor_div_natCast, natCast_floor_eq_intCast_floor (by positivity)]
  have h2 : Int.fract (y / q) = (y - q * ((⌊y⌋₊ / q : ℕ) : ℝ)) / q := by
    rw [← Int.self_sub_floor, h1]; field_simp
  rw [h2, div_lt_div_iff_of_pos_right hqr, sub_lt_iff_lt_add,
    show (v : ℝ) + q * ((⌊y⌋₊ / q : ℕ) : ℝ) = ((v + q * (⌊y⌋₊ / q) : ℕ) : ℝ) by push_cast; ring,
    ← Nat.floor_lt hy]
  have := Nat.div_add_mod ⌊y⌋₊ q
  omega

/-- For `x` uniform on `[0, 1)`, the probability that `⌊q x⌋` satisfies `P` is at most the
proportion of `r` in `0, …, q - 1` with `P r`. -/
lemma volume_floor_le {q : ℕ} (hq : 0 < q) (P : ℕ → Prop) :
    volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ P ⌊(q : ℝ) * x⌋₊} ≤
      ENNReal.ofReal (((range q).filter P).card / q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsub : {x : ℝ | x ∈ Set.Ico 0 1 ∧ P ⌊(q : ℝ) * x⌋₊} ⊆
      ⋃ r ∈ (range q).filter P, Set.Ico ((r : ℝ) / q) ((r + 1) / q) := by
    rintro x ⟨⟨h0, h1⟩, hP⟩
    simp only [Set.mem_iUnion]
    have hqx : 0 ≤ (q : ℝ) * x := by positivity
    refine ⟨⌊(q : ℝ) * x⌋₊, mem_filter.2 ⟨mem_range.2 ?_, hP⟩, ?_, ?_⟩
    · rw [Nat.floor_lt hqx]; nlinarith
    · rw [div_le_iff₀ hqr, mul_comm x]; exact Nat.floor_le hqx
    · rw [lt_div_iff₀ hqr, mul_comm x]; exact Nat.lt_floor_add_one _
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
  have : ∀ r : ℕ, volume (Set.Ico ((r : ℝ) / q) ((r + 1) / q)) = ENNReal.ofReal (1 / q) := by
    intro r; rw [Real.volume_Ico]; congr 1; ring
  simp only [this, Finset.sum_const, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- The proportion of `x ∈ [0, 1)` with `{q x} ∈ [a, b)` is at most `b - a`. -/
lemma volume_fract_le {q : ℕ} (hq : 0 < q) (a b : ℝ) :
    volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ a ≤ Int.fract ((q : ℝ) * x) ∧ Int.fract ((q : ℝ) * x) < b} ≤
      ENNReal.ofReal (b - a) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hsub : {x : ℝ | x ∈ Set.Ico 0 1 ∧ a ≤ Int.fract ((q : ℝ) * x) ∧
      Int.fract ((q : ℝ) * x) < b} ⊆
      ⋃ r ∈ range q, Set.Ico (((r : ℝ) + a) / q) ((r + b) / q) := by
    rintro x ⟨⟨h0, h1⟩, ha, hb⟩
    simp only [Set.mem_iUnion]
    have hqx : 0 ≤ (q : ℝ) * x := by positivity
    have hf : Int.fract ((q : ℝ) * x) = q * x - (⌊(q : ℝ) * x⌋₊ : ℝ) := by
      rw [← Int.self_sub_floor, natCast_floor_eq_intCast_floor hqx]
    rw [hf] at ha hb
    refine ⟨⌊(q : ℝ) * x⌋₊, mem_range.2 ?_, ?_, ?_⟩
    · rw [Nat.floor_lt hqx]; nlinarith
    · rw [div_le_iff₀ hqr]; linarith
    · rw [lt_div_iff₀ hqr]; linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (le_of_eq ?_))
  have : ∀ r : ℕ, volume (Set.Ico (((r : ℝ) + a) / q) ((r + b) / q)) =
      ENNReal.ofReal ((b - a) / q) := by
    intro r; rw [Real.volume_Ico]; congr 1; ring
  simp only [this, Finset.sum_const, nsmul_eq_mul, card_range]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- The finite maximal estimate for the events `{h_i ^ 2 x} < c_i / D`, where all the widths have
the common denominator `D`. -/
lemma rational_maximal (h c : ℕ → ℕ) (hinj : Function.Injective h) (hpos : ∀ i, 0 < h i) {D : ℕ}
    (hD : 0 < D) (hc : ∀ i, c i ≤ D) {N j : ℕ} {H : ℝ} (hH : 0 < H)
    (hmass : ∑ i ∈ range N, (c i : ℝ) / D ≤ 2 ^ j) :
    volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < (c i : ℝ) / D then (1 : ℝ) else 0) -
        ∑ i ∈ range k, (c i : ℝ) / D|} ≤
      ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H) := by
  set P₀ := ∏ i ∈ range N, h i with hP
  have hP0 : 0 < P₀ := Finset.prod_pos fun i _ => hpos i
  set L := 2 * D * P₀ with hL
  have hL0 : 0 < L := by positivity
  set q : ℕ → ℕ := fun i => P₀ / h i with hq
  set b : ℕ → ℕ := fun i => 2 * D * q i with hb
  have hqh : ∀ i < N, q i * h i = P₀ := fun i hi =>
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem h (mem_range.2 hi))
  have hq0 : ∀ i < N, 0 < q i := by
    intro i hi
    rcases Nat.eq_zero_or_pos (q i) with h0 | h0
    · have := hqh i hi; rw [h0] at this; omega
    · exact h0
  have hbh : ∀ i < N, b i * h i = L := by
    intro i hi; simp only [hb, hL]; rw [mul_assoc, hqh i hi]
  have hb0 : ∀ i < N, 0 < b i := fun i hi => by have := hq0 i hi; positivity
  have hbinj : Set.InjOn b (range N : Finset ℕ) := by
    intro i hi l hl hil
    have hi' : i < N := by simpa using hi
    have hl' : l < N := by simpa using hl
    apply hinj
    have e := (hbh i hi').trans (hbh l hl').symm
    rw [hil] at e
    exact Nat.eq_of_mul_eq_mul_left (hb0 l hl') e
  set v : ℕ → ℕ := fun i => c i * (2 * q i) * b i with hv
  set w : ℕ → ℕ := fun m => ∑ i ∈ range N, if b i = m then v i else 0 with hw
  have hwb : ∀ i < N, w (b i) = v i := by
    intro i hi
    simp only [hw]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l hl hli
      have : b l ≠ b i := fun e => hli (hbinj hl (by simpa using hi) e)
      simp [this]
    · intro hni; exact absurd (mem_range.2 hi) hni
  have hdens : ∀ i < N, dens w (b i) = (c i : ℝ) / D := by
    intro i hi
    have h1 : (0 : ℝ) < q i := by exact_mod_cast hq0 i hi
    have h2 : (0 : ℝ) < D := by exact_mod_cast hD
    unfold dens
    rw [hwb i hi]
    simp only [hv, hb]
    push_cast
    field_simp
  have hsumd : ∀ k ≤ N, ∑ i ∈ range k, dens w (b i) = ∑ i ∈ range k, (c i : ℝ) / D := by
    intro k hk
    exact Finset.sum_congr rfl fun i hi => hdens i (by have := mem_range.1 hi; omega)
  have hres := residue_maximal w b (L := L ^ 2) hbinj
    (fun i hi => by
      have := hq0 i hi
      have : 0 < D * q i := by positivity
      simp only [hb]; rw [mul_assoc]; omega)
    (fun i hi => by
      rw [hwb i hi]
      simp only [hv]
      rw [sq]
      apply Nat.mul_le_mul_right
      simp only [hb]
      calc c i * (2 * q i) ≤ D * (2 * q i) := Nat.mul_le_mul_right _ (hc i)
        _ = 2 * D * q i := by ring)
    (by rw [hsumd N le_rfl]; exact hmass) hH (by positivity)
    (fun i hi => pow_dvd_pow_of_dvd ⟨h i, (hbh i hi).symm⟩ 2)
  have hLr : (0 : ℝ) < ((L ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < L ^ 2)
  refine le_trans (measure_mono ?_) ((volume_floor_le (by positivity : 0 < L ^ 2)
    (fun r => ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if r % b i ^ 2 < w (b i) then (1 : ℝ) else 0) -
        ∑ i ∈ range k, dens w (b i)|)).trans (ENNReal.ofReal_le_ofReal ?_))
  · rintro x ⟨hx, k, hkN, hk⟩
    refine ⟨hx, k, hkN, ?_⟩
    rw [hsumd k hkN]
    refine hk.trans (le_of_eq ?_)
    congr 2
    apply Finset.sum_congr rfl
    intro i hi
    have hiN : i < N := by have := mem_range.1 hi; omega
    have hbr : (0 : ℝ) < b i := by exact_mod_cast hb0 i hiN
    have hy : 0 ≤ ((L ^ 2 : ℕ) : ℝ) * x := mul_nonneg hLr.le hx.1
    have h1 := fract_div_lt_iff hy (q := b i ^ 2) (pow_pos (hb0 i hiN) 2) (w (b i))
    have e1 : ((L ^ 2 : ℕ) : ℝ) * x / ((b i ^ 2 : ℕ) : ℝ) = (h i : ℝ) ^ 2 * x := by
      rw [← hbh i hiN]; push_cast; field_simp
    have e2 : (w (b i) : ℝ) / ((b i ^ 2 : ℕ) : ℝ) = (c i : ℝ) / D := by
      rw [← hdens i hiN]; unfold dens; push_cast; rfl
    rw [e1, e2] at h1
    simp only [h1]
  · rw [div_le_iff₀ hLr, mul_comm _ ((L ^ 2 : ℕ) : ℝ)]
    exact_mod_cast hres

/-- The finite maximal estimate on the unit interval for real widths, by approximation from below
with a common denominator. -/
lemma real_maximal (h : ℕ → ℕ) (hinj : Function.Injective h) (hpos : ∀ i, 0 < h i) (δ : ℕ → ℝ)
    (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, δ i ≤ 1) {N j : ℕ} {H : ℝ} (hH : 0 < H)
    (hmass : ∑ i ∈ range N, δ i ≤ 2 ^ j) :
    volume {x : ℝ | x ∈ Set.Ico 0 1 ∧ ∃ k ≤ N, 2 * H + 3 ≤
      |∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < δ i then (1 : ℝ) else 0) -
        ∑ i ∈ range k, δ i|} ≤
      ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 3 / H) := by
  set D := ⌈N * H⌉₊ + N + 1 with hD
  have hD0 : 0 < D := by omega
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hND : (N : ℝ) / D ≤ 1 := by
    rw [div_le_one hDr]; exact_mod_cast (by omega : N ≤ D)
  have hNH : (N : ℝ) / D ≤ 1 / H := by
    rw [div_le_div_iff₀ hDr hH, one_mul]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈N * H⌉₊ ≤ D)
  set c : ℕ → ℕ := fun i => ⌊δ i * D⌋₊ with hc
  have hcD : ∀ i, c i ≤ D := by
    intro i
    apply Nat.floor_le_of_le
    nlinarith [hδ1 i]
  have hlow : ∀ i, (c i : ℝ) / D ≤ δ i := by
    intro i
    rw [div_le_iff₀ hDr]
    exact Nat.floor_le (mul_nonneg (hδ0 i) hDr.le)
  have hup : ∀ i, δ i ≤ (c i : ℝ) / D + 1 / D := by
    intro i
    rw [← add_div, le_div_iff₀ hDr]
    exact (Nat.lt_floor_add_one _).le
  have hrat := rational_maximal h c hinj hpos hD0 hcD (N := N) (j := j) hH
    ((Finset.sum_le_sum fun i _ => hlow i).trans hmass)
  set E := {x : ℝ | x ∈ Set.Ico 0 1 ∧ ∃ k ≤ N, 2 * H + 2 ≤
      |∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < (c i : ℝ) / D then (1 : ℝ) else 0) -
        ∑ i ∈ range k, (c i : ℝ) / D|} with hE
  set G : ℕ → Set ℝ := fun i => {x : ℝ | x ∈ Set.Ico 0 1 ∧
    (c i : ℝ) / D ≤ Int.fract (((h i ^ 2 : ℕ) : ℝ) * x) ∧
      Int.fract (((h i ^ 2 : ℕ) : ℝ) * x) < δ i} with hG
  have hGvol : volume (⋃ i ∈ range N, G i) ≤ ENNReal.ofReal (1 / H) := by
    calc _ ≤ ∑ i ∈ range N, volume (G i) := measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ range N, ENNReal.ofReal (1 / D) := by
          apply Finset.sum_le_sum
          intro i _
          refine (volume_fract_le (pow_pos (hpos i) 2) _ _).trans
            (ENNReal.ofReal_le_ofReal ?_)
          linarith [hup i]
      _ = ENNReal.ofReal (N / D) := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hNH
  have hsub : {x : ℝ | x ∈ Set.Ico 0 1 ∧ ∃ k ≤ N, 2 * H + 3 ≤
      |∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < δ i then (1 : ℝ) else 0) -
        ∑ i ∈ range k, δ i|} ⊆ E ∪ ⋃ i ∈ range N, G i := by
    rintro x ⟨hx, k, hkN, hk⟩
    by_cases hxG : x ∈ ⋃ i ∈ range N, G i
    · exact Or.inr hxG
    · refine Or.inl ⟨hx, k, hkN, ?_⟩
      simp only [Set.mem_iUnion, not_exists] at hxG
      have hsame : ∑ i ∈ range k, (if Int.fract ((h i : ℝ) ^ 2 * x) < δ i then (1 : ℝ) else 0) =
          ∑ i ∈ range k,
            (if Int.fract ((h i : ℝ) ^ 2 * x) < (c i : ℝ) / D then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN : i ∈ range N := range_mono hkN hi
        have hiff : Int.fract ((h i : ℝ) ^ 2 * x) < δ i ↔
            Int.fract ((h i : ℝ) ^ 2 * x) < (c i : ℝ) / D := by
          constructor
          · intro h1
            by_contra h2
            push Not at h2
            apply hxG i hiN
            simp only [hG, Set.mem_ofPred_eq]
            push_cast
            exact ⟨hx, h2, h1⟩
          · exact fun h1 => h1.trans_le (hlow i)
        simp only [hiff]
      rw [hsame] at hk
      have h1 : ∑ i ∈ range k, (c i : ℝ) / D ≤ ∑ i ∈ range k, δ i :=
        Finset.sum_le_sum fun i _ => hlow i
      have h2 : ∑ i ∈ range k, δ i ≤ ∑ i ∈ range k, (c i : ℝ) / D + 1 := by
        calc _ ≤ ∑ i ∈ range k, ((c i : ℝ) / D + 1 / D) := Finset.sum_le_sum fun i _ => hup i
          _ = ∑ i ∈ range k, (c i : ℝ) / D + k / D := by
              rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]; ring
          _ ≤ ∑ i ∈ range k, (c i : ℝ) / D + N / D := by gcongr
          _ ≤ _ := by linarith
      rcases le_abs.1 hk with h3 | h3
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))
  calc _ ≤ volume E + volume (⋃ i ∈ range N, G i) :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (256 * (j + 1) ^ 3 * 2 ^ j / H ^ 2 + 2 / H) + ENNReal.ofReal (1 / H) :=
        add_le_add hrat hGvol
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Corollary 4**: the metric statement (9) for Lebesgue almost every real `x`. The integers
`h 0, h 1, …` are distinct and positive, in any order. -/
theorem erdos676_metric (h : ℕ → ℕ) (hinj : Function.Injective h) (hpos : ∀ i, 0 < h i)
    (δ : ℕ → ℝ) (hδ0 : ∀ i, 0 ≤ δ i) (hδ1 : ∀ i, δ i ≤ 1)
    (hS : Tendsto (fun N => ∑ i ∈ range N, δ i) atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ x : ℝ, ∃ K : ℝ, ∀ N : ℕ,
      |(((range N).filter (fun i => Int.fract ((h i : ℝ) ^ 2 * x) < δ i)).card : ℝ) -
          ∑ i ∈ range N, δ i| ≤
        K * (√(∑ i ∈ range N, δ i) * Real.log (2 + ∑ i ∈ range N, δ i) ^ (2 + ε)) := by
  have hunit := strong_law_of_maximal (volume.restrict (Set.Ico (0 : ℝ) 1))
    (fun i (x : ℝ) => Int.fract ((h i : ℝ) ^ 2 * x) < δ i) δ hδ0 (by
      intro i hi x
      rw [hi, not_lt]
      exact Int.fract_nonneg _) hS (by
      intro j N H hH hmass
      rw [Measure.restrict_apply' measurableSet_Ico]
      refine le_trans (measure_mono ?_) (real_maximal h hinj hpos δ hδ0 hδ1 hH hmass)
      rintro x ⟨hx1, hx2⟩
      exact ⟨hx2, hx1⟩) hε
  rw [ae_restrict_iff' measurableSet_Ico] at hunit
  -- translate by integers
  have hall : ∀ᵐ x : ℝ, ∀ n : ℤ, x + n ∈ Set.Ico (0 : ℝ) 1 → ∃ K : ℝ, ∀ N : ℕ,
      |∑ i ∈ range N,
          (if Int.fract ((h i : ℝ) ^ 2 * (x + n)) < δ i then (1 : ℝ) else 0) -
          ∑ i ∈ range N, δ i| ≤
        K * (√(∑ i ∈ range N, δ i) * Real.log (2 + ∑ i ∈ range N, δ i) ^ (2 + ε)) := by
    rw [ae_all_iff]
    intro n
    exact (measurePreserving_add_right volume (n : ℝ)).quasiMeasurePreserving.ae hunit
  filter_upwards [hall] with x hx
  obtain ⟨K, hK⟩ := hx (-⌊x⌋) (by
    push_cast
    exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩)
  refine ⟨K, fun N => ?_⟩
  have := hK N
  rw [← Finset.sum_boole]
  have hf : ∀ i, Int.fract ((h i : ℝ) ^ 2 * (x + ((-⌊x⌋ : ℤ) : ℝ))) =
      Int.fract ((h i : ℝ) ^ 2 * x) := by
    intro i
    have : (h i : ℝ) ^ 2 * (x + ((-⌊x⌋ : ℤ) : ℝ)) =
        (h i : ℝ) ^ 2 * x + (((h i : ℤ) ^ 2 * (-⌊x⌋) : ℤ) : ℝ) := by push_cast; ring
    rw [this, Int.fract_add_intCast]
  simpa only [hf] using this

end Erdos676Concentration
