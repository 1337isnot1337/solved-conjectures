import Mathlib.Tactic
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Erdős 301 density: elementary prime estimates

* `sum_log_div_le`: `∑_{p ≤ n} log p / p ≤ 2 log n`;
* `prod_inv_le`: `∏_{p ≤ n} (1 - 1/p)⁻¹ ≤ e⁴ (1 + log n)` (Rankin's trick);
* `rankin_sum_le`: reciprocal sums over integers with prescribed prime factors.
-/

namespace Erdos301Density

open Finset Real

theorem sum_log_div_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ 2 * Real.log n := by
  have key : ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ n * Real.log n := by
    have h1 : ∀ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p =
        ∑ m ∈ (Finset.Ioc 0 n).filter (p ∣ ·), Real.log p := by
      intro p _
      rw [Finset.sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm' (t' := Finset.Ioc 0 n)
      (s' := fun m => (Nat.primesLE n).filter (· ∣ m))]
    · have h2 : ∀ m ∈ Finset.Ioc 0 n,
          ∑ p ∈ (Nat.primesLE n).filter (· ∣ m), Real.log p ≤ Real.log n := by
        intro m hm
        simp only [Finset.mem_Ioc] at hm
        have hfe : (Nat.primesLE n).filter (· ∣ m) = m.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
          constructor
          · rintro ⟨⟨_, hp⟩, hd⟩; exact ⟨hp, hd, by omega⟩
          · rintro ⟨hp, hd, _⟩
            exact ⟨⟨(Nat.le_of_dvd hm.1 hd).trans hm.2, hp⟩, hd⟩
        rw [hfe]
        have hpos : ∀ p ∈ m.primeFactors, ((p : ℕ) : ℝ) ≠ 0 := by
          intro p hp
          have := (Nat.prime_of_mem_primeFactors hp).pos
          positivity
        rw [← Real.log_prod hpos]
        have hle : ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) ≤ n := by
          exact_mod_cast (Nat.le_of_dvd hm.1 (Nat.prod_primeFactors_dvd m)).trans hm.2
        have hpos' : (0 : ℝ) < ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) := by
          have : 0 < ∏ p ∈ m.primeFactors, p :=
            Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
          exact_mod_cast this
        push_cast at hle hpos'
        exact Real.log_le_log hpos' hle
      calc ∑ m ∈ Finset.Ioc 0 n, ∑ p ∈ (Nat.primesLE n).filter (· ∣ m), Real.log p
          ≤ ∑ m ∈ Finset.Ioc 0 n, Real.log n := Finset.sum_le_sum h2
        _ = n * Real.log n := by simp
    · intro p m
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      tauto
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : Nat.primesLE 0 = ∅ := by decide
    simp [this]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : ∀ p ∈ Nat.primesLE n, Real.log p / p ≤
      (2 / n) * (((n / p : ℕ) : ℝ) * Real.log p) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    have hp0 : 0 < p := hp.2.pos
    have hp0' : (0 : ℝ) < p := by exact_mod_cast hp0
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp0)
    have hq : 1 ≤ n / p := (Nat.one_le_div_iff hp0).2 hp.1
    have hineq : n ≤ 2 * (n / p) * p := by
      have h1 := Nat.div_add_mod n p
      have h2 := Nat.mod_lt n hp0
      have h3 : p ≤ (n / p) * p := Nat.le_mul_of_pos_left p hq
      nlinarith
    have hineq' : (n : ℝ) ≤ 2 * ((n / p : ℕ) : ℝ) * p := by exact_mod_cast hineq
    rw [div_le_iff₀ hp0']
    have : (2 / (n : ℝ)) * (((n / p : ℕ) : ℝ) * Real.log p) * p =
        (2 * ((n / p : ℕ) : ℝ) * p) / n * Real.log p := by
      field_simp
    rw [this]
    have : 1 ≤ (2 * ((n / p : ℕ) : ℝ) * p) / n := by
      rw [le_div_iff₀ hn']; linarith
    nlinarith
  calc ∑ p ∈ Nat.primesLE n, Real.log p / p
      ≤ ∑ p ∈ Nat.primesLE n, (2 / n) * (((n / p : ℕ) : ℝ) * Real.log p) :=
        Finset.sum_le_sum h3
    _ = (2 / n) * ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p := by
        rw [Finset.mul_sum]
    _ ≤ (2 / n) * (n * Real.log n) := by gcongr
    _ = 2 * Real.log n := by field_simp

/-- The completely multiplicative function `m ↦ m ^ (-σ)`. -/
noncomputable def rpowHom (σ : ℝ) : ℕ →* ℝ where
  toFun m := (m : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    push_cast
    exact Real.mul_rpow (by positivity) (by positivity)

theorem rpowHom_apply (σ : ℝ) (m : ℕ) : rpowHom σ m = (m : ℝ) ^ (-σ) := rfl

theorem rpow_step {σ : ℝ} (hσ : 1 < σ) {x : ℝ} (hx : 0 < x) :
    (σ - 1) * (x + 1) ^ (-σ) ≤ x ^ (1 - σ) - (x + 1) ^ (1 - σ) := by
  have hx1 : 0 < x + 1 := by linarith
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx1, Real.rpow_def_of_pos hx1]
  set a := σ - 1
  have ha : 0 < a := by simp only [a]; linarith
  set L1 := Real.log x
  set L2 := Real.log (x + 1)
  have hL : 1 / (x + 1) ≤ L2 - L1 := by
    have := Real.one_sub_inv_le_log_of_pos (x := (x + 1) / x) (by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at this
    have e : 1 - ((x + 1) / x)⁻¹ = 1 / (x + 1) := by field_simp; ring
    linarith
  have e1 : Real.exp (L1 * (1 - σ)) = Real.exp (-(a * L2)) * Real.exp (a * (L2 - L1)) := by
    rw [← Real.exp_add]; congr 1; simp only [a]; ring
  have e2 : Real.exp (L2 * (1 - σ)) = Real.exp (-(a * L2)) := by
    congr 1; simp only [a]; ring
  have e3 : Real.exp (L2 * (-σ)) = Real.exp (-(a * L2)) * Real.exp (-L2) := by
    rw [← Real.exp_add]; congr 1; simp only [a]; ring
  have e4 : Real.exp (-L2) = 1 / (x + 1) := by
    rw [Real.exp_neg, Real.exp_log hx1]; ring
  rw [e1, e2, e3, e4]
  have hE : 0 < Real.exp (-(a * L2)) := Real.exp_pos _
  have h5 : a * (L2 - L1) + 1 ≤ Real.exp (a * (L2 - L1)) := Real.add_one_le_exp _
  have h6 : a * (1 / (x + 1)) ≤ a * (L2 - L1) := mul_le_mul_of_nonneg_left hL ha.le
  nlinarith

theorem sum_rpow_le {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    ∑ m ∈ Finset.range N, (m : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hσ1 : 0 < σ - 1 := by linarith
  -- telescoping bound: for N ≥ 2, ∑_{m<N} m^{-σ} ≤ 1 + (1 - (N-1)^{1-σ})/(σ-1)
  have key : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 2), (m : ℝ) ^ (-σ) ≤
      1 + (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro N
    induction N with
    | zero =>
      simp [Finset.sum_range_succ, Real.zero_rpow (by linarith : -σ ≠ 0)]
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hst := rpow_step hσ (x := ((N + 1 : ℕ) : ℝ)) (by positivity)
      have e : (((N + 1 + 2 - 1 : ℕ)) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have e' : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have e'' : ((N + 1 + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have : (((N + 1 : ℕ) : ℝ) + 1) ^ (-σ) ≤
          ((((N + 1 : ℕ) : ℝ)) ^ (1 - σ) - (((N + 1 : ℕ) : ℝ) + 1) ^ (1 - σ)) / (σ - 1) := by
        rw [le_div_iff₀ hσ1]; linarith
      have h2 : (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) +
          ((((N + 1 : ℕ) : ℝ)) ^ (1 - σ) - (((N + 1 : ℕ) : ℝ) + 1) ^ (1 - σ)) / (σ - 1) =
          (1 - (((N + 1 : ℕ) : ℝ) + 1) ^ (1 - σ)) / (σ - 1) := by
        field_simp; ring
      push_cast at ih hst this h2 ⊢
      have e3 : (N : ℝ) + 2 = N + 1 + 1 := by ring
      rw [e3]
      linarith
  rcases N with _ | _ | N
  · have := inv_pos.2 hσ1; simp; linarith
  · have := inv_pos.2 hσ1; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]; linarith
  · refine (key N).trans ?_
    have : 0 ≤ ((N + 1 : ℕ) : ℝ) ^ (1 - σ) := by positivity
    have : (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) := by
      apply div_le_div_of_nonneg_right _ hσ1.le; linarith
    linarith

theorem summable_rpowHom {σ : ℝ} (hσ : 1 < σ) : Summable (rpowHom σ) := by
  have : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := Real.summable_nat_rpow.2 (by linarith)
  exact this

theorem tsum_rpow_le {σ : ℝ} (hσ : 1 < σ) : ∑' m : ℕ, (m : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) :=
  Real.tsum_le_of_sum_range_le (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (sum_rpow_le hσ)

/-- Finite reciprocal-power sums over integers with prime factors in `s`. -/
theorem sum_factored_rpow_le (s : Finset ℕ) {σ : ℝ} (hσ : 1 < σ) (F : Finset ℕ)
    (hF : ∀ b ∈ F, b ∈ Nat.factoredNumbers s) :
    ∑ b ∈ F, (b : ℝ) ^ (-σ) ≤ ∏ p ∈ s with p.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have h := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers
    (summable_rpowHom hσ) s
  simp only [rpowHom_apply] at h
  rw [h, tsum_subtype (Nat.factoredNumbers s) (fun m : ℕ => (m : ℝ) ^ (-σ))]
  have hs : Summable ((Nat.factoredNumbers s).indicator (fun m : ℕ => (m : ℝ) ^ (-σ))) :=
    (summable_rpowHom hσ).indicator _
  calc ∑ b ∈ F, (b : ℝ) ^ (-σ)
      = ∑ b ∈ F, (Nat.factoredNumbers s).indicator (fun m : ℕ => (m : ℝ) ^ (-σ)) b := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [Set.indicator_of_mem (hF b hb)]
    _ ≤ _ := hs.sum_le_tsum F (fun i _ => Set.indicator_nonneg (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) i)

theorem prod_rpow_le (s : Finset ℕ) {σ : ℝ} (hσ : 1 < σ) :
    ∏ p ∈ s with p.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 1 + 1 / (σ - 1) := by
  have h := EulerProduct.prod_filter_prime_geometric_eq_tsum_factoredNumbers
    (summable_rpowHom hσ) s
  simp only [rpowHom_apply] at h
  rw [h, tsum_subtype (Nat.factoredNumbers s) (fun m : ℕ => (m : ℝ) ^ (-σ))]
  refine le_trans ?_ (tsum_rpow_le hσ)
  apply Summable.tsum_le_tsum _ ((summable_rpowHom hσ).indicator _) (summable_rpowHom hσ)
  intro m
  by_cases hm : m ∈ Nat.factoredNumbers s
  · rw [Set.indicator_of_mem hm]
  · rw [Set.indicator_of_notMem hm]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Per-prime comparison used in Rankin's trick. -/
theorem inv_one_sub_le {p : ℕ} (hp : 2 ≤ p) {L : ℝ} (hL : 0 < L) :
    (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (2 * (Real.log p / p) / L) * (1 - (p : ℝ) ^ (-(1 + 1 / L)))⁻¹ := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  set x : ℝ := 1 / p with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by rw [hx]; rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  set y : ℝ := (p : ℝ) ^ (-(1 + 1 / L))
  have hy : y = x * Real.exp (-(Real.log p / L)) := by
    simp only [y, hx]
    rw [Real.rpow_def_of_pos hp0]
    rw [show (1 : ℝ) / p = Real.exp (-Real.log p) by rw [Real.exp_neg, Real.exp_log hp0, one_div],
      ← Real.exp_add]
    congr 1; ring
  have hy1 : x * (1 - Real.log p / L) ≤ y := by
    rw [hy]
    have := Real.one_sub_le_exp_neg (Real.log p / L)
    exact mul_le_mul_of_nonneg_left this hx0.le
  have hy0 : y < 1 := by
    have : Real.exp (-(Real.log p / L)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := div_nonneg hlog hL.le; linarith
    rw [hy]; nlinarith
  have hE : 1 + 2 * x * Real.log p / L ≤ Real.exp (2 * (Real.log p / p) / L) := by
    have := Real.add_one_le_exp (2 * (Real.log p / p) / L)
    have e : 2 * (Real.log p / p) / L = 2 * x * Real.log p / L := by
      simp only [hx]; ring
    rw [e] at this ⊢; linarith
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  rw [inv_eq_one_div, div_le_iff₀ h1x]
  rw [show Real.exp (2 * (Real.log p / p) / L) * (1 - y)⁻¹ * (1 - x) =
      Real.exp (2 * (Real.log p / p) / L) * (1 - x) / (1 - y) by field_simp]
  rw [le_div_iff₀ h1y]
  have hq : 0 ≤ x * Real.log p / L := by positivity
  have hE0 : 0 ≤ Real.exp (2 * (Real.log p / p) / L) := (Real.exp_pos _).le
  have k1 : 1 - y ≤ 1 - x + x * Real.log p / L := by
    have : x * (1 - Real.log p / L) = x - x * Real.log p / L := by ring
    linarith
  have k2 : 1 - x + x * Real.log p / L ≤ (1 - x) * (1 + 2 * x * Real.log p / L) := by
    have : (1 - x) * (1 + 2 * x * Real.log p / L) =
        1 - x + 2 * (1 - x) * (x * Real.log p / L) := by ring
    rw [this]; nlinarith
  have k3 : (1 - x) * (1 + 2 * x * Real.log p / L) ≤
      (1 - x) * Real.exp (2 * (Real.log p / p) / L) := mul_le_mul_of_nonneg_left hE h1x.le
  nlinarith

/-- Mertens-type bound by Rankin's trick. -/
theorem prod_inv_le (n : ℕ) (hn : 2 ≤ n) :
    ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp 4 * (1 + Real.log n) := by
  set L := Real.log n
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hprime : ∀ p ∈ Nat.primesLE n, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primesLE hp).two_le
  calc ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ))⁻¹
      ≤ ∏ p ∈ Nat.primesLE n, (Real.exp (2 * (Real.log p / p) / L) *
          (1 - (p : ℝ) ^ (-(1 + 1 / L)))⁻¹) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have : (1 : ℝ) / p < 1 := by
            rw [div_lt_one (by have := hprime p hp; positivity)]
            exact_mod_cast (by have := hprime p hp; omega : 1 < p)
          have : 0 < 1 - 1 / (p : ℝ) := by linarith
          positivity
        · intro p hp; exact inv_one_sub_le (hprime p hp) hL
    _ = Real.exp (2 * (∑ p ∈ Nat.primesLE n, Real.log p / p) / L) *
          ∏ p ∈ Nat.primesLE n, (1 - (p : ℝ) ^ (-(1 + 1 / L)))⁻¹ := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.mul_sum, Finset.sum_div]
    _ ≤ Real.exp 4 * (1 + L) := by
        apply mul_le_mul
        · apply Real.exp_le_exp.2
          rw [div_le_iff₀ hL]
          have := sum_log_div_le n
          linarith
        · have h := prod_rpow_le (Nat.primesLE n) (σ := 1 + 1 / L) (by
            have : 0 < 1 / L := by positivity
            linarith)
          have e : (Nat.primesLE n).filter Nat.Prime = Nat.primesLE n := by
            apply Finset.filter_true_of_mem
            intro p hp; exact Nat.prime_of_mem_primesLE hp
          rw [e] at h
          have e2 : 1 / (1 + 1 / L - 1) = L := by field_simp; ring
          rw [e2] at h
          exact h
        · apply Finset.prod_nonneg
          intro p hp
          have h2 := hprime p hp
          have hp0 : (0 : ℝ) < p := by positivity
          have : (p : ℝ) ^ (-(1 + 1 / L)) < 1 := by
            apply Real.rpow_lt_one_of_one_lt_of_neg
            · exact_mod_cast (by omega : 1 < p)
            · have : 0 < 1 / L := by positivity
              linarith
          have : 0 < 1 - (p : ℝ) ^ (-(1 + 1 / L)) := by linarith
          positivity
        · positivity

/-- Lower bound `∏_{p ≤ n} (1 - 1/p) ≥ e^{-4} / (1 + log n)`. -/
theorem prod_ge (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (-4) / (1 + Real.log n) ≤ ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) := by
  have h := prod_inv_le n hn
  rw [Finset.prod_inv_distrib] at h
  have hpos : 0 < ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have h2 := (Nat.prime_of_mem_primesLE hp).two_le
    have : (1 : ℝ) / p < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < p)
    linarith
  have hL : 0 < 1 + Real.log n := by
    have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
    linarith
  rw [div_le_iff₀ hL]
  rw [inv_le_iff_one_le_mul₀ hpos] at h
  have e : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-4)
  nlinarith

/-- Rankin bound for reciprocal sums of integers up to `Y` with prime factors in `s`. -/
theorem rankin_sum_le (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (F : Finset ℕ) (Y : ℕ)
    (hY : 2 ≤ Y) (hF : ∀ b ∈ F, b ∈ Nat.factoredNumbers s ∧ b ≤ Y) :
    ∑ b ∈ F, (1 / (b : ℝ)) ≤ Real.exp 1 * ∏ q ∈ s, (1 - 1 / (q : ℝ))⁻¹ := by
  set L := Real.log Y
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hY)
  set σ := 1 + 1 / L
  have hσ : 1 < σ := by have : 0 < 1 / L := by positivity
                        simp only [σ]; linarith
  have h1 : ∀ b ∈ F, 1 / (b : ℝ) ≤ Real.exp 1 * (b : ℝ) ^ (-σ) := by
    intro b hb
    obtain ⟨hbf, hbY⟩ := hF b hb
    have hb0 : 0 < b := Nat.pos_of_ne_zero hbf.1
    have hb0' : (0 : ℝ) < b := by exact_mod_cast hb0
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    rw [Real.rpow_def_of_pos hb0', ← Real.exp_add, one_div, ← Real.exp_log hb0', ← Real.exp_neg,
      Real.exp_log hb0']
    apply Real.exp_le_exp.2
    have : Real.log b ≤ L := Real.log_le_log hb0' (by exact_mod_cast hbY)
    have e : 1 + Real.log b * -σ = 1 - Real.log b - Real.log b / L := by
      simp only [σ]; ring
    rw [e]
    have : Real.log b / L ≤ 1 := by rw [div_le_one hL]; exact this
    linarith
  calc ∑ b ∈ F, (1 / (b : ℝ)) ≤ ∑ b ∈ F, Real.exp 1 * (b : ℝ) ^ (-σ) := Finset.sum_le_sum h1
    _ = Real.exp 1 * ∑ b ∈ F, (b : ℝ) ^ (-σ) := by rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * ∏ p ∈ s with p.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
        gcongr
        exact sum_factored_rpow_le s hσ F (fun b hb => (hF b hb).1)
    _ ≤ Real.exp 1 * ∏ q ∈ s, (1 - 1 / (q : ℝ))⁻¹ := by
        gcongr ?_ * ?_
        have e : s.filter Nat.Prime = s := Finset.filter_true_of_mem hs
        rw [e]
        apply Finset.prod_le_prod₀
        · intro q hq
          have h2 := (hs q hq).two_le
          have hp0 : (0 : ℝ) < q := by positivity
          have : (q : ℝ) ^ (-σ) < 1 := by
            apply Real.rpow_lt_one_of_one_lt_of_neg
            · exact_mod_cast (by omega : 1 < q)
            · linarith
          have : 0 < 1 - (q : ℝ) ^ (-σ) := by linarith
          positivity
        · intro q hq
          have h2 := (hs q hq).two_le
          have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
          have hq0 : (0 : ℝ) < q := by linarith
          have hle : (q : ℝ) ^ (-σ) ≤ 1 / q := by
            rw [one_div, ← Real.rpow_neg_one]
            apply Real.rpow_le_rpow_of_exponent_le hq1.le
            linarith
          have : (q : ℝ) ^ (-σ) < 1 := lt_of_le_of_lt hle (by rw [div_lt_one hq0]; exact hq1)
          have h1q : 0 < 1 - 1 / (q : ℝ) := by
            have : (1 : ℝ) / q < 1 := by rw [div_lt_one hq0]; exact hq1
            linarith
          apply inv_anti₀ h1q
          linarith

/-- Prime reciprocal sum over a dyadic-in-logarithm group. -/
theorem group_sum_le (z : ℕ) (hz : 2 ≤ z) :
    ∑ q ∈ (Nat.primesLE z).filter (fun q => z < q ^ 2), (1 / (q : ℝ)) ≤ 4 := by
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  have hLz : 0 < Real.log z := Real.log_pos hz'
  have h1 : ∀ q ∈ (Nat.primesLE z).filter (fun q => z < q ^ 2),
      1 / (q : ℝ) ≤ (2 / Real.log z) * (Real.log q / q) := by
    intro q hq
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1.2.pos
    have hlog : Real.log z < 2 * Real.log q := by
      rw [← Real.log_rpow hq0]
      apply Real.log_lt_log (by positivity)
      have : ((q : ℝ)) ^ (2 : ℝ) = ((q ^ 2 : ℕ) : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; ring
      rw [this]; exact_mod_cast hq.2
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hq0]
    have : 2 * Real.log q / q * q = 2 * Real.log q := by field_simp
    nlinarith
  calc ∑ q ∈ (Nat.primesLE z).filter (fun q => z < q ^ 2), (1 / (q : ℝ))
      ≤ ∑ q ∈ (Nat.primesLE z).filter (fun q => z < q ^ 2),
          (2 / Real.log z) * (Real.log q / q) := Finset.sum_le_sum h1
    _ ≤ ∑ q ∈ Nat.primesLE z, (2 / Real.log z) * (Real.log q / q) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro q hq _
        have hq0 := (Nat.prime_of_mem_primesLE hq).pos
        have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq0)
        positivity
    _ = (2 / Real.log z) * ∑ q ∈ Nat.primesLE z, Real.log q / q := by rw [Finset.mul_sum]
    _ ≤ (2 / Real.log z) * (2 * Real.log z) := by
        gcongr; exact sum_log_div_le z
    _ = 4 := by field_simp; ring

end Erdos301Density
