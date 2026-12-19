import Conjectures.Erdos1188CoveringSystems.Build
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counting the eligible moduli

A lower bound for the number of eligible integers `n ≤ x` (`E0 h u x`).
Every integer in `[1,x]` that is not eligible is small, or has a prime factor
above `Z = 2^{B-10A}`, or is divisible by `p²` for a prime `p > y`, or has a
large `y`-smooth part, or has all its prime factors at most `V = 2^{8A}`.
The first and third sets are small, the second is bounded by the union bound
`∑_{Z<p≤x} x/p`, and the remaining two by Markov's inequality applied to the
estimate `SmoothPartBound` (proved in `Mertens.lean`) on `∑_{n≤x} log (v-smooth part of n)`.
-/

set_option linter.unusedSimpArgs false

namespace Erdos1188CoveringSystems

open Finset Real

/-- The smooth-part estimate `∑_{n ≤ x} log s_v(n) ≤ C x log v` for all `x`
and all `v ≥ 2` (the estimate `∑_{p ≤ v} log p / (p - 1) ≪ log v` of the
written proof, Section 3).  It is proved in `Mertens.lean` as
`smoothPartBound` with `C = 6`. -/
def SmoothPartBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : ℕ, 2 ≤ v →
    ∑ n ∈ Icc 1 x, Real.log (smoothPart v n) ≤ C * x * Real.log v

theorem log_smoothPart_nonneg (v n : ℕ) : 0 ≤ Real.log (smoothPart v n) :=
  Real.log_nonneg (by exact_mod_cast smoothPart_pos v n)

theorem markov_card (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ s, 0 ≤ f n) (T : ℝ) :
    ((s.filter (fun n => T ≤ f n)).card : ℝ) * T ≤ ∑ n ∈ s, f n := by
  calc ((s.filter (fun n => T ≤ f n)).card : ℝ) * T
      = ∑ _n ∈ s.filter (fun n => T ≤ f n), T := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ s.filter (fun n => T ≤ f n), f n := sum_le_sum fun n hn => (mem_filter.1 hn).2
    _ ≤ ∑ n ∈ s, f n := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun n hn _ => hf n hn

theorem sum_inv_sq_le (y : ℕ) (hy : 1 ≤ y) :
    ∀ N, y ≤ N → ∑ m ∈ Ioc y N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / y - 1 / N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [sum_Ioc_succ_top hN]
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hy.trans hN
    have key : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

theorem sum_inv_sq_le' (y N : ℕ) (hy : 1 ≤ y) :
    ∑ m ∈ Ioc y N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / y := by
  by_cases h : y ≤ N
  · have := sum_inv_sq_le y hy N h
    have : (0 : ℝ) ≤ 1 / N := by positivity
    linarith
  · push Not at h
    rw [Ioc_eq_empty (by omega)]
    simp

/-- **Lower bound for the eligible integers.** -/
theorem card_E0_ge (h u x : ℕ) (hh : 100 ≤ h) (hu1 : 1 ≤ u) (hx : 2 ^ (2 * (h * h * u)) ≤ x)
    (C : ℝ)
    (hC : ∀ x v : ℕ, 2 ≤ v → ∑ n ∈ Icc 1 x, Real.log (smoothPart v n) ≤ C * x * Real.log v) :
    (x : ℝ) - x / 2 ^ (h * u)
      - x * (∑ p ∈ (Ioc (2 ^ (h * h * u - 10 * (h * u))) x).filter Nat.Prime, (1 : ℝ) / p)
      - x / 2 ^ (2 * u) - 2 * C * x / h - 8 * C * x / h ≤ (E0 h u x).card := by
  classical
  set A := h * u with hAdef
  set B := h * h * u with hBdef
  set y := 2 ^ (2 * u) with hydef
  set Z := 2 ^ (B - 10 * A) with hZdef
  set V := 2 ^ (8 * A) with hVdef
  set L := 2 ^ (2 * B - A) with hLdef
  have hBA : B = h * A := by rw [hBdef, hAdef]; ring
  have hB100 : 100 * A ≤ B := by rw [hBA]; exact Nat.mul_le_mul_right _ hh
  have hA1 : 1 ≤ A := by rw [hAdef]; nlinarith
  let I := Icc 1 x
  let Ba := I.filter (fun n => n < L)
  let Bb := I.filter (fun n => ∃ p ∈ n.primeFactors, Z < p)
  let Bc := I.filter (fun n => ∃ p ∈ n.primeFactors, y < p ∧ p ^ 2 ∣ n)
  let Bd := I.filter (fun n => Real.log ((2 : ℝ) ^ A) ≤ Real.log (smoothPart y n))
  let Bf := I.filter (fun n => Real.log ((2 : ℝ) ^ (2 * B - A)) ≤ Real.log (smoothPart V n))
  have hcover : I ⊆ E0 h u x ∪ Ba ∪ Bb ∪ Bc ∪ Bd ∪ Bf := by
    intro n hn
    have hn' := mem_Icc.1 hn
    by_cases ha : n < L
    · have : n ∈ Ba := mem_filter.2 ⟨hn, ha⟩
      simp only [mem_union]; tauto
    by_cases hb : ∃ p ∈ n.primeFactors, Z < p
    · have : n ∈ Bb := mem_filter.2 ⟨hn, hb⟩
      simp only [mem_union]; tauto
    by_cases hc : ∃ p ∈ n.primeFactors, y < p ∧ p ^ 2 ∣ n
    · have : n ∈ Bc := mem_filter.2 ⟨hn, hc⟩
      simp only [mem_union]; tauto
    by_cases hd : 2 ^ A < smoothPart y n
    · have : n ∈ Bd := by
        refine mem_filter.2 ⟨hn, ?_⟩
        apply Real.log_le_log (by positivity)
        exact_mod_cast hd.le
      simp only [mem_union]; tauto
    by_cases hf : ∃ p ∈ n.primeFactors, V < p
    · have : n ∈ E0 h u x := by
        simp only [E0, mem_filter]
        push Not at ha hb hc hd
        exact ⟨hn, ha, hn'.2, hb, fun p hp hyp => hc p hp hyp, hd, hf⟩
      simp only [mem_union]; tauto
    · have : n ∈ Bf := by
        refine mem_filter.2 ⟨hn, ?_⟩
        push Not at hf ha
        rw [smoothPart_eq_self (by omega) hf]
        apply Real.log_le_log (by positivity)
        exact_mod_cast ha
      simp only [mem_union]; tauto
  have hcard : (x : ℝ) ≤ (E0 h u x).card + Ba.card + Bb.card + Bc.card + Bd.card + Bf.card := by
    have h1 := card_le_card hcover
    have h2 : (E0 h u x ∪ Ba ∪ Bb ∪ Bc ∪ Bd ∪ Bf).card ≤
        (E0 h u x).card + Ba.card + Bb.card + Bc.card + Bd.card + Bf.card := by
      refine (card_union_le _ _).trans ?_
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      refine (card_union_le _ _).trans ?_
      gcongr
      exact card_union_le _ _
    have h3 : I.card = x := by simp [I]
    have : x ≤ (E0 h u x).card + Ba.card + Bb.card + Bc.card + Bd.card + Bf.card := by omega
    exact_mod_cast this
  -- the five losses
  have hxpos : (0 : ℝ) < x := by
    have : 0 < 2 ^ (2 * B) := by positivity
    exact_mod_cast (show 0 < x by omega)
  have hBa : (Ba.card : ℝ) ≤ x / 2 ^ A := by
    have h1 : Ba.card ≤ L := by
      calc Ba.card ≤ (range L).card := card_le_card (by
            intro n hn; simp only [Ba, mem_filter] at hn; exact mem_range.2 hn.2)
        _ = L := card_range L
    have h2 : L * 2 ^ A ≤ x := by
      rw [hLdef, ← pow_add, show 2 * B - A + A = 2 * B by omega]; exact hx
    rw [le_div_iff₀ (by positivity)]
    have : (Ba.card : ℝ) * 2 ^ A ≤ (L : ℝ) * 2 ^ A := by gcongr
    calc (Ba.card : ℝ) * 2 ^ A ≤ (L : ℝ) * 2 ^ A := this
      _ ≤ x := by exact_mod_cast h2
  have hBb : (Bb.card : ℝ) ≤ x * ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p := by
    have hsub : Bb ⊆ ((Ioc Z x).filter Nat.Prime).biUnion (fun p => I.filter (p ∣ ·)) := by
      intro n hn
      simp only [Bb, mem_filter] at hn
      obtain ⟨hnI, p, hp, hZp⟩ := hn
      simp only [mem_biUnion, mem_filter, mem_Ioc]
      have hpn := Nat.le_of_dvd (by simp [I] at hnI; omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨p, ⟨⟨hZp, hpn.trans (mem_Icc.1 hnI).2⟩, Nat.prime_of_mem_primeFactors hp⟩, hnI,
        Nat.dvd_of_mem_primeFactors hp⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    calc (Bb.card : ℝ) ≤ ∑ p ∈ (Ioc Z x).filter Nat.Prime, ((I.filter (p ∣ ·)).card : ℝ) := by
          exact_mod_cast h1
      _ ≤ ∑ p ∈ (Ioc Z x).filter Nat.Prime, (x : ℝ) / p := by
          apply sum_le_sum
          intro p _
          exact (Nat.cast_le.2 (card_multiples_le x p)).trans Nat.cast_div_le
      _ = x * ∑ p ∈ (Ioc Z x).filter Nat.Prime, (1 : ℝ) / p := by
          rw [mul_sum]; congr 1; ext p; ring
  have hBc : (Bc.card : ℝ) ≤ x / y := by
    have hsub : Bc ⊆ (Ioc y x).biUnion (fun m => I.filter (m ^ 2 ∣ ·)) := by
      intro n hn
      simp only [Bc, mem_filter] at hn
      obtain ⟨hnI, p, hp, hyp, hdvd⟩ := hn
      simp only [mem_biUnion, mem_filter, mem_Ioc]
      have hpn := Nat.le_of_dvd (by simp [I] at hnI; omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨p, ⟨hyp, hpn.trans (mem_Icc.1 hnI).2⟩, hnI, hdvd⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have hy1 : 1 ≤ y := Nat.one_le_two_pow
    calc (Bc.card : ℝ) ≤ ∑ m ∈ Ioc y x, ((I.filter (m ^ 2 ∣ ·)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ m ∈ Ioc y x, (x : ℝ) * (1 / (m : ℝ) ^ 2) := by
          apply sum_le_sum
          intro m _
          refine (Nat.cast_le.2 (card_multiples_le x (m ^ 2))).trans (Nat.cast_div_le.trans ?_)
          push_cast; rw [mul_one_div]
      _ = x * ∑ m ∈ Ioc y x, (1 : ℝ) / (m : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ x * (1 / y) := by gcongr; exact sum_inv_sq_le' y x hy1
      _ = x / y := by ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hBd : (Bd.card : ℝ) ≤ 2 * C * x / h := by
    have h1 := markov_card I (fun n => Real.log (smoothPart y n))
      (fun n _ => log_smoothPart_nonneg y n) (Real.log ((2 : ℝ) ^ A))
    have h1' : (Bd.card : ℝ) * Real.log ((2 : ℝ) ^ A) ≤
        ∑ n ∈ I, Real.log (smoothPart y n) := h1
    have h2 := hC x y (by rw [hydef]; exact le_self_pow₀ (by norm_num) (by omega))
    rw [Real.log_pow] at h1'
    rw [hydef, Nat.cast_pow, Real.log_pow] at h2
    push_cast at h2
    have h1 := h1'
    have h3 : (Bd.card : ℝ) * (A * Real.log 2) ≤ C * x * (2 * u * Real.log 2) :=
      h1.trans h2
    have hA : (A : ℝ) = h * u := by rw [hAdef]; push_cast; ring
    have hu' : (0 : ℝ) < u := by exact_mod_cast hu1
    have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    rw [hA] at h3
    rw [div_eq_mul_inv]
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < h * u * Real.log 2 by positivity)
    calc (Bd.card : ℝ) * (h * u * Real.log 2) ≤ C * x * (2 * u * Real.log 2) := by linarith
      _ = 2 * C * x * (h : ℝ)⁻¹ * (h * u * Real.log 2) := by field_simp
  have hBf : (Bf.card : ℝ) ≤ 8 * C * x / h := by
    have h1 := markov_card I (fun n => Real.log (smoothPart V n))
      (fun n _ => log_smoothPart_nonneg V n) (Real.log ((2 : ℝ) ^ (2 * B - A)))
    have h1' : (Bf.card : ℝ) * Real.log ((2 : ℝ) ^ (2 * B - A)) ≤
        ∑ n ∈ I, Real.log (smoothPart V n) := h1
    have h2 := hC x V (by rw [hVdef]; exact le_self_pow₀ (by norm_num) (by omega))
    rw [Real.log_pow] at h1'
    rw [hVdef, Nat.cast_pow, Real.log_pow] at h2
    have h1 := h1'
    have h3 : (Bf.card : ℝ) * ((2 * B - A : ℕ) * Real.log 2) ≤ C * x * ((8 * A : ℕ) * Real.log 2) := by
      push_cast at h2 ⊢; exact h1.trans h2
    have hge : (h : ℝ) * A ≤ ((2 * B - A : ℕ) : ℝ) := by
      have : h * A ≤ 2 * B - A := by rw [hBA]; have := Nat.mul_le_mul_right A (show 1 ≤ h by omega); omega
      exact_mod_cast this
    have hA' : (0 : ℝ) < A := by exact_mod_cast hA1
    have hh' : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
    have h4 : (Bf.card : ℝ) * (h * A * Real.log 2) ≤ C * x * (8 * A * Real.log 2) := by
      have : (Bf.card : ℝ) * (h * A * Real.log 2) ≤ (Bf.card : ℝ) * ((2 * B - A : ℕ) * Real.log 2) := by
        gcongr
      push_cast at h3 ⊢
      linarith
    rw [div_eq_mul_inv]
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < h * A * Real.log 2 by positivity)
    calc (Bf.card : ℝ) * (h * A * Real.log 2) ≤ C * x * (8 * A * Real.log 2) := h4
      _ = 8 * C * x * (h : ℝ)⁻¹ * (h * A * Real.log 2) := by field_simp
  have hy : ((y : ℕ) : ℝ) = (2 : ℝ) ^ (2 * u) := by rw [hydef]; push_cast; ring
  rw [hy] at hBc
  have hZ : ((Z : ℕ)) = 2 ^ (h * h * u - 10 * (h * u)) := rfl
  linarith

end Erdos1188CoveringSystems
