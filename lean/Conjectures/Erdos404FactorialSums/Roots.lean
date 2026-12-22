import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Erdős #404, fixed start: small values of a monic polynomial at negative integers, and runs

A monic rational polynomial of degree `r ≥ 1` has `|Q(-j)| ≥ 2` for all but at most `4 r`
natural numbers `j`, since each complex root is at distance `< 2` from at most four integers.
-/

namespace Erdos404FactorialSums

open Polynomial Finset

theorem two_pow_le_norm_prod (w : ℂ) (s : Multiset ℂ) (hs : ∀ z ∈ s, 2 ≤ ‖w - z‖) :
    (2 : ℝ) ^ Multiset.card s ≤ ‖(s.map fun z => w - z).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ]
    have h1 := hs a (Multiset.mem_cons_self _ _)
    have h2 := ih fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have : (0 : ℝ) ≤ 2 ^ Multiset.card s := by positivity
    nlinarith [norm_nonneg (w - a)]

theorem near_int (x : ℝ) (j : ℕ) (h : |(j : ℝ) - x| < 2) :
    j ∈ (range 4).image (fun k : ℕ => (⌊x - 2⌋ + 1 + (k : ℤ)).toNat) := by
  rw [abs_lt] at h
  set f := ⌊x - 2⌋ with hf
  have h1 : (f : ℝ) ≤ x - 2 := Int.floor_le _
  have h2 : x - 2 < (f : ℝ) + 1 := Int.lt_floor_add_one _
  have hj1 : f < (j : ℤ) := by
    have : (f : ℝ) < j := by linarith
    exact_mod_cast this
  have hj2 : (j : ℤ) < f + 5 := by
    have : (j : ℝ) < f + 5 := by linarith
    exact_mod_cast this
  rw [Finset.mem_image]
  refine ⟨((j : ℤ) - f - 1).toNat, ?_, ?_⟩
  · simp only [mem_range]; omega
  · omega

theorem exceptional_set (Q : ℚ[X]) (hQ : Q.Monic) (hr : 1 ≤ Q.natDegree) :
    ∃ E : Finset ℕ, E.card ≤ 4 * Q.natDegree ∧
      ∀ j : ℕ, j ∉ E → (2 : ℝ) ≤ |((Q.eval (-(j : ℚ)) : ℚ) : ℝ)| := by
  classical
  set Qc := Q.map (algebraMap ℚ ℂ) with hQc
  have hQcm : Qc.Monic := hQ.map _
  have hdeg : Qc.natDegree = Q.natDegree := natDegree_map _
  have hcard : Multiset.card Qc.roots = Qc.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQcm hcard
  refine ⟨Qc.roots.toFinset.biUnion
    (fun z => (range 4).image (fun k : ℕ => (⌊-z.re - 2⌋ + 1 + (k : ℤ)).toNat)), ?_, ?_⟩
  · refine (card_biUnion_le).trans ?_
    calc ∑ z ∈ Qc.roots.toFinset, ((range 4).image _).card ≤ ∑ _z ∈ Qc.roots.toFinset, 4 := by
          refine Finset.sum_le_sum fun z _ => ?_
          exact (card_image_le).trans (by simp)
      _ = 4 * Qc.roots.toFinset.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * Q.natDegree := by
          have := Multiset.toFinset_card_le Qc.roots
          omega
  · intro j hj
    have hfar : ∀ z ∈ Qc.roots, 2 ≤ ‖(-(j : ℂ)) - z‖ := by
      intro z hz
      by_contra hlt
      push Not at hlt
      apply hj
      rw [mem_biUnion]
      refine ⟨z, Multiset.mem_toFinset.mpr hz, near_int _ _ ?_⟩
      have := (Complex.abs_re_le_norm ((-(j : ℂ)) - z)).trans_lt hlt
      simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re] at this
      rw [abs_lt] at this ⊢
      constructor <;> linarith [this.1, this.2]
    have heval : ((Q.eval (-(j : ℚ)) : ℚ) : ℂ) = Qc.eval (-(j : ℂ)) := by
      rw [hQc, eval_map]
      have : (-(j : ℂ)) = algebraMap ℚ ℂ (-(j : ℚ)) := by simp
      rw [this, eval₂_at_apply]; rfl
    have hn : |((Q.eval (-(j : ℚ)) : ℚ) : ℝ)| = ‖Qc.eval (-(j : ℂ))‖ := by
      rw [← heval, Complex.norm_ratCast]
    rw [hn]
    conv_rhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    have := two_pow_le_norm_prod (-(j : ℂ)) Qc.roots hfar
    simp only [Function.comp_def, eval_sub, eval_X, eval_C]
    refine le_trans ?_ this
    rw [hcard, hdeg]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Q.natDegree := pow_le_pow_right₀ (by norm_num) hr

/-- Counting lemma: if every run avoiding `E` has length at most `K`, then
`N ≤ e + (e + 1) K` where `e` counts the points of `E` below `N`. -/
theorem run_count (E : Finset ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∀ N : ℕ, (∀ s k : ℕ, s + k ≤ N → (∀ t, s ≤ t → t < s + k → t ∉ E) → (k : ℝ) ≤ K) →
      (N : ℝ) ≤ ((E.filter (· < N)).card : ℝ) + ((E.filter (· < N)).card + 1) * K := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hrun
    by_cases hex : (E.filter (· < N)).Nonempty
    · set t := (E.filter (· < N)).max' hex with ht
      have htmem := (E.filter (· < N)).max'_mem hex
      rw [← ht, mem_filter] at htmem
      have hfree : ∀ u, t + 1 ≤ u → u < t + 1 + (N - t - 1) → u ∉ E := by
        intro u hu1 hu2 huE
        have : u ≤ t := (E.filter (· < N)).le_max' u (mem_filter.mpr ⟨huE, by omega⟩)
        omega
      have hk := hrun (t + 1) (N - t - 1) (by omega) hfree
      have hih := ih t htmem.2 (fun s k hsk hfr => hrun s k (by omega) hfr)
      have hsub : insert t (E.filter (· < t)) ⊆ E.filter (· < N) := by
        intro u hu
        rw [mem_insert] at hu
        rcases hu with rfl | hu
        · exact mem_filter.mpr ⟨htmem.1, htmem.2⟩
        · rw [mem_filter] at hu ⊢; exact ⟨hu.1, by omega⟩
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem (by simp)] at hcard
      have hc : ((E.filter (· < t)).card : ℝ) + 1 ≤ (E.filter (· < N)).card := by
        exact_mod_cast hcard
      have hNt : (N : ℝ) = t + 1 + ((N - t - 1 : ℕ) : ℝ) := by
        have : N = t + 1 + (N - t - 1) := by omega
        conv_lhs => rw [this]
        push_cast; ring
      rw [hNt]
      nlinarith
    · have hfree : ∀ u, 0 ≤ u → u < 0 + N → u ∉ E := by
        intro u _ hu huE
        exact hex ⟨u, mem_filter.mpr ⟨huE, by omega⟩⟩
      have := hrun 0 N (by omega) hfree
      have h0 : 0 ≤ ((E.filter (· < N)).card : ℝ) := by positivity
      nlinarith

end Erdos404FactorialSums
