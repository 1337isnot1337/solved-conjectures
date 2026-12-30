import Conjectures.LatinSquareSymbolCoverage.Process
import Conjectures.LatinSquareSymbolCoverage.EdgeProb
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The three parts of the union bound

The bad events of the random process: a cut with a large excess, a small rectangle that becomes
too dense, and a small rectangle missed too rarely.  Each part has expectation at most `1/4`.
-/

namespace LatinSquareSymbolCoverage

open Finset

variable {n : ℕ}

lemma union_cuts {T K : ℕ} {t : ℝ} (ht : t = 1 / (2 * (K : ℝ) ^ 2)) (hK12 : 12 ≤ K)
    (hK4 : K ^ 4 ≤ n) (hTn : T ≤ n) (hn' : (0 : ℝ) < n)
    (hexp : ((n : ℝ) + 1) * Real.exp (-n) ≤ 1 / 4)
    (h1 : Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ)
    (step1 : ∀ U V H d', Regular H d' → n < d' + T →
      ∑ σ ∈ PM H, Real.exp (h1 U V H σ) ≤ (PM H).card)
    (hU : Regular (univ : Finset (Fin n × Fin n)) n) :
    ∑ i ∈ range (T + 1) ×ˢ (univ : Finset (Finset (Fin n) × Finset (Fin n))),
      Real.exp (-(t * ((n : ℝ) ^ 2 / K) - t ^ 2 * K * n * i.1))
        * Ex T univ (fun l => Real.exp (along (h1 i.2.1 i.2.2) univ (l.take i.1))) ≤ 1 / 4 := by
  have hK1 : 1 ≤ K := by omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK1
  set cuts : Finset (ℕ × Finset (Fin n) × Finset (Fin n)) := range (T + 1) ×ˢ univ with hcuts
  set c1 : ℕ → ℝ := fun τ => t * ((n : ℝ) ^ 2 / K) - t ^ 2 * K * n * τ with hc1
  change ∑ i ∈ cuts, Real.exp (-c1 i.1)
    * Ex T univ (fun l => Real.exp (along (h1 i.2.1 i.2.2) univ (l.take i.1))) ≤ 1 / 4
  have hb : ∀ i ∈ cuts, Real.exp (-c1 i.1)
      * Ex T univ (fun l => Real.exp (along (h1 i.2.1 i.2.2) univ (l.take i.1)))
      ≤ Real.exp (-(3 * n)) := by
    intro i hi
    rw [hcuts, mem_product, mem_range] at hi
    have hτ : (i.1 : ℝ) ≤ n := by exact_mod_cast (show i.1 ≤ n by omega)
    have h2 := Ex_exp_le_one (h := h1 i.2.1 i.2.2) (k := T) (j := i.1) hU
      (fun H d' hH _ hlt => step1 _ _ H d' hH (by omega))
    refine (mul_le_of_le_one_right (Real.exp_nonneg _) h2).trans (Real.exp_le_exp.2 ?_)
    have h3 : 3 * (n : ℝ) ≤ c1 i.1 := by
      have h4 : t ^ 2 * K * n * i.1 ≤ t ^ 2 * K * n * n :=
        mul_le_mul_of_nonneg_left hτ (by positivity)
      have h5 : t * ((n : ℝ) ^ 2 / K) - t ^ 2 * K * n * n = (n : ℝ) ^ 2 / (4 * K ^ 3) := by
        rw [ht]; field_simp; ring
      have h6 : 3 * (n : ℝ) ≤ (n : ℝ) ^ 2 / (4 * K ^ 3) := by
        rw [le_div_iff₀ (by positivity)]
        have h7 : (K : ℝ) ^ 4 ≤ n := by exact_mod_cast hK4
        have h8 : (12 : ℝ) ≤ K := by exact_mod_cast hK12
        have h9 : 12 * (K : ℝ) ^ 3 ≤ n := by
          refine le_trans ?_ h7
          rw [pow_succ' (K : ℝ) 3]
          exact mul_le_mul_of_nonneg_right h8 (by positivity)
        have := mul_le_mul_of_nonneg_left h9 hn'.le
        linarith
      simp only [hc1]
      linarith
    linarith
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h1 : (cuts.card : ℝ) ≤ ((n : ℝ) + 1) * Real.exp (2 * n) := by
    have h2 : cuts.card = (T + 1) * (2 ^ n * 2 ^ n) := by
      rw [hcuts, card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_finset,
        Fintype.card_fin]
    have h3 : (2 : ℝ) ^ n * 2 ^ n ≤ Real.exp (2 * n) := by
      have h4 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp 1
        linarith
      have h5 := pow_le_pow_left₀ (by norm_num) h4 n
      rw [← Real.exp_nat_mul, mul_one] at h5
      rw [two_mul, Real.exp_add]
      exact mul_le_mul h5 h5 (by positivity) (Real.exp_nonneg _)
    rw [h2]
    push_cast
    refine mul_le_mul ?_ h3 (by positivity) (by positivity)
    have : (T : ℝ) ≤ n := by exact_mod_cast hTn
    linarith
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  have e : 2 * (n : ℝ) + -(3 * n) = -n := by ring
  rw [e]
  exact hexp

lemma union_times {T a b : ℕ} {ξ C3 κ lam Hent s' : ℝ}
    (rects : Finset (Finset (Fin n) × Finset (Fin n)))
    (hmem : ∀ p ∈ rects, p.1.card = a ∧ p.2.card = b)
    (hrc : (rects.card : ℝ) = Real.exp Hent) (hTn : T ≤ n) (hn' : (0 : ℝ) < n)
    (hn16' : (16 : ℝ) ≤ n) (hlog : 1 ≤ Real.log n) (hlam0 : 0 ≤ lam)
    (hloglam : lam ≤ Real.log n) (hξ : 0 < ξ) (hC30 : 0 < C3)
    (hs' : s' = ξ / (2 * C3 * (1 + lam) ^ 2)) (k4 : κ ≤ ξ ^ 2 / (8 * C3))
    (hHs : Hent ≤ κ * n / (1 + lam) ^ 2)
    (ev3 : (1 + Real.log n) ^ 3 ≤ ξ ^ 2 / (24 * C3) * n)
    (h3 : Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ)
    (step3 : ∀ X Y : Finset (Fin n), X.card = a → Y.card = b → ∀ H d', Regular H d' →
      n < d' + T → ∑ σ ∈ PM H, Real.exp (h3 X Y H σ) ≤ (PM H).card)
    (hU : Regular (univ : Finset (Fin n × Fin n)) n) :
    ∑ i ∈ range (T + 1) ×ˢ rects,
      Real.exp (-(s' * (ξ * n) - s' ^ 2 * C3 * (1 + lam) ^ 2 * i.1))
        * Ex T univ (fun l => Real.exp (along (h3 i.2.1 i.2.2) univ (l.take i.1))) ≤ 1 / 4 := by
  have hs'0 : 0 < s' := by rw [hs']; positivity
  set times : Finset (ℕ × Finset (Fin n) × Finset (Fin n)) := range (T + 1) ×ˢ rects with htimes
  set c3 : ℕ → ℝ := fun τ => s' * (ξ * n) - s' ^ 2 * C3 * (1 + lam) ^ 2 * τ with hc3
  change ∑ i ∈ times, Real.exp (-c3 i.1)
    * Ex T univ (fun l => Real.exp (along (h3 i.2.1 i.2.2) univ (l.take i.1))) ≤ 1 / 4
  set e0 : ℝ := ξ ^ 2 * n / (4 * C3 * (1 + lam) ^ 2) with he0
  have hb : ∀ i ∈ times, Real.exp (-c3 i.1)
      * Ex T univ (fun l => Real.exp (along (h3 i.2.1 i.2.2) univ (l.take i.1)))
      ≤ Real.exp (-e0) := by
    intro i hi
    rw [htimes, mem_product, mem_range] at hi
    obtain ⟨hX, hY⟩ := hmem _ hi.2
    have hτ : (i.1 : ℝ) ≤ n := by exact_mod_cast (show i.1 ≤ n by omega)
    have h2 := Ex_exp_le_one (h := h3 i.2.1 i.2.2) (k := T) (j := i.1) hU
      (fun H d' hH _ hlt => step3 _ _ hX hY H d' hH (by omega))
    refine (mul_le_of_le_one_right (Real.exp_nonneg _) h2).trans (Real.exp_le_exp.2 ?_)
    have h4 : s' ^ 2 * C3 * (1 + lam) ^ 2 * i.1 ≤ s' ^ 2 * C3 * (1 + lam) ^ 2 * n :=
      mul_le_mul_of_nonneg_left hτ (by positivity)
    have h5 : s' * (ξ * n) - s' ^ 2 * C3 * (1 + lam) ^ 2 * n = e0 := by
      rw [hs', he0]; field_simp; ring
    simp only [hc3]
    linarith
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul, htimes, card_product, card_range]
  push_cast
  rw [hrc]
  have h1 : Hent ≤ e0 / 2 := by
    refine hHs.trans ?_
    have h2 := mul_le_mul_of_nonneg_right k4 hn'.le
    have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (1 + lam) ^ 2)
    refine h3.trans (le_of_eq ?_)
    rw [he0]; field_simp; ring
  have h4 : 3 * Real.log n ≤ e0 / 2 := by
    have h5 : (1 + lam) ^ 2 ≤ (1 + Real.log n) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h6 : Real.log n * (1 + lam) ^ 2 ≤ (1 + Real.log n) ^ 3 := by
      rw [pow_succ' (1 + Real.log n) 2]
      exact mul_le_mul (by linarith) h5 (by positivity) (by linarith)
    have h7 := h6.trans ev3
    have e : e0 / 2 = ξ ^ 2 * n / (8 * C3 * (1 + lam) ^ 2) := by
      rw [he0, div_div]; congr 1; ring
    rw [e, le_div_iff₀ (by positivity)]
    have h8 := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 24 * C3)
    have e2 : 24 * C3 * (ξ ^ 2 / (24 * C3) * n) = ξ ^ 2 * n := by field_simp
    linarith
  have hTn' : (T : ℝ) + 1 ≤ n + 1 := by
    have : (T : ℝ) ≤ n := by exact_mod_cast hTn
    linarith
  have h9 : Real.exp Hent * Real.exp (-e0) ≤ Real.exp (-(3 * Real.log n)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have h10 : Real.exp (-(3 * Real.log n)) = 1 / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg, one_div]
    congr 1
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn']
  rw [mul_assoc]
  refine (mul_le_mul hTn' (h9.trans h10.le) (by positivity) (by positivity)).trans ?_
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  have h11 : 16 * (n : ℝ) ≤ n * n := mul_le_mul_of_nonneg_right hn16' hn'.le
  have h12 : 16 * ((n : ℝ) * n) ≤ n * (n * n) := by
    have := mul_le_mul_of_nonneg_right hn16' (mul_nonneg hn'.le hn'.le)
    linarith
  have e3 : (n : ℝ) ^ 3 = n * (n * n) := by ring
  rw [e3]
  linarith

lemma union_rects {T a b : ℕ} {δ ξ κ c2 lam Hent q : ℝ}
    (rects : Finset (Finset (Fin n) × Finset (Fin n)))
    (hmem : ∀ p ∈ rects, p.1.card = a ∧ p.2.card = b)
    (hrc : (rects.card : ℝ) = Real.exp Hent) (hn' : (0 : ℝ) < n) (hn16' : (16 : ℝ) ≤ n)
    (hc2 : c2 = δ ^ 2 * Real.exp (-(3 * ξ)) / 4) (hq : q = Real.exp (-lam - 3 * ξ))
    (hTge : (n : ℝ) / 2 ≤ T) (k5 : κ ≤ c2 / 2)
    (hHe : Hent ≤ κ * n * Real.exp (-lam))
    (hexpH : 2 * Real.log n ≤ κ * (n * Real.exp (-lam)))
    (h5 : Finset (Fin n) → Finset (Fin n) → Finset (Fin n × Fin n) → Equiv.Perm (Fin n) → ℝ)
    (step5 : ∀ X Y : Finset (Fin n), X.card = a → Y.card = b → ∀ H d', Regular H d' →
      n < d' + T → ∑ σ ∈ PM H, Real.exp (h5 X Y H σ) ≤ (PM H).card)
    (hU : Regular (univ : Finset (Fin n × Fin n)) n) :
    ∑ i ∈ rects, Real.exp (-(q * T * δ ^ 2 / 2))
      * Ex T univ (fun l => Real.exp (along (h5 i.1 i.2) univ (l.take T))) ≤ 1 / 4 := by
  have hq0 : 0 < q := by rw [hq]; positivity
  set c5 : ℝ := q * T * δ ^ 2 / 2 with hc5
  set e0 : ℝ := c2 * (n * Real.exp (-lam)) with he0
  have hc5e : e0 ≤ c5 := by
    have h1 : q = Real.exp (-lam) * Real.exp (-(3 * ξ)) := by
      rw [hq, ← Real.exp_add]; ring_nf
    have h2 : e0 = q * (n / 2) * δ ^ 2 / 2 := by rw [he0, hc2, h1]; ring
    rw [h2, hc5]
    have := mul_le_mul_of_nonneg_left hTge hq0.le
    have := mul_le_mul_of_nonneg_right this (sq_nonneg δ)
    linarith
  have hb : ∀ i ∈ rects, Real.exp (-c5)
      * Ex T univ (fun l => Real.exp (along (h5 i.1 i.2) univ (l.take T)))
      ≤ Real.exp (-e0) := by
    intro i hi
    obtain ⟨hX, hY⟩ := hmem _ hi
    have h2 := Ex_exp_le_one (h := h5 i.1 i.2) (k := T) (j := T) hU
      (fun H d' hH _ hlt => step5 _ _ hX hY H d' hH hlt)
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) h2).trans (Real.exp_le_exp.2 (by linarith))
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul, hrc, ← Real.exp_add]
  have h1 : Hent ≤ e0 / 2 := by
    refine hHe.trans ?_
    have := mul_le_mul_of_nonneg_right k5 (mul_nonneg hn'.le (Real.exp_nonneg (-lam)))
    rw [he0]; linarith
  have h2 : 2 * Real.log n ≤ e0 / 2 := by
    refine hexpH.trans ?_
    have := mul_le_mul_of_nonneg_right k5 (mul_nonneg hn'.le (Real.exp_nonneg (-lam)))
    rw [he0]; linarith
  have h3 : Real.exp (Hent + -e0) ≤ Real.exp (-(2 * Real.log n)) :=
    Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-(2 * Real.log n)) = 1 / (n : ℝ) ^ 2 := by
    rw [Real.exp_neg, one_div]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hn']
  refine (h3.trans h4.le).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h5 : (16 : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by norm_num) hn16' 2
  linarith

end LatinSquareSymbolCoverage
