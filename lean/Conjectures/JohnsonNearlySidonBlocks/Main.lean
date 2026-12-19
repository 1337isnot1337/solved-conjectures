import Conjectures.JohnsonNearlySidonBlocks.Construct
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nearly Sidon sets whose signed sumsets have long blocks (Part 2)

For every `h ≥ 2` and every `f : ℕ → ℝ` with `f n → ∞` we construct, for all large `n`, one
set `A_n` of `n` positive integers such that for **every** `r + s = h` simultaneously
`|rA_n - sA_n| ∼ n^h / (r! s!)`, `b_1(rA_n - sA_n) ≤ f n`, and every element of
`rA_n - sA_n` lies in a run of at least `n^h / f n` consecutive integers of the sumset
(equivalently, the shortest maximal block has length at least `n^h / f n`).

The proof diagonalises the fixed-`q` construction `construct` over `q → ∞`.
-/

namespace JohnsonNearlySidonBlocks

open Finset Filter Topology

lemma lq_tendsto (h : ℕ) : Tendsto (lq h) atTop (𝓝 1) := by
  unfold lq
  have a : Tendsto (fun q : ℕ => (q : ℝ) + 2 * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have b : Tendsto (fun q : ℕ => 3 * (h : ℝ) / ((q : ℝ) + 2 * h)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop a
  have c : Tendsto (fun q : ℕ => (1 - 3 * (h : ℝ) / ((q : ℝ) + 2 * h)) ^ h) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub b).pow h
  have d : Tendsto (fun q : ℕ => 1 / (q : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  simpa using c.sub d

/-- The trivial upper bound `|rA - sA| r! s! ≤ (|A| + h)^h`. -/
lemma card_mul_fact_le (A : Finset ℤ) (r s : ℕ) :
    (signedSumset A r s).card * (r.factorial * s.factorial) ≤ (A.card + (r + s)) ^ (r + s) := by
  have h1 := card_signedSumset_le_choose A r s
  have hr : (A.card + r - 1).choose r * r.factorial ≤ (A.card + (r + s)) ^ r := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hs : (A.card + s - 1).choose s * s.factorial ≤ (A.card + (r + s)) ^ s := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  calc (signedSumset A r s).card * (r.factorial * s.factorial)
      ≤ ((A.card + r - 1).choose r * (A.card + s - 1).choose s) * (r.factorial * s.factorial) :=
        Nat.mul_le_mul_right _ h1
    _ = ((A.card + r - 1).choose r * r.factorial) * ((A.card + s - 1).choose s * s.factorial) := by
        ring
    _ ≤ (A.card + (r + s)) ^ r * (A.card + (r + s)) ^ s := Nat.mul_le_mul hr hs
    _ = (A.card + (r + s)) ^ (r + s) := (pow_add _ _ _).symm

lemma upper_tendsto (h : ℕ) : Tendsto (fun n : ℕ => (1 + (h : ℝ) / n) ^ h) atTop (𝓝 1) := by
  have := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_const_div_atTop_nhds_zero_nat (h : ℝ))).pow h
  simpa using this

/-- **Part 2 of the Johnson nearly-Sidon block theorem.**  For every `h ≥ 2` and every
`f : ℕ → ℝ` tending to infinity there are sets `A n` of exactly `n` positive integers (for all
large `n`) such that, for every `r + s = h` simultaneously, the number of maximal blocks
`b_1(rA - sA)` is at most `f n`, every block has length at least `n^h / f n`, and
`|rA - sA| / (n^h / (r! s!)) → 1`. -/
theorem nearly_sidon_long_blocks (h : ℕ) (hh : 2 ≤ h) (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
    ∃ A : ℕ → Finset ℤ, ∃ N₀ : ℕ,
      (∀ n, N₀ ≤ n → (A n).card = n ∧ (∀ a ∈ A n, 0 < a) ∧
        ∀ r s : ℕ, r + s = h →
          (blockCount (signedSumset (A n) r s) 1 : ℝ) ≤ f n ∧
          RunsAtLeast (signedSumset (A n) r s) ((n : ℝ) ^ h / f n)) ∧
      ∀ r s : ℕ, r + s = h →
        Tendsto (fun n => ((signedSumset (A n) r s).card : ℝ) /
          ((n : ℝ) ^ h / (r.factorial * s.factorial))) atTop (𝓝 1) := by
  choose! B c N A hc hA using fun q (hq : h ≤ q) => construct h q hh hq
  choose Nf hNf using fun q => tendsto_atTop_atTop.1 hf (max (B q : ℝ) (1 / c q))
  set M' : ℕ → ℕ := fun q => ∑ i ∈ range (q + 1), max (N i) (Nf i) with hM'
  have hMM' : ∀ q, max (N q) (Nf q) ≤ M' q := fun q =>
    single_le_sum (f := fun i => max (N i) (Nf i)) (fun _ _ => Nat.zero_le _) (self_mem_range_succ q)
  set Q : ℕ → ℕ := fun n => Nat.findGreatest (fun q => h ≤ q ∧ M' q ≤ n) n with hQdef
  have hQ : ∀ n, max h (M' h) ≤ n → h ≤ Q n ∧ M' (Q n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun q => h ≤ q ∧ M' q ≤ n) (m := h) (le_of_max_le_left hn)
      ⟨le_rfl, le_of_max_le_right hn⟩
  have hQtend : Tendsto Q atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b => ⟨max (max b h) (M' (max b h)), fun n hn => ?_⟩
    refine (le_max_left b h).trans (Nat.le_findGreatest (le_of_max_le_left hn) ⟨le_max_right _ _, ?_⟩)
    exact le_of_max_le_right hn
  have good : ∀ n, max h (M' h) ≤ n → h ≤ Q n ∧ N (Q n) ≤ n ∧
      max (B (Q n) : ℝ) (1 / c (Q n)) ≤ f n := by
    intro n hn
    obtain ⟨hhQ, hMQ⟩ := hQ n hn
    exact ⟨hhQ, (le_max_left _ _).trans ((hMM' _).trans hMQ),
      hNf _ n ((le_max_right _ _).trans ((hMM' _).trans hMQ))⟩
  refine ⟨fun n => A (Q n) n, max h (M' h), fun n hn => ?_, fun r s hrs => ?_⟩
  · obtain ⟨hhQ, hNn, hfn⟩ := good n hn
    obtain ⟨hcard, hpos, hall⟩ := hA (Q n) hhQ n hNn
    refine ⟨hcard, hpos, fun r s hrs => ?_⟩
    obtain ⟨hb, hrun, -⟩ := hall r s hrs
    refine ⟨(show (blockCount (signedSumset (A (Q n) n) r s) 1 : ℝ) ≤ B (Q n) by
      exact_mod_cast hb).trans ((le_max_left _ _).trans hfn), hrun.mono ?_⟩
    have hcq := hc _ hhQ
    have h1 : 1 / c (Q n) ≤ f n := (le_max_right _ _).trans hfn
    have h2 : (n : ℝ) ^ h / f n ≤ (n : ℝ) ^ h / (1 / c (Q n)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) h1
    rw [one_div, div_inv_eq_mul, mul_comm] at h2
    exact h2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((lq_tendsto h).comp hQtend)
      (upper_tendsto h) ?_ ?_
    · refine eventually_atTop.2 ⟨max (max h (M' h)) 1, fun n hn => ?_⟩
      obtain ⟨hhQ, hNn, -⟩ := good n (le_of_max_le_left hn)
      obtain ⟨-, -, hall⟩ := hA (Q n) hhQ n hNn
      obtain ⟨-, -, hlow⟩ := hall r s hrs
      have hnpos : (0 : ℝ) < (n : ℝ) ^ h := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
        positivity
      simp only [Function.comp_apply]
      rw [div_div_eq_mul_div, le_div_iff₀ hnpos]
      exact hlow
    · refine eventually_atTop.2 ⟨max (max h (M' h)) 1, fun n hn => ?_⟩
      obtain ⟨hhQ, hNn, -⟩ := good n (le_of_max_le_left hn)
      obtain ⟨hcard, -, -⟩ := hA (Q n) hhQ n hNn
      have hup := card_mul_fact_le (A (Q n) n) r s
      rw [hcard, hrs] at hup
      have hupR : ((signedSumset (A (Q n) n) r s).card : ℝ) * (r.factorial * s.factorial) ≤
          ((n : ℝ) + h) ^ h := by exact_mod_cast hup
      have hn1 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := le_of_max_le_right hn; omega)
      have hnpos : (0 : ℝ) < (n : ℝ) ^ h := by positivity
      rw [div_div_eq_mul_div, div_le_iff₀ hnpos]
      have : (1 + (h : ℝ) / n) ^ h * (n : ℝ) ^ h = ((n : ℝ) + h) ^ h := by
        rw [← mul_pow]; congr 1; field_simp
      rw [this]; exact hupR

end JohnsonNearlySidonBlocks
