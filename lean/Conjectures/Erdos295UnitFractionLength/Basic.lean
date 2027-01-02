import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős 295: the minimum length `k(N)` and the first crossing length `h(N)`

* `recip B = ∑_{b ∈ B} 1/b` (in `ℚ`), `IsRep N D`: `D ⊆ [N, ∞)` and `recip D = 1`.
* `k N`: least size of a representing set; `h N`: least `h` with `∑_{n=N}^{N+h-1} 1/n ≥ 1`.
* `exists_rep`: every `N ≥ 1` has a representing set (strict greedy expansion).
* `h_le_card`, `h_le_k`: every representing set has at least `h N` terms.
* `h_lower`: `h N ≥ (e - 1)(N - 1/2)`.
-/

namespace Erdos295UnitFractionLength

open Finset

/-- The reciprocal sum `s(B) = ∑_{b∈B} 1/b`. -/
def recip (B : Finset ℕ) : ℚ := ∑ b ∈ B, (1 : ℚ) / b

/-- `D` is a representing set at start `N`: its denominators are at least `N` and
`∑_{b∈D} 1/b = 1`. -/
def IsRep (N : ℕ) (D : Finset ℕ) : Prop := (∀ b ∈ D, N ≤ b) ∧ recip D = 1

/-- `k(N)`: the minimum number of distinct denominators at least `N` whose reciprocals sum
to one. -/
noncomputable def k (N : ℕ) : ℕ := sInf {m | ∃ D, IsRep N D ∧ D.card = m}

/-- `h(N)`: the least `h` with `1/N + 1/(N+1) + ⋯ + 1/(N+h-1) ≥ 1`. -/
noncomputable def h (N : ℕ) : ℕ := sInf {m | 1 ≤ recip (Ico N (N + m))}

lemma recip_insert {B : Finset ℕ} {c : ℕ} (hc : c ∉ B) :
    recip (insert c B) = 1 / (c : ℚ) + recip B := by
  unfold recip; rw [sum_insert hc]

/-- The strict greedy (Fibonacci–Sylvester) expansion: a positive rational `a/b < 1/m`
is a sum of reciprocals of distinct integers greater than `m`. -/
lemma greedy (n : ℕ) : ∀ a b m : ℕ, 0 < a → a ≤ n → 0 < b → 1 ≤ m →
    ((a : ℚ) / b < 1 / m) → ∃ E : Finset ℕ, (∀ x ∈ E, m < x) ∧ recip E = (a : ℚ) / b := by
  induction n with
  | zero => intro a b m ha han; omega
  | succ n ih =>
    intro a b m ha han hb hm hlt
    have hex : ∃ c, b ≤ a * c := ⟨b, by nlinarith⟩
    classical
    set c := Nat.find hex with hcdef
    have hc : b ≤ a * c := Nat.find_spec hex
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0] at hc; omega
      · exact h0
    have hcmin : a * (c - 1) < b := by
      have := Nat.find_min hex (show c - 1 < c by omega)
      omega
    have hbR : (0 : ℚ) < b := by exact_mod_cast hb
    have hcR : (1 : ℚ) ≤ c := by exact_mod_cast hc1
    have hmR : (1 : ℚ) ≤ m := by exact_mod_cast hm
    -- `m < c`
    have hmc : m < c := by
      by_contra hcon
      have hcm : (c : ℚ) ≤ m := by exact_mod_cast (not_lt.1 hcon)
      have h1 : (1 : ℚ) / m ≤ 1 / c := one_div_le_one_div_of_le (by linarith) hcm
      have h2 : (1 : ℚ) / c ≤ a / b := by
        rw [div_le_div_iff₀ (by linarith) hbR]
        have : (b : ℚ) ≤ a * c := by exact_mod_cast hc
        linarith
      linarith
    rcases Nat.eq_or_lt_of_le hc with heq | hlt2
    · refine ⟨{c}, by simpa using hmc, ?_⟩
      simp only [recip, sum_singleton]
      have : (b : ℚ) = a * c := by exact_mod_cast heq
      rw [this]; field_simp
    · -- remainder `(a c - b) / (b c)`
      set a' := a * c - b with ha'
      have ha'pos : 0 < a' := by omega
      have ha'lt : a' < a := by
        have : a * c = a * (c - 1) + a := by
          rcases c with _ | c
          · omega
          · simp [Nat.mul_succ]
        omega
      have hrem : (a' : ℚ) / (b * c) = a / b - 1 / c := by
        have : (a' : ℚ) = a * c - b := by
          rw [ha']; push_cast [Nat.cast_sub hc]; ring
        rw [this]; field_simp
      have hsmall : (a' : ℚ) / (b * c) < 1 / c := by
        rw [div_lt_div_iff₀ (by positivity) (by linarith)]
        have hab : (a : ℚ) < b := by
          have h1 : (1 : ℚ) / m ≤ 1 := by rw [div_le_one (by linarith)]; exact hmR
          have h2 : (a : ℚ) / b < 1 := lt_of_lt_of_le hlt h1
          rwa [div_lt_one hbR] at h2
        have : (a' : ℚ) < b := by
          have : (a' : ℚ) < a := by exact_mod_cast ha'lt
          linarith
        nlinarith
      obtain ⟨E, hE, hEs⟩ := ih a' (b * c) c ha'pos (by omega) (by positivity) hc1
        (by push_cast; exact hsmall)
      have hcE : c ∉ E := fun h => lt_irrefl c (hE c h)
      refine ⟨insert c E, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hmc
        · exact hmc.trans (hE x hx)
      · rw [recip_insert hcE, hEs]; push_cast; rw [hrem]; ring

lemma recip_Ico_succ (N m : ℕ) :
    recip (Ico N (N + (m + 1))) = recip (Ico N (N + m)) + 1 / ((N + m : ℕ) : ℚ) := by
  unfold recip
  rw [show N + (m + 1) = N + m + 1 by ring, sum_Ico_succ_top (by omega)]

lemma recip_Ico_nonneg (N m : ℕ) : 0 ≤ recip (Ico N (N + m)) :=
  sum_nonneg fun _ _ => by positivity

/-- `log(N+m) - log N ≤ ∑_{n=N}^{N+m-1} 1/n`. -/
lemma log_le_recip_block {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    Real.log (((N + m : ℕ) : ℝ)) - Real.log N ≤ ((recip (Ico N (N + m)) : ℚ) : ℝ) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  induction m with
  | zero => simp [recip]
  | succ m ih =>
    rw [recip_Ico_succ]
    push_cast at ih ⊢
    have hpos : (0 : ℝ) < N + m := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h1 : Real.log ((N : ℝ) + (m + 1)) - Real.log ((N : ℝ) + m) ≤ 1 / ((N : ℝ) + m) := by
      rw [← Real.log_div (by linarith) hpos.ne']
      have := Real.log_le_sub_one_of_pos (x := ((N : ℝ) + (m + 1)) / (N + m))
        (by positivity)
      have e : ((N : ℝ) + (m + 1)) / (N + m) - 1 = 1 / ((N : ℝ) + m) := by
        field_simp; ring
      linarith
    linarith

/-- Every start `N ≥ 1` admits a representing set. -/
theorem exists_rep {N : ℕ} (hN : 1 ≤ N) : ∃ D, IsRep N D := by
  classical
  -- the harmonic block eventually reaches `1`
  have hdiv : ∃ m, 1 ≤ recip (Ico N (N + m)) := by
    refine ⟨2 * N, ?_⟩
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h3 := log_le_recip_block hN (2 * N)
    have e : Real.log (((N + 2 * N : ℕ) : ℝ)) - Real.log N = Real.log 3 := by
      rw [← Real.log_div (by push_cast; linarith) (by linarith)]
      congr 1; push_cast; field_simp; ring
    rw [e] at h3
    have hl3 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_three.le
    exact_mod_cast hl3.trans h3
  set m := Nat.find hdiv with hmdef
  have hm : 1 ≤ recip (Ico N (N + m)) := Nat.find_spec hdiv
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hm; simp [recip] at hm; linarith
  obtain ⟨j, hjm⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hj : recip (Ico N (N + j)) < 1 := by
    have := Nat.find_min hdiv (show j < m by omega)
    exact lt_of_not_ge this
  rw [hjm, recip_Ico_succ] at hm
  set r := 1 - recip (Ico N (N + j)) with hr
  have hr0 : 0 < r := by linarith
  have hNj : (1 : ℚ) ≤ ((N + j : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ N + j by omega)
  rcases eq_or_lt_of_le (show r ≤ 1 / ((N + j : ℕ) : ℚ) by linarith) with heq | hlt
  · refine ⟨Ico N (N + (j + 1)), ?_, ?_⟩
    · intro b hb; exact (mem_Ico.1 hb).1
    · rw [recip_Ico_succ]; linarith
  · -- greedy expansion of the remainder with denominators above `N + j`
    have hrpos : 0 < r.num := Rat.num_pos.2 hr0
    obtain ⟨E, hE, hEs⟩ := greedy r.num.toNat r.num.toNat r.den (N + j) (by omega) le_rfl
      r.den_pos (by omega) (by
        have : ((r.num.toNat : ℕ) : ℚ) / (r.den : ℚ) = r := by
          rw [show ((r.num.toNat : ℕ) : ℚ) = ((r.num : ℤ) : ℚ) by
            exact_mod_cast Int.toNat_of_nonneg hrpos.le]
          exact Rat.num_div_den r
        rw [this]; exact hlt)
    have hrE : recip E = r := by
      rw [hEs, show ((r.num.toNat : ℕ) : ℚ) = ((r.num : ℤ) : ℚ) by
        exact_mod_cast Int.toNat_of_nonneg hrpos.le]
      exact Rat.num_div_den r
    have hdisj : Disjoint (Ico N (N + j)) E := by
      rw [disjoint_left]
      intro x hx hxE
      have := hE x hxE
      have := (mem_Ico.1 hx).2
      omega
    refine ⟨Ico N (N + j) ∪ E, ?_, ?_⟩
    · intro b hb
      rcases mem_union.1 hb with hb | hb
      · exact (mem_Ico.1 hb).1
      · have := hE b hb; omega
    · have hu : recip (Ico N (N + j) ∪ E) = recip (Ico N (N + j)) + recip E := by
        unfold recip; exact sum_union hdisj
      rw [hu, hrE, hr]; ring

/-- A set of `n` distinct integers at least `N ≥ 1` has reciprocal sum at most that of
`N, N+1, …, N+n-1`. -/
lemma recip_le_block {N : ℕ} (hN : 1 ≤ N) :
    ∀ n (D : Finset ℕ), D.card = n → (∀ b ∈ D, N ≤ b) → recip D ≤ recip (Ico N (N + n)) := by
  intro n
  induction n with
  | zero => intro D hD _; rw [card_eq_zero.1 hD]; simp [recip]
  | succ n ih =>
    intro D hD hDN
    have hne : D.Nonempty := card_pos.1 (by omega)
    set x := D.max' hne with hx
    have hxD : x ∈ D := D.max'_mem hne
    have hsub : D ⊆ Icc N x := fun b hb => mem_Icc.2 ⟨hDN b hb, D.le_max' b hb⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc, hD] at hcard
    have hxge : N + n ≤ x := by omega
    have herase := ih (D.erase x) (by rw [card_erase_of_mem hxD, hD]; rfl)
      (fun b hb => hDN b (mem_of_mem_erase hb))
    have hsplit : recip D = recip (D.erase x) + 1 / (x : ℚ) := by
      unfold recip; rw [← sum_erase_add _ _ hxD]
    rw [hsplit, recip_Ico_succ]
    have h1 : (1 : ℚ) / x ≤ 1 / ((N + n : ℕ) : ℚ) := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < N + n by omega)
      · exact_mod_cast hxge
    linarith

lemma h_mem {N : ℕ} (hN : 1 ≤ N) : 1 ≤ recip (Ico N (N + h N)) := by
  obtain ⟨D, hD⟩ := exists_rep hN
  have hne : {m | 1 ≤ recip (Ico N (N + m))}.Nonempty :=
    ⟨D.card, by
      have := recip_le_block hN D.card D rfl hD.1
      rw [hD.2] at this; exact this⟩
  exact Nat.sInf_mem hne

/-- Every representing set has at least `h(N)` elements. -/
theorem h_le_card {N : ℕ} (hN : 1 ≤ N) {D : Finset ℕ} (hD : IsRep N D) : h N ≤ D.card := by
  apply Nat.sInf_le
  have := recip_le_block hN D.card D rfl hD.1
  rw [hD.2] at this; exact this

/-- `k(N)` is attained by a representing set. -/
theorem k_spec {N : ℕ} (hN : 1 ≤ N) : ∃ D, IsRep N D ∧ D.card = k N := by
  obtain ⟨D, hD⟩ := exists_rep hN
  exact Nat.sInf_mem (s := {m | ∃ D, IsRep N D ∧ D.card = m}) ⟨D.card, D, hD, rfl⟩

theorem k_le_card {N : ℕ} {D : Finset ℕ} (hD : IsRep N D) : k N ≤ D.card :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- `h(N) ≤ k(N)`. -/
theorem h_le_k {N : ℕ} (hN : 1 ≤ N) : h N ≤ k N := by
  obtain ⟨D, hD, hc⟩ := k_spec hN
  rw [← hc]; exact h_le_card hN hD

/-- `1/n ≤ log(2n+1) - log(2n-1)`: the integral of the convex function `1/t` over the unit
interval centred at `n`. -/
lemma inv_le_log_midpoint {n : ℝ} (hn : 1 ≤ n) :
    1 / n ≤ Real.log (2 * n + 1) - Real.log (2 * n - 1) := by
  set t := 1 / (2 * n) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : |t| < 1 := by
    rw [abs_of_nonneg ht0, ht, div_lt_one (by linarith)]; linarith
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one ht1
  have hle := le_hasSum hs 0 (fun j _ => by positivity)
  have e1 : 1 + t = (2 * n + 1) / (2 * n) := by rw [ht]; field_simp
  have e2 : 1 - t = (2 * n - 1) / (2 * n) := by rw [ht]; field_simp
  rw [e1, e2, Real.log_div (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)]
    at hle
  have e3 : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * t ^ (2 * 0 + 1) = 1 / n := by
    rw [ht]; norm_num; field_simp
  rw [e3] at hle
  linarith

/-- `∑_{n=N}^{N+m-1} 1/n ≤ log(2(N+m)-1) - log(2N-1)`. -/
lemma recip_block_le_log {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    ((recip (Ico N (N + m)) : ℚ) : ℝ) ≤
      Real.log (2 * ((N + m : ℕ) : ℝ) - 1) - Real.log (2 * (N : ℝ) - 1) := by
  induction m with
  | zero => simp [recip]
  | succ m ih =>
    rw [recip_Ico_succ]
    push_cast at ih ⊢
    have h1 := inv_le_log_midpoint (n := (N : ℝ) + m)
      (by have : (1 : ℝ) ≤ N := by exact_mod_cast hN
          linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have e : 2 * ((N : ℝ) + (m + 1)) - 1 = 2 * ((N : ℝ) + m) + 1 := by ring
    rw [e]
    have e2 : 2 * ((N : ℝ) + m) - 1 = 2 * ((N : ℝ) + m) - 1 := rfl
    linarith

/-- **The lower bound `h(N) ≥ (e - 1)(N - 1/2)`**, by the midpoint (convexity) comparison. -/
theorem h_lower {N : ℕ} (hN : 1 ≤ N) :
    (Real.exp 1 - 1) * ((N : ℝ) - 1 / 2) ≤ h N := by
  have hm := h_mem hN
  have hb := recip_block_le_log hN (h N)
  have hmR : (1 : ℝ) ≤ ((recip (Ico N (N + h N)) : ℚ) : ℝ) := by exact_mod_cast hm
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos1 : 0 < 2 * (N : ℝ) - 1 := by linarith
  have hpos2 : 0 < 2 * ((N + h N : ℕ) : ℝ) - 1 := by push_cast; linarith [(Nat.cast_nonneg (h N) : (0:ℝ) ≤ _)]
  have hlog : 1 ≤ Real.log ((2 * ((N + h N : ℕ) : ℝ) - 1) / (2 * (N : ℝ) - 1)) := by
    rw [Real.log_div hpos2.ne' hpos1.ne']; linarith
  have hexp : Real.exp 1 ≤ (2 * ((N + h N : ℕ) : ℝ) - 1) / (2 * (N : ℝ) - 1) := by
    have := Real.exp_le_exp.2 hlog
    rwa [Real.exp_log (div_pos hpos2 hpos1)] at this
  rw [le_div_iff₀ hpos1] at hexp
  push_cast at hexp
  nlinarith

end Erdos295UnitFractionLength
