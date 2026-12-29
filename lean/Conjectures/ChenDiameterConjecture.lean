import Conjectures.ChenDiameterConjecture.Diameter
import Conjectures.ChenDiameterConjecture.EmptyLayer

/-!
# Diameter from two local intersection numbers

Let `G` be a connected graph of maximum degree `k` and girth `2s-1` or `2s`, with `s ≥ 2`. Suppose
that `x` has exactly `c` neighbours at distance `s-1` from `y` whenever `d(x,y) = s`, and exactly
`a` such neighbours whenever `d(x,y) = s-1`. If `2 ≤ c ≤ k` and `a ≤ c`, then `G` has finite
diameter at most `2^25 (s-1)^3 k/c`. For `s ≥ 3` and `c ≥ 3` the diameter is at most
`2^25 (s-1)^3 log k / log c`, and the constant can be replaced by `134(s-1)` once
`k ≥ 2^24 (s-1)^2`. The bound `2(s-1)k` holds at every scale and does not need `c ≤ k`.

No published theorem is assumed. The regularity reduction and the bound `2k/c + 1` at `s = 2` for
`a ≤ c`, which the written proof cites, are proved here. For graphs with two degrees a variance
estimate proved here replaces the cited logarithmic theorem.

The graph is not assumed finite. Finiteness of the diameter is stated as `G.ediam ≠ ⊤`, because
`SimpleGraph.diam` is zero when distances are unbounded.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

omit [G.LocallyFinite] in
/-- A uniform bound on distances in a connected graph bounds the diameter. -/
theorem diam_le_of_dist_le (hc : G.Connected) {B : ℝ} (h : ∀ x y, (G.dist x y : ℝ) ≤ B) :
    G.ediam ≠ ⊤ ∧ (G.diam : ℝ) ≤ B := by
  have := hc.nonempty
  constructor
  · obtain ⟨n, hn⟩ := exists_nat_ge B
    refine ne_top_of_le_ne_top (ENat.natCast_ne_top n) (ediam_le_of_edist_le fun x y => ?_)
    rw [← (hc.preconnected x y).coe_dist_eq_edist]
    exact_mod_cast (h x y).trans hn
  · obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
    rw [← hxy]; exact h x y

namespace IsLocalGraph

variable {s c a k : ℕ} (H : IsLocalGraph G s c a k)
include H

/-- **Main theorem, linear bound.** This is Chen's Conjecture 3.4 for neighbour counts, with the
constant `C_s = 2^25 (s-1)^3`. -/
theorem diam_le_linear (hs : 2 ≤ s) (hc : 2 ≤ c) (hck : c ≤ k) (hac : a ≤ c) :
    G.ediam ≠ ⊤ ∧ (G.diam : ℝ) ≤ 2 ^ 25 * ((s : ℝ) - 1) ^ 3 * (k / c) := by
  have h := diam_le_of_dist_le H.connected (H.dist_le_linear hs hc hck hac)
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at h

/-- The linear bound without a separate hypothesis `c ≤ k`, when the distance `s` occurs. -/
theorem diam_le_linear_of_exists (hs : 2 ≤ s) (hc : 2 ≤ c) (hac : a ≤ c)
    (hex : ∃ x y, G.dist x y = s) :
    G.ediam ≠ ⊤ ∧ (G.diam : ℝ) ≤ 2 ^ 25 * ((s : ℝ) - 1) ^ 3 * (k / c) := by
  obtain ⟨x, y, hxy⟩ := hex
  exact H.diam_le_linear hs hc (H.le_of_dist_eq hxy) hac

/-- **Main theorem, logarithmic bound**, with the constant `C_s = 2^25 (s-1)^3`. -/
theorem diam_le_log (hs : 3 ≤ s) (hc : 3 ≤ c) (hck : c ≤ k) (hac : a ≤ c) :
    G.ediam ≠ ⊤ ∧
      (G.diam : ℝ) ≤ 2 ^ 25 * ((s : ℝ) - 1) ^ 3 * (Real.log k / Real.log c) := by
  have h := diam_le_of_dist_le H.connected (H.dist_le_log hs hc hck hac)
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at h

/-- The logarithmic bound with constant `134(s-1)` for `k ≥ 2^24 (s-1)^2`. -/
theorem diam_le_log_large (hs : 3 ≤ s) (hc : 3 ≤ c) (hck : c ≤ k) (hac : a ≤ c)
    (hk : 2 ^ 24 * (s - 1) ^ 2 ≤ k) :
    G.ediam ≠ ⊤ ∧ (G.diam : ℝ) ≤ 134 * ((s : ℝ) - 1) * (Real.log k / Real.log c) := by
  have h := diam_le_of_dist_le H.connected (H.dist_le_log_large hs hc hck hac hk)
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at h

/-- The elementary bound `2(s-1)k`, at every scale. -/
theorem diam_le_elementary (hs : 2 ≤ s) (hc : 2 ≤ c) (hac : a ≤ c) :
    G.ediam ≠ ⊤ ∧ G.diam ≤ 2 * (s - 1) * k := by
  have h := diam_le_of_dist_le H.connected (B := ((2 * (s - 1) * k : ℕ) : ℝ)) fun x y => by
    exact_mod_cast H.dist_le_elementary hs hc hac x y
  exact ⟨h.1, by exact_mod_cast h.2⟩

end IsLocalGraph

/-- The bound `2k/c + 1` at scale `s = 2`, which is Chen's Theorem 1.3 for `a ≤ c`. -/
theorem IsLocalGraph.diam_le_two {c a k : ℕ} (H : IsLocalGraph G 2 c a k) (hc : 2 ≤ c)
    (hac : a ≤ c) : G.ediam ≠ ⊤ ∧ (G.diam : ℝ) ≤ 2 * (k / c) + 1 :=
  diam_le_of_dist_le H.connected (H.dist_le_two rfl hc hac)

/-! ### The variance estimate with suprema -/

/-- `D(f)`, the supremum over all vertices of the standard deviation of `f` over the neighbours. -/
noncomputable def supSD (G : SimpleGraph V) [G.LocallyFinite] (f : V → ℝ) : ℝ :=
  ⨆ z, √(localVar G f z)

/-- `H(f)`, the maximum of `D(P^i f)` over `0 ≤ i ≤ t`. -/
noncomputable def maxSD (G : SimpleGraph V) [G.LocallyFinite] (t : ℕ) (f : V → ℝ) : ℝ :=
  ⨆ i : Fin (t + 1), supSD G ((walk G)^[i] f)

theorem abs_walk_iterate_le (hd : ∀ x, 0 < G.degree x) {f : V → ℝ} {M : ℝ}
    (hf : ∀ x, |f x| ≤ M) (i : ℕ) (x : V) : |(walk G)^[i] f x| ≤ M := by
  induction i generalizing x with
  | zero => exact hf x
  | succ i ih =>
    have h : (0 : ℝ) < G.degree x := by exact_mod_cast hd x
    rw [Function.iterate_succ_apply', walk, abs_div, abs_of_pos h, div_le_iff₀ h]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_comm, ← nsmul_eq_mul, ← card_neighborFinset_eq_degree, ← sum_const]
    exact sum_le_sum fun y _ => ih y

theorem localSD_supSD (hd : ∀ x, 0 < G.degree x) {f : V → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    LocalSD G f (supSD G f) := by
  intro x
  have hbdd : BddAbove (Set.range fun z => √(localVar G f z)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    have hM : 0 ≤ M := (abs_nonneg _).trans (hf z)
    refine Real.sqrt_le_iff.mpr ⟨hM, localVar_le_of_sum (hd z) (m := 0) ?_⟩
    rw [← nsmul_eq_mul, ← card_neighborFinset_eq_degree, ← sum_const]
    refine sum_le_sum fun y _ => ?_
    rw [sub_zero, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf y) 2
  exact (Real.sqrt_le_left (Real.iSup_nonneg fun _ => Real.sqrt_nonneg _)).mp
    (le_ciSup hbdd x)

/-- **Equation (7)** as in the written proof, for bounded `f` on a `k`-regular graph with
`s ≥ 3`, `2 ≤ c ≤ k`, `a ≤ c` and `k ≥ s`, where `S` averages over balls of radius `s-1`. -/
theorem IsLocalGraph.variance_estimate {s c a k : ℕ} (H : IsLocalGraph G s c a k) (hs : 3 ≤ s)
    (hc : 2 ≤ c) (hck : c ≤ k) (hac : a ≤ c) (hr : ∀ v, G.degree v = k) (hk : s ≤ k)
    {f : V → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) :
    supSD G (ballAvg G (s - 1) f) ≤
      (1 / √((c : ℝ) - 1) + 7 * √((s - 1 : ℕ) / k)) * maxSD G (s - 1) f := by
  have hd : ∀ x, 0 < G.degree x := fun x => by rw [hr]; omega
  have := H.connected.nonempty
  have h0 : 0 ≤ maxSD G (s - 1) f :=
    Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.sqrt_nonneg _
  have h1 := (H.core (by omega)).localSD_ballAvg hr (by omega) hc hck hac (by omega) h0
    (f := f) fun i hi x => by
      refine (localSD_supSD hd (abs_walk_iterate_le hd hf i) x).trans ?_
      refine pow_le_pow_left₀ (Real.iSup_nonneg fun _ => Real.sqrt_nonneg _) ?_ 2
      exact le_ciSup (f := fun i : Fin (s - 1 + 1) => supSD G ((walk G)^[i] f))
        (Set.finite_range _).bddAbove ⟨i, by omega⟩
  exact ciSup_le fun z => Real.sqrt_le_iff.mpr ⟨by positivity, h1 z⟩

open Finset SimpleGraph
open scoped Classical

/-- **Chen's Conjecture 3.4** for neighbour counts, with the quantifiers as in the source: for each
`s ≥ 2` one constant serves every connected graph in the class with `2 ≤ c ≤ k` and `a ≤ c`. -/
theorem exists_linear_constant {s : ℕ} (hs : 2 ≤ s) :
    ∃ C : ℝ, ∀ (V : Type*) (G : SimpleGraph V) [G.LocallyFinite] (c a k : ℕ),
      IsLocalGraph G s c a k → 2 ≤ c → c ≤ k → a ≤ c →
        G.ediam ≠ ⊤ ∧ (G.diam : ℝ) ≤ C * (k / c) :=
  ⟨2 ^ 25 * ((s : ℝ) - 1) ^ 3, fun _ _ _ _ _ _ H hc hck hac => H.diam_le_linear hs hc hck hac⟩

/-- If `c ≥ k^ε`, then the logarithmic bound does not depend on `k`. -/
theorem IsLocalGraph.diam_le_of_rpow_le {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {s c a k : ℕ} (H : IsLocalGraph G s c a k) (hs : 3 ≤ s) (hc : 3 ≤ c) (hck : c ≤ k)
    (hac : a ≤ c) {ε : ℝ} (hε : 0 < ε) (h : (k : ℝ) ^ ε ≤ c) :
    G.ediam ≠ ⊤ ∧ (G.diam : ℝ) ≤ 2 ^ 25 * ((s : ℝ) - 1) ^ 3 / ε := by
  obtain ⟨h1, h2⟩ := H.diam_le_log hs hc hck hac
  refine ⟨h1, h2.trans ?_⟩
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h3 := Real.log_le_log (Real.rpow_pos_of_pos hk ε) h
  rw [Real.log_rpow hk] at h3
  have h4 : 0 < Real.log c := Real.log_pos (by linarith)
  have h5 : Real.log k / Real.log c ≤ 1 / ε := by
    rw [div_le_div_iff₀ h4 hε]; linarith
  have h6 : (0 : ℝ) ≤ 2 ^ 25 * ((s : ℝ) - 1) ^ 3 := by
    have : (0 : ℝ) ≤ (s : ℝ) - 1 := by linarith
    positivity
  calc _ ≤ 2 ^ 25 * ((s : ℝ) - 1) ^ 3 * (1 / ε) := mul_le_mul_of_nonneg_left h5 h6
    _ = _ := by ring

/-- The cycle of length `2s` satisfies the conditions with `c = 2`, `a = 0` and `k = 2`. Here the
distance `s` occurs. -/
theorem even_cycle_isLocalGraph {s : ℕ} (hs : 2 ≤ s) :
    IsLocalGraph (cycleGraph (2 * s)) s 2 0 2 where
  connected := cycle_connected (by omega)
  degree_le v := (cycle_degree (by omega) v).le
  exists_degree := ⟨⟨0, by omega⟩, cycle_degree (by omega) _⟩
  girth_eq := Or.inr (cycle_girth (by omega))
  count_c x y h := by
    have hn : 3 ≤ 2 * s := by omega
    have hx := x.isLt
    have hy := y.isLt
    rw [cycle_dist hn] at h
    refine Eq.trans ?_ ((card_neighborFinset_eq_degree _ _).trans (cycle_degree hn x))
    refine congrArg card (filter_true_of_mem fun z hz => ?_)
    rw [mem_neighborFinset, cycle_adj hn] at hz
    have := z.isLt
    rw [cycle_dist hn]; omega
  count_a x y h := by
    have hn : 3 ≤ 2 * s := by omega
    have hx := x.isLt
    have hy := y.isLt
    rw [cycle_dist hn] at h
    rw [card_eq_zero, filter_eq_empty_iff]
    intro z hz
    rw [mem_neighborFinset, cycle_adj hn] at hz
    have := z.isLt
    rw [cycle_dist hn]; omega

/-- The diameter of the cycle of length `2s` is `s`. -/
theorem even_cycle_diam {s : ℕ} (hs : 2 ≤ s) : (cycleGraph (2 * s)).diam = s := by
  have hn : 3 ≤ 2 * s := by omega
  have : Nonempty (Fin (2 * s)) := ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · obtain ⟨u, v, h⟩ := (cycleGraph (2 * s)).exists_dist_eq_diam
    rw [← h, cycle_dist hn]; omega
  · have h1 := dist_le_diam (connected_iff_ediam_ne_top.mp (cycle_connected hn))
      (u := ⟨0, by omega⟩) (v := ⟨s, by omega⟩)
    rw [cycle_dist hn] at h1
    simp only at h1; omega

end ChenDiameterConjecture
