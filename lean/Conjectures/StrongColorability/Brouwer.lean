import Conjectures.TreeTreewidthGrids.FixedPoint
import Mathlib.Topology.Algebra.Order.Field

/-!
# Weights from a fixed point

Suppose that for every probability vector `w` on a finite set the average of `p w` against `w` exceeds
the average of `c`. Then a probability vector exists for which `p` is at least `c` at every point. This
uses Brouwer's fixed point theorem. The file also contains a continuous partition of unity on an
integer grid.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

/-- A continuous map onto the probability vectors that fixes all of them. -/
def toSimplex (x : V → ℝ) (v : V) : ℝ :=
  (max 0 (x v) + max 0 (1 - ∑ u, max 0 (x u)) / Fintype.card V) / max 1 (∑ u, max 0 (x u))

lemma toSimplex_nonneg (x : V → ℝ) (v : V) : 0 ≤ toSimplex x v := by
  unfold toSimplex; positivity

lemma toSimplex_sum [Nonempty V] (x : V → ℝ) : ∑ v, toSimplex x v = 1 := by
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold toSimplex
  rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hV]
  rcases le_total (∑ u, max 0 (x u)) 1 with h | h
  · rw [max_eq_right (sub_nonneg.2 h), max_eq_left h]; ring
  · rw [max_eq_left (sub_nonpos.2 h), max_eq_right h, add_zero, div_self]
    exact (one_pos.trans_le h).ne'

lemma toSimplex_eq {x : V → ℝ} (h0 : ∀ v, 0 ≤ x v) (h1 : ∑ v, x v = 1) : toSimplex x = x := by
  have e : ∑ u, max 0 (x u) = 1 := by rw [← h1]; exact sum_congr rfl fun v _ => max_eq_right (h0 v)
  funext v
  unfold toSimplex
  rw [e, sub_self, max_self, max_self, zero_div, add_zero, div_one, max_eq_right (h0 v)]

lemma toSimplex_continuous : Continuous (toSimplex : (V → ℝ) → V → ℝ) := by
  have h : Continuous fun x : V → ℝ => ∑ u, max 0 (x u) :=
    continuous_finsetSum _ fun u _ => continuous_const.max (continuous_apply u)
  refine continuous_pi fun v => ?_
  unfold toSimplex
  refine Continuous.div ?_ (continuous_const.max h) fun x => ?_
  · exact (continuous_const.max (continuous_apply v)).add
      ((continuous_const.max (continuous_const.sub h)).div_const _)
  · exact (one_pos.trans_le (le_max_left _ _)).ne'

/-- **Weights from a fixed point.** -/
theorem exists_weights [Nonempty V] {p : (V → ℝ) → V → ℝ} (hp : Continuous p)
    (p0 : ∀ w v, 0 ≤ p w v) (c : V → ℝ)
    (H : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∑ v, w v = 1 → (∀ v, c v ≤ 0 → w v = 0) →
      ∑ v, w v * c v < ∑ v, w v * p w v) :
    ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧ ∀ v, c v ≤ p w v := by
  let z : (V → ℝ) → V → ℝ := fun w v => max 0 (c v - p w v)
  have z0 : ∀ w v, 0 ≤ z w v := fun w v => le_max_left _ _
  have zs : ∀ w, 0 ≤ ∑ v, z w v := fun w => sum_nonneg fun v _ => z0 w v
  have zc : Continuous z := continuous_pi fun v =>
    continuous_const.max (continuous_const.sub ((continuous_apply v).comp hp))
  let F : (V → ℝ) → V → ℝ := fun w v => (w v + z w v) / (1 + ∑ u, z w u)
  have F0 : ∀ w, (∀ v, 0 ≤ w v) → ∀ v, 0 ≤ F w v := fun w hw v =>
    div_nonneg (add_nonneg (hw v) (z0 w v)) (by linarith [zs w])
  have F1 : ∀ w, ∑ v, w v = 1 → ∑ v, F w v = 1 := fun w hw => by
    simp only [F]
    rw [← sum_div, sum_add_distrib, hw, div_self]
    linarith [zs w]
  have Fc : Continuous F := continuous_pi fun v =>
    ((continuous_apply v).add ((continuous_apply v).comp zc)).div
      (continuous_const.add (continuous_finsetSum _ fun u _ => (continuous_apply u).comp zc))
      fun w => by linarith [zs w]
  obtain ⟨x, hx⟩ := TreeTreewidthGrids.exists_fixedPoint_of_continuous
    (f := fun x => F (toSimplex x)) (Fc.comp toSimplex_continuous) (R := 1) fun x => by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_
      have h0 := F0 _ (toSimplex_nonneg x)
      rw [Real.norm_of_nonneg (h0 v), ← F1 _ (toSimplex_sum x)]
      exact single_le_sum (fun v _ => h0 v) (mem_univ v)
  have x0 : ∀ v, 0 ≤ x v := fun v => by rw [← hx]; exact F0 _ (toSimplex_nonneg x) v
  have x1 : ∑ v, x v = 1 := by
    conv_lhs => rw [← hx]
    exact F1 _ (toSimplex_sum x)
  rw [toSimplex_eq x0 x1] at hx
  refine ⟨x, x0, x1, ?_⟩
  have fix : ∀ v, x v * ∑ u, z x u = z x v := fun v => by
    have h := congrFun hx v
    simp only [F] at h
    rw [div_eq_iff (by linarith [zs x])] at h
    linarith
  by_cases hz : ∑ u, z x u = 0
  · intro v
    have := (sum_eq_zero_iff_of_nonneg fun v _ => z0 x v).1 hz v (mem_univ v)
    have h := le_max_right 0 (c v - p x v)
    have e : z x v = max 0 (c v - p x v) := rfl
    rw [← e, this] at h
    linarith
  · exfalso
    have hz' : 0 < ∑ u, z x u := lt_of_le_of_ne (zs x) (Ne.symm hz)
    have big : ∀ v, 0 < x v → p x v < c v := fun v hv => by
      by_contra hc
      have : z x v = 0 := max_eq_left (by linarith)
      have h := fix v
      rw [this] at h
      exact (mul_pos hv hz').ne' h
    refine absurd (H x x0 x1 fun v hv => ?_) (not_lt.2 (sum_le_sum fun v _ => ?_))
    · by_contra hc
      have := big v (lt_of_le_of_ne (x0 v) (Ne.symm hc))
      linarith [p0 x v]
    · rcases (x0 v).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (big v h).le h.le

/-! ### Rounding to a grid -/

/-- The projection to the unit interval. -/
def clip (t : ℝ) : ℝ := max 0 (min 1 t)

/-- The hat function about `k` at `n x`. -/
def tent (n : ℕ) (x : ℝ) (k : Fin (n + 1)) : ℝ := clip (n * x - k + 1) - clip (n * x - k)

lemma clip_mono {a b : ℝ} (h : a ≤ b) : clip a ≤ clip b := max_le_max le_rfl (min_le_min le_rfl h)

lemma tent_nonneg (n : ℕ) (x : ℝ) (k : Fin (n + 1)) : 0 ≤ tent n x k :=
  sub_nonneg.2 (clip_mono (by linarith))

lemma tent_sum {n : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∑ k, tent n x k = 1 := by
  have e : ∀ m : ℕ, ∑ k ∈ range m, (clip (n * x - k + 1) - clip (n * x - k)) =
      clip (n * x + 1) - clip (n * x + 1 - m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih]
      push_cast
      rw [show n * x - m + 1 = n * x + 1 - m by ring,
        show n * x - m = n * x + 1 - (m + 1) by ring]
      ring
  have h := Fin.sum_univ_eq_sum_range (fun k : ℕ => clip (n * x - k + 1) - clip (n * x - k)) (n + 1)
  unfold tent
  rw [h, e]
  have hn : (0 : ℝ) ≤ n * x := by positivity
  have hn' : (n : ℝ) * x ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg _) h1
  have a : clip (n * x + 1) = 1 := by
    unfold clip; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have b : clip (n * x + 1 - (n + 1 : ℕ)) = 0 := by
    unfold clip
    refine max_eq_left ((min_le_right _ _).trans ?_)
    push_cast; linarith
  rw [a, b, sub_zero]

lemma tent_near {n : ℕ} {x : ℝ} {k : Fin (n + 1)} (h : tent n x k ≠ 0) :
    |n * x - (k : ℕ)| ≤ 1 := by
  by_contra hc
  apply h
  unfold tent
  rcases lt_abs.1 (not_le.1 hc) with h | h
  · have a : ∀ t : ℝ, 1 ≤ t → clip t = 1 := fun t ht => by
      unfold clip; rw [min_eq_left ht, max_eq_right zero_le_one]
    rw [a _ (by linarith), a _ h.le, sub_self]
  · have a : ∀ t : ℝ, t ≤ 0 → clip t = 0 := fun t ht => by
      unfold clip; exact max_eq_left ((min_le_right _ _).trans ht)
    rw [a _ (by linarith), a _ (by linarith), sub_self]

lemma tent_continuous (n : ℕ) (k : Fin (n + 1)) : Continuous fun x => tent n x k := by
  unfold tent clip
  fun_prop

end
end StrongColorability
