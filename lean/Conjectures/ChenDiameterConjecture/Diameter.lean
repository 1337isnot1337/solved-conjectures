import Conjectures.ChenDiameterConjecture.Commute
import Conjectures.ChenDiameterConjecture.ScaleTwo

/-!
# Distance bounds

The logarithmic bound for `k ≥ 2^24 t²`, in the regular case by ball averages and in the case of
two degrees by sphere averages, and then all bounds of the main theorem as bounds on distances.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

omit [G.LocallyFinite] in
/-- An average over a nonempty set of vertices within distance `t` moves a function by `t`. -/
theorem abs_avg_sub_le (hc : G.Connected) {f₀ f : V → ℝ} {r : ℝ} {t : ℕ}
    (h0 : ∀ u v, G.Adj u v → |f₀ u - f₀ v| ≤ 1) (hf : ∀ x, |f x - f₀ x| ≤ r) {x : V}
    {A : Finset V} (hA : A.Nonempty) (hd : ∀ u ∈ A, G.dist x u ≤ t) :
    |(∑ u ∈ A, f u) / #A - f₀ x| ≤ r + t := by
  have hb : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr hA
  have e : (∑ u ∈ A, f u) / #A - f₀ x = (∑ u ∈ A, (f u - f₀ x)) / #A := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp
  rw [e, abs_div, abs_of_pos hb, div_le_iff₀ hb]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun u hu => ?_
  have h1 := abs_sub_le_dist hc h0 u x
  have h2 : (G.dist u x : ℝ) ≤ t := by rw [SimpleGraph.dist_comm]; exact_mod_cast hd u hu
  have h3 := abs_sub_le (f u) (f₀ u) (f₀ x)
  linarith [hf u]

omit [G.LocallyFinite] in
theorem Moves.mono {t t' : ℕ} (h : t ≤ t') {T : (V → ℝ) → V → ℝ} (hT : Moves G t T) :
    Moves G t' T := fun f₀ h0 f r hf x =>
  (hT f₀ h0 f r hf x).trans (by have : (t : ℝ) ≤ t' := by exact_mod_cast h
                                linarith)

theorem moves_walk (hc : G.Connected) (hd : ∀ x, 0 < G.degree x) (i : ℕ) :
    Moves G i (walk G)^[i] := by
  induction i with
  | zero => intro f₀ _ f r hf x; simpa using hf x
  | succ i ih =>
    intro f₀ h0 f r hf x
    rw [Function.iterate_succ_apply', walk, ← card_neighborFinset_eq_degree]
    have := abs_avg_sub_le (t := 1) hc h0 (ih f₀ h0 f r hf) (x := x) (A := G.neighborFinset x)
      (card_pos.mp (by rw [card_neighborFinset_eq_degree]; exact hd x))
      (fun u hu => (dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hu)).le)
    push_cast at this ⊢; linarith

theorem moves_ballAvg (hc : G.Connected) (t : ℕ) : Moves G t (ballAvg G t) :=
  fun _ h0 _ _ hf x => abs_avg_sub_le hc h0 hf (card_pos.mp (card_ballSet_pos hc x t))
    fun _ hu => (mem_ballSet hc _ _ _).mp hu

namespace Core

variable {t c a : ℕ} (C : Core G t c a)
include C

/-- The logarithmic bound with constant `134t` for `k ≥ 2^24 t²`, when some pair of vertices is at
distance `t+1`. -/
theorem dist_le_log_large {k : ℕ} (hk : ∀ v, G.degree v ≤ k) (hk' : ∃ v, G.degree v = k)
    (ht2 : 2 ≤ t) (hc3 : 3 ≤ c) (hac : a ≤ c) (hkt : 2 ^ 24 * t ^ 2 ≤ k) {x₀ z₀ : V}
    (hfar : G.dist x₀ z₀ = t + 1) (x y : V) :
    (G.dist x y : ℝ) ≤ 134 * t * (Real.log k / Real.log c) := by
  have hcn := C.connected
  have hc2 : 2 ≤ c := by omega
  have hcd := C.le_degree hc2 hfar
  have hd : ∀ v, 0 < G.degree v := fun v => by have := hcd v; omega
  have hck : c ≤ k := (hcd x₀).trans (hk x₀)
  have hkt1 : t + 1 ≤ k := by nlinarith
  rcases C.regular_or hc2 hfar with hreg | ⟨ha, he, _⟩
  · have hr : ∀ v, G.degree v = k := by
      obtain ⟨v₀, hv₀⟩ := hk'
      intro v; rw [hreg v v₀, hv₀]
    refine dist_le_log_of_contraction hcn hd (by omega) hc3 hck hk hkt (T := ballAvg G t)
      (W := {B | ∃ i ≤ t, B = (walk G)^[i]}) ?_ ?_ (moves_ballAvg hcn t) ?_ x y
    · rintro B ⟨i, _, rfl⟩ f; exact C.ballAvg_iterate hr hc2 i f
    · rintro B ⟨i, hi, rfl⟩; exact (moves_walk hcn hd i).mono hi
    · intro f δ hδ h
      exact C.localSD_ballAvg hr ht2 hc2 hck hac hkt1 hδ fun i hi => h _ ⟨i, hi, rfl⟩
  · subst ha
    have hB := C.sameDegree hc2 hfar
    have h2t : 2 * (t / 2) = t := by obtain ⟨r, hr⟩ := he; omega
    have hne : ∀ i ≤ t, ∀ x, (sph G x i).Nonempty := by
      intro i hi x
      obtain ⟨z, hz⟩ := C.exists_far hc2 hfar x
      obtain ⟨w, hw⟩ := exists_dist_eq hcn (x := x) (z := z) (i := i) (by omega)
      exact ⟨w, (mem_sph hcn).mpr hw⟩
    have hmove : ∀ i ≤ t, Moves G t (sphAvg G i) := fun i hi _ h0 _ _ hf x =>
      abs_avg_sub_le hcn h0 hf (hne i hi x) fun u hu => by rw [mem_sph hcn] at hu; omega
    refine dist_le_log_of_contraction hcn hd (by omega) hc3 hck hk hkt (T := sphAvg G t)
      (W := {B | ∃ j < t / 2, B = sphAvg G (2 * j)}) ?_ ?_ (hmove t le_rfl) ?_ x y
    · rintro B ⟨j, hj, rfl⟩ f
      have := C.sphAvg_comm hB (i := t / 2) (j := j) (by omega) (by omega) f
      rwa [h2t] at this
    · rintro B ⟨j, hj, rfl⟩; exact hmove _ (by omega)
    · intro f δ hδ h
      exact C.localSD_sphAvg hB hc2 hcd hk' hkt1 he hδ fun j hj => h _ ⟨j, hj, rfl⟩

end Core

/-- `log k / log c ≤ k / c` for `k ≥ c ≥ 3`. -/
theorem log_div_le {c k : ℕ} (hc : 3 ≤ c) (hck : c ≤ k) :
    Real.log k / Real.log c ≤ k / c := by
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have hck' : (c : ℝ) ≤ k := by exact_mod_cast hck
  have hc0 : (0 : ℝ) < c := by linarith
  have h1 : 1 ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]
    linarith [Real.exp_one_lt_d9]
  have h2 : Real.log k = Real.log c + Real.log (k / c) := by
    rw [Real.log_div (by linarith) hc0.ne']; ring
  have h3 : 1 ≤ (k : ℝ) / c := by rwa [le_div_iff₀ hc0, one_mul]
  have h4 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < k / c)
  have h5 := Real.log_nonneg h3
  rw [div_le_iff₀ (by linarith), h2]
  nlinarith

namespace IsLocalGraph

variable {s c a k : ℕ} (H : IsLocalGraph G s c a k)
include H

/-- If the count `c` occurs, then `c` is at most the maximum degree. -/
theorem le_of_dist_eq {x y : V} (h : G.dist x y = s) : c ≤ k := by
  rw [← H.count_c x y h]
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [card_neighborFinset_eq_degree]; exact H.degree_le x

/-- Either some pair has distance exactly `s`, or all distances are at most `s-1`. -/
theorem far_or :
    (∃ x y, G.dist x y = s - 1 + 1) ∨ ∀ x y, G.dist x y ≤ s - 1 := by
  by_cases h : ∀ x y, G.dist x y ≤ s - 1
  · exact Or.inr h
  · push Not at h
    obtain ⟨x, y, hxy⟩ := h
    obtain ⟨w, hw⟩ := exists_dist_eq H.connected (x := x) (z := y) (i := s - 1 + 1) (by omega)
    exact Or.inl ⟨x, w, hw⟩

/-- **Regularity reduction.** If the distance `s` occurs, then the graph is `k`-regular, or `a = 0`,
`s` is odd and there are two degrees `p ≠ q`, both at least `c`, with adjacent vertices of
different degrees. In the second case the graph is bipartite with constant degree on each part. -/
theorem regular_or_two_degrees (hs : 2 ≤ s) (hc : 2 ≤ c) {x₀ z₀ : V} (h : G.dist x₀ z₀ = s) :
    (∀ v, G.degree v = k) ∨ (a = 0 ∧ Odd s ∧ ∃ p q, p ≠ q ∧ c ≤ p ∧ c ≤ q ∧
      (∀ v, G.degree v = p ∨ G.degree v = q) ∧ ∀ u v, G.Adj u v → G.degree u ≠ G.degree v) := by
  have C := H.core hs
  have h' : G.dist x₀ z₀ = s - 1 + 1 := by omega
  rcases C.regular_or hc h' with hr | ⟨ha, he, hne⟩
  · obtain ⟨v₀, hv₀⟩ := H.exists_degree
    exact Or.inl fun v => by rw [hr v v₀, hv₀]
  · right
    obtain ⟨y, hy, _⟩ := exists_parent H.connected (x := z₀) (u := x₀)
      (by rw [SimpleGraph.dist_comm]; omega)
    have hcd := C.le_degree hc h'
    refine ⟨ha, ?_, G.degree x₀, G.degree y, hne _ _ hy, hcd _, hcd _, fun v => ?_, hne⟩
    · obtain ⟨r, hr⟩ := he; exact ⟨r, by omega⟩
    · rw [(C.sameDegree hc h').degree_eq H.connected hy v]
      split_ifs <;> simp

/-- The elementary bound `2(s-1)k`, at every scale and without `c ≤ k`. -/
theorem dist_le_elementary (hs : 2 ≤ s) (hc : 2 ≤ c) (hac : a ≤ c) (x y : V) :
    G.dist x y ≤ 2 * (s - 1) * k := by
  rcases Nat.eq_zero_or_pos (G.dist x y) with h | h
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨p, hp, _⟩ := exists_parent H.connected h
    have h1 : 0 < G.degree y := by
      rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨p, by simpa using hp⟩
    exact (H.core hs).dist_le_two_mul H.degree_le (h1.trans_le (H.degree_le y)) hc hac x y

/-- The bound `2k/c + 1` at `s = 2`. -/
theorem dist_le_two (hs : s = 2) (hc : 2 ≤ c) (hac : a ≤ c) (x y : V) :
    (G.dist x y : ℝ) ≤ 2 * (k / c) + 1 := by
  subst hs
  have C := H.core le_rfl
  have hr : ∀ v, G.degree v = k := by
    obtain ⟨v₀, hv₀⟩ := H.exists_degree
    intro v
    rw [← hv₀]
    obtain ⟨w⟩ := H.connected.preconnected v v₀
    clear hv₀
    induction w with
    | nil => rfl
    | cons h _ ih => exact (C.degree_eq_of_dist hc (dist_eq_one_iff_adj.mpr h)).trans ih
  exact Core.dist_le_scale_two C hr hc hac x y

/-- The logarithmic bound with constant `134(s-1)` for `k ≥ 2^24 (s-1)²`. -/
theorem dist_le_log_large (hs : 3 ≤ s) (hc : 3 ≤ c) (hck : c ≤ k) (hac : a ≤ c)
    (hk : 2 ^ 24 * (s - 1) ^ 2 ≤ k) (x y : V) :
    (G.dist x y : ℝ) ≤ 134 * ((s - 1 : ℕ) : ℝ) * (Real.log k / Real.log c) := by
  rcases H.far_or with ⟨x₀, z₀, h⟩ | h
  · exact (H.core (by omega)).dist_le_log_large H.degree_le H.exists_degree (by omega) hc hac hk h
      x y
  · have h1 : (G.dist x y : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast h x y
    have h2 := one_le_log_div hc hck
    have h3 : (0 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- The logarithmic bound with constant `2^25 (s-1)³`. -/
theorem dist_le_log (hs : 3 ≤ s) (hc : 3 ≤ c) (hck : c ≤ k) (hac : a ≤ c) (x y : V) :
    (G.dist x y : ℝ) ≤ 2 ^ 25 * ((s - 1 : ℕ) : ℝ) ^ 3 * (Real.log k / Real.log c) := by
  have h2 := one_le_log_div hc hck
  have h3 : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - 1)
  by_cases hk : 2 ^ 24 * (s - 1) ^ 2 ≤ k
  · refine (H.dist_le_log_large hs hc hck hac hk x y).trans
      (mul_le_mul_of_nonneg_right ?_ (by linarith))
    have h4 : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ h3
    nlinarith
  · have h4 : (G.dist x y : ℝ) ≤ 2 * ((s - 1 : ℕ) : ℝ) * k := by
      exact_mod_cast H.dist_le_elementary (by omega) (by omega) hac x y
    have h5 : (k : ℝ) ≤ 2 ^ 24 * ((s - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast (not_le.mp hk).le
    have h6 : (0 : ℝ) ≤ 2 ^ 25 * ((s - 1 : ℕ) : ℝ) ^ 3 := by positivity
    calc _ ≤ 2 * ((s - 1 : ℕ) : ℝ) * (2 ^ 24 * ((s - 1 : ℕ) : ℝ) ^ 2) :=
          h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
      _ = 2 ^ 25 * ((s - 1 : ℕ) : ℝ) ^ 3 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 h6

/-- The linear bound with constant `2^25 (s-1)³`. -/
theorem dist_le_linear (hs : 2 ≤ s) (hc : 2 ≤ c) (hck : c ≤ k) (hac : a ≤ c) (x y : V) :
    (G.dist x y : ℝ) ≤ 2 ^ 25 * ((s - 1 : ℕ) : ℝ) ^ 3 * (k / c) := by
  have h3 : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ s - 1)
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hck' : (c : ℝ) ≤ k := by exact_mod_cast hck
  have h1 : (1 : ℝ) ≤ k / c := by rwa [le_div_iff₀ (by linarith), one_mul]
  have h4 : (1 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ h3
  have h5 : ((s - 1 : ℕ) : ℝ) ≤ ((s - 1 : ℕ) : ℝ) ^ 3 := by nlinarith
  by_cases hs2 : s = 2
  · have h6 := H.dist_le_two hs2 hc hac x y
    refine h6.trans ?_
    have : 3 * ((k : ℝ) / c) ≤ 2 ^ 25 * ((s - 1 : ℕ) : ℝ) ^ 3 * (k / c) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · by_cases hc3 : 3 ≤ c
    · exact (H.dist_le_log (by omega) hc3 hck hac x y).trans
        (mul_le_mul_of_nonneg_left (log_div_le hc3 hck) (by positivity))
    · have hc2 : c = 2 := by omega
      have h6 : (G.dist x y : ℝ) ≤ 2 * ((s - 1 : ℕ) : ℝ) * k := by
        exact_mod_cast H.dist_le_elementary hs hc hac x y
      refine h6.trans ?_
      subst hc2
      have h7 : 2 * ((s - 1 : ℕ) : ℝ) * k = 4 * ((s - 1 : ℕ) : ℝ) * (k / ((2 : ℕ) : ℝ)) := by
        push_cast; ring
      rw [h7]
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end IsLocalGraph

end ChenDiameterConjecture
