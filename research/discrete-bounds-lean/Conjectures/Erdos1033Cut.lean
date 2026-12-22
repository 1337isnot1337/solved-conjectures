import Conjectures.Erdos1033Boundary

/-!
# The sharp scalar bound

For nonpositive determinant, move along (-V, 2U) to an edge in the direction
where the quadratic cannot decrease.
-/

namespace Erdos1033

private lemma forward_edge {a c u v : ℝ} (hf : Feasible a c)
    (hv : 0 < v) (hs : v < 2 * u) :
    ∃ t : ℝ, 0 ≤ t ∧ Feasible (a - v*t) (c + 2*u*t) ∧ OnEdge (a - v*t) (c + 2*u*t) := by
  obtain ⟨ha, hc, hl, hu⟩ := hf
  let A := a / v
  let B := ((yConst - 1/2)/2 - (a+c)) / (2*u - v)
  let t := min A B
  have hp : 0 < 2*u-v := by linarith
  have ht : 0 ≤ t := le_min (div_nonneg ha hv.le) (div_nonneg (sub_nonneg.mpr hu) hp.le)
  have htA : t*v ≤ a := (le_div_iff₀ hv).mp (min_le_left A B)
  have htB : t*(2*u-v) ≤ (yConst - 1/2)/2 - (a+c) :=
    (le_div_iff₀ hp).mp (min_le_right A B)
  have htU := mul_nonneg (show 0 ≤ u by linarith) ht
  have htS := mul_nonneg hp.le ht
  refine ⟨t, ht, ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rcases le_total A B with h | h
  · have hval : t*v = a := (eq_div_iff hv.ne').mp (min_eq_left h)
    exact Or.inl (by linarith)
  · have hval : t*(2*u-v) = (yConst - 1/2)/2 - (a+c) :=
      (eq_div_iff hp.ne').mp (min_eq_right h)
    exact Or.inr (Or.inr (Or.inr (by linarith)))

private lemma backward_edge {a c u v : ℝ} (hf : Feasible a c)
    (hv : 0 < v) (hs : v < 2 * u) :
    ∃ t : ℝ, 0 ≤ t ∧ Feasible (a + v*t) (c - 2*u*t) ∧ OnEdge (a + v*t) (c - 2*u*t) := by
  obtain ⟨ha, hc, hl, hu⟩ := hf
  let A := c / (2*u)
  let B := (1+a+2*c-yConst) / (4*u-v)
  let t := min A B
  have hp : 0 < 4*u-v := by linarith
  have h2 : 0 < 2*u := by linarith
  have ht : 0 ≤ t := le_min (div_nonneg hc h2.le) (div_nonneg (sub_nonneg.mpr hl) hp.le)
  have htA : t*(2*u) ≤ c := (le_div_iff₀ h2).mp (min_le_left A B)
  have htB : t*(4*u-v) ≤ 1+a+2*c-yConst := (le_div_iff₀ hp).mp (min_le_right A B)
  have htV := mul_nonneg hv.le ht
  have htS := mul_nonneg (sub_nonneg.mpr hs.le) ht
  refine ⟨t, ht, ⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rcases le_total A B with h | h
  · have hval : t*(2*u) = c := (eq_div_iff h2.ne').mp (min_eq_left h)
    exact Or.inr (Or.inl (by linarith))
  · have hval : t*(4*u-v) = 1+a+2*c-yConst := (eq_div_iff hp.ne').mp (min_eq_right h)
    exact Or.inr (Or.inr (Or.inl (by linarith)))

private lemma Q_motion (L a c t : ℝ) :
    Q yConst L (a - V L*t) (c + 2*U L*t) - Q yConst L a c =
      (2*U L - V L*F yConst L - detQ L*c) * t - U L * detQ L * t^2 := by
  unfold Q detQ
  ring

theorem Q_lt_half_before {a c L : ℝ} (hf : Feasible a c)
    (hL : 1 ≤ L) (hL' : L < 152 / 100) :
    Q yConst L a c < 1/2 := by
  by_cases hd : 0 < detQ L
  · exact Q_lt_half_small hL hL'.le hd hf.2.1
  have hl : 0 < L := by linarith
  have hv : 0 < V L := by unfold V; positivity
  have hu : 0 < U L := by unfold U; positivity
  have hs : V L < 2 * U L := by simp only [U, V, div_eq_mul_inv]; linarith
  have hq : U L * detQ L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu.le (not_lt.mp hd)
  rcases le_total 0 (2*U L - V L*F yConst L - detQ L*c) with hp | hp
  · obtain ⟨t, ht, hf', he⟩ := forward_edge hf hv hs
    have h := Q_motion L a c t
    have hh := Q_lt_half_edge hL hL'.le hf' he
    linarith [mul_nonneg hp ht, mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg t)]
  · obtain ⟨t, ht, hf', he⟩ := backward_edge hf hv hs
    have h := Q_motion L a c (-t)
    simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, neg_sq] at h
    have hh := Q_lt_half_edge hL hL'.le hf' he
    linarith [mul_nonpos_of_nonpos_of_nonneg hp ht, mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg t)]

theorem Q_le_half {a c L : ℝ} (hf : Feasible a c) (hL : 1 ≤ L) :
    Q yConst L a c ≤ 1 / 2 := by
  rcases lt_or_ge L (152 / 100) with h | h
  · exact (Q_lt_half_before hf hL h).le
  · exact Q_le_half_large h a c


theorem feasible_opt : Feasible aOpt cOpt := by
  obtain ⟨h1, h2⟩ := aOpt_bounds
  obtain ⟨h3, h4⟩ := cOpt_bounds
  have hl := yConst_gt
  have hu := yConst_lt
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The only feasible equality point is the double root with its prescribed optimizer. -/
theorem Q_eq_half_iff {a c L : ℝ} (hf : Feasible a c) (hL : 1 ≤ L) :
    Q yConst L a c = 1 / 2 ↔ L = L0 ∧ a = aOpt ∧ c = cOpt := by
  constructor
  · intro he
    have hl : 152 / 100 ≤ L := le_of_not_gt fun h => (Q_lt_half_before hf hL h).ne he
    have hp : 0 < L := by linarith
    have hd := detQ_large hl
    have hu : 0 < U L := by unfold U; positivity
    have hr := Rpoly_large hl
    rw [Rpoly_eq_unconstrained hp.ne'] at hr
    have hdif := nonneg_of_mul_nonneg_right hr (by positivity)
    have hs := two_squares L a c
    rw [he, sub_self, mul_zero] at hs
    have ha2 := mul_nonneg hd.le (sq_nonneg (2 * U L * a + V L * c - F yConst L))
    have hc2 := sq_nonneg (detQ L * c + V L * F yConst L - 2 * U L)
    have hr2 := mul_nonneg (show 0 ≤ 2 * U L by positivity) hdif
    have hz : Rpoly yConst L = 0 := by
      rw [Rpoly_eq_unconstrained hp.ne']
      have hdiff0 := le_antisymm (show 2 * U L *
          (detQ L - 2 * (W L * F yConst L ^ 2 + U L - V L * F yConst L)) ≤ 0
        by linarith only [ha2, hc2, hs]) hr2
      rw [(mul_eq_zero.mp hdiff0).resolve_left (by positivity), mul_zero]
    have ha : 2 * U L * a + V L * c - F yConst L = 0 := by
      have h := le_antisymm (show detQ L * (2 * U L * a + V L * c - F yConst L)^2 ≤ 0
        by linarith only [hc2, hr2, hs]) ha2
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left hd.ne')
    have hc : detQ L * c + V L * F yConst L - 2 * U L = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith only [ha2, hr2, hs]) hc2)
    have h3 : 0 < b3 yConst := by linarith [b3_bounds.1]
    have h1 : L1 < 152 / 100 := by
      have hpos := Rpoly_152_pos
      rw [Rpoly_factor] at hpos
      exact sub_pos.mp (pos_of_mul_pos_right hpos (by positivity))
    rw [Rpoly_factor] at hz
    have h0 := (mul_eq_zero.mp hz).resolve_right (sub_pos.mpr (h1.trans_le hl)).ne'
    have heL : L = L0 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left h3.ne'))
    subst L
    refine ⟨rfl, ?_, ?_⟩
    · unfold aOpt
      rw [eq_div_iff hd.ne']
      apply mul_left_cancel₀ (show 2 * U L0 ≠ 0 by positivity)
      unfold detQ at hc ⊢
      linear_combination (4 * U L0 * W L0 - V L0 ^ 2) * ha - V L0 * hc
    · unfold cOpt
      rw [eq_div_iff hd.ne']
      linarith
  · rintro ⟨rfl, rfl, rfl⟩
    exact Q_at_opt

end Erdos1033
