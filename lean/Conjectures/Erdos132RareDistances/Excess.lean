import Conjectures.Erdos132RareDistances.Centres

/-!
# The excess bounds and the sufficient criterion, in normalized form

`InRange Δ d` is the enlarged interval `d (1 - d) ≥ Δ ^ 2 - 1`.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- The enlarged interval of middle lengths, for diameter `Δ` and second-largest length one. -/
def InRange (Δ d : ℝ) : Prop := 0 < d ∧ Δ ^ 2 - 1 ≤ d * (1 - d)

theorem InRange.lt_one {Δ d : ℝ} (hΔ : 1 < Δ) (h : InRange Δ d) : d < 1 := by
  by_contra h'
  have h1 := mul_nonneg h.1.le (sub_nonneg.2 (not_lt.1 h'))
  have h2 : 1 < Δ ^ 2 := one_lt_pow₀ hΔ two_ne_zero
  have := h.2
  linarith

/-- Two active neighbours of `x` at a middle distance `d`, on one side of a farthest direction. -/
theorem two_on_side {P : Finset ℂ} {Δ d : ℝ} (h : TwoTop P Δ) (hd : InRange Δ d) {x t y z : ℂ}
    (hx : x ∈ active P Δ) (ht : t ∈ P) (hmax : ∀ p ∈ P, dist x p ≤ dist x t)
    (hy : y ∈ active P Δ) (hz : z ∈ active P Δ) (hxy : dist x y = d) (hxz : dist x z = d)
    (hside : SameSide x t y z) (hord : dt (t - x) (z - x) < dt (t - x) (y - x)) :
    y ∈ leaves P Δ ∧ z ∈ ends P Δ ∧ dist y z < d ∧ ∃ w ∈ P, nbr P 1 y = {w} ∧ dist w z = Δ := by
  obtain ⟨t₀, ht₀⟩ := exists_isFar h
  have hT : 1 ≤ dist x t := by
    obtain ⟨p, hp, -, h1⟩ := exists_far h hx
    exact h1.trans (hmax p hp)
  have hfar : IsFar P Δ (Function.update t₀ x t) := by
    intro p hp
    by_cases hpx : p = x
    · rw [hpx, Function.update_self]; exact ⟨ht, hmax, hT⟩
    · rw [Function.update_of_ne hpx]; exact ht₀ p hp
  have hc : Collides P Δ (Function.update t₀ x t) d x y z :=
    ⟨hy, hz, hxy, hxz, by rw [Function.update_self]; exact hside, by rw [Function.update_self]; exact hord⟩
  obtain ⟨h1, h2, h3, w, hw, h4, h5⟩ := hc.leaf h hfar hx hd.1 hd.2
  exact ⟨h1, h2, h3, w, hw, h4, (mem_nbr.1 h5).2⟩

/-- There are at most two active neighbours at a middle distance on each side of a farthest direction. -/
theorem card_each_side {P : Finset ℂ} {Δ d : ℝ} (h : TwoTop P Δ) (hd : InRange Δ d) {x t : ℂ}
    (hx : x ∈ active P Δ) (ht : t ∈ P) (hmax : ∀ p ∈ P, dist x p ≤ dist x t) :
    ((nbr (active P Δ) d x).filter fun y => 0 ≤ cr x t y).card ≤ 2 ∧
      ((nbr (active P Δ) d x).filter fun y => cr x t y < 0).card ≤ 2 := by
  obtain ⟨t₀, ht₀⟩ := exists_isFar h
  have hT : 1 ≤ dist x t := by
    obtain ⟨p, hp, -, h1⟩ := exists_far h hx
    exact h1.trans (hmax p hp)
  have hfar : IsFar P Δ (Function.update t₀ x t) := by
    intro p hp
    by_cases hpx : p = x
    · rw [hpx, Function.update_self]; exact ⟨ht, hmax, hT⟩
    · rw [Function.update_of_ne hpx]; exact ht₀ p hp
  constructor
  · exact card_side_le_two h hfar hx hd.1 hd.2 (fun y => 0 ≤ cr x t y)
      fun y z h1 h2 => by rw [Function.update_self]; exact Or.inl ⟨h1, h2⟩
  · exact card_side_le_two h hfar hx hd.1 hd.2 (fun y => cr x t y < 0)
      fun y z h1 h2 => by rw [Function.update_self]; exact Or.inr ⟨h1, h2⟩

/-- The total excess over the enlarged interval. -/
theorem sum_excess_le_two {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) (D : Finset ℝ) (hD : ∀ d ∈ D, InRange Δ d) :
    ∑ d ∈ D, (pairCount (active P Δ) d - (active P Δ).card) ≤ 2 * leafWeight P Δ := by
  obtain ⟨t, ht⟩ := exists_isFar h
  have := sum_excess_le h ht D hD 4 (card_centres_le_four h ht D)
  omega

/-- The total excess over the part `d ^ 2 ≥ Δ ^ 2 - 1` of the interval. -/
theorem sum_excess_le_one {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) (D : Finset ℝ)
    (hD : ∀ d ∈ D, InRange Δ d ∧ Δ ^ 2 - 1 ≤ d ^ 2) :
    ∑ d ∈ D, (pairCount (active P Δ) d - (active P Δ).card) ≤ leafWeight P Δ := by
  obtain ⟨t, ht⟩ := exists_isFar h
  have := sum_excess_le h ht D (fun d hd => (hD d hd).1) 2
    (card_centres_le_two h ht D fun d hd => ⟨(hD d hd).1.1, (hD d hd).1.2, (hD d hd).2⟩)
  omega

/-- The shortest distance among active points, when it is a middle length. -/
theorem shortest_active {P : Finset ℂ} {Δ d : ℝ} (h : TwoTop P Δ) (hd : InRange Δ d)
    (hmin : ∀ e ∈ distances (active P Δ), d ≤ e) : pairCount (active P Δ) d ≤ (active P Δ).card := by
  obtain ⟨t, ht⟩ := exists_isFar h
  refine pairCount_le_of_no_collision ht hd.1 fun x hx y z hc => ?_
  have h1 := (hc.leaf h ht hx hd.1 hd.2).2.2.1
  exact absurd (hmin _ (dist_mem_distances hc.left_mem hc.right_mem hc.ne)) (not_le.2 h1)

theorem top_rare {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) : Δ ∈ rare P :=
  diameter_rare h.top_mem fun d hd => (h.le_or d hd).elim le_of_eq fun h1 => h1.trans h.one_lt.le

/-- A rare length below `Δ` gives two rare lengths. -/
theorem two_le_rare {P : Finset ℂ} {Δ c : ℝ} (h : TwoTop P Δ) (hc : c ∈ rare P) (hlt : c < Δ) : 2 ≤ (rare P).card :=
  Finset.one_lt_card.2 ⟨c, hc, Δ, top_rare h, hlt.ne⟩

/-- More than `leafWeight` occurring lengths in the smaller interval give two rare lengths. -/
theorem two_rare_of_many {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) (hact : active P Δ = P) (D : Finset ℝ)
    (hD : ∀ d ∈ D, d ∈ distances P ∧ InRange Δ d ∧ Δ ^ 2 - 1 ≤ d ^ 2) (hcard : leafWeight P Δ < D.card) :
    2 ≤ (rare P).card := by
  have h1 := sum_excess_le_one h D fun d hd => (hD d hd).2
  rw [hact] at h1
  obtain ⟨d, hd, h2⟩ : ∃ d ∈ D, pairCount P d ≤ P.card := by
    by_contra hn
    push Not at hn
    have : D.card • 1 ≤ ∑ d ∈ D, (pairCount P d - P.card) := card_nsmul_le_sum _ _ _ fun d hd => by
      have := hn d hd; omega
    rw [smul_eq_mul, mul_one] at this
    omega
  exact two_le_rare h (mem_filter.2 ⟨(hD d hd).1, h2⟩) (((hD d hd).2.1.lt_one h.one_lt).trans h.one_lt)

/-- Frequent lengths force many pairs to meet the complement of the active set. -/
theorem complement_pairs {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) (D : Finset ℝ)
    (hD : ∀ d ∈ D, (InRange Δ d ∧ Δ ^ 2 - 1 ≤ d ^ 2) ∧ P.card + 1 ≤ pairCount P d) :
    (D.card : ℤ) * (P.card - (active P Δ).card + 1) - leafWeight P Δ ≤
      ∑ d ∈ D, ((pairCount P d : ℤ) - pairCount (active P Δ) d) := by
  have h1 := sum_excess_le_one h D fun d hd => (hD d hd).1
  have h2 : (D.card : ℤ) * (P.card + 1) ≤ ∑ d ∈ D, (pairCount P d : ℤ) := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun d hd => by exact_mod_cast (hD d hd).2
  have h3 : ∑ d ∈ D, (pairCount (active P Δ) d : ℤ) ≤ D.card * (active P Δ).card + leafWeight P Δ := by
    have : ∑ d ∈ D, pairCount (active P Δ) d ≤ D.card * (active P Δ).card + leafWeight P Δ := by
      refine le_trans ?_ (Nat.add_le_add_left h1 _)
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_le_sum fun d _ => by omega
    exact_mod_cast this
  rw [sum_sub_distrib]
  linarith

/-- Without leaves every occurring middle length is rare. -/
theorem rare_of_no_leaves {P : Finset ℂ} {Δ d : ℝ} (h : TwoTop P Δ) (hact : active P Δ = P)
    (hL : leaves P Δ = ∅) (hd : d ∈ distances P) (hr : InRange Δ d) : d ∈ rare P := by
  have h1 := sum_excess_le_two h {d} fun e he => by rw [mem_singleton.1 he]; exact hr
  have h2 : leafWeight P Δ = 0 := by rw [leafWeight, hL, sum_empty]
  rw [sum_singleton, hact, h2] at h1
  exact mem_filter.2 ⟨hd, by omega⟩

/-- The ends of the enlarged interval. -/
theorem inRange_iff {Δ d : ℝ} (hΔ : 1 < Δ) (hΔ2 : Δ ^ 2 - 1 ≤ 1 / 4) : InRange Δ d ↔
    (1 - √(1 - 4 * (Δ ^ 2 - 1))) / 2 ≤ d ∧ d ≤ (1 + √(1 - 4 * (Δ ^ 2 - 1))) / 2 := by
  have h0 : 0 < Δ ^ 2 - 1 := sub_pos.2 (one_lt_pow₀ hΔ two_ne_zero)
  set r := √(1 - 4 * (Δ ^ 2 - 1)) with hr
  have hr2 : r ^ 2 = 1 - 4 * (Δ ^ 2 - 1) := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have e : (2 * d - 1) ^ 2 ≤ r ^ 2 ↔ Δ ^ 2 - 1 ≤ d * (1 - d) := by
    rw [hr2]; constructor <;> intro h <;> linarith
  have hr1 : r < 1 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_; rw [hr2]; linarith
  constructor
  · intro h
    have := abs_le_of_sq_le_sq' (e.2 h.2) hr0
    constructor <;> linarith [this.1, this.2]
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, e.1 (sq_le_sq' (by linarith) (by linarith))⟩

/-- The lower end of the enlarged interval is at most one third when `Δ ≤ √11 / 3`. -/
theorem lower_end_le {Δ : ℝ} (hΔ2 : Δ ^ 2 ≤ 11 / 9) : (1 - √(1 - 4 * (Δ ^ 2 - 1))) / 2 ≤ 1 / 3 := by
  have : (1 / 3 : ℝ) ≤ √(1 - 4 * (Δ ^ 2 - 1)) := Real.le_sqrt_of_sq_le (by linarith)
  linarith

/-- If no distance lies below the enlarged interval, then the smallest distance is rare. -/
theorem min_rare_above {P : Finset ℂ} {Δ a : ℝ} (h : TwoTop P Δ) (hΔ2 : Δ ^ 2 ≤ 11 / 9) (ha : a ∈ distances P)
    (hmin : ∀ d ∈ distances P, a ≤ d) (hlo : (1 + √(1 - 4 * (Δ ^ 2 - 1))) / 2 < a) : a ∈ rare P := by
  have h1 := lower_end_le hΔ2
  have h2 : 2 / 3 < a := by linarith
  refine min_rare_of_ratio (D := Δ) ha hmin (fun d hd => (h.le_or d hd).elim le_of_eq fun h1 => h1.trans h.one_lt.le) ?_
  have := pow_lt_pow_left₀ h2 (by norm_num) two_ne_zero
  linarith

/-- The sufficient criterion for two rare distances. -/
theorem two_rare_of_no_leaves {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) (hΔ2 : Δ ^ 2 ≤ 11 / 9)
    (hact : active P Δ = P) (hL : leaves P Δ = ∅) : 2 ≤ (rare P).card := by
  by_cases hex : ∃ d ∈ distances P, InRange Δ d
  · obtain ⟨d, hd, hr⟩ := hex
    exact two_le_rare h (rare_of_no_leaves h hact hL hd hr) ((hr.lt_one h.one_lt).trans h.one_lt)
  push Not at hex
  have hr := fun d => inRange_iff (d := d) h.one_lt (by linarith)
  have hb := lower_end_le hΔ2
  set b := (1 - √(1 - 4 * (Δ ^ 2 - 1))) / 2 with hbdef
  have hu : (1 + √(1 - 4 * (Δ ^ 2 - 1))) / 2 = 1 - b := by rw [hbdef]; ring
  rw [hu] at hr
  by_cases hlow : ∃ d ∈ distances P, d < b
  · obtain ⟨c, hc, hcb⟩ := exists_rare_below (l := b) (u := 1 - b) (by linarith)
      (fun d hd hdb => hex d hd ((hr d).2 hdb)) hlow
    exact two_le_rare h hc (by linarith [h.one_lt])
  push Not at hlow
  obtain ⟨a, ha, hmin⟩ := exists_min_image (distances P) id ⟨_, h.one_mem⟩
  refine two_le_rare h (min_rare_above h hΔ2 ha hmin ?_) ((hmin _ h.one_mem).trans_lt h.one_lt)
  rw [hu]
  by_contra hle
  exact hex a ha ((hr a).2 ⟨hlow a ha, not_lt.1 hle⟩)

/-- A counterexample has its shortest distance below the enlarged interval. -/
theorem shortest_lt_of_counterexample {P : Finset ℂ} {Δ a : ℝ} (h : TwoTop P Δ) (hΔ2 : Δ ^ 2 ≤ 11 / 9)
    (hact : active P Δ = P) (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) (hc : (rare P).card < 2) :
    a < (1 - √(1 - 4 * (Δ ^ 2 - 1))) / 2 := by
  by_contra hle
  push Not at hle
  have haΔ : a < Δ := (hmin _ h.one_mem).trans_lt h.one_lt
  refine absurd (two_le_rare h ?_ haΔ) (not_le.2 hc)
  rcases le_or_gt a ((1 + √(1 - 4 * (Δ ^ 2 - 1))) / 2) with h1 | h1
  · have h2 := shortest_active h ((inRange_iff h.one_lt (by linarith)).2 ⟨hle, h1⟩) (by rw [hact]; exact hmin)
    rw [hact] at h2
    exact mem_filter.2 ⟨ha, h2⟩
  · exact min_rare_above h hΔ2 ha hmin h1

end

end Erdos132RareDistances
