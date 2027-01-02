import Conjectures.Erdos132RareDistances.Examples
import Conjectures.Erdos132RareDistances.Rate
import Conjectures.Erdos132RareDistances.Sharp
import Conjectures.Erdos132RareDistances.Transfer

/-!
# Rare distances in finite planar sets (Erdős problem 132)

A positive distance is *rare* in a finite planar set `P` if it occurs on at least one and at most
`#P` unordered pairs.  This file states the results of `results/erdos-132-rare-distances`.

* `exists_rare_lower_bound`: at least `c * n ^ (1 / 32768)` rare distances for all large `n`.
* `two_rare_of_second_largest`, `rare_of_mem_middle`: two rare distances when the second-largest distance is at
  least `5 / √29` times the largest and every point satisfies one of three incidence conditions.
* `excess_le_leafWeight`, `excess_le_two_mul_leafWeight`: bounds for the total excess multiplicity.
* `two_rare_of_leaves_empty`, `counterexample_window`, `counterexample_window_close`,
  `counterexample_window_large`, `counterexample_comparable`, `counterexample_order`: necessary conditions for a configuration, all of whose points meet one of the two
  longest distances, to have fewer than two rare distances.
* `inactive_bound`, `inactive_classes`: bounds with arbitrary further points.  Only these two use the
  explicit hypothesis `BrassHullBound`.

`exists_two_centres` shows that a pair can have two centres, `card_rare_rhombus` is the four-point set with one
rare distance, and `cross_layer_energy` is the cubic lower bound for two concentric polygons.

In the normalized statements `TwoTop P Δ` says that the two largest distances are `1 < Δ`, `active P Δ`
is the set of points meeting one of them, `ends P Δ` is the set of diameter endpoints, and `leaves P Δ` is the
set of active points outside `ends P Δ` with exactly one neighbour at distance one, that neighbour lying in
`ends P Δ`.  The results about a single point, two neighbours and their sides (`two_on_side`,
`card_each_side`, `card_centres_le_two`, `card_centres_le_four`, `Collides.close`) are stated for `ℂ`.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-! ### The power lower bound -/

/-- Every sufficiently large planar set of `n` points has at least `c * n ^ (1 / 32768)` rare distances. -/
theorem exists_rare_lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ P : Finset Plane, N ≤ P.card →
    c * (P.card : ℝ) ^ (1 / 32768 : ℝ) ≤ (rare P).card := by
  obtain ⟨c, hc, N, h⟩ := exists_rate_complex
  refine ⟨c, hc, N, fun P hP => ?_⟩
  have hi := card_image_of_injective P scales_one.injective
  have := h (P.image toC) (by rw [hi]; exact hP)
  rwa [hi, image_rare scales_one] at this

/-! ### Two rare distances under incidence conditions, without normalization -/

/-- The three incidence conditions: `x` is an endpoint of a diameter `D`, or has two neighbours at distance `s`,
or has a neighbour at distance `s` which is not an endpoint of a diameter. -/
def Incidence (P : Finset Plane) (s D : ℝ) (x : Plane) : Prop :=
  (∃ y ∈ P, dist x y = D) ∨ (∃ y ∈ P, ∃ z ∈ P, y ≠ z ∧ dist x y = s ∧ dist x z = s) ∨
    ∃ y ∈ P, dist x y = s ∧ ∀ z ∈ P, dist y z ≠ D

private theorem normalize {P : Finset Plane} {s D : ℝ} (hlt : s < D) (hs : s ∈ distances P)
    (hD : D ∈ distances P) (hle : ∀ d ∈ distances P, d = D ∨ d ≤ s) (hinc : ∀ x ∈ P, Incidence P s D x) :
    let P' := P.image fun x : Plane => ((s⁻¹ : ℝ) : ℂ) * toC x
    TwoTop P' (s⁻¹ * D) ∧ active P' (s⁻¹ * D) = P' ∧ leaves P' (s⁻¹ * D) = ∅ := by
  intro P'
  have hs0 := distances_pos hs
  have hc := scales_toC (inv_pos.2 hs0)
  have h1 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs0.ne'
  have hn : ∀ x d, nbr P' (s⁻¹ * d) (((s⁻¹ : ℝ) : ℂ) * toC x) = (nbr P d x).image _ := fun x d => hc.nbr P d x
  have hn1 : ∀ x, nbr P' 1 (((s⁻¹ : ℝ) : ℂ) * toC x) = (nbr P s x).image _ := fun x => by rw [← hn, h1]
  refine ⟨twoTop_image hc h1 hlt hs hD hle, filter_true_of_mem fun p hp => ?_, filter_eq_empty_iff.2 fun p hp => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    rw [hn, hn1, image_nonempty, image_nonempty]
    rcases hinc x hx with ⟨y, hy, h⟩ | ⟨y, hy, z, -, -, h, -⟩ | ⟨y, hy, h, -⟩
    · exact Or.inl ⟨y, mem_nbr.2 ⟨hy, h⟩⟩
    · exact Or.inr ⟨y, mem_nbr.2 ⟨hy, h⟩⟩
    · exact Or.inr ⟨y, mem_nbr.2 ⟨hy, h⟩⟩
  · rintro ⟨w, hw, he⟩
    obtain ⟨hp1, hp2⟩ := mem_sdiff.1 hp
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (active_subset _ _ hp1)
    have mem : ∀ y ∈ P, dist x y = s → ((s⁻¹ : ℝ) : ℂ) * toC y = w := fun y hy h => by
      have : ((s⁻¹ : ℝ) : ℂ) * toC y ∈ nbr P' 1 (((s⁻¹ : ℝ) : ℂ) * toC x) := by
        rw [hn1]; exact mem_image_of_mem _ (mem_nbr.2 ⟨hy, h⟩)
      rw [he] at this; exact mem_singleton.1 this
    rcases hinc x hx with ⟨y, hy, h⟩ | ⟨y, hy, z, hz, hyz, h, h'⟩ | ⟨y, hy, h, h'⟩
    · refine hp2 (mem_filter.2 ⟨active_subset _ _ hp1, ?_⟩)
      rw [hn, image_nonempty]; exact ⟨y, mem_nbr.2 ⟨hy, h⟩⟩
    · exact hyz (hc.injective ((mem y hy h).trans (mem z hz h').symm))
    · rw [← mem y hy h] at hw
      have h2 := (mem_filter.1 hw).2
      rw [hn, image_nonempty] at h2
      obtain ⟨z, hz⟩ := h2
      exact h' z (mem_nbr.1 hz).1 (mem_nbr.1 hz).2

/-- Two rare distances at every order, when the second-largest distance `s` is at least `5 / √29` times the
diameter `D` and every point satisfies one of the three incidence conditions.  (The source assumes at least five
points; this is not needed.) -/
theorem two_rare_of_second_largest {P : Finset Plane} {s D : ℝ} (hlt : s < D) (hs : s ∈ distances P)
    (hD : D ∈ distances P) (hle : ∀ d ∈ distances P, d = D ∨ d ≤ s) (hratio : 5 / √29 * D ≤ s)
    (hinc : ∀ x ∈ P, Incidence P s D x) : 2 ≤ (rare P).card := by
  obtain ⟨h1, h2, h3⟩ := normalize hlt hs hD hle hinc
  have hs0 := distances_pos hs
  have h29 : √29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have hp : 0 < √29 := by positivity
  have h4 : s⁻¹ * D ≤ √29 / 5 := by
    rw [inv_mul_eq_div, div_le_div_iff₀ hs0 (by norm_num)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hp] at hratio; linarith
  have h5 := pow_le_pow_left₀ (by linarith [h1.one_lt]) h4 2
  rw [div_pow, h29] at h5
  have := two_rare_of_no_leaves h1 (by linarith) h2 h3
  rwa [(scales_toC (inv_pos.2 hs0)).card_rare] at this

/-- Under the same incidence conditions, writing `D = s * √(1 + h ^ 2)` with `0 < h ≤ 1 / 2`, every occurring
distance between `s * h` and `s * (1 + √(1 - 4 * h ^ 2)) / 2` is rare. -/
theorem rare_of_mem_middle {P : Finset Plane} {s h d : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2)
    (hs : s ∈ distances P) (hD : s * √(1 + h ^ 2) ∈ distances P)
    (hle : ∀ d ∈ distances P, d = s * √(1 + h ^ 2) ∨ d ≤ s) (hinc : ∀ x ∈ P, Incidence P s (s * √(1 + h ^ 2)) x)
    (hd : d ∈ distances P) (hlo : s * h ≤ d) (hhi : d ≤ s * ((1 + √(1 - 4 * h ^ 2)) / 2)) : d ∈ rare P := by
  have hs0 := distances_pos hs
  have hr : √(1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hr1 : 1 < √(1 + h ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith [pow_pos h0 2])
  obtain ⟨g1, g2, g3⟩ := normalize (by linarith [mul_lt_mul_of_pos_left hr1 hs0] : s < s * √(1 + h ^ 2)) hs hD hle hinc
  have hc := scales_toC (inv_pos.2 hs0)
  have hΔ : s⁻¹ * (s * √(1 + h ^ 2)) = √(1 + h ^ 2) := inv_mul_cancel_left₀ hs0.ne' _
  rw [hΔ] at g1 g2 g3
  have hh : h ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ h0.le h1 2; linarith
  refine (hc.mem_rare P d).1 (rare_of_no_leaves g1 g2 g3 ?_ ?_)
  · rw [hc.distances]; exact mem_image_of_mem _ hd
  · refine (inRange_iff hr1 (by rw [hr]; linarith)).2 ?_
    rw [hr, show 1 + h ^ 2 - 1 = h ^ 2 by ring]
    have e1 : h ≤ s⁻¹ * d := by rw [inv_mul_eq_div, le_div_iff₀ hs0]; linarith
    have e2 : s⁻¹ * d ≤ (1 + √(1 - 4 * h ^ 2)) / 2 := by rw [inv_mul_eq_div, div_le_iff₀ hs0]; linarith
    refine ⟨le_trans ?_ e1, e2⟩
    have : 1 - 2 * h ≤ √(1 - 4 * h ^ 2) := Real.le_sqrt_of_sq_le (by
      have := mul_nonneg h0.le (by linarith : 0 ≤ 1 - 2 * h); linarith)
    linarith

/-! ### The excess bounds, with second-largest distance one -/

private theorem middle_range {h d : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2)
    (hd : d ∈ Set.Icc h ((1 + √(1 - 4 * h ^ 2)) / 2)) :
    InRange √(1 + h ^ 2) d ∧ √(1 + h ^ 2) ^ 2 - 1 ≤ d ^ 2 := by
  have hr : √(1 + h ^ 2) ^ 2 = 1 + h ^ 2 := Real.sq_sqrt (by positivity)
  have hr1 : 1 < √(1 + h ^ 2) := Real.lt_sqrt_of_sq_lt (by linarith [pow_pos h0 2])
  have hh : h ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ h0.le h1 2; linarith
  have h2 := pow_le_pow_left₀ h0.le hd.1 2
  refine ⟨(inRange_iff hr1 (by rw [hr]; linarith)).2 ?_, by rw [hr]; linarith⟩
  rw [hr, show 1 + h ^ 2 - 1 = h ^ 2 by ring]
  refine ⟨le_trans ?_ hd.1, hd.2⟩
  have : 1 - 2 * h ≤ √(1 - 4 * h ^ 2) := Real.le_sqrt_of_sq_le (by
    have := mul_nonneg h0.le (by linarith : 0 ≤ 1 - 2 * h); linarith)
  linarith

/-- For `h ≤ d ≤ U` at most two active points outside `leaves` are at distance `d` from an active point. -/
theorem card_nonleaf_le_two {P : Finset Plane} {h d : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2) (hT : TwoTop P √(1 + h ^ 2))
    (hd : d ∈ Set.Icc h ((1 + √(1 - 4 * h ^ 2)) / 2)) {x : Plane} (hx : x ∈ active P √(1 + h ^ 2)) :
    (nbr (active P √(1 + h ^ 2) \ leaves P √(1 + h ^ 2)) d x).card ≤ 2 := by
  have hr := (middle_range h0 h1 hd).1
  have := card_nonleaf_le (image_twoTop scales_one hT) (x := toC x)
    (by rw [image_active scales_one]; exact mem_image_of_mem _ hx) hr.1 hr.2
  rwa [image_active scales_one, image_leaves scales_one, ← image_sdiff _ _ scales_one.injective,
    image_nbr scales_one, card_image_of_injective _ scales_one.injective] at this

/-- The total excess over distinct lengths in `[h, U]` is at most the leaf weight. -/
theorem excess_le_leafWeight {P : Finset Plane} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2)
    (hT : TwoTop P √(1 + h ^ 2)) (D : Finset ℝ) (hD : ∀ d ∈ D, d ∈ Set.Icc h ((1 + √(1 - 4 * h ^ 2)) / 2)) :
    ∑ d ∈ D, (pairCount (active P √(1 + h ^ 2)) d - (active P √(1 + h ^ 2)).card) ≤ leafWeight P √(1 + h ^ 2) := by
  have := sum_excess_le_one (image_twoTop scales_one hT) D fun d hd => middle_range h0 h1 (hD d hd)
  rw [image_leafWeight scales_one, image_active scales_one, card_image_of_injective _ scales_one.injective] at this
  rwa [sum_congr rfl fun d hd => by
    rw [image_pairCount scales_one _ (middle_range h0 h1 (hD d hd)).1.1]] at this

/-- If every point is active and more than `leafWeight` lengths of `[h, U]` occur, two distances are rare. -/
theorem two_rare_of_many_lengths {P : Finset Plane} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2)
    (hT : TwoTop P √(1 + h ^ 2)) (hact : active P √(1 + h ^ 2) = P) (D : Finset ℝ)
    (hD : ∀ d ∈ D, d ∈ distances P ∧ d ∈ Set.Icc h ((1 + √(1 - 4 * h ^ 2)) / 2))
    (hcard : leafWeight P √(1 + h ^ 2) < D.card) : 2 ≤ (rare P).card := by
  have := two_rare_of_many (image_twoTop scales_one hT) (by rw [image_active scales_one, hact]) D
    (fun d hd => ⟨by rw [image_distances scales_one]; exact (hD d hd).1, middle_range h0 h1 (hD d hd).2⟩)
    (by rwa [image_leafWeight scales_one])
  rwa [image_rare scales_one] at this

/-- If `k` lengths of `[h, U]` all occur at least `n + 1` times, at least `k (n - N + 1) - Q` pairs of these lengths
meet the complement of the active set, where `N` is the number of active points and `Q` the leaf weight. -/
theorem pairs_meeting_complement {P : Finset Plane} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2)
    (hT : TwoTop P √(1 + h ^ 2)) (D : Finset ℝ)
    (hD : ∀ d ∈ D, d ∈ Set.Icc h ((1 + √(1 - 4 * h ^ 2)) / 2) ∧ P.card + 1 ≤ pairCount P d) :
    (D.card : ℤ) * (P.card - (active P √(1 + h ^ 2)).card + 1) - leafWeight P √(1 + h ^ 2) ≤
      ∑ d ∈ D, ((pairCount P d : ℤ) - pairCount (active P √(1 + h ^ 2)) d) := by
  have hr := fun d hd => middle_range h0 h1 (hD d hd).1
  have := complement_pairs (image_twoTop scales_one hT) D fun d hd => ⟨hr d hd, by
    rw [card_image_of_injective _ scales_one.injective, image_pairCount scales_one _ (hr d hd).1.1]; exact (hD d hd).2⟩
  rw [image_leafWeight scales_one, image_active scales_one, card_image_of_injective _ scales_one.injective,
    card_image_of_injective _ scales_one.injective] at this
  rwa [sum_congr rfl fun d hd => by
    rw [image_pairCount scales_one _ (hr d hd).1.1, image_pairCount scales_one _ (hr d hd).1.1]] at this

/-- The total excess over distinct lengths `d` with `d (1 - d) ≥ Δ ^ 2 - 1` is at most twice the leaf weight. -/
theorem excess_le_two_mul_leafWeight {P : Finset Plane} {Δ : ℝ} (hT : TwoTop P Δ) (D : Finset ℝ)
    (hD : ∀ d ∈ D, 0 < d ∧ Δ ^ 2 - 1 ≤ d * (1 - d)) :
    ∑ d ∈ D, (pairCount (active P Δ) d - (active P Δ).card) ≤ 2 * leafWeight P Δ := by
  have := sum_excess_le_two (image_twoTop scales_one hT) D hD
  rw [image_leafWeight scales_one, image_active scales_one, card_image_of_injective _ scales_one.injective] at this
  rwa [sum_congr rfl fun d hd => by rw [image_pairCount scales_one _ (hD d hd).1]] at this

/-- The shortest distance among the active points, if `d (1 - d) ≥ Δ ^ 2 - 1`, occurs there at most once per active
point. -/
theorem shortest_active_le {P : Finset Plane} {Δ d : ℝ} (hT : TwoTop P Δ) (hd : 0 < d) (hJ : Δ ^ 2 - 1 ≤ d * (1 - d))
    (hmin : ∀ e ∈ distances (active P Δ), d ≤ e) : pairCount (active P Δ) d ≤ (active P Δ).card := by
  have := shortest_active (image_twoTop scales_one hT) ⟨hd, hJ⟩
    (by rw [image_active scales_one, image_distances scales_one]; exact hmin)
  rwa [image_active scales_one, card_image_of_injective _ scales_one.injective, image_pairCount scales_one _ hd] at this

/-! ### Configurations all of whose points meet one of the two longest distances -/

private theorem sqrt_eleven {Δ : ℝ} (h1 : 1 < Δ) (h : Δ ≤ √11 / 3) : Δ ^ 2 ≤ 11 / 9 := by
  have := pow_le_pow_left₀ (by linarith) h 2
  rw [div_pow, Real.sq_sqrt (by norm_num)] at this; linarith

/-- If `Δ ≤ √11 / 3`, every point is active and there are no leaves, then two distances are rare, and so is every
occurring `d` with `d (1 - d) ≥ Δ ^ 2 - 1`. -/
theorem two_rare_of_leaves_empty {P : Finset Plane} {Δ : ℝ} (hT : TwoTop P Δ) (hΔ : Δ ≤ √11 / 3)
    (hact : active P Δ = P) (hL : leaves P Δ = ∅) :
    2 ≤ (rare P).card ∧ ∀ d ∈ distances P, Δ ^ 2 - 1 ≤ d * (1 - d) → d ∈ rare P := by
  have hT' := image_twoTop scales_one hT
  have ha : active (P.image toC) Δ = P.image toC := by rw [image_active scales_one, hact]
  have hl : leaves (P.image toC) Δ = ∅ := by rw [image_leaves scales_one, hL, image_empty]
  have h1 := two_rare_of_no_leaves hT' (sqrt_eleven hT.one_lt hΔ) ha hl
  rw [image_rare scales_one] at h1
  refine ⟨h1, fun d hd hJ => ?_⟩
  have := rare_of_no_leaves hT' ha hl (by rw [image_distances scales_one]; exact hd) ⟨distances_pos hd, hJ⟩
  rwa [image_rare scales_one] at this

/-- The shortest distance `a` of a configuration of at least five points, all active, with fewer than two rare
distances satisfies `Δ - 1 ≤ a < 4 (Δ ^ 2 - 1)`. -/
theorem counterexample_window {P : Finset Plane} {Δ a : ℝ} (hT : TwoTop P Δ) (hP : 5 ≤ P.card)
    (hact : active P Δ = P) (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) (hc : (rare P).card < 2) :
    Δ - 1 ≤ a ∧ a < 4 * (Δ ^ 2 - 1) := by
  have hT' := image_twoTop scales_one hT
  have hact' : active (P.image toC) Δ = P.image toC := by rw [image_active scales_one, hact]
  rw [← image_distances scales_one] at ha hmin
  rw [← image_rare scales_one] at hc
  exact ⟨gap_le_shortest hT' hact' ha hmin hc,
    shortest_lt_four hT' (by rwa [card_image_of_injective _ scales_one.injective]) hact' ha hmin hc⟩

/-- For `Δ ≤ √11 / 3` the upper end improves to `b = (1 - √(1 - 4 (Δ ^ 2 - 1))) / 2`, which equals
`2 (Δ + 1) / (1 + √(1 - 4 (Δ ^ 2 - 1))) * (Δ - 1)`. -/
theorem counterexample_window_close {P : Finset Plane} {Δ a : ℝ} (hT : TwoTop P Δ) (hΔ : Δ ≤ √11 / 3)
    (hact : active P Δ = P) (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) (hc : (rare P).card < 2) :
    Δ - 1 ≤ a ∧ a < (1 - √(1 - 4 * (Δ ^ 2 - 1))) / 2 ∧ (1 - √(1 - 4 * (Δ ^ 2 - 1))) / 2 =
      2 * (Δ + 1) / (1 + √(1 - 4 * (Δ ^ 2 - 1))) * (Δ - 1) := by
  have hT' := image_twoTop scales_one hT
  have hact' : active (P.image toC) Δ = P.image toC := by rw [image_active scales_one, hact]
  have h2 := sqrt_eleven hT.one_lt hΔ
  rw [← image_distances scales_one] at ha hmin
  rw [← image_rare scales_one] at hc
  exact ⟨gap_le_shortest hT' hact' ha hmin hc, shortest_lt_of_counterexample hT' h2 hact' ha hmin hc,
    lower_end_eq (by linarith)⟩

/-- A configuration with every point active and fewer than two rare distances has at most
`π (Δ + 1) / (Δ - 1)` points.  For at least `85` points its second-largest distance, which is one, is at least
`5 / √29` times the diameter, and for at least `63` points `Δ ≤ √11 / 3`. -/
theorem counterexample_order {P : Finset Plane} {Δ : ℝ} (hT : TwoTop P Δ) (hact : active P Δ = P)
    (hc : (rare P).card < 2) : (P.card : ℝ) ≤ Real.pi * (Δ + 1) / (Δ - 1) ∧
      (85 ≤ P.card → 5 / √29 * Δ ≤ 1) ∧ (63 ≤ P.card → Δ ≤ √11 / 3) := by
  have hT' := image_twoTop scales_one hT
  have hact' : active (P.image toC) Δ = P.image toC := by rw [image_active scales_one, hact]
  rw [← image_rare scales_one] at hc
  have hi := card_image_of_injective P scales_one.injective
  have hΔ := hT.one_lt
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have := card_mul_gap_le hT' hact' hc
    rw [hi] at this
    exact (le_div_iff₀ (sub_pos.2 hΔ)).2 this
  · have h1 := sq_le_of_eightyfive hT' hact' hc (by rwa [hi])
    have h2 : Δ ≤ √29 / 5 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  · have h1 := sq_le_of_sixtythree hT' hact' hc (by rwa [hi])
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith

/-- For at least `63` points the restriction on `Δ` in `two_rare_of_leaves_empty` is automatic. -/
theorem two_rare_of_large {P : Finset Plane} {Δ : ℝ} (hT : TwoTop P Δ) (hP : 63 ≤ P.card)
    (hact : active P Δ = P) (hL : leaves P Δ = ∅) : 2 ≤ (rare P).card := by
  by_contra hc
  exact hc (two_rare_of_leaves_empty hT ((counterexample_order hT hact (not_le.1 hc)).2.2 hP) hact hL).1

/-- As the order grows, the shortest distance of a configuration with every point active and fewer than two rare
distances is at most `(2 + ε) (Δ - 1)`. -/
theorem counterexample_ratio {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ (P : Finset Plane) (Δ a : ℝ), n₀ ≤ P.card →
    TwoTop P Δ → active P Δ = P → a ∈ distances P → (∀ d ∈ distances P, a ≤ d) → (rare P).card < 2 →
    a < (2 + ε) * (Δ - 1) := by
  obtain ⟨n₀, h⟩ := shortest_lt_of_large hε
  refine ⟨n₀, fun P Δ a hn hT hact ha hmin hc => ?_⟩
  rw [← image_distances scales_one] at ha hmin
  rw [← image_rare scales_one] at hc
  exact h (P.image toC) Δ a (by rwa [card_image_of_injective _ scales_one.injective]) (image_twoTop scales_one hT)
    (by rw [image_active scales_one, hact]) ha hmin hc

/-! ### Arbitrary inactive points, conditional on Brass's bound -/

/-- If the shortest distance `a` is less than `Δ - 1`, it occurs at most `n + 2 i + 4 - s` times, where `i` is the
number of inactive points and `s` the number of classes of diameter endpoints with equal diameter neighbours.
Conditional on `BrassHullBound`. -/
theorem inactive_bound (hB : BrassHullBound) {P : Finset Plane} {Δ a : ℝ} (hT : TwoTop P Δ) (ha : a ∈ distances P)
    (hmin : ∀ d ∈ distances P, a ≤ d) (haΔ : a < Δ - 1) :
    (pairCount P a : ℤ) ≤ P.card + 2 * (P.card - (active P Δ).card) + 4 - classCount P Δ := by
  have h0 := distances_pos ha
  rw [← image_distances scales_one] at ha hmin
  have := pairCount_le_inactive hB (image_twoTop scales_one hT) ha hmin haΔ
  rwa [image_active scales_one, image_classCount scales_one, image_pairCount scales_one _ h0,
    card_image_of_injective _ scales_one.injective, card_image_of_injective _ scales_one.injective] at this

/-- In the same range fewer than two rare distances force `s ≤ 2 i + 3`.  Conditional on `BrassHullBound`. -/
theorem inactive_classes (hB : BrassHullBound) {P : Finset Plane} {Δ a : ℝ} (hT : TwoTop P Δ) (ha : a ∈ distances P)
    (hmin : ∀ d ∈ distances P, a ≤ d) (haΔ : a < Δ - 1) (hc : (rare P).card < 2) :
    (classCount P Δ : ℤ) ≤ 2 * (P.card - (active P Δ).card) + 3 := by
  rw [← image_distances scales_one] at ha hmin
  rw [← image_rare scales_one] at hc
  have := classCount_le_of_counterexample hB (image_twoTop scales_one hT) ha hmin haΔ hc
  rwa [image_active scales_one, image_classCount scales_one, card_image_of_injective _ scales_one.injective,
    card_image_of_injective _ scales_one.injective] at this

end

/-- Hopf and Pannwitz in the Euclidean plane: the largest distance is rare. -/
theorem largest_distance_rare {P : Finset Plane} {D : ℝ} (hD : D ∈ distances P) (h : ∀ d ∈ distances P, d ≤ D) :
    D ∈ rare P := by
  rw [← image_distances scales_one] at hD h
  rw [← image_rare scales_one]
  exact diameter_rare hD h

/-- The shortest distance of a counterexample with every point active is comparable to `Δ - 1`: the ratio is at
least one and less than twelve.  The inequality `Δ ≤ 2` needs no case distinction on `ends P Δ`. -/
theorem counterexample_comparable {P : Finset Plane} {Δ a : ℝ} (hT : TwoTop P Δ) (hP : 5 ≤ P.card)
    (hact : active P Δ = P) (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) (hc : (rare P).card < 2) :
    Δ ≤ 2 ∧ Δ - 1 ≤ a ∧ a < 12 * (Δ - 1) := by
  obtain ⟨h1, h2⟩ := counterexample_window hT hP hact ha hmin hc
  have h3 : Δ ≤ 2 := by linarith [hmin 1 hT.one_mem]
  have h4 := mul_nonneg (sub_nonneg.2 hT.one_lt.le) (sub_nonneg.2 h3)
  exact ⟨h3, h1, by linarith⟩

/-- For at least `63` points the sharper window holds without a hypothesis on `Δ`. -/
theorem counterexample_window_large {P : Finset Plane} {Δ a : ℝ} (hT : TwoTop P Δ) (hP : 63 ≤ P.card)
    (hact : active P Δ = P) (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) (hc : (rare P).card < 2) :
    Δ - 1 ≤ a ∧ a < (1 - √(1 - 4 * (Δ ^ 2 - 1))) / 2 := by
  have h := counterexample_window_close hT ((counterexample_order hT hact hc).2.2 hP) hact ha hmin hc
  exact ⟨h.1, h.2.1⟩

end Erdos132RareDistances
