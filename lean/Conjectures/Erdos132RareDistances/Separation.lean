import Conjectures.Erdos132RareDistances.ClosePair
import Conjectures.Erdos132RareDistances.Perimeter
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Distances below the gap `Δ - 1`

If the smallest distance is less than `Δ - 1` then its pairs stay inside the set of diameter endpoints
or inside its complement.  The diameter endpoints split into classes with equal diameter neighbours.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- The number of classes of diameter endpoints with equal sets of diameter neighbours. -/
def classCount {α : Type*} [MetricSpace α] (P : Finset α) (Δ : ℝ) : ℕ := ((ends P Δ).image (nbr P Δ)).card

theorem two_le_classCount {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) : 2 ≤ classCount P Δ := by
  obtain ⟨x, hx, y, hy, hxy, hd⟩ := mem_distances.1 h.top_mem
  have hx' : x ∈ ends P Δ := mem_ends hx hy hd
  have hy' : y ∈ ends P Δ := mem_ends hy hx (by rw [dist_comm]; exact hd)
  refine Finset.one_lt_card.2 ⟨_, mem_image_of_mem _ hx', _, mem_image_of_mem _ hy', fun he => ?_⟩
  have : y ∈ nbr P Δ x := mem_nbr.2 ⟨hy, hd⟩
  rw [he] at this
  have := (mem_nbr.1 this).2
  rw [dist_self] at this
  linarith [h.one_lt]

/-- Points closer than `Δ - 1` have the same diameter neighbours. -/
theorem nbr_eq_of_close {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) {x y : ℂ} (hx : x ∈ P) (hy : y ∈ P)
    (hxy : dist x y < Δ - 1) : nbr P Δ x = nbr P Δ y := by
  have key : ∀ x ∈ P, ∀ y ∈ P, dist x y < Δ - 1 → nbr P Δ x ⊆ nbr P Δ y := by
    intro x hx y hy hxy p hp
    obtain ⟨hpP, hpd⟩ := mem_nbr.1 hp
    refine mem_nbr.2 ⟨hpP, (h.dist_le hy hpP).resolve_right fun h1 => ?_⟩
    have := dist_triangle x y p
    linarith
  exact (key x hx y hy hxy).antisymm (key y hy x hx (by rwa [dist_comm]))

/-- The smallest distance within points on a circle of radius `Δ` whose mutual distances are at most `Δ`. -/
theorem opairs_arc_le {K : Finset ℂ} {w : ℂ} {Δ a : ℝ} (hΔ : 0 < Δ) (ha : 0 < a) (hK : K.Nonempty)
    (hw : ∀ x ∈ K, dist w x = Δ) (hd : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ Δ) : (opairs K a).card + 2 ≤ 2 * K.card := by
  obtain ⟨k, hk⟩ := hK
  have hdt : ∀ x ∈ K, ∀ y ∈ K, 0 < dt (x - w) (y - w) := by
    intro x hx y hy
    have := pow_le_pow_left₀ dist_nonneg (hd y hy x hx) 2
    have := pow_pos hΔ 2
    rw [dt_sub, hw x hx, hw y hy]; linarith
  let t : ℂ → ℝ := fun x => cr w k x / dt (k - w) (x - w)
  have hkw : 0 < dt (k - w) (k - w) := hdt k hk k hk
  have ht : ∀ x ∈ K, ∀ y ∈ K, t x ≤ t y → 0 ≤ cr w x y := by
    intro x hx y hy hxy
    have h1 := hdt k hk x hx; have h2 := hdt k hk y hy
    have h3 := (div_le_div_iff₀ h1 h2).1 hxy
    refine nonneg_of_mul_nonneg_right (a := dt (k - w) (k - w)) ?_ hkw
    have : dt (k - w) (k - w) * cr w x y = cr w k y * dt (k - w) (x - w) - cr w k x * dt (k - w) (y - w) := by
      simp only [dt, cr, Complex.sub_re, Complex.sub_im]; ring
    linarith
  have hwx : ∀ x ∈ K, w ≠ x := fun x hx => dist_pos.1 (by rw [hw x hx]; exact hΔ)
  have uniq : ∀ x ∈ K, ∀ y ∈ nbr K a x, ∀ z ∈ nbr K a x, SameSide w x y z → y = z := by
    intro x hx y hy z hz hs
    obtain ⟨hy, hya⟩ := mem_nbr.1 hy; obtain ⟨hz, hza⟩ := mem_nbr.1 hz
    refine side_inj (hwx x hx) ((hw y hy).trans (hw z hz).symm) hs ?_
    rw [dt_sub, dt_sub, hw y hy, hw z hz, dist_comm y, dist_comm z, hya, hza]
  let p : ℂ → ℕ := fun x => ((nbr K a x).filter fun y => 0 ≤ cr w x y).card
  let q : ℂ → ℕ := fun x => ((nbr K a x).filter fun y => cr w x y < 0).card
  have hpq : ∀ x, (nbr K a x).card = p x + q x := fun x =>
    (card_split (nbr K a x) (fun y => 0 ≤ cr w x y) (fun y => cr w x y < 0) fun _ => not_le.symm).symm
  have hp : ∀ x ∈ K, p x ≤ 1 := fun x hx => card_le_one.2 fun y hy z hz =>
    uniq x hx y (mem_filter.1 hy).1 z (mem_filter.1 hz).1 (Or.inl ⟨(mem_filter.1 hy).2, (mem_filter.1 hz).2⟩)
  have hq : ∀ x ∈ K, q x ≤ 1 := fun x hx => card_le_one.2 fun y hy z hz =>
    uniq x hx y (mem_filter.1 hy).1 z (mem_filter.1 hz).1 (Or.inr ⟨(mem_filter.1 hy).2, (mem_filter.1 hz).2⟩)
  obtain ⟨f, hf, hfmin⟩ := exists_min_image K t ⟨k, hk⟩
  obtain ⟨l, hl, hlmax⟩ := exists_max_image K t ⟨k, hk⟩
  have hqf : q f = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    exact absurd (ht f hf y (mem_nbr.1 h1).1 (hfmin y (mem_nbr.1 h1).1)) (not_le.2 h2))
  have hpl : p l = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hy
    obtain ⟨h1, h3⟩ := mem_nbr.1 h1
    have h4 := ht y h1 l hl (hlmax y h1)
    have h5 : cr w y l = -cr w l y := by simp only [cr]; ring
    have h6 : cr w l y = 0 := by linarith
    have h7 : cr w l l = 0 := by simp only [cr]; ring
    have h8 : dt (l - w) (y - w) = dt (l - w) (l - w) := by
      have e1 : dt (l - w) (y - w) ^ 2 + cr w l y ^ 2 = dist w l ^ 2 * dist w y ^ 2 := by
        rw [dist_sq, dist_sq]; simp only [dt, cr, Complex.sub_re, Complex.sub_im]; ring
      have e2 : dt (l - w) (l - w) ^ 2 + cr w l l ^ 2 = dist w l ^ 2 * dist w l ^ 2 := by
        rw [dist_sq]; simp only [dt, cr, Complex.sub_re, Complex.sub_im]; ring
      rw [h6, hw y h1, hw l hl] at e1; rw [h7, hw l hl] at e2
      exact (pow_left_inj₀ (hdt l hl y h1).le (hdt l hl l hl).le two_ne_zero).1 (by linarith)
    have h9 : y = l := side_inj (hwx l hl) ((hw y h1).trans (hw l hl).symm) (Or.inl ⟨h6.ge, h7.ge⟩) h8
    rw [h9, dist_self] at h3; exact ha.ne h3)
  have s1 : ∑ x ∈ K, p x + 1 ≤ K.card := by
    rw [← add_sum_erase K p hl, hpl, zero_add, ← card_erase_add_one hl]
    refine Nat.add_le_add_right ?_ 1
    have := sum_le_card_nsmul (K.erase l) p 1 fun x hx => hp x (mem_erase.1 hx).2
    simpa using this
  have s2 : ∑ x ∈ K, q x + 1 ≤ K.card := by
    rw [← add_sum_erase K q hf, hqf, zero_add, ← card_erase_add_one hf]
    refine Nat.add_le_add_right ?_ 1
    have := sum_le_card_nsmul (K.erase f) q 1 fun x hx => hq x (mem_erase.1 hx).2
    simpa using this
  rw [card_opairs, sum_congr rfl fun x _ => hpq x, sum_add_distrib]
  omega

/-- The diameter endpoints contain at most `#(ends P Δ) - classCount P Δ` pairs at distance `a < Δ - 1`. -/
theorem pairCount_ends_le {P : Finset ℂ} {Δ a : ℝ} (h : TwoTop P Δ) (ha : 0 < a) (haΔ : a < Δ - 1) :
    pairCount (ends P Δ) a + classCount P Δ ≤ (ends P Δ).card := by
  have h1 := two_mul_pairCount (ends P Δ) ha
  have hAP : ends P Δ ⊆ P := filter_subset _ _
  have hfib := card_eq_sum_card_image (nbr P Δ) (ends P Δ)
  have h2 : (opairs (ends P Δ) a).card + 2 * classCount P Δ ≤ 2 * (ends P Δ).card := by
    rw [hfib, mul_sum, card_opairs, classCount, mul_comm 2 (card _), ← smul_eq_mul, ← sum_const,
      ← sum_fiberwise_of_maps_to (g := nbr P Δ) (fun x hx => mem_image_of_mem _ hx), ← sum_add_distrib]
    refine sum_le_sum fun c hc => ?_
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hc
    obtain ⟨w, hw⟩ := (mem_filter.1 hx₀).2
    set K := (ends P Δ).filter fun x => nbr P Δ x = nbr P Δ x₀
    have hK := opairs_arc_le (K := K) (w := w) (by linarith [h.one_lt] : 0 < Δ) ha
      ⟨x₀, mem_filter.2 ⟨hx₀, rfl⟩⟩ (fun x hx => by
        have : w ∈ nbr P Δ x := by rw [(mem_filter.1 hx).2]; exact hw
        rw [dist_comm]; exact (mem_nbr.1 this).2)
      fun x hx y hy => h.dist_le_top (hAP (mem_filter.1 hx).1) (hAP (mem_filter.1 hy).1)
    refine le_trans (Nat.add_le_add_right (le_of_eq ?_) 2) hK
    rw [card_opairs]
    refine sum_congr rfl fun x hx => congrArg card ?_
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    ext y
    rw [mem_nbr, mem_nbr]
    refine ⟨fun ⟨h3, h4⟩ => ⟨mem_filter.2 ⟨h3, ?_⟩, h4⟩, fun ⟨h3, h4⟩ => ⟨(mem_filter.1 h3).1, h4⟩⟩
    rw [← hx2]
    exact (nbr_eq_of_close h (hAP hx1) (hAP h3) (by rw [h4]; exact haΔ)).symm
  omega

/-- No pair at distance `a < Δ - 1` joins a diameter endpoint to another point. -/
theorem pairCount_split {P : Finset ℂ} {Δ a : ℝ} (h : TwoTop P Δ) (ha : 0 < a) (haΔ : a < Δ - 1) :
    pairCount P a = pairCount (ends P Δ) a + pairCount (P \ ends P Δ) a := by
  have h1 := two_mul_pairCount P ha
  have h2 := two_mul_pairCount (ends P Δ) ha
  have h3 := two_mul_pairCount (P \ ends P Δ) ha
  have hAP : ends P Δ ⊆ P := filter_subset _ _
  have same : ∀ x ∈ P, ∀ y ∈ P, dist x y = a → (x ∈ ends P Δ ↔ y ∈ ends P Δ) := by
    intro x hx y hy hxy
    have := nbr_eq_of_close h hx hy (by rw [hxy]; exact haΔ)
    simp only [ends, mem_filter, hx, hy, true_and, this]
  have h4 : (opairs P a).card = (opairs (ends P Δ) a).card + (opairs (P \ ends P Δ) a).card := by
    rw [card_opairs, card_opairs, card_opairs, ← sum_sdiff hAP, add_comm]
    congr 1
    · refine sum_congr rfl fun x hx => congrArg card ?_
      ext y; rw [mem_nbr, mem_nbr]
      exact ⟨fun ⟨h5, h6⟩ => ⟨(same x (hAP hx) y h5 h6).1 hx, h6⟩, fun ⟨h5, h6⟩ => ⟨hAP h5, h6⟩⟩
    · refine sum_congr rfl fun x hx => congrArg card ?_
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      ext y; rw [mem_nbr, mem_nbr]
      exact ⟨fun ⟨h5, h6⟩ => ⟨mem_sdiff.2 ⟨h5, fun h7 => hx2 ((same x hx1 y h5 h6).2 h7)⟩, h6⟩,
        fun ⟨h5, h6⟩ => ⟨(mem_sdiff.1 h5).1, h6⟩⟩
  omega

/-- A point on the boundary of a disk containing the set is exposed. -/
theorem exposedAt_of_disk {S : Finset ℂ} {x c : ℂ} {r : ℝ} (hx : dist x c = r) (h : ∀ z ∈ S, dist z c ≤ r) :
    ExposedAt S x (x - c) := by
  intro z hz hzx
  have h1 := pow_le_pow_left₀ dist_nonneg (h z hz) 2
  have h2 := pow_pos (dist_pos.2 hzx) 2
  rw [← hx, dist_sq, dist_sq] at h1
  rw [dist_sq] at h2
  simp only [dt, Complex.sub_re, Complex.sub_im]
  linarith

theorem Exposed.of_at {S : Finset ℂ} (h : ∀ x ∈ S, ∃ ν, ExposedAt S x ν) : Exposed S := fun x hx => by
  obtain ⟨ν, hν⟩ := h x hx
  exact ⟨ν, fun z hz hzx => by have := hν z hz hzx; simpa only [dt, Complex.sub_re, Complex.sub_im] using this⟩

/-- Every active point which is not a diameter endpoint is exposed among the non-endpoints. -/
theorem exposedAt_active {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) {x : ℂ} (hx : x ∈ active P Δ \ ends P Δ) :
    ∃ ν, ExposedAt (P \ ends P Δ) x ν := by
  obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
  obtain ⟨hxP, h1⟩ := mem_filter.1 hx1
  obtain ⟨c, hc⟩ := h1.resolve_left fun h3 => hx2 (mem_filter.2 ⟨hxP, h3⟩)
  obtain ⟨hcP, hcd⟩ := mem_nbr.1 hc
  refine ⟨_, exposedAt_of_disk hcd fun z hz => ?_⟩
  obtain ⟨hz1, hz2⟩ := mem_sdiff.1 hz
  exact (h.dist_le hz1 hcP).resolve_left fun h4 => hz2 (mem_ends hz1 hcP h4)

theorem exposed_ends {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) : Exposed (ends P Δ) := Exposed.of_at fun x hx => by
  obtain ⟨hxP, c, hc⟩ := mem_filter.1 hx
  obtain ⟨hcP, hcd⟩ := mem_nbr.1 hc
  exact ⟨_, exposedAt_of_disk hcd fun z hz => h.dist_le_top (mem_filter.1 hz).1 hcP⟩

theorem exposed_rest {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) (hact : active P Δ = P) :
    Exposed (P \ ends P Δ) := Exposed.of_at fun x hx => exposedAt_active h (by rw [hact]; exact hx)

/-- The lower threshold for the smallest distance of a counterexample. -/
theorem gap_le_shortest {P : Finset ℂ} {Δ a : ℝ} (h : TwoTop P Δ) (hact : active P Δ = P)
    (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) (hc : (rare P).card < 2) : Δ - 1 ≤ a := by
  by_contra hn
  push Not at hn
  have ha0 := distances_pos ha
  have h1 := pairCount_ends_le h ha0 hn
  have h2 := two_le_classCount h
  have h3 := (exposed_rest h hact).pairCount_min_le ha0 fun x hx y hy hxy =>
    hmin _ (dist_mem_distances (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1 hxy)
  have h4 := pairCount_split h ha0 hn
  have h5 := card_sdiff_add_card_eq_card (show ends P Δ ⊆ P from filter_subset _ _)
  refine absurd (two_le_rare h (c := a) (mem_filter.2 ⟨ha, by omega⟩) ?_) (not_le.2 hc)
  exact (hmin _ h.one_mem).trans_lt h.one_lt

/-- The number of vertices of the convex hull: points with a strictly supporting line. -/
def hullCount (X : Finset ℂ) : ℕ := (X.filter fun x => ∃ ν, ExposedAt X x ν).card

/-- Brass's bound for the multiplicity of the smallest distance in terms of the number of hull vertices, as
stated by Pach.  It is used only as an explicit hypothesis. -/
def BrassHullBound : Prop := ∀ (X : Finset ℂ) (a : ℝ), 0 < a → (∀ x ∈ X, ∀ y ∈ X, x ≠ y → a ≤ dist x y) →
  (pairCount X a : ℤ) ≤ 3 * X.card - 2 * hullCount X + 4

/-- The bound with arbitrary inactive points, conditional on `BrassHullBound`. -/
theorem pairCount_le_inactive (hB : BrassHullBound) {P : Finset ℂ} {Δ a : ℝ} (h : TwoTop P Δ) (ha : a ∈ distances P)
    (hmin : ∀ d ∈ distances P, a ≤ d) (haΔ : a < Δ - 1) :
    (pairCount P a : ℤ) ≤ P.card + 2 * (P.card - (active P Δ).card) + 4 - classCount P Δ := by
  have ha0 := distances_pos ha
  have h1 := pairCount_ends_le h ha0 haΔ
  have h4 := pairCount_split h ha0 haΔ
  have h5 := card_sdiff_add_card_eq_card (show ends P Δ ⊆ P from filter_subset _ _)
  have h6 := card_sdiff_add_card_eq_card (ends_subset P Δ)
  have h3 := hB (P \ ends P Δ) a ha0 fun x hx y hy hxy =>
    hmin _ (dist_mem_distances (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1 hxy)
  have h7 : (active P Δ \ ends P Δ).card ≤ hullCount (P \ ends P Δ) := card_le_card fun x hx =>
    mem_filter.2 ⟨mem_sdiff.2 ⟨active_subset _ _ (mem_sdiff.1 hx).1, (mem_sdiff.1 hx).2⟩, exposedAt_active h hx⟩
  omega

/-- In the range `a < Δ - 1` a counterexample has few classes, conditional on `BrassHullBound`. -/
theorem classCount_le_of_counterexample (hB : BrassHullBound) {P : Finset ℂ} {Δ a : ℝ} (h : TwoTop P Δ)
    (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) (haΔ : a < Δ - 1) (hc : (rare P).card < 2) :
    (classCount P Δ : ℤ) ≤ 2 * (P.card - (active P Δ).card) + 3 := by
  have h1 := pairCount_le_inactive hB h ha hmin haΔ
  have h2 : P.card < pairCount P a := by
    by_contra h3
    refine absurd (two_le_rare h (c := a) (mem_filter.2 ⟨ha, not_lt.1 h3⟩) ?_) (not_le.2 hc)
    exact (hmin _ h.one_mem).trans_lt h.one_lt
  omega

/-- The perimeter estimate for a set all of whose points are active. -/
theorem card_mul_shortest_le {P : Finset ℂ} {Δ a : ℝ} (h : TwoTop P Δ) (hact : active P Δ = P)
    (ha : a ∈ distances P) (hmin : ∀ d ∈ distances P, a ≤ d) : P.card * a ≤ Real.pi * (Δ + 1) := by
  have h5 := card_sdiff_add_card_eq_card (show ends P Δ ⊆ P from filter_subset _ _)
  have hA : ((ends P Δ).card : ℝ) * a ≤ Real.pi * Δ := by
    refine (exposed_ends h).card_mul_le ?_ (fun x hx y hy hxy =>
      hmin _ (dist_mem_distances (mem_filter.1 hx).1 (mem_filter.1 hy).1 hxy)) fun x hx y hy =>
      h.dist_le_top (mem_filter.1 hx).1 (mem_filter.1 hy).1
    obtain ⟨x, hx, y, hy, hxy, hd⟩ := mem_distances.1 h.top_mem
    exact Finset.one_lt_card.2 ⟨x, mem_ends hx hy hd, y, mem_ends hy hx (by rw [dist_comm]; exact hd), hxy⟩
  have hB : ((P \ ends P Δ).card : ℝ) * a ≤ Real.pi * 1 := by
    by_cases h2 : 2 ≤ (P \ ends P Δ).card
    · refine (exposed_rest h hact).card_mul_le h2 (fun x hx y hy hxy =>
        hmin _ (dist_mem_distances (mem_sdiff.1 hx).1 (mem_sdiff.1 hy).1 hxy)) fun x hx y hy => ?_
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      exact (h.dist_le hx1 (mem_sdiff.1 hy).1).resolve_left fun h4 => hx2 (mem_ends hx1 (mem_sdiff.1 hy).1 h4)
    · have h3 : ((P \ ends P Δ).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : (P \ ends P Δ).card ≤ 1)
      have h4 := mul_le_mul_of_nonneg_right h3 (distances_pos ha).le
      linarith [hmin _ h.one_mem, Real.pi_gt_three]
  have h6 : (P.card : ℝ) = (P \ ends P Δ).card + (ends P Δ).card := by exact_mod_cast h5.symm
  rw [h6, add_mul]; linarith

/-- The order of a counterexample with every point active. -/
theorem card_mul_gap_le {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) (hact : active P Δ = P) (hc : (rare P).card < 2) :
    P.card * (Δ - 1) ≤ Real.pi * (Δ + 1) := by
  obtain ⟨a, ha, hmin⟩ := exists_min_image (distances P) id ⟨_, h.one_mem⟩
  exact (mul_le_mul_of_nonneg_left (gap_le_shortest h hact ha hmin hc) (Nat.cast_nonneg _)).trans
    (card_mul_shortest_le h hact ha hmin)

/-- At order at least `85` a counterexample with every point active has `Δ ^ 2 ≤ 29 / 25`. -/
theorem sq_le_of_eightyfive {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) (hact : active P Δ = P) (hc : (rare P).card < 2)
    (hP : 85 ≤ P.card) : Δ ^ 2 ≤ 29 / 25 := by
  have h1 := card_mul_gap_le h hact hc
  have h2 : (85 : ℝ) ≤ P.card := by exact_mod_cast hP
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h.one_lt.le)
  have h4 := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (by linarith [h.one_lt] : 0 ≤ Δ + 1)
  have h5 : Δ ≤ 1.07698 := by linarith
  have := pow_le_pow_left₀ (by linarith [h.one_lt]) h5 2
  linarith

/-- At order at least `63` a counterexample with every point active has `Δ ^ 2 ≤ 11 / 9`. -/
theorem sq_le_of_sixtythree {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) (hact : active P Δ = P) (hc : (rare P).card < 2)
    (hP : 63 ≤ P.card) : Δ ^ 2 ≤ 11 / 9 := by
  have h1 := card_mul_gap_le h hact hc
  have h2 : (63 : ℝ) ≤ P.card := by exact_mod_cast hP
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 h.one_lt.le)
  have h4 := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (by linarith [h.one_lt] : 0 ≤ Δ + 1)
  have h5 : Δ ≤ 1.1051 := by linarith
  have := pow_le_pow_left₀ (by linarith [h.one_lt]) h5 2
  linarith

/-- The upper bound for the smallest distance, as a multiple of `Δ - 1`. -/
theorem lower_end_eq {Δ : ℝ} (hΔ2 : Δ ^ 2 - 1 ≤ 1 / 4) : (1 - √(1 - 4 * (Δ ^ 2 - 1))) / 2 =
    2 * (Δ + 1) / (1 + √(1 - 4 * (Δ ^ 2 - 1))) * (Δ - 1) := by
  have h1 : √(1 - 4 * (Δ ^ 2 - 1)) ^ 2 = 1 - 4 * (Δ ^ 2 - 1) := Real.sq_sqrt (by linarith)
  have h2 : 0 < 1 + √(1 - 4 * (Δ ^ 2 - 1)) := by positivity
  rw [div_mul_eq_mul_div, div_eq_div_iff two_ne_zero h2.ne']
  linear_combination (-1 : ℝ) * h1

/-- For large orders the smallest distance of a counterexample is at most about twice `Δ - 1`. -/
theorem shortest_lt_of_large {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ (P : Finset ℂ) (Δ a : ℝ), n₀ ≤ P.card → TwoTop P Δ →
    active P Δ = P → a ∈ distances P → (∀ d ∈ distances P, a ≤ d) → (rare P).card < 2 → a < (2 + ε) * (Δ - 1) := by
  let g : ℝ → ℝ := fun Δ => 2 * (Δ + 1) / (1 + √(1 - 4 * (Δ ^ 2 - 1)))
  have hg : ContinuousAt g 1 := by
    refine ContinuousAt.div (by fun_prop) ?_ (by positivity)
    exact (continuous_const.add (Real.continuous_sqrt.comp (by fun_prop))).continuousAt
  have hg1 : g 1 = 2 := by simp only [g]; norm_num
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 hg ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / δ)
  refine ⟨max 63 m, fun P Δ a hn h hact ha hmin hc => ?_⟩
  have hΔ2 := sq_le_of_sixtythree h hact hc (le_of_max_le_left hn)
  have h1 := shortest_lt_of_counterexample h hΔ2 hact ha hmin hc
  have hΔ0 : 0 < Δ - 1 := by linarith [h.one_lt]
  rw [lower_end_eq (by linarith)] at h1
  refine h1.trans_le (mul_le_mul_of_nonneg_right ?_ hΔ0.le)
  have h2 := card_mul_gap_le h hact hc
  have hΔ : Δ ≤ 1.2 := le_of_sq_le_sq (by linarith) (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right Real.pi_lt_d4.le (by linarith : 0 ≤ Δ + 1)
  have h4 : (m : ℝ) ≤ P.card := by exact_mod_cast le_of_max_le_right hn
  have h5 : Δ - 1 < δ := by
    have h6 := mul_lt_mul_of_pos_right (hm.trans_le h4) hΔ0
    have h7 : 8 / δ * (Δ - 1) < 8 := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hδ] at h7
    linarith
  have h8 := hgδ (x := Δ) (by rw [Real.dist_eq, abs_of_pos hΔ0]; exact h5)
  rw [hg1, Real.dist_eq] at h8
  have := (abs_lt.1 h8).2
  simp only [g] at this
  linarith

end

end Erdos132RareDistances
