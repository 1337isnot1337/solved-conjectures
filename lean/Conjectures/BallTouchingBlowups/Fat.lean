import Conjectures.BallTouchingBlowups.Class
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Intersection graphs of fat convex bodies

`hasCuts_fatGraph` is Lemma 1 of the written proof.
-/

namespace BallTouchingBlowups

open Real MeasureTheory Metric
open scoped Classical ENNReal

universe u

/-- The Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The set `A` is an `α`-fat convex body: it is compact and convex, it has nonempty interior, and it
contains a ball whose radius is the diameter of `A` divided by `α`. -/
def Fat {d : ℕ} (α : ℝ) (A : Set (Space d)) : Prop :=
  IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty ∧ ∃ x, closedBall x (diam A / α) ⊆ A

/-- The graph `G` is the intersection graph of a finite family `O` of `α`-fat convex bodies, and no
point is in the interior of more than `k` of them. -/
def FatGraph (d k : ℕ) (α : ℝ) (V : Type u) (G : SimpleGraph V) : Prop :=
  Finite V ∧ ∃ O : V → Set (Space d), (∀ v, Fat α (O v)) ∧
    (∀ x, {v | x ∈ interior (O v)}.encard ≤ k) ∧ ∀ u v, G.Adj u v ↔ u ≠ v ∧ (O u ∩ O v).Nonempty

variable {d : ℕ} {α : ℝ}

lemma Fat.diam_pos (hd : 1 ≤ d) {A : Set (Space d)} (h : Fat α A) : 0 < diam A := by
  obtain ⟨y, hy⟩ := h.2.2.1
  obtain ⟨r, hr, hr2⟩ := Metric.isOpen_iff.1 isOpen_interior y hy
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨e, he⟩ := exists_norm_eq (Space d) (by positivity : 0 ≤ r / 2)
  have h1 : y + e ∈ A := interior_subset (hr2 (by rw [mem_ball, dist_self_add_left, he]; linarith))
  have h2 := dist_le_diam_of_mem h.1.isBounded h1 (interior_subset hy)
  rw [dist_self_add_left, he] at h2
  linarith

/-- The remark at the beginning of the proof of Lemma 1: near every point `x` of a fat body there is a
ball of a given size in the interior. -/
lemma Fat.exists_ball (hα : 0 < α) {A : Set (Space d)} (h : Fat α A) {x : Space d} (hx : x ∈ A)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ diam A) :
    ∃ c, ball c (δ / α) ⊆ interior A ∧ ball c (δ / α) ⊆ closedBall x δ := by
  obtain ⟨z, hz⟩ := h.2.2.2
  have hD : 0 < diam A := hδ.trans_le hδ2
  set t := δ / diam A with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hD).2 hδ2
  have key : ∀ w ∈ ball (x + t • (z - x)) (δ / α), w ∈ A ∧ dist w x ≤ δ := by
    intro w hw
    set y := x + t⁻¹ • (w - x) with hy
    have hw2 : w = x + t • (y - x) := by
      rw [hy, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
    have hyA : y ∈ A := by
      refine hz ?_
      have h1 : dist w (x + t • (z - x)) = t * dist y z := by
        rw [hw2, dist_add_left, dist_smul₀, dist_sub_right, Real.norm_of_nonneg ht0.le]
      rw [mem_ball, h1] at hw
      rw [mem_closedBall]
      refine le_of_mul_le_mul_left (hw.le.trans (le_of_eq ?_)) ht0
      rw [ht]; field_simp
    refine ⟨?_, ?_⟩
    · rw [hw2]
      exact h.2.1.add_smul_sub_mem hx hyA ⟨ht0.le, ht1⟩
    · rw [hw2, dist_self_add_left, norm_smul, ← dist_eq_norm, Real.norm_of_nonneg ht0.le]
      calc t * dist y x ≤ t * diam A :=
            mul_le_mul_of_nonneg_left (dist_le_diam_of_mem h.1.isBounded hyA hx) ht0.le
        _ = δ := by rw [ht]; field_simp
  exact ⟨x + t • (z - x), interior_maximal (fun w hw => (key w hw).1) isOpen_ball,
    fun w hw => (key w hw).2⟩

/-- Volumes are compared. If open balls are contained in a large ball and no point is in more than `k`
of them, then the sum of the powers of the radii is bounded. -/
lemma sum_pow_le {ι : Type*} (S : Finset ι) (c : ι → Space d) (ρ : ι → ℝ) (hρ : ∀ i ∈ S, 0 < ρ i)
    {k : ℕ} (hk : ∀ x, (S.filter fun i => x ∈ ball (c i) (ρ i)).card ≤ k) {y : Space d} {R : ℝ}
    (hR : 0 < R) (h : ∀ i ∈ S, ball (c i) (ρ i) ⊆ closedBall y R) :
    ∑ i ∈ S, ρ i ^ d ≤ k * R ^ d := by
  set β := volume (ball (0 : Space d) 1) with hβ
  have hβ0 : β ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hβ1 : β ≠ ∞ := measure_ball_lt_top.ne
  have hv : ∀ i ∈ S, volume (ball (c i) (ρ i)) = ENNReal.ofReal (ρ i ^ d) * β := fun i hi => by
    rw [Measure.addHaar_ball_of_pos _ _ (hρ i hi), finrank_euclideanSpace_fin]
  have hv2 : volume (closedBall y R) = ENNReal.ofReal (R ^ d) * β := by
    rw [Measure.addHaar_closedBall _ _ hR.le, finrank_euclideanSpace_fin]
  have h1 : ∑ i ∈ S, volume (ball (c i) (ρ i)) ≤ k * volume (closedBall y R) := by
    calc ∑ i ∈ S, volume (ball (c i) (ρ i)) =
          ∑ i ∈ S, ∫⁻ x, (ball (c i) (ρ i)).indicator 1 x :=
          Finset.sum_congr rfl fun i _ => (lintegral_indicator_one measurableSet_ball).symm
      _ = ∫⁻ x, ∑ i ∈ S, (ball (c i) (ρ i)).indicator 1 x :=
          (lintegral_finsetSum _ fun i _ => measurable_one.indicator measurableSet_ball).symm
      _ ≤ ∫⁻ x, k * (closedBall y R).indicator 1 x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ closedBall y R
          · simp only [Set.indicator_apply, Pi.one_apply, hx, ite_true, mul_one, Finset.sum_boole]
            exact_mod_cast hk x
          · refine (Finset.sum_eq_zero fun i hi => ?_).trans_le zero_le
            exact Set.indicator_of_notMem (fun h2 => hx (h i hi h2)) _
      _ = k * volume (closedBall y R) := by
          rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_closedBall),
            lintegral_indicator_one measurableSet_closedBall]
  rw [Finset.sum_congr rfl hv, ← Finset.sum_mul, hv2, ← mul_assoc,
    ENNReal.mul_le_mul_iff_left hβ0 hβ1, ← ENNReal.ofReal_sum_of_nonneg fun i hi =>
      pow_nonneg (hρ i hi).le _, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1

/-- The balls in the interiors of the bodies. -/
lemma sum_pow_le_of_fat {V : Type u} [Fintype V] {O : V → Set (Space d)} {k : ℕ} (hα : 0 < α)
    (hO : ∀ v, Fat α (O v)) (hk : ∀ x, (Finset.univ.filter fun v => x ∈ interior (O v)).card ≤ k)
    (S : Finset V) (x : V → Space d) (δ : V → ℝ)
    (hS : ∀ v ∈ S, x v ∈ O v ∧ 0 < δ v ∧ δ v ≤ diam (O v)) {y : Space d} {R : ℝ} (hR : 0 < R)
    (h : ∀ v ∈ S, dist (x v) y + δ v ≤ R) : ∑ v ∈ S, δ v ^ d ≤ k * (α * R) ^ d := by
  have h1 : ∀ v, ∃ c, v ∈ S → ball c (δ v / α) ⊆ interior (O v) ∧
      ball c (δ v / α) ⊆ closedBall (x v) (δ v) := by
    intro v
    by_cases hv : v ∈ S
    · obtain ⟨c, hc⟩ := (hO v).exists_ball hα (hS v hv).1 (hS v hv).2.1 (hS v hv).2.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose c hc using h1
  have h2 := sum_pow_le S c (fun v => δ v / α) (fun v hv => div_pos (hS v hv).2.1 hα) (k := k)
    (fun z => le_trans (Finset.card_le_card fun v hv => ?_) (hk z)) hR
    (fun v hv => ((hc v hv).2.trans (closedBall_subset_closedBall' (by linarith [h v hv]))))
  · simp only [div_pow, ← Finset.sum_div] at h2
    rw [div_le_iff₀ (by positivity)] at h2
    rw [mul_pow]; linarith
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ v, (hc v h3).1 h4⟩

/-- The bound for the number of edges. -/
lemma edges_le_of_fat {V : Type u} [Fintype V] {G : SimpleGraph V} {O : V → Set (Space d)} {k : ℕ}
    (hd : 1 ≤ d) (hα : 0 < α) (hO : ∀ v, Fat α (O v))
    (hk : ∀ x, (Finset.univ.filter fun v => x ∈ interior (O v)).card ≤ k)
    (hG : ∀ u v, G.Adj u v → (O u ∩ O v).Nonempty) :
    (G.edgeSet.ncard : ℝ) ≤ k * (2 * α) ^ d * Fintype.card V := by
  let N : V → Finset V := fun v => Finset.univ.filter fun u => G.Adj v u ∧ diam (O v) ≤ diam (O u)
  have h1 : ∀ v, ((N v).card : ℝ) ≤ k * (2 * α) ^ d := by
    intro v
    have hD := (hO v).diam_pos hd
    have hN : ∀ u, ∃ x, u ∈ N v → x ∈ O v ∧ x ∈ O u := by
      intro u
      by_cases hu : u ∈ N v
      · obtain ⟨x, hx⟩ := hG v u (Finset.mem_filter.1 hu).2.1
        exact ⟨x, fun _ => hx⟩
      · exact ⟨0, fun h => absurd h hu⟩
    choose x hx using hN
    obtain ⟨y, hy⟩ := (hO v).2.2.1
    have h2 := sum_pow_le_of_fat hα hO hk (N v) x (fun _ => diam (O v))
      (fun u hu => ⟨(hx u hu).2, hD, (Finset.mem_filter.1 hu).2.2⟩) (y := y)
      (by positivity : 0 < 2 * diam (O v)) (fun u hu => by
        linarith [dist_le_diam_of_mem (hO v).1.isBounded (hx u hu).1 (interior_subset hy)])
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    refine le_of_mul_le_mul_right (h2.trans (le_of_eq ?_)) (pow_pos hD d)
    rw [mul_assoc, ← mul_pow]; ring_nf
  have h2 : G.edgeSet ⊆ ((Finset.univ.biUnion fun v => (N v).image fun u => s(v, u) :
      Finset (Sym2 V)) : Set (Sym2 V)) := by
    intro e
    induction e with
    | h u v =>
      intro h
      have h : G.Adj u v := h
      simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image, Set.mem_image]
      rcases le_total (diam (O u)) (diam (O v)) with h3 | h3
      · exact ⟨u, Finset.mem_coe.2 (Finset.mem_univ _), v, by simp [N, h, h3], rfl⟩
      · exact ⟨v, Finset.mem_coe.2 (Finset.mem_univ _), u, by simp [N, h.symm, h3], Sym2.eq_swap⟩
  have h3 := Set.ncard_le_ncard h2 (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h3
  have h4 : (G.edgeSet.ncard : ℝ) ≤ ∑ v, ((N v).card : ℝ) := by
    exact_mod_cast h3.trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun v _ => Finset.card_image_le))
  refine h4.trans ((Finset.sum_le_sum fun v _ => h1 v).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- There is a ball that contains points of large measure, although no smaller ball of 3/4 of its
radius does. It takes the place of the smallest ball in the written proof. -/
lemma exists_radius {V : Type u} [Fintype V] (z : V → Space d) (ν : V → ℝ) {k : ℕ} {q : ℝ}
    (hν : ∀ v, 0 ≤ ν v) (hz : ∀ x, (Finset.univ.filter fun v => z v = x).card ≤ k)
    (hq : ∀ v, k * ν v < q) (hq0 : 0 < q) (hq1 : q ≤ ∑ v, ν v) :
    ∃ (r : ℝ) (c : Space d), 0 < r ∧ q ≤ ∑ v with z v ∈ closedBall c r, ν v ∧
      ∀ y, ∑ v with z v ∈ closedBall y (3 / 4 * r), ν v < q := by
  let M : ℝ → Prop := fun r => ∃ c, q ≤ ∑ v with z v ∈ closedBall c r, ν v
  -- a small ball contains at most one of the points
  obtain ⟨r₀, hr₀, hr₀2⟩ : ∃ r₀ > 0, ∀ u v, z u ≠ z v → 2 * r₀ < dist (z u) (z v) := by
    have h1 : ∀ p : V × V, ∃ r > 0, z p.1 ≠ z p.2 → 2 * r < dist (z p.1) (z p.2) := by
      intro p
      by_cases h : z p.1 = z p.2
      · exact ⟨1, one_pos, fun h2 => absurd h h2⟩
      · have := dist_pos.2 h
        exact ⟨dist (z p.1) (z p.2) / 4, by positivity, fun _ => by linarith⟩
    choose r hr hr2 using h1
    obtain ⟨r₀, h2, h3⟩ : ∃ r₀ > 0, ∀ p ∈ (Finset.univ : Finset (V × V)), r₀ ≤ r p := by
      rcases (Finset.univ : Finset (V × V)).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, by simp [h]⟩
      · obtain ⟨p, -, hp⟩ := Finset.exists_min_image _ r h
        exact ⟨r p, hr p, hp⟩
    exact ⟨r₀, h2, fun u v h => by linarith [hr2 (u, v) h, h3 (u, v) (Finset.mem_univ _)]⟩
  have hsmall : ∀ r ≤ r₀, ¬ M r := by
    rintro r hr ⟨c, hc⟩
    rcases (Finset.univ.filter fun v => z v ∈ closedBall c r).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · rw [h, Finset.sum_empty] at hc; linarith
    have h1 : ∀ v ∈ Finset.univ.filter fun v => z v ∈ closedBall c r, z v = z u := by
      intro v hv
      by_contra hne
      have h2 := hr₀2 v u hne
      have h3 := (Finset.mem_filter.1 hv).2
      have h4 := (Finset.mem_filter.1 hu).2
      rw [mem_closedBall] at h3 h4
      linarith [dist_triangle_right (z v) (z u) c]
    set S := Finset.univ.filter fun v => z v ∈ closedBall c r with hS
    obtain ⟨w, hw, hw2⟩ := S.exists_max_image ν ⟨u, hu⟩
    have h2 := Finset.sum_le_card_nsmul S ν (ν w) hw2
    have h3 : (S.card : ℝ) ≤ k := by
      refine Nat.cast_le.2 (le_trans (Finset.card_le_card fun v hv => ?_) (hz (z u)))
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 v hv⟩
    rw [nsmul_eq_mul] at h2
    linarith [mul_le_mul_of_nonneg_right h3 (hν w), hq w]
  have hlarge : ∃ R > 0, M R := by
    obtain ⟨R, hR⟩ := (Set.finite_range z).isBounded.subset_closedBall 0
    refine ⟨max R 1, by positivity, 0, hq1.trans (le_of_eq ?_)⟩
    rw [Finset.filter_true_of_mem]
    exact fun v _ => closedBall_subset_closedBall (le_max_left _ _) (hR ⟨v, rfl⟩)
  obtain ⟨R, hR, hMR⟩ := hlarge
  have hex : ∃ j : ℕ, ¬ M (R * (3 / 4) ^ j) := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hr₀ hR) (by norm_num : (3 / 4 : ℝ) < 1)
    refine ⟨j, hsmall _ ?_⟩
    rw [lt_div_iff₀ hR] at hj; linarith
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have := Nat.find_spec hex
    rw [h, pow_zero, mul_one] at this
    exact this hMR
  have h1 : M (R * (3 / 4) ^ j) := not_not.1 (Nat.find_min hex (by omega))
  have h2 := Nat.find_spec hex
  rw [hj] at h2
  obtain ⟨c, hc⟩ := h1
  refine ⟨R * (3 / 4) ^ j, c, by positivity, hc, fun y => not_le.1 fun h => h2 ⟨y, ?_⟩⟩
  rwa [pow_succ, show R * ((3 / 4) ^ j * (3 / 4)) = 3 / 4 * (R * (3 / 4) ^ j) by ring]

lemma sum_biUnion_le_sum {ι β : Type*} (t : Finset ι) (s : ι → Finset β) {f : β → ℝ}
    (hf : ∀ b, 0 ≤ f b) : ∑ b ∈ t.biUnion s, f b ≤ ∑ i ∈ t, ∑ b ∈ s i, f b := by
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have := Finset.sum_union_inter (s₁ := s a) (s₂ := t.biUnion s) (f := f)
    have := Finset.sum_nonneg fun b (_ : b ∈ s a ∩ t.biUnion s) => hf b
    linarith

/-- The function that maps distances to the interval `[0,1]`. -/
noncomputable def ramp (x : ℝ) : ℝ := min 1 (max 0 (4 * x - 5))

lemma ramp_sub_le {x y : ℝ} : ramp x - ramp y ≤ 4 * |x - y| := by
  have h1 := le_abs_self (x - y)
  have h2 := abs_nonneg (x - y)
  unfold ramp
  rcases min_cases 1 (max 0 (4 * x - 5)) with h | h <;>
    rcases min_cases 1 (max 0 (4 * y - 5)) with h' | h' <;>
    rcases max_cases 0 (4 * x - 5) with h3 | h3 <;>
    rcases max_cases 0 (4 * y - 5) with h4 | h4 <;> linarith

/-- Property (P) for the intersection graphs of fat convex bodies. The finite set `t` comes from a
covering of a ball of radius `3/2` by balls of radius `3/4`. -/
lemma propertyP_of_fat {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    {O : V → Set (Space d)} {k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hα : 0 < α) (hO : ∀ v, Fat α (O v))
    (hk : ∀ x, (Finset.univ.filter fun v => x ∈ interior (O v)).card ≤ k)
    (hG : ∀ u v, G.Adj u v → (O u ∩ O v).Nonempty) {t : Finset (Space d)}
    (ht : closedBall 0 (3 / 2) ⊆ ⋃ y ∈ t, closedBall y (3 / 4)) :
    PropertyP G d (10 * α * (k : ℝ) ^ (1 / (d : ℝ))) (k * (t.card + 1)) (1 / (t.card + 1)) := by
  intro ν hν hν2
  set T := ∑ v, ν v with hT
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hN : (0 : ℝ) < t.card + 1 := by positivity
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hT0 : 0 < T := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have h1 := (hν v).trans_lt (hν2 v)
    by_contra h
    exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)))
  -- the centres of balls in the bodies
  choose z hz using fun v => (hO v).2.2.2
  have hzO : ∀ v, z v ∈ interior (O v) := fun v =>
    interior_maximal (ball_subset_closedBall.trans (hz v)) isOpen_ball
      (mem_ball_self (div_pos ((hO v).diam_pos hd) hα))
  obtain ⟨r, c, hr, hr1, hr2⟩ := exists_radius z ν (k := k) (q := 1 / (t.card + 1) * T) hν
    (fun x => le_trans (Finset.card_le_card fun v hv => Finset.mem_filter.2
      ⟨Finset.mem_univ v, (Finset.mem_filter.1 hv).2 ▸ hzO v⟩) (hk x))
    (fun v => by
      have := hν2 v
      rw [lt_div_iff₀ (by positivity)] at this
      rw [one_div_mul_eq_div, lt_div_iff₀ hN]
      linarith) (by positivity) (by
      rw [one_div_mul_eq_div, div_le_iff₀ hN]
      nlinarith [(Nat.cast_nonneg t.card : (0 : ℝ) ≤ t.card)])
  -- the ball that is larger by one half
  have hbig : ∑ v with z v ∈ closedBall c (3 / 2 * r), ν v ≤ t.card * (1 / (t.card + 1) * T) := by
    have h1 : (Finset.univ.filter fun v => z v ∈ closedBall c (3 / 2 * r)) ⊆
        t.biUnion fun y => Finset.univ.filter fun v => z v ∈ closedBall (c + r • y) (3 / 4 * r) := by
      intro v hv
      have hv := (Finset.mem_filter.1 hv).2
      have h2 : r⁻¹ • (z v - c) ∈ closedBall (0 : Space d) (3 / 2) := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
          ← dist_eq_norm, inv_mul_le_iff₀ hr]
        rw [mem_closedBall] at hv; linarith
      obtain ⟨y, hy, h3⟩ := Set.mem_iUnion₂.1 (ht h2)
      refine Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩⟩
      have h4 : z v = c + r • (r⁻¹ • (z v - c)) := by
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]; abel
      rw [h4, mem_closedBall, dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]
      rw [mem_closedBall] at h3
      nlinarith
    refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun v _ _ => hν v).trans ?_
    refine (sum_biUnion_le_sum _ _ hν).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun y _ => (hr2 _).le).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]
  -- the intervals
  let F : Space d → ℝ := fun y => ramp (dist y c / r)
  have hF : Continuous F := by unfold F ramp; fun_prop
  have hF0 : ∀ y, 0 ≤ F y ∧ F y ≤ 1 := fun y =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hint : ∀ v, ∃ a b : ℝ, F '' O v = Set.Icc a b := fun v =>
    ⟨_, _, eq_Icc_of_connected_compact (((hO v).2.1.isConnected
      ((hO v).2.2.1.mono interior_subset)).image F hF.continuousOn) ((hO v).1.image hF)⟩
  choose a b hab using hint
  have hle : ∀ v, a v ≤ b v := fun v => by
    rw [← Set.nonempty_Icc, ← hab v]
    exact ((hO v).2.2.1.mono interior_subset).image F
  have hmem : ∀ v, ∀ y ∈ O v, F y ∈ Set.Icc (a v) (b v) := fun v y hy => by
    rw [← hab v]; exact ⟨y, hy, rfl⟩
  have hA : ∀ v, ∃ y ∈ O v, F y = a v := fun v => by
    have : a v ∈ F '' O v := by rw [hab v]; exact Set.left_mem_Icc.2 (hle v)
    exact this
  have hB : ∀ v, ∃ y ∈ O v, F y = b v := fun v => by
    have : b v ∈ F '' O v := by rw [hab v]; exact Set.right_mem_Icc.2 (hle v)
    exact this
  have h01 : ∀ v, 0 ≤ a v ∧ b v ≤ 1 := fun v => by
    obtain ⟨y, -, hy⟩ := hA v
    obtain ⟨x, -, hx⟩ := hB v
    exact ⟨hy ▸ (hF0 y).1, hx ▸ (hF0 x).2⟩
  refine ⟨a, b, fun v => ⟨(h01 v).1, hle v, (h01 v).2⟩, fun u v huv => ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := hG u v huv
    exact ⟨F y, hmem u y hy1, hmem v y hy2⟩
  · -- the sum of the powers of the lengths
    set δ : V → ℝ := fun v => min (diam (O v)) r with hδ
    have hδ0 : ∀ v, 0 < δ v := fun v => lt_min ((hO v).diam_pos hd) hr
    have hlen : ∀ v, b v - a v ≤ 4 / r * δ v := by
      intro v
      obtain ⟨y, hy1, hy2⟩ := hA v
      obtain ⟨x, hx1, hx2⟩ := hB v
      rcases min_cases (diam (O v)) r with ⟨h, -⟩ | ⟨h, -⟩
      · have h1 : b v - a v ≤ 4 * |dist x c / r - dist y c / r| := by
          rw [← hy2, ← hx2]; exact ramp_sub_le
        have h2 : |dist x c / r - dist y c / r| ≤ diam (O v) / r := by
          rw [← sub_div, abs_div, abs_of_pos hr]
          exact div_le_div_of_nonneg_right ((abs_dist_sub_le x y c).trans
            (dist_le_diam_of_mem (hO v).1.isBounded hx1 hy1)) hr.le
        rw [show δ v = diam (O v) from h]
        calc _ ≤ 4 * (diam (O v) / r) := h1.trans (by linarith)
          _ = _ := by ring
      · rw [show δ v = r from h, div_mul_cancel₀ _ hr.ne']
        linarith [(h01 v).1, (h01 v).2]
    set S := Finset.univ.filter fun v => a v < b v with hS
    have h1 : ∀ v, ∃ x, v ∈ S → x ∈ O v ∧ dist x c ≤ 3 / 2 * r := by
      intro v
      obtain ⟨y, hy1, hy2⟩ := hA v
      refine ⟨y, fun hv => ⟨hy1, ?_⟩⟩
      by_contra h
      have h2 : 3 / 2 < dist y c / r := by rw [lt_div_iff₀ hr]; exact not_le.1 h
      have h3 : F y = 1 := by
        change min 1 (max 0 (4 * (dist y c / r) - 5)) = 1
        exact min_eq_left (le_max_of_le_right (by linarith))
      have h4 := (Finset.mem_filter.1 hv).2
      linarith [(h01 v).2]
    choose x hx using h1
    have h2 := sum_pow_le_of_fat hα hO hk S x δ
      (fun v hv => ⟨(hx v hv).1, hδ0 v, min_le_left _ _⟩) (y := c)
      (by positivity : 0 < 5 / 2 * r) (fun v hv => by
        linarith [(hx v hv).2, (min_le_right _ _ : δ v ≤ r)])
    have h3 : ∑ v, (b v - a v) ^ (d : ℝ) = ∑ v ∈ S, (b v - a v) ^ d := by
      simp only [rpow_natCast]
      refine (Finset.sum_filter_of_ne fun v _ hv => ?_).symm
      refine lt_of_le_of_ne (hle v) fun h => hv ?_
      rw [h, sub_self, zero_pow (by omega)]
    have h4 : (10 * α * (k : ℝ) ^ (1 / (d : ℝ))) ^ (d : ℝ) = (10 * α) ^ d * k := by
      rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hk0.le, one_div_mul_cancel hd0,
        rpow_one, rpow_natCast]
    rw [h3, h4]
    calc ∑ v ∈ S, (b v - a v) ^ d ≤ ∑ v ∈ S, (4 / r) ^ d * δ v ^ d := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (sub_nonneg.2 (hle v)) (hlen v) d
      _ ≤ (4 / r) ^ d * (k * (α * (5 / 2 * r)) ^ d) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (10 * α) ^ d * k := by
          rw [mul_left_comm, ← mul_pow, show 4 / r * (α * (5 / 2 * r)) = 10 * α by field_simp; ring]
          ring
  · refine hr1.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hν v)
    have h1 := (Finset.mem_filter.1 hv).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩
    have h2 : F (z v) = 0 := by
      have : dist (z v) c / r ≤ 1 := (div_le_one hr).2 h1
      change min 1 (max 0 (4 * (dist (z v) c / r) - 5)) = 0
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    rw [← h2]
    exact hmem v _ (interior_subset (hzO v))
  · have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v => z v ∈ closedBall c (3 / 2 * r)) ν
    have h2 : t.card * (1 / (t.card + 1) * T) + 1 / (t.card + 1) * T = T := by field_simp
    have h3 : 1 / (t.card + 1) * T ≤ ∑ v with ¬ z v ∈ closedBall c (3 / 2 * r), ν v := by linarith
    refine h3.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) fun v _ _ => hν v)
    have h1 : 3 / 2 * r < dist (z v) c := not_le.1 (Finset.mem_filter.1 hv).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩
    have h2 : F (z v) = 1 := by
      have : 3 / 2 < dist (z v) c / r := (lt_div_iff₀ hr).2 h1
      change min 1 (max 0 (4 * (dist (z v) c / r) - 5)) = 1
      exact min_eq_left (le_max_of_le_right (by linarith))
    rw [← h2]
    exact hmem v _ (interior_subset (hzO v))

/-- **Lemma 1** of the written proof. The intersection graphs of the finite families of `α`-fat convex
bodies of ply at most `k` have cuts of exponent `d`. -/
theorem hasCuts_fatGraph (d k : ℕ) (α : ℝ) (hd : 2 ≤ d) (hk : 1 ≤ k) (ha : 2 ≤ α) :
    HasCuts.{u} (FatGraph d k α) d := by
  have hα : 0 < α := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcard : ∀ {V : Type u} [Fintype V] {O : V → Set (Space d)},
      (∀ x, {v | x ∈ interior (O v)}.encard ≤ k) →
      ∀ x, (Finset.univ.filter fun v => x ∈ interior (O v)).card ≤ k := by
    intro V _ O h x
    have h1 := h x
    rw [← Finset.coe_filter_univ, Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1
  refine ⟨?_, ⟨2 * (k * (2 * α) ^ d), ?_, ?_⟩, ?_⟩
  · rintro V G ⟨hV, O, h1, h2, h3⟩ s
    refine ⟨inferInstance, fun v => O v, fun v => h1 v, fun x => ?_, fun u v => ?_⟩
    · refine le_trans ?_ (h2 x)
      exact Set.encard_le_encard_of_injOn (f := Subtype.val) (fun v hv => hv)
        Subtype.val_injective.injOn
    · rw [SimpleGraph.comap_adj, Function.Embedding.subtype_apply, Function.Embedding.subtype_apply,
        h3, Ne, Ne, Subtype.ext_iff]
  · have : 1 ≤ (2 * α) ^ d := one_le_pow₀ (by linarith)
    nlinarith
  · rintro V _ G ⟨-, O, h1, h2, h3⟩
    refine (edges_le_of_fat (by omega) hα h1 (hcard h2) fun u v h => ((h3 u v).1 h).2).trans
      (le_of_eq (by ring))
  · obtain ⟨t, -, ht, ht2⟩ := (isCompact_closedBall (0 : Space d) (3 / 2)).finite_cover_balls
      (by norm_num : (0 : ℝ) < 3 / 4)
    lift t to Finset (Space d) using ht
    have ht3 : closedBall (0 : Space d) (3 / 2) ⊆ ⋃ y ∈ t, closedBall y (3 / 4) :=
      ht2.trans (Set.iUnion₂_mono fun y _ => ball_subset_closedBall)
    have ht4 : (1 : ℝ) ≤ t.card := by
      obtain ⟨y, hy, -⟩ := Set.mem_iUnion₂.1
        (ht3 (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 3 / 2)))
      exact_mod_cast Finset.card_pos.2 ⟨y, hy⟩
    refine ⟨10 * α * (k : ℝ) ^ (1 / (d : ℝ)), k * (t.card + 1), 1 / (t.card + 1), ?_, by nlinarith, by positivity,
      one_div_le_one_div_of_le two_pos (by linarith), ?_⟩
    rotate_left
    · rintro V _ _ G ⟨-, O, h1, h2, h3⟩
      exact propertyP_of_fat (by omega) hk hα h1 (hcard h2) (fun u v h => ((h3 u v).1 h).2) ht3
    · have : 1 ≤ (k : ℝ) ^ (1 / (d : ℝ)) := one_le_rpow hk1 (by positivity)
      nlinarith

end BallTouchingBlowups
