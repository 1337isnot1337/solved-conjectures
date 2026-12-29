import Conjectures.ErdosBalogDistinctCircumradii.Basic
import Conjectures.ErdosBalogDistinctCircumradii.PoorPairs

/-!
# A line or a circle with a positive proportion of the points

Inversion about each point turns the circles through it into lines. If no line and no circle is
rich, the points determine at least a constant times `n ^ 3` different circles. A set with
`O(n)` radii then contradicts the subquadratic bound for unit circles through three points.
-/

namespace ErdosBalogDistinctCircumradii

open Finset

noncomputable section

open Classical in
/-- Centers of the circles of radius `r` through at least three points of `P`. -/
def richCenters (P : Finset ℂ) (r : ℝ) : Set ℂ :=
  {c | 3 ≤ (P.filter fun z => dist z c = r).card}

/-- The number of distinct unit circles through at least three points of `P`. The set of centers
is finite, see `richCenters_finite`. -/
def unitCircleCount (P : Finset ℂ) : ℕ := (richCenters P 1).ncard

/-- The unrestricted solution of Erdős Problem 104, as an explicit hypothesis. The maximum number
`U(n)` of distinct unit circles through at least three of `n` points of the plane is `o(n ^ 2)`. -/
def UnitCircleBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card →
    (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2

theorem det_ne_zero_of_dist {x y z c : ℂ} {r : ℝ} (hx : dist x c = r) (hy : dist y c = r)
    (hz : dist z c = r) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : det x y z ≠ 0 := by
  have hs : EuclideanGeometry.Cospherical ({x, y, z} : Set ℂ) := by
    refine ⟨c, r, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have h := hs.affineIndependent_of_ne hxy hxz hyz
  rw [affineIndependent_iff_not_collinear_set, collinear_iff] at h
  exact h

theorem mem_radii_of_dist {P : Finset ℂ} {x y z c : ℂ} {r : ℝ} (hr : 0 < r) (hxP : x ∈ P)
    (hyP : y ∈ P) (hzP : z ∈ P) (hx : dist x c = r) (hy : dist y c = r) (hz : dist z c = r)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : r ∈ radii P :=
  mem_radii.mpr ⟨hr, x, hxP, y, hyP, z, hzP, det_ne_zero_of_dist hx hy hz hxy hxz hyz,
    c, hx, hy, hz⟩

theorem richCenters_finite (P : Finset ℂ) (r : ℝ) : (richCenters P r).Finite := by
  classical
  let f : ℂ × ℂ × ℂ → ℂ := fun t =>
    if h : ∃ c : ℂ, dist t.1 c = r ∧ dist t.2.1 c = r ∧ dist t.2.2 c = r then h.choose else 0
  refine ((P ×ˢ P ×ˢ P).image f).finite_toSet.subset ?_
  intro c hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp (show 2 < _ from hc)
  rw [mem_filter] at hx hy hz
  have hex : ∃ c : ℂ, dist x c = r ∧ dist y c = r ∧ dist z c = r := ⟨c, hx.2, hy.2, hz.2⟩
  rw [mem_coe, mem_image]
  refine ⟨(x, y, z), by simp [hx.1, hy.1, hz.1], ?_⟩
  have : f (x, y, z) = hex.choose := dite_eq_left hex
  rw [this]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact center_unique (det_ne_zero_of_dist hx.2 hy.2 hz.2 hxy hxz hyz) h1 h2 h3 hx.2 hy.2 hz.2

/-- Scaling by `1 / r` turns circles of radius `r` into unit circles. -/
theorem richCenters_le {P : Finset ℂ} {r : ℝ} (hr : 0 < r) {ε : ℝ} {N : ℕ}
    (h : ∀ P : Finset ℂ, N ≤ P.card → (unitCircleCount P : ℝ) ≤ ε * (P.card : ℝ) ^ 2)
    (hN : N ≤ P.card) : ((richCenters P r).ncard : ℝ) ≤ ε * (P.card : ℝ) ^ 2 := by
  classical
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hinj : Function.Injective fun z : ℂ => z / r := fun a b hab => by
    simpa [hr'] using hab
  have hcard : (P.image fun z => z / (r : ℂ)).card = P.card := card_image_of_injective _ hinj
  have h1 := h (P.image fun z => z / (r : ℂ)) (by rw [hcard]; exact hN)
  rw [hcard] at h1
  refine le_trans ?_ h1
  have hdist : ∀ z c : ℂ, dist (z / r) (c / r) = dist z c / r := by
    intro z c
    rw [Complex.dist_eq, ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.dist_eq]
  have : (richCenters P r).ncard ≤ unitCircleCount (P.image fun z => z / (r : ℂ)) := by
    refine Set.ncard_le_ncard_of_injOn (fun z => z / (r : ℂ)) ?_ hinj.injOn (richCenters_finite _ _)
    intro c hc
    have hc' : 3 ≤ (P.filter fun z => dist z c = r).card := hc
    change 3 ≤ ((P.image fun z => z / (r : ℂ)).filter fun z => dist z (c / r) = 1).card
    refine hc'.trans ?_
    rw [← card_image_of_injective _ hinj]
    refine card_le_card fun w hw => ?_
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    obtain ⟨hz, hzc⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_image_of_mem _ hz, ?_⟩
    rw [hdist, hzc, div_self hr.ne']
  exact_mod_cast this

/-- Inversion about `p`, in coordinates. -/
def inv (p x : ℂ) : ℝ × ℝ :=
  ((x.re - p.re) / ((x.re - p.re) ^ 2 + (x.im - p.im) ^ 2),
    (x.im - p.im) / ((x.re - p.re) ^ 2 + (x.im - p.im) ^ 2))

theorem normSq_pos {p x : ℂ} (h : x ≠ p) : 0 < (x.re - p.re) ^ 2 + (x.im - p.im) ^ 2 := by
  rw [← dist_sq]
  exact pow_pos (dist_pos.mpr h) 2

/-- An image line pulls back to a line or a circle through the center of inversion. -/
theorem inv_line_iff {p x : ℂ} (h : x ≠ p) (A B C : ℝ) :
    A * (inv p x).1 + B * (inv p x).2 = C ↔
      A * (x.re - p.re) + B * (x.im - p.im) =
        C * ((x.re - p.re) ^ 2 + (x.im - p.im) ^ 2) := by
  have := normSq_pos h
  unfold inv
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff this.ne']

theorem inv_injOn (p : ℂ) : Set.InjOn (inv p) {p}ᶜ := by
  intro x hx y hy hxy
  have h1 := normSq_pos (show x ≠ p from hx)
  have h2 := normSq_pos (show y ≠ p from hy)
  have e1 : (inv p x).1 ^ 2 + (inv p x).2 ^ 2 =
      ((x.re - p.re) ^ 2 + (x.im - p.im) ^ 2)⁻¹ := by unfold inv; field_simp
  have e2 : (inv p y).1 ^ 2 + (inv p y).2 ^ 2 =
      ((y.re - p.re) ^ 2 + (y.im - p.im) ^ 2)⁻¹ := by unfold inv; field_simp
  rw [hxy, e2, inv_inj] at e1
  have a1 := congrArg Prod.fst hxy
  have a2 := congrArg Prod.snd hxy
  simp only [inv] at a1 a2
  rw [e1, div_left_inj' h1.ne'] at a1 a2
  exact Complex.ext (by linarith) (by linarith)

open Classical in
/-- No line and no circle contains `n / 2000` of the points. -/
def NoRichCurve (P : Finset ℂ) : Prop :=
  (∀ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0) →
    2000 * (P.filter fun z => A * z.re + B * z.im = C).card < P.card) ∧
  ∀ (c : ℂ) (r : ℝ), 0 < r → 2000 * (P.filter fun z => dist z c = r).card < P.card

/-- The inverted image of the other points. -/
def invSet (P : Finset ℂ) (p : ℂ) : Finset (ℝ × ℝ) := by
  classical exact (P.erase p).image (inv p)

theorem card_invSet {P : Finset ℂ} {p : ℂ} (hp : p ∈ P) : (invSet P p).card = P.card - 1 := by
  classical
  unfold invSet
  rw [card_image_of_injOn, card_erase_of_mem hp]
  exact (inv_injOn p).mono fun x hx => (mem_erase.mp hx).1

open Classical in
theorem inv_line_card {P : Finset ℂ} (h : NoRichCurve P) (p : ℂ) {A B : ℝ} (C : ℝ)
    (hAB : A ≠ 0 ∨ B ≠ 0) :
    2000 * ((invSet P p).filter fun q => A * q.1 + B * q.2 = C).card < P.card := by
  have hAB' : 0 < A ^ 2 + B ^ 2 := by
    rcases hAB with h | h
    · nlinarith [sq_nonneg B, sq_pos_of_ne_zero h]
    · nlinarith [sq_nonneg A, sq_pos_of_ne_zero h]
  by_cases hC : C = 0
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (h.1 A B (A * p.re + B * p.im) hAB)
    refine (card_le_card (t := (P.filter fun z => A * z.re + B * z.im =
      A * p.re + B * p.im).image (inv p)) fun q hq => ?_).trans card_image_le
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    obtain ⟨hxp, hx⟩ := mem_erase.mp hx
    rw [inv_line_iff hxp, hC] at he
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, by linarith⟩, rfl⟩
  · let c : ℂ := ⟨p.re + A / (2 * C), p.im + B / (2 * C)⟩
    let r : ℝ := √((A / (2 * C)) ^ 2 + (B / (2 * C)) ^ 2)
    have hrs : 0 < (A / (2 * C)) ^ 2 + (B / (2 * C)) ^ 2 := by
      have : (A / (2 * C)) ^ 2 + (B / (2 * C)) ^ 2 = (A ^ 2 + B ^ 2) / (2 * C) ^ 2 := by ring
      rw [this]; positivity
    have hr : 0 < r := Real.sqrt_pos.mpr hrs
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) (h.2 c r hr)
    refine (card_le_card (t := (P.filter fun z => dist z c = r).image (inv p))
      fun q hq => ?_).trans card_image_le
    obtain ⟨hq, he⟩ := mem_filter.mp hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    obtain ⟨hxp, hx⟩ := mem_erase.mp hx
    rw [inv_line_iff hxp] at he
    refine mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
    rw [dist_eq_iff _ _ hr.le, Real.sq_sqrt hrs.le]
    simp only [c]
    field_simp
    linear_combination (-4 * C) * he

/-- Center of the circle through `p` that inverts to the line `y = l.1 * x + l.2`. -/
def invCenter (p : ℂ) (l : ℝ × ℝ) : ℂ := ⟨p.re - l.1 / (2 * l.2), p.im + 1 / (2 * l.2)⟩

theorem inv_onLine_iff {p x : ℂ} (hx : x ≠ p) {l : ℝ × ℝ} (hl : l.2 ≠ 0) :
    (inv p x).2 = l.1 * (inv p x).1 + l.2 ↔
      dist x (invCenter p l) = dist p (invCenter p l) := by
  have h := inv_line_iff hx (-l.1) 1 l.2
  have h1 : (inv p x).2 = l.1 * (inv p x).1 + l.2 ↔
      -l.1 * (inv p x).1 + 1 * (inv p x).2 = l.2 := by constructor <;> intro h <;> linarith
  rw [h1, h, dist_eq_iff _ _ dist_nonneg, dist_sq]
  simp only [invCenter]
  constructor
  · intro h
    field_simp
    linear_combination (-4 * l.2) * h
  · intro h
    field_simp at h
    have h' : (4 * l.2) * (-l.1 * (x.re - p.re) + 1 * (x.im - p.im) -
        l.2 * ((x.re - p.re) ^ 2 + (x.im - p.im) ^ 2)) = 0 := by linear_combination -h
    have := (mul_eq_zero.mp h').resolve_left (by simpa using hl)
    linarith

open Classical in
/-- Ordered pairs whose circle through `p` contains at most `richBound` points of `P`. -/
def goodPairs (P : Finset ℂ) (p : ℂ) : Finset (ℂ × ℂ) :=
  ((P.erase p) ×ˢ (P.erase p)).filter fun q =>
    (inv p q.1).1 ≠ (inv p q.2).1 ∧ (lineThrough (inv p q.1) (inv p q.2)).2 ≠ 0 ∧
      (onLine (invSet P p) (lineThrough (inv p q.1) (inv p q.2))).card < richBound

theorem goodPairs_card {P : Finset ℂ} (h : NoRichCurve P) (hn : 2 ^ 27 ≤ P.card) {p : ℂ}
    (hp : p ∈ P) : (P.card - 1) ^ 2 ≤ 2 * ((goodPairs P p).card + richBound * (P.card - 1)) := by
  classical
  set Q := invSet P p with hQ
  have hQc : Q.card = P.card - 1 := card_invSet hp
  have h1 : Q.card ^ 2 ≤ 2 * (poorPairs Q).card := by
    refine poorPairs_card (by omega) (fun l => ?_) (fun x => ?_)
    · have := inv_line_card h p (A := -l.1) (B := 1) l.2 (Or.inr one_ne_zero)
      have e : onLine Q l = Q.filter fun q => -l.1 * q.1 + 1 * q.2 = l.2 := by
        ext q; simp only [mem_onLine, mem_filter]
        refine and_congr_right fun _ => ?_
        constructor <;> intro h <;> linarith
      rw [← e] at this; omega
    · have := inv_line_card h p (A := 1) (B := 0) x (Or.inl one_ne_zero)
      have e : (Q.filter fun z => z.1 = x) = Q.filter fun q => 1 * q.1 + 0 * q.2 = x := by
        ext q; simp
      rw [← e] at this; omega
  rw [hQc] at h1
  let Z := (poorPairs Q).filter fun q => (lineThrough q.1 q.2).2 = 0
  let G := (poorPairs Q).filter fun q => ¬ (lineThrough q.1 q.2).2 = 0
  have hsplit : Z.card + G.card = (poorPairs Q).card := card_filter_add_card_filter_not _
  have hG : G.card ≤ (goodPairs P p).card := by
    refine (card_le_card (t := (goodPairs P p).image fun q => (inv p q.1, inv p q.2))
      fun q hq => ?_).trans card_image_le
    obtain ⟨hq, hz⟩ := mem_filter.mp hq
    obtain ⟨hq, hne, hK⟩ := mem_filter.mp hq
    obtain ⟨q1, q2⟩ := q
    obtain ⟨a, b⟩ := mem_product.mp hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp a
    obtain ⟨y, hy, rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hne, hz, hK⟩, rfl⟩
  have hZ : Z.card ≤ richBound * (P.card - 1) := by
    rw [← hQc]
    refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (s := Z) (t := Q) ?_ richBound ?_
    · intro q hq
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
    · intro z hzQ
      rcases (Z.filter fun q => q.1 = z).eq_empty_or_nonempty with he | ⟨q0, hq0⟩
      · rw [he]; simp
      · have hz0 : z.1 ≠ 0 := by
          intro h0
          obtain ⟨hq, rfl⟩ := mem_filter.mp hq0
          have hl := (mem_filter.mp hq).2
          have := lineThrough_left q0.1 q0.2
          rw [h0, hl, mul_zero, add_zero] at this
          obtain ⟨x, hx, hxz⟩ := mem_image.mp hzQ
          have hN := normSq_pos (mem_erase.mp hx).1
          rw [← hxz] at this h0
          simp only [inv, div_eq_zero_iff, hN.ne', or_false] at this h0
          rw [this, h0] at hN; simp at hN
        obtain ⟨hq, hqz⟩ := mem_filter.mp hq0
        have hpoor := (mem_filter.mp (mem_filter.mp hq).1).2.2
        have hslope : ∀ q ∈ Z.filter (fun q => q.1 = z), lineThrough q.1 q.2 = (z.2 / z.1, 0) := by
          intro q hq
          obtain ⟨hqZ, rfl⟩ := mem_filter.mp hq
          have hl := (mem_filter.mp hqZ).2
          have := lineThrough_left q.1 q.2
          rw [hl, add_zero] at this
          refine Prod.ext ?_ hl
          rw [this]; field_simp
        rw [hslope q0 hq0] at hpoor
        refine le_trans ?_ hpoor.le
        refine card_le_card_of_injOn Prod.snd ?_ ?_
        · intro q hq
          have hs := hslope q hq
          obtain ⟨hq, -⟩ := mem_filter.mp hq
          obtain ⟨hq, -⟩ := mem_filter.mp hq
          obtain ⟨hq, hne, -⟩ := mem_filter.mp hq
          rw [← hs]
          exact mem_onLine.mpr ⟨(mem_product.mp hq).2, lineThrough_right hne⟩
        · intro q hq q' hq' hqq
          exact Prod.ext ((mem_filter.mp hq).2.trans (mem_filter.mp hq').2.symm) hqq
  omega

/-- A good pair gives a circle through `p` with at least three and at most `richBound` points. -/
theorem goodPairs_circle {P : Finset ℂ} {p : ℂ} (hp : p ∈ P) {q : ℂ × ℂ}
    (hq : q ∈ goodPairs P p) : ∃ c : ℂ, ∃ r ∈ radii P, c ∈ richCenters P r ∧
      dist p c = r ∧ dist q.1 c = r ∧ dist q.2 c = r ∧
      ∃ S : Finset ℂ, S.card ≤ richBound ∧ ∀ z ∈ P, dist z c = r → z ∈ S := by
  classical
  obtain ⟨hq, hne, hl, hK⟩ := mem_filter.mp hq
  obtain ⟨h1, h2⟩ := mem_product.mp hq
  obtain ⟨h1p, h1⟩ := mem_erase.mp h1
  obtain ⟨h2p, h2⟩ := mem_erase.mp h2
  set l := lineThrough (inv p q.1) (inv p q.2)
  set c := invCenter p l with hc
  have d1 : dist q.1 c = dist p c := (inv_onLine_iff h1p hl).mp (lineThrough_left _ _)
  have d2 : dist q.2 c = dist p c := (inv_onLine_iff h2p hl).mp (lineThrough_right hne)
  have h12 : q.1 ≠ q.2 := fun h => hne (by rw [h])
  have hpos : 0 < dist p c := by
    rw [dist_pos, hc]
    intro h
    have := congrArg Complex.im h
    simp only [invCenter] at this
    have h0 : 1 / (2 * l.2) = 0 := by linarith
    simp at h0
    exact hl h0
  refine ⟨c, dist p c, mem_radii_of_dist hpos hp h1 h2 rfl d1 d2 h1p.symm h2p.symm h12, ?_,
    rfl, d1, d2, insert p (((P.erase p)).filter fun x => inv p x ∈ onLine (invSet P p) l), ?_, ?_⟩
  · refine two_lt_card.mpr ⟨p, ?_, q.1, ?_, q.2, ?_, h1p.symm, h2p.symm, h12⟩ <;>
      simp [hp, h1, h2, d1, d2]
  · refine (card_insert_le _ _).trans ?_
    have : ((P.erase p).filter fun x => inv p x ∈ onLine (invSet P p) l).card ≤
        (onLine (invSet P p) l).card := by
      refine card_le_card_of_injOn (inv p) (fun x hx => (mem_filter.mp hx).2) ?_
      exact (inv_injOn p).mono fun x hx => (mem_erase.mp (mem_filter.mp hx).1).1
    omega
  · intro z hz hzd
    by_cases hzp : z = p
    · simp [hzp]
    · have hz' : z ∈ P.erase p := mem_erase.mpr ⟨hzp, hz⟩
      exact mem_insert_of_mem (mem_filter.mpr ⟨hz', mem_onLine.mpr
        ⟨mem_image_of_mem _ hz', (inv_onLine_iff hzp hl).mpr hzd⟩⟩)

/-- Section 2 of the source, with the constant `1 / 2000` in place of `1 / 2`. For fixed `B` a
large set with at most `B n` radii has a line or a circle through at least `n / 2000` points. -/
theorem exists_rich_curve (hU : UnitCircleBound) (B : ℝ) :
    ∃ N : ℕ, ∀ P : Finset ℂ, N ≤ P.card → (radiusCount P : ℝ) ≤ B * P.card → ¬ NoRichCurve P := by
  classical
  set K : ℝ := (richBound : ℝ) with hK
  have hK0 : 0 < K := by rw [hK]; norm_num [richBound]
  set B' : ℝ := max B 1 with hB'
  have hB0 : 0 < B' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨N, hN⟩ := hU (1 / (16 * K ^ 3 * B')) (by positivity)
  refine ⟨max N (2 ^ 27), fun P hP hR hno => ?_⟩
  have hPN : N ≤ P.card := (le_max_left _ _).trans hP
  have hP2 : 2 ^ 27 ≤ P.card := (le_max_right _ _).trans hP
  -- all good triples
  let T : Finset (Σ _ : ℂ, ℂ × ℂ) := P.sigma fun p => goodPairs P p
  have hch : ∀ t ∈ T, ∃ g : Σ _ : ℝ, ℂ, g.1 ∈ radii P ∧ g.2 ∈ richCenters P g.1 ∧
      dist t.1 g.2 = g.1 ∧ dist t.2.1 g.2 = g.1 ∧ dist t.2.2 g.2 = g.1 ∧
      ∃ S : Finset ℂ, S.card ≤ richBound ∧ ∀ z ∈ P, dist z g.2 = g.1 → z ∈ S := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_sigma.mp ht
    obtain ⟨c, r, hr, hc, h⟩ := goodPairs_circle h1 h2
    exact ⟨⟨r, c⟩, hr, hc, h⟩
  choose! g hg1 hg2 hg3 hg4 hg5 hg6 using hch
  let Γ : Finset (Σ _ : ℝ, ℂ) :=
    (radii_finite P).toFinset.sigma fun r => (richCenters_finite P r).toFinset
  have hfib : T.card ≤ richBound ^ 3 * Γ.card := by
    refine card_le_mul_card_image_of_maps_to (f := g) (t := Γ) ?_ _ ?_
    · intro t ht
      exact mem_sigma.mpr ⟨(Set.Finite.mem_toFinset _).mpr (hg1 t ht),
        (Set.Finite.mem_toFinset _).mpr (hg2 t ht)⟩
    · intro γ _
      rcases (T.filter fun t => g t = γ).eq_empty_or_nonempty with he | ⟨t0, ht0⟩
      · rw [he]; simp
      · obtain ⟨htT, rfl⟩ := mem_filter.mp ht0
        obtain ⟨S, hS, hSP⟩ := hg6 t0 htT
        calc _ ≤ (S ×ˢ S ×ˢ S).card := by
              refine card_le_card_of_injOn (fun t => (t.1, t.2.1, t.2.2)) ?_ ?_
              · intro t ht
                obtain ⟨ht, he⟩ := mem_filter.mp ht
                obtain ⟨m1, m2⟩ := mem_sigma.mp ht
                obtain ⟨m3, m4⟩ := mem_product.mp (mem_filter.mp m2).1
                have a1 := hg3 t ht; have a2 := hg4 t ht; have a3 := hg5 t ht
                rw [he] at a1 a2 a3
                exact mem_product.mpr ⟨hSP _ m1 a1, mem_product.mpr
                  ⟨hSP _ (mem_erase.mp m3).2 a2, hSP _ (mem_erase.mp m4).2 a3⟩⟩
              · rintro ⟨a, b, c⟩ _ ⟨a', b', c'⟩ _ h
                simp only [Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h; rfl
          _ = S.card ^ 3 := by rw [card_product, card_product]; ring
          _ ≤ _ := Nat.pow_le_pow_left hS 3
  have hΓ : (Γ.card : ℝ) ≤ (B' * P.card) * (1 / (16 * K ^ 3 * B') * (P.card : ℝ) ^ 2) := by
    have h1 : (Γ.card : ℝ) = ∑ r ∈ (radii_finite P).toFinset, ((richCenters P r).ncard : ℝ) := by
      rw [card_sigma, Nat.cast_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [Set.ncard_eq_toFinset_card _ (richCenters_finite P r)]
    rw [h1]
    calc _ ≤ ∑ r ∈ (radii_finite P).toFinset, 1 / (16 * K ^ 3 * B') * (P.card : ℝ) ^ 2 :=
          sum_le_sum fun r hr =>
            richCenters_le ((Set.Finite.mem_toFinset _).mp hr).1 hN hPN
      _ = (radiusCount P : ℝ) * (1 / (16 * K ^ 3 * B') * (P.card : ℝ) ^ 2) := by
          rw [sum_const, nsmul_eq_mul, radiusCount, Set.ncard_eq_toFinset_card _ (radii_finite P)]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (hR.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  have hTlow : P.card * (P.card - 1) ^ 2 ≤
      2 * (T.card + P.card * (richBound * (P.card - 1))) := by
    have h1 := sum_le_sum fun p (hp : p ∈ P) => goodPairs_card hno hP2 hp
    rw [← mul_sum, sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
      ← card_sigma] at h1
    exact h1
  set n : ℝ := (P.card : ℝ) with hn
  have hn2 : (2 : ℝ) ^ 27 ≤ n := by rw [hn]; exact_mod_cast hP2
  have hfib' : (T.card : ℝ) ≤ K ^ 3 * Γ.card := by rw [hK]; exact_mod_cast hfib
  have hTlow' : n * (n - 1) ^ 2 ≤ 2 * (T.card + n * (K * (n - 1))) := by
    have h1 : ((P.card - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← h1, hK, hn]; exact_mod_cast hTlow
  have hT : (T.card : ℝ) ≤ n ^ 3 / 16 := by
    refine hfib'.trans ((mul_le_mul_of_nonneg_left hΓ (by positivity)).trans_eq ?_)
    field_simp
  have hKv : K = 262144 := by rw [hK]; norm_num [richBound]
  norm_num at hn2
  have hn0 : 0 < n := by linarith
  have h3 : n * (n - 1) ^ 2 ≤ n * (n ^ 2 / 8 + 2 * (K * (n - 1))) := by nlinarith
  have h4 := le_of_mul_le_mul_left h3 hn0
  rw [hKv] at h4
  nlinarith

end

end ErdosBalogDistinctCircumradii
