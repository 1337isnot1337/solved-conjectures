import Conjectures.Erdos132RareDistances.ShortPair

/-!
# Counting the middle distances

The second-largest distance is normalized to one and the diameter is `Δ`.  `active` is the set of
points meeting one of the two longest distances, `ends` the set of diameter endpoints, and `leaves`
the set of active points which are not diameter endpoints and have exactly one neighbour at distance
one, that neighbour being a diameter endpoint.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

section Metric
variable {α : Type*} [MetricSpace α]

/-- The endpoints of pairs at distance `Δ`. -/
def ends (P : Finset α) (Δ : ℝ) : Finset α := P.filter fun x => (nbr P Δ x).Nonempty

/-- The points which have a neighbour at distance `Δ` or at distance one. -/
def active (P : Finset α) (Δ : ℝ) : Finset α :=
  P.filter fun x => (nbr P Δ x).Nonempty ∨ (nbr P 1 x).Nonempty

/-- The active points outside `ends` whose only neighbour at distance one belongs to `ends`. -/
def leaves (P : Finset α) (Δ : ℝ) : Finset α :=
  (active P Δ \ ends P Δ).filter fun y => ∃ w ∈ ends P Δ, nbr P 1 y = {w}

/-- The sum over leaves of the `Δ`-degree of the unique neighbour at distance one. -/
def leafWeight (P : Finset α) (Δ : ℝ) : ℕ := ∑ y ∈ leaves P Δ, ∑ w ∈ nbr P 1 y, (nbr P Δ w).card

theorem mem_nbr {P : Finset α} {d : ℝ} {x y : α} : y ∈ nbr P d x ↔ y ∈ P ∧ dist x y = d := mem_filter

theorem active_subset (P : Finset α) (Δ : ℝ) : active P Δ ⊆ P := filter_subset _ _

theorem ends_subset (P : Finset α) (Δ : ℝ) : ends P Δ ⊆ active P Δ := fun x hx => by
  have := mem_filter.1 hx
  exact mem_filter.2 ⟨this.1, Or.inl this.2⟩

theorem mem_ends {P : Finset α} {Δ : ℝ} {x y : α} (hx : x ∈ P) (hy : y ∈ P) (h : dist x y = Δ) : x ∈ ends P Δ :=
  mem_filter.2 ⟨hx, ⟨y, mem_nbr.2 ⟨hy, h⟩⟩⟩

theorem TwoTop.dist_le {P : Finset α} {Δ : ℝ} (h : TwoTop P Δ) {x y : α} (hx : x ∈ P) (hy : y ∈ P) :
    dist x y = Δ ∨ dist x y ≤ 1 := by
  by_cases hxy : x = y
  · right; rw [hxy, dist_self]; exact zero_le_one
  · exact h.le_or _ (dist_mem_distances hx hy hxy)

theorem TwoTop.dist_le_top {P : Finset α} {Δ : ℝ} (h : TwoTop P Δ) {x y : α} (hx : x ∈ P) (hy : y ∈ P) :
    dist x y ≤ Δ := (h.dist_le hx hy).elim le_of_eq fun h' => h'.trans h.one_lt.le

theorem exists_far {P : Finset α} {Δ : ℝ} (h : TwoTop P Δ) {x : α} (hx : x ∈ active P Δ) :
    ∃ t ∈ P, (∀ p ∈ P, dist x p ≤ dist x t) ∧ 1 ≤ dist x t := by
  obtain ⟨hxP, hx⟩ := mem_filter.1 hx
  obtain ⟨t, ht, hmax⟩ := exists_max_image P (dist x) ⟨x, hxP⟩
  refine ⟨t, ht, hmax, ?_⟩
  rcases hx with ⟨p, hp⟩ | ⟨p, hp⟩
  · obtain ⟨hp, hd⟩ := mem_nbr.1 hp; exact h.one_lt.le.trans (hd ▸ hmax p hp)
  · obtain ⟨hp, hd⟩ := mem_nbr.1 hp; exact hd ▸ hmax p hp

end Metric

/-- Two neighbours of an active point on one side of a farthest direction. -/
structure Collides (P : Finset ℂ) (Δ : ℝ) (t : ℂ → ℂ) (d : ℝ) (x y z : ℂ) : Prop where
  left_mem : y ∈ active P Δ
  right_mem : z ∈ active P Δ
  left : dist x y = d
  right : dist x z = d
  side : SameSide x (t x) y z
  lt : dt (t x - x) (z - x) < dt (t x - x) (y - x)

/-- A choice of farthest points. -/
def IsFar (P : Finset ℂ) (Δ : ℝ) (t : ℂ → ℂ) : Prop :=
  ∀ x ∈ active P Δ, t x ∈ P ∧ (∀ p ∈ P, dist x p ≤ dist x (t x)) ∧ 1 ≤ dist x (t x)

theorem exists_isFar {P : Finset ℂ} {Δ : ℝ} (h : TwoTop P Δ) : ∃ t, IsFar P Δ t := by
  choose! t ht using fun x (hx : x ∈ active P Δ) => exists_far h hx
  exact ⟨t, ht⟩

/-- The structure of an angular collision. -/
theorem Collides.leaf {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x y z : ℂ} (h : TwoTop P Δ) (ht : IsFar P Δ t)
    (hx : x ∈ active P Δ) (hd : 0 < d) (hJ : Δ ^ 2 - 1 ≤ d * (1 - d)) (hc : Collides P Δ t d x y z) :
    y ∈ leaves P Δ ∧ z ∈ ends P Δ ∧ dist y z < d ∧ ∃ w ∈ P, nbr P 1 y = {w} ∧ z ∈ nbr P Δ w := by
  obtain ⟨htP, hmax, hT⟩ := ht x hx
  have hxP := active_subset _ _ hx
  have hyP := active_subset _ _ hc.left_mem
  have hzP := active_subset _ _ hc.right_mem
  have key : ∀ w ∈ P, 1 ≤ dist y w → dist w y = 1 ∧ dist w z = Δ := by
    intro w hw h1
    have h2 := far_lt h.one_lt hT hd hJ hc.left hc.right hc.side hc.lt (h.dist_le_top hzP htP) (hmax w hw)
      (h.dist_le_top hw htP) (h.dist_le_top hxP htP) (by rwa [dist_comm])
    rw [dist_comm] at h1
    have h3 : dist w z = Δ := (h.dist_le hw hzP).resolve_right (by linarith)
    refine ⟨le_antisymm ((h.dist_le hw hyP).resolve_left ?_) h1, h3⟩
    rw [← h3]; exact h2.ne
  obtain ⟨w, hw, -, hw1⟩ := exists_far h hc.left_mem
  obtain ⟨hwy, hwz⟩ := key w hw hw1
  have hyz : y ≠ z := by rintro h0; rw [h0, hwz] at hwy; exact h.one_lt.ne hwy.symm
  have hshort := short_of_collision h.one_lt hT hd hJ hc.left hc.right hc.side hc.lt (h.dist_le_top hzP htP)
    (h.dist_le_top hw htP) (h.dist_le_top hxP hw) hwy hwz
  have huniq : nbr P 1 y = {w} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_nbr.2 ⟨hw, by rw [dist_comm]; exact hwy⟩, fun p hp => ?_⟩
    obtain ⟨hp, hp1⟩ := mem_nbr.1 hp
    obtain ⟨g1, g2⟩ := key p hp hp1.ge
    exact far_unique h.one_lt hc.left hc.right hyz hshort g1 g2 hwy hwz (h.dist_le hxP hp) (h.dist_le hxP hw)
  refine ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨hc.left_mem, fun hye => ?_⟩, w, mem_ends hw hzP hwz, huniq⟩,
    mem_ends hzP hw (by rw [dist_comm]; exact hwz), hshort, w, hw, huniq, mem_nbr.2 ⟨hzP, hwz⟩⟩
  obtain ⟨p, hp⟩ := (mem_filter.1 hye).2
  obtain ⟨hp, hpd⟩ := mem_nbr.1 hp
  have := (key p hp (by rw [hpd]; exact h.one_lt.le)).1
  rw [dist_comm, hpd] at this
  exact h.one_lt.ne this.symm

/-- On one side, neighbours at the same distance are ordered by their component along `t - x`. -/
theorem side_inj {x t y z : ℂ} (hxt : x ≠ t) (hd : dist x y = dist x z) (hs : SameSide x t y z)
    (h : dt (t - x) (y - x) = dt (t - x) (z - x)) : y = z := by
  have hT := pow_pos (dist_pos.2 hxt) 2
  have hsq := congrArg (· ^ 2) hd
  simp only [dist_sq] at hsq hT
  have e : ∀ p : ℂ, cr x t p ^ 2 = ((x.re - t.re) ^ 2 + (x.im - t.im) ^ 2) * ((x.re - p.re) ^ 2 + (x.im - p.im) ^ 2)
      - dt (t - x) (p - x) ^ 2 := by
    intro p; simp only [dt, cr, Complex.sub_re, Complex.sub_im]; ring
  have hc : cr x t y ^ 2 = cr x t z ^ 2 := by rw [e, e, hsq, h]
  have hc' : cr x t y = cr x t z := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (pow_left_inj₀ h1 h2 two_ne_zero).1 hc
    · refine neg_injective ((pow_left_inj₀ (neg_pos.2 h1).le (neg_pos.2 h2).le two_ne_zero).1 ?_)
      rw [neg_sq, neg_sq, hc]
  simp only [dt, cr, Complex.sub_re, Complex.sub_im] at h hc'
  refine Complex.ext (mul_left_cancel₀ hT.ne' ?_) (mul_left_cancel₀ hT.ne' ?_)
  · linear_combination (t.re - x.re) * h - (t.im - x.im) * hc'
  · linear_combination (t.im - x.im) * h + (t.re - x.re) * hc'

/-- The ordered pairs of colliding neighbours of `x` at distance `d`. -/
def collisions (P : Finset ℂ) (Δ : ℝ) (t : ℂ → ℂ) (d : ℝ) (x : ℂ) : Finset (ℂ × ℂ) :=
  (active P Δ ×ˢ active P Δ).filter fun p => Collides P Δ t d x p.1 p.2

theorem mem_collisions {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x : ℂ} {p : ℂ × ℂ} :
    p ∈ collisions P Δ t d x ↔ Collides P Δ t d x p.1 p.2 := by
  rw [collisions, mem_filter, mem_product]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.left_mem, h.right_mem⟩, h⟩⟩

theorem collides_or {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x y z : ℂ} (h1 : 1 ≤ dist x (t x))
    (hy : y ∈ nbr (active P Δ) d x) (hz : z ∈ nbr (active P Δ) d x) (hyz : y ≠ z) (hs : SameSide x (t x) y z) :
    Collides P Δ t d x y z ∨ Collides P Δ t d x z y := by
  obtain ⟨hy, hyd⟩ := mem_nbr.1 hy; obtain ⟨hz, hzd⟩ := mem_nbr.1 hz
  rcases lt_trichotomy (dt (t x - x) (z - x)) (dt (t x - x) (y - x)) with h | h | h
  · exact Or.inl ⟨hy, hz, hyd, hzd, hs, h⟩
  · exact absurd (side_inj (dist_pos.1 (by linarith)) (hyd.trans hzd.symm) hs h.symm) hyz
  · exact Or.inr ⟨hz, hy, hzd, hyd, hs.imp And.symm And.symm, h⟩

theorem card_side_le {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x : ℂ} (h1 : 1 ≤ dist x (t x)) (q : ℂ → Prop)
    (hq : ∀ y z, q y → q z → SameSide x (t x) y z) :
    ((nbr (active P Δ) d x).filter q).card ≤ 1 + ((collisions P Δ t d x).filter fun p => q p.1).card := by
  rcases ((nbr (active P Δ) d x).filter q).eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  obtain ⟨y, hy, hmax⟩ := exists_max_image _ (fun z => dt (t x - x) (z - x)) hne
  rw [← card_erase_add_one hy, add_comm]
  refine Nat.add_le_add_left (card_le_card_of_injOn (fun z => (y, z)) (fun z hz => ?_)
    fun a _ b _ hab => congrArg Prod.snd hab) 1
  obtain ⟨hzy, hz⟩ := mem_erase.1 (mem_coe.1 hz)
  obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
  obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
  refine mem_coe.2 (mem_filter.2 ⟨mem_collisions.2 ?_, hy2⟩)
  refine (collides_or h1 hy1 hz1 hzy.symm (hq _ _ hy2 hz2)).resolve_right fun hc => ?_
  exact absurd (hmax z hz) (not_le.2 hc.lt)

theorem card_split {β : Type*} (s : Finset β) (q q' : β → Prop) (h : ∀ a, q' a ↔ ¬ q a) :
    (s.filter q).card + (s.filter q').card = s.card := by
  rw [← card_filter_add_card_filter_not (s := s) q]
  congr 2; ext a; simp only [mem_filter, h]

theorem card_nbr_le {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x : ℂ} (h1 : 1 ≤ dist x (t x)) :
    (nbr (active P Δ) d x).card ≤ 2 + (collisions P Δ t d x).card := by
  have a := card_side_le (P := P) (Δ := Δ) (d := d) h1 (fun y => 0 ≤ cr x (t x) y) fun y z h2 h3 => Or.inl ⟨h2, h3⟩
  have b := card_side_le (P := P) (Δ := Δ) (d := d) h1 (fun y => cr x (t x) y < 0) fun y z h2 h3 => Or.inr ⟨h2, h3⟩
  have c := card_split (nbr (active P Δ) d x) (fun y => 0 ≤ cr x (t x) y) (fun y => cr x (t x) y < 0)
    fun _ => not_le.symm
  have e := card_split (collisions P Δ t d x) (fun p => 0 ≤ cr x (t x) p.1) (fun p => cr x (t x) p.1 < 0)
    fun _ => not_le.symm
  omega

/-- On each side of a farthest direction there are at most two active neighbours at distance `d`. -/
theorem card_side_le_two {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} {x : ℂ} (h : TwoTop P Δ) (ht : IsFar P Δ t)
    (hx : x ∈ active P Δ) (hd : 0 < d) (hJ : Δ ^ 2 - 1 ≤ d * (1 - d)) (q : ℂ → Prop)
    (hq : ∀ y z, q y → q z → SameSide x (t x) y z) : ((nbr (active P Δ) d x).filter q).card ≤ 2 := by
  by_contra hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hlt)
  have key : ∀ u v w, Collides P Δ t d x u v → Collides P Δ t d x v w → False := fun u v w h1 h2 =>
    (mem_sdiff.1 (mem_filter.1 (h2.leaf h ht hx hd hJ).1).1).2 (h1.leaf h ht hx hd hJ).2.1
  have hor : ∀ u ∈ (nbr (active P Δ) d x).filter q, ∀ v ∈ (nbr (active P Δ) d x).filter q, u ≠ v →
      Collides P Δ t d x u v ∨ Collides P Δ t d x v u := fun u hu v hv huv =>
    collides_or (ht x hx).2.2 (mem_filter.1 hu).1 (mem_filter.1 hv).1 huv (hq _ _ (mem_filter.1 hu).2 (mem_filter.1 hv).2)
  rcases hor a ha b hb hab with h1 | h1 <;> rcases hor b hb c hc hbc with h2 | h2 <;>
    rcases hor a ha c hc hac with h3 | h3
  all_goals first
    | exact key _ _ _ h1 h2
    | exact key _ _ _ h2 h1
    | exact key _ _ _ h1 h3
    | exact key _ _ _ h3 h1
    | exact key _ _ _ h2 h3
    | exact key _ _ _ h3 h2

/-- At most two active points outside `leaves` are at distance `d` from an active point. -/
theorem card_nonleaf_le {P : Finset ℂ} {Δ d : ℝ} {x : ℂ} (h : TwoTop P Δ)
    (hx : x ∈ active P Δ) (hd : 0 < d) (hJ : Δ ^ 2 - 1 ≤ d * (1 - d)) :
    (nbr (active P Δ \ leaves P Δ) d x).card ≤ 2 := by
  obtain ⟨t, ht⟩ := exists_isFar h
  by_contra hlt
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (not_le.1 hlt)
  have mem : ∀ u ∈ nbr (active P Δ \ leaves P Δ) d x, u ∈ nbr (active P Δ) d x ∧ u ∉ leaves P Δ := fun u hu => by
    obtain ⟨h1, h2⟩ := mem_nbr.1 hu
    exact ⟨mem_nbr.2 ⟨(mem_sdiff.1 h1).1, h2⟩, (mem_sdiff.1 h1).2⟩
  have hn : ∀ u ∈ nbr (active P Δ \ leaves P Δ) d x, ∀ v ∈ nbr (active P Δ \ leaves P Δ) d x, u ≠ v →
      ¬ SameSide x (t x) u v := fun u hu v hv huv hs =>
    (collides_or (ht x hx).2.2 (mem u hu).1 (mem v hv).1 huv hs).elim
      (fun h1 => (mem u hu).2 (h1.leaf h ht hx hd hJ).1) fun h1 => (mem v hv).2 (h1.leaf h ht hx hd hJ).1
  have h1 := hn a ha b hb hab; have h2 := hn a ha c hc hac; have h3 := hn b hb c hc hbc
  unfold SameSide at h1 h2 h3
  rcases le_or_gt 0 (cr x (t x) a) with g1 | g1 <;> rcases le_or_gt 0 (cr x (t x) b) with g2 | g2 <;>
    rcases le_or_gt 0 (cr x (t x) c) with g3 | g3
  all_goals first
    | exact h1 (Or.inl ⟨g1, g2⟩)
    | exact h1 (Or.inr ⟨g1, g2⟩)
    | exact h2 (Or.inl ⟨g1, g3⟩)
    | exact h2 (Or.inr ⟨g1, g3⟩)
    | exact h3 (Or.inl ⟨g2, g3⟩)
    | exact h3 (Or.inr ⟨g2, g3⟩)

/-- Without collisions a length occurs on at most one pair per active point. -/
theorem pairCount_le_of_no_collision {P : Finset ℂ} {Δ d : ℝ} {t : ℂ → ℂ} (ht : IsFar P Δ t) (hd : 0 < d)
    (h : ∀ x ∈ active P Δ, ∀ y z, ¬ Collides P Δ t d x y z) : pairCount (active P Δ) d ≤ (active P Δ).card := by
  have h1 := two_mul_pairCount (active P Δ) hd
  have h2 : (opairs (active P Δ) d).card ≤ (active P Δ).card * 2 := by
    rw [card_opairs, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => (card_nbr_le (ht x hx).2.2).trans ?_
    have : collisions P Δ t d x = ∅ := eq_empty_of_forall_notMem fun p hp => h x hx _ _ (mem_collisions.1 hp)
    rw [this]; simp
  omega

/-- If each leaf pair has at most `K` centres, the total excess is at most `K / 2` times the leaf weight. -/
theorem sum_excess_le {P : Finset ℂ} {Δ : ℝ} {t : ℂ → ℂ} (h : TwoTop P Δ) (ht : IsFar P Δ t) (D : Finset ℝ)
    (hD : ∀ d ∈ D, 0 < d ∧ Δ ^ 2 - 1 ≤ d * (1 - d)) (K : ℕ)
    (hK : ∀ y z, ((active P Δ).filter fun x => ∃ d ∈ D, Collides P Δ t d x y z).card ≤ K) :
    2 * ∑ d ∈ D, (pairCount (active P Δ) d - (active P Δ).card) ≤ K * leafWeight P Δ := by
  set H := active P Δ
  let s : Finset ((ℝ × ℂ) × (ℂ × ℂ)) := ((D ×ˢ H) ×ˢ (H ×ˢ H)).filter fun p => Collides P Δ t p.1.1 p.1.2 p.2.1 p.2.2
  let E : Finset (ℂ × ℂ) := (leaves P Δ).biUnion fun y => (nbr P 1 y).biUnion fun w => (nbr P Δ w).image fun z => (y, z)
  have hE : E.card ≤ leafWeight P Δ :=
    card_biUnion_le.trans (sum_le_sum fun y _ => card_biUnion_le.trans (sum_le_sum fun w _ => card_image_le))
  have hs : s.card ≤ K * E.card := by
    refine card_le_mul_card_image_of_maps_to (f := Prod.snd) (fun p hp => ?_) K fun q _ => ?_
    · obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨hp3, -⟩ := mem_product.1 hp1
      obtain ⟨hp4, hp5⟩ := mem_product.1 hp3
      obtain ⟨h1, -, -, w, -, h2, h3⟩ := hp2.leaf h ht hp5 (hD _ hp4).1 (hD _ hp4).2
      exact mem_biUnion.2 ⟨_, h1, mem_biUnion.2 ⟨w, by rw [h2]; exact mem_singleton_self _, mem_image.2 ⟨_, h3, rfl⟩⟩⟩
    · refine le_trans ?_ (hK q.1 q.2)
      refine card_le_card_of_injOn (fun p => p.1.2) (fun p hp => ?_) fun p hp p' hp' hpp => ?_
      · obtain ⟨hp1, hp2⟩ := mem_filter.1 (mem_coe.1 hp)
        obtain ⟨hp1, hp3⟩ := mem_filter.1 hp1
        obtain ⟨hp4, hp5⟩ := mem_product.1 (mem_product.1 hp1).1
        rw [← hp2]
        exact mem_coe.2 (mem_filter.2 ⟨hp5, _, hp4, hp3⟩)
      · obtain ⟨hp1, hp2⟩ := mem_filter.1 (mem_coe.1 hp)
        obtain ⟨hq1, hq2⟩ := mem_filter.1 (mem_coe.1 hp')
        have e1 := (mem_filter.1 hp1).2.left
        have e2 := (mem_filter.1 hq1).2.left
        have e3 : p.2 = p'.2 := hp2.trans hq2.symm
        have e4 : p.1.2 = p'.1.2 := hpp
        rw [e3, e4, e2] at e1
        exact Prod.ext (Prod.ext e1.symm e4) e3
  have hsum : s.card = ∑ d ∈ D, ∑ x ∈ H, (collisions P Δ t d x).card := by
    rw [← sum_product', card_filter, sum_product]
    exact sum_congr rfl fun p _ => by rw [collisions, card_filter]
  have hd : ∀ d ∈ D, 2 * (pairCount H d - H.card) ≤ ∑ x ∈ H, (collisions P Δ t d x).card := by
    intro d hd
    have h1 := two_mul_pairCount H (hD d hd).1
    have h2 : (opairs H d).card ≤ H.card * 2 + ∑ x ∈ H, (collisions P Δ t d x).card := by
      rw [card_opairs, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_le_sum fun x hx => card_nbr_le (ht x hx).2.2
    omega
  rw [mul_sum]
  exact (sum_le_sum hd).trans (hsum ▸ hs.trans (Nat.mul_le_mul_left _ hE))

end

end Erdos132RareDistances
