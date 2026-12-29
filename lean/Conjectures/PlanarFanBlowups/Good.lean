import Conjectures.PlanarFanBlowups.Cantor

/-!
# Grids with few deleted vertices

`Y` is a set of deleted points of the integer grid.  A point `z` is *good* if every box of radius
`2 ^ i` around `z` contains at most `2 ^ i / 8` points of `Y`.

* `good_lipschitz`: a function that changes by at most one along the remaining grid edges is
  `100`-Lipschitz (maximum norm) on the good points of a central square.
* `card_bad_le`: a set of linear growth has few bad points.

These are the two parts of Lemma 2 of the written proof.  The grid here extends beyond the square
that contains the points of interest, so that no box is cut off by the border.
-/

namespace PlanarFanBlowups

/-- The box of radius `r` around `z` in the maximum norm. -/
def box (z : ℤ × ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (z.1 - r) (z.1 + r) ×ˢ Finset.Icc (z.2 - r) (z.2 + r)

lemma mem_box {z p : ℤ × ℤ} {r : ℕ} :
    p ∈ box z r ↔ (z.1 - r ≤ p.1 ∧ p.1 ≤ z.1 + r) ∧ z.2 - r ≤ p.2 ∧ p.2 ≤ z.2 + r := by
  simp [box]

lemma box_eq_sq (z : ℤ × ℤ) (r : ℕ) : box z r = sq (z.1 - r, z.2 - r) (2 * r + 1) := by
  ext p
  rw [mem_box, mem_sq]
  push_cast
  constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> omega

/-- A point whose dyadic boxes contain few points of `Y`. -/
def Good (Y : Finset (ℤ × ℤ)) (z : ℤ × ℤ) : Prop :=
  ∀ i : ℕ, 8 * (box z (2 ^ i) ∩ Y).card ≤ 2 ^ i

lemma Good.notMem {Y : Finset (ℤ × ℤ)} {z : ℤ × ℤ} (h : Good Y z) {p : ℤ × ℤ}
    (hp : p ∈ box z 1) : p ∉ Y := by
  intro hY
  have h1 := h 0
  have : 0 < (box z (2 ^ 0) ∩ Y).card := Finset.card_pos.2 ⟨p, Finset.mem_inter.2 ⟨hp, hY⟩⟩
  omega

/-- If a set contains fewer points than there are heights in `J`, then some height is free. -/
lemma exists_free_row (T : Finset (ℤ × ℤ)) (J : Finset ℤ) (h : T.card < J.card) :
    ∃ y ∈ J, ∀ x, (x, y) ∉ T := by
  by_contra hne
  push Not at hne
  have : J ⊆ T.image Prod.snd := by
    intro y hy
    obtain ⟨x, hx⟩ := hne y hy
    exact Finset.mem_image.2 ⟨_, hx, rfl⟩
  have := (Finset.card_le_card this).trans Finset.card_image_le
  omega

lemma exists_free_column (T : Finset (ℤ × ℤ)) (J : Finset ℤ) (h : T.card < J.card) :
    ∃ x ∈ J, ∀ y, (x, y) ∉ T := by
  by_contra hne
  push Not at hne
  have : J ⊆ T.image Prod.fst := by
    intro y hy
    obtain ⟨x, hx⟩ := hne y hy
    exact Finset.mem_image.2 ⟨_, hx, rfl⟩
  have := (Finset.card_le_card this).trans Finset.card_image_le
  omega

/-- Grid neighbours: one coordinate agrees and the other differs by one. -/
def GridAdj (p q : ℤ × ℤ) : Prop :=
  (p.2 = q.2 ∧ |p.1 - q.1| = 1) ∨ (p.1 = q.1 ∧ |p.2 - q.2| = 1)

/-- `φ` changes by at most one along the grid edges inside `U`. -/
def EdgeLip (U : Set (ℤ × ℤ)) (φ : ℤ × ℤ → ℤ) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U, GridAdj p q → |φ p - φ q| ≤ 1

lemma walk_aux (f : ℤ → ℤ) (a : ℤ) (n : ℕ)
    (h : ∀ x, a ≤ x → x < a + n → |f x - f (x + 1)| ≤ 1) : |f a - f (a + n)| ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := abs_le.1 (ih fun x hx hx' => h x hx (by push_cast; omega))
    have h2 := abs_le.1 (h (a + n) (by omega) (by push_cast; omega))
    push_cast
    rw [← add_assoc]
    exact abs_le.2 ⟨by omega, by omega⟩

/-- A function on the integers with steps of size at most one on an interval. -/
lemma walk_bound (f : ℤ → ℤ) (l u : ℤ)
    (h : ∀ x, l ≤ x → x < u → |f x - f (x + 1)| ≤ 1) {a b : ℤ} (ha : l ≤ a) (ha' : a ≤ u)
    (hb : l ≤ b) (hb' : b ≤ u) : |f a - f b| ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab)
    obtain rfl : b = a + n := by omega
    refine (walk_aux f a n fun x h1 h2 => h x (by omega) (by omega)).trans ?_
    exact le_abs.2 (Or.inr (by omega))
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab)
    obtain rfl : a = b + n := by omega
    rw [abs_sub_comm]
    refine (walk_aux f b n fun x h1 h2 => h x (by omega) (by omega)).trans ?_
    exact le_abs.2 (Or.inl (by omega))

section
variable {Y : Finset (ℤ × ℤ)} {φ : ℤ × ℤ → ℤ} {U : Set (ℤ × ℤ)}

lemma row_bound (hφ : EdgeLip {p | p ∈ U ∧ p ∉ Y} φ) {z : ℤ × ℤ} {R : ℕ}
    (hU : ∀ p ∈ box z R, p ∈ U) {y : ℤ} (hy : z.2 - R ≤ y) (hy' : y ≤ z.2 + R)
    (hfree : ∀ x, (x, y) ∉ box z R ∩ Y) {a b : ℤ} (ha : z.1 - R ≤ a) (ha' : a ≤ z.1 + R)
    (hb : z.1 - R ≤ b) (hb' : b ≤ z.1 + R) : |φ (a, y) - φ (b, y)| ≤ |a - b| := by
  refine walk_bound (fun x => φ (x, y)) (z.1 - R) (z.1 + R) (fun x h1 h2 => ?_) ha ha' hb hb'
  have m1 : (x, y) ∈ box z R := mem_box.2 ⟨⟨h1, h2.le⟩, hy, hy'⟩
  have m2 : (x + 1, y) ∈ box z R := mem_box.2 ⟨⟨by simp only; omega, h2⟩, hy, hy'⟩
  exact hφ _ ⟨hU _ m1, fun h => hfree x (Finset.mem_inter.2 ⟨m1, h⟩)⟩ _
    ⟨hU _ m2, fun h => hfree _ (Finset.mem_inter.2 ⟨m2, h⟩)⟩ (Or.inl ⟨rfl, by simp⟩)

lemma column_bound (hφ : EdgeLip {p | p ∈ U ∧ p ∉ Y} φ) {z : ℤ × ℤ} {R : ℕ}
    (hU : ∀ p ∈ box z R, p ∈ U) {x : ℤ} (hx : z.1 - R ≤ x) (hx' : x ≤ z.1 + R)
    (hfree : ∀ y, (x, y) ∉ box z R ∩ Y) {a b : ℤ} (ha : z.2 - R ≤ a) (ha' : a ≤ z.2 + R)
    (hb : z.2 - R ≤ b) (hb' : b ≤ z.2 + R) : |φ (x, a) - φ (x, b)| ≤ |a - b| := by
  refine walk_bound (fun y => φ (x, y)) (z.2 - R) (z.2 + R) (fun y h1 h2 => ?_) ha ha' hb hb'
  have m1 : (x, y) ∈ box z R := mem_box.2 ⟨⟨hx, hx'⟩, h1, h2.le⟩
  have m2 : (x, y + 1) ∈ box z R := mem_box.2 ⟨⟨hx, hx'⟩, by simp only; omega, h2⟩
  exact hφ _ ⟨hU _ m1, fun h => hfree y (Finset.mem_inter.2 ⟨m1, h⟩)⟩ _
    ⟨hU _ m2, fun h => hfree _ (Finset.mem_inter.2 ⟨m2, h⟩)⟩ (Or.inr ⟨rfl, by simp⟩)

/-- From a good point one reaches every free row of a dyadic box cheaply. -/
lemma free_row_near (hφ : EdgeLip {p | p ∈ U ∧ p ∉ Y} φ) {z : ℤ × ℤ} (hz : Good Y z) (i : ℕ) :
    (∀ p ∈ box z (2 ^ i), p ∈ U) → ∀ y, z.2 - (2 ^ i : ℕ) ≤ y → y ≤ z.2 + (2 ^ i : ℕ) →
      (∀ x, (x, y) ∉ box z (2 ^ i) ∩ Y) → ∀ x, z.1 - (2 ^ i : ℕ) ≤ x → x ≤ z.1 + (2 ^ i : ℕ) →
        |φ (x, y) - φ z| ≤ 12 * (2 ^ i : ℕ) := by
  induction i with
  | zero =>
    intro hU y hy hy' hfree x hx hx'
    have hcol : ∀ y', (z.1, y') ∉ box z (2 ^ 0) ∩ Y := by
      intro y' h
      rw [Finset.mem_inter] at h
      exact hz.notMem h.1 h.2
    have h1 := row_bound hφ hU hy hy' hfree hx hx' (b := z.1) (by simp) (by simp)
    have h2 := column_bound hφ hU (x := z.1) (by simp) (by simp) hcol hy hy' (b := z.2)
      (by simp) (by simp)
    push_cast at hx hx' hy hy' ⊢
    have h3 : |x - z.1| ≤ 1 := abs_le.2 ⟨by omega, by omega⟩
    have h4 : |y - z.2| ≤ 1 := abs_le.2 ⟨by omega, by omega⟩
    have h1 := abs_le.1 (h1.trans h3)
    have h2 := abs_le.1 (h2.trans h4)
    have e : φ (z.1, z.2) = φ z := rfl
    rw [e] at h2
    exact abs_le.2 ⟨by omega, by omega⟩
  | succ i ih =>
    intro hU y hy hy' hfree x hx hx'
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have hgood := hz (i + 1)
    rw [hpow] at hU hy hy' hfree hx hx' hgood ⊢
    have hR : 0 < 2 ^ i := by positivity
    set R := 2 ^ i with hRdef
    have hcard : (box z (2 * R) ∩ Y).card < (Finset.Icc (z.1 - R) (z.1 + R)).card := by
      rw [Int.card_Icc]; omega
    have hcard' : (box z (2 * R) ∩ Y).card < (Finset.Icc (z.2 - R) (z.2 + R)).card := by
      rw [Int.card_Icc]; omega
    obtain ⟨x0, hx0, hx0f⟩ := exists_free_column _ _ hcard
    obtain ⟨y0, hy0, hy0f⟩ := exists_free_row _ _ hcard'
    rw [Finset.mem_Icc] at hx0 hy0
    have hmono : box z R ⊆ box z (2 * R) := by
      intro p hp
      rw [mem_box] at hp ⊢
      push_cast
      refine ⟨?_, ?_⟩ <;> omega
    push_cast at hy hy' hx hx'
    have h1 := ih (fun p hp => hU p (hmono hp)) y0 hy0.1 hy0.2
      (fun x h => hy0f x (Finset.inter_subset_inter_right hmono h)) x0 hx0.1 hx0.2
    have h2 := column_bound hφ hU (x := x0) (by push_cast; omega) (by push_cast; omega) hx0f
      (a := y) (b := y0) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
      (by push_cast; omega)
    have h3 := row_bound hφ hU (y := y) (by push_cast; omega) (by push_cast; omega) hfree
      (a := x) (b := x0) (by push_cast; omega) (by push_cast; omega) (by push_cast; omega)
      (by push_cast; omega)
    have h4 : |y - y0| ≤ 3 * R := abs_le.2 ⟨by omega, by omega⟩
    have h5 : |x - x0| ≤ 3 * R := abs_le.2 ⟨by omega, by omega⟩
    have h1 := abs_le.1 h1
    have h2 := abs_le.1 (h2.trans h4)
    have h3 := abs_le.1 (h3.trans h5)
    push_cast
    exact abs_le.2 ⟨by omega, by omega⟩

/-- **Lemma 2(a).** Good points of the square `[0, S)²` in a larger grid. -/
lemma good_lipschitz {S : ℕ} (hU : ∀ p : ℤ × ℤ, -(4 * S : ℤ) ≤ p.1 → p.1 < 5 * S →
      -(4 * S : ℤ) ≤ p.2 → p.2 < 5 * S → p ∈ U)
    (hφ : EdgeLip {p | p ∈ U ∧ p ∉ Y} φ) {z w : ℤ × ℤ} (hz : Good Y z) (hw : Good Y w)
    (hzS : z ∈ sq (0, 0) S) (hwS : w ∈ sq (0, 0) S) {d : ℤ} (h1 : |z.1 - w.1| ≤ d)
    (h2 : |z.2 - w.2| ≤ d) : |φ z - φ w| ≤ 100 * d := by
  have hzS := mem_sq.1 hzS
  have hwS := mem_sq.1 hwS
  simp only [zero_add] at hzS hwS
  -- reduce to the case where `d` is the distance
  wlog hd : d ≤ max |z.1 - w.1| |z.2 - w.2| generalizing d
  · have := this (le_max_left _ _) (le_max_right _ _) le_rfl
    have : max |z.1 - w.1| |z.2 - w.2| ≤ d := max_le h1 h2
    omega
  have hd0 : 0 ≤ d := (abs_nonneg _).trans h1
  rcases hd0.eq_or_lt with hd0 | hd0
  · subst hd0
    have e1 := abs_nonpos_iff.1 h1
    have e2 := abs_nonpos_iff.1 h2
    have : z = w := Prod.ext (by omega) (by omega)
    simp [this]
  have hdS : d < S := by
    refine lt_of_le_of_lt hd (max_lt ?_ ?_) <;> exact abs_lt.2 ⟨by omega, by omega⟩
  -- a dyadic radius between `2 d` and `4 d`
  obtain ⟨i, hi1, hi2⟩ : ∃ i : ℕ, d ≤ (2 ^ i : ℕ) ∧ ((2 ^ i : ℕ) : ℤ) < 2 * d := by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd0.le
    have hn : 0 < n := by omega
    have hex : ∃ i, n ≤ 2 ^ i := ⟨n, Nat.lt_two_pow_self.le⟩
    classical
    refine ⟨Nat.find hex, by exact_mod_cast Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; push_cast; omega
    · have h3 := Nat.find_min hex (Nat.sub_one_lt h.ne')
      have h4 : 2 ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h]
      rw [h4]; push Not at h3; exact_mod_cast (by omega : 2 * 2 ^ (Nat.find hex - 1) < 2 * n)
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
  have gz := hz (i + 1)
  have gw := hw (i + 1)
  have nz := free_row_near hφ hz (i + 1)
  have nw := free_row_near hφ hw (i + 1)
  rw [hpow] at gz gw nz nw
  set R := 2 ^ i with hR
  have hRpos : 0 < R := by rw [hR]; positivity
  have boxU : ∀ v : ℤ × ℤ, (0 ≤ v.1 ∧ v.1 < S ∧ 0 ≤ v.2 ∧ v.2 < S) →
      ∀ p ∈ box v (2 * R), p ∈ U := by
    intro v hv p hp
    rw [mem_box] at hp
    push_cast at hp
    exact hU p (by omega) (by omega) (by omega) (by omega)
  have hcard : ((box z (2 * R) ∩ Y) ∪ (box w (2 * R) ∩ Y)).card <
      (Finset.Icc (z.2 - R) (z.2 + R)).card := by
    refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
    rw [Int.card_Icc]; omega
  obtain ⟨y, hy, hfree⟩ := exists_free_row _ _ hcard
  rw [Finset.mem_Icc] at hy
  rw [abs_le] at h1 h2
  have e1 := abs_le.1 (nz (boxU z hzS) y (by push_cast; omega) (by push_cast; omega)
    (fun x h => hfree x (Finset.mem_union_left _ h)) z.1 (by push_cast; omega)
    (by push_cast; omega))
  have e2 := abs_le.1 (nw (boxU w hwS) y (by push_cast; omega) (by push_cast; omega)
    (fun x h => hfree x (Finset.mem_union_right _ h)) z.1 (by push_cast; omega)
    (by push_cast; omega))
  push_cast at e1 e2
  exact abs_le.2 ⟨by omega, by omega⟩

end

/-- A finite Vitali covering lemma for boxes: some disjoint boxes, enlarged, cover all centres. -/
lemma vitali (r : ℤ × ℤ → ℕ) (n : ℕ) : ∀ t : Finset (ℤ × ℤ), t.card = n →
    ∃ u ⊆ t, (u : Set (ℤ × ℤ)).PairwiseDisjoint (fun a => box a (r a)) ∧
      ∀ a ∈ t, ∃ b ∈ u, a ∈ box b (2 * r b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t ht
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨a, ha, hmax⟩ := t.exists_max_image r hne
    have hself : a ∈ box a (r a) := mem_box.2 ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    let t' := t.filter fun b => Disjoint (box a (r a)) (box b (r b))
    have hsub : t' ⊆ t := Finset.filter_subset _ _
    have hat : a ∉ t' := fun h =>
      Finset.disjoint_left.1 (Finset.mem_filter.1 h).2 hself hself
    have hlt : t'.card < n := by
      rw [← ht]
      exact Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub |>.2 ⟨a, ha, hat⟩)
    obtain ⟨u, hu, hdis, hcov⟩ := ih _ hlt t' rfl
    refine ⟨insert a u, Finset.insert_subset ha (hu.trans hsub), ?_, ?_⟩
    · rw [Finset.coe_insert]
      refine hdis.insert fun b hb _ => ?_
      exact (Finset.mem_filter.1 (hu hb)).2
    · intro b hb
      by_cases h : b ∈ t'
      · obtain ⟨c, hc, h⟩ := hcov b h
        exact ⟨c, Finset.mem_insert_of_mem hc, h⟩
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        have h' : ¬ Disjoint (box a (r a)) (box b (r b)) := fun h' =>
          h (Finset.mem_filter.2 ⟨hb, h'⟩)
        obtain ⟨p, hp, hp'⟩ := Finset.not_disjoint_iff.1 h'
        have := hmax b hb
        rw [mem_box] at hp hp' ⊢
        push_cast
        refine ⟨?_, ?_⟩ <;> omega

/-- **Lemma 2(b), with the measure bound.** A set `E` of linear growth has few bad points. -/
lemma card_bad_le (Y E : Finset (ℤ × ℤ)) (m : ℕ)
    (hE : ∀ a ρ, ((sq a ρ).filter fun p => p ∈ E).card ≤ 240 * ρ * m) [DecidablePred (Good Y)] :
    (E.filter fun z => ¬ Good Y z).card ≤ 9600 * m * Y.card := by
  have hbad : ∀ z : ℤ × ℤ, ∃ i : ℕ, ¬ Good Y z → 2 ^ i < 8 * (box z (2 ^ i) ∩ Y).card := by
    intro z
    by_cases h : Good Y z
    · exact ⟨0, fun h' => absurd h h'⟩
    · unfold Good at h
      push Not at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, fun _ => hi⟩
  choose i hi using hbad
  obtain ⟨u, hu, hdis, hcov⟩ := vitali (fun z => 2 ^ i z) _ (E.filter fun z => ¬ Good Y z) rfl
  have hsub : (E.filter fun z => ¬ Good Y z) ⊆
      u.biUnion fun b => (box b (2 * 2 ^ i b)).filter fun p => p ∈ E := by
    intro z hz
    obtain ⟨b, hb, h⟩ := hcov z hz
    exact Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_filter.2 ⟨h, (Finset.mem_filter.1 hz).1⟩⟩
  have hsum : ∑ b ∈ u, (box b (2 ^ i b) ∩ Y).card ≤ Y.card := by
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.2 fun b _ => Finset.inter_subset_right)
    · intro a ha b hb hab
      exact (hdis ha hb hab).mono Finset.inter_subset_left Finset.inter_subset_left
  calc (E.filter fun z => ¬ Good Y z).card
      ≤ ∑ b ∈ u, ((box b (2 * 2 ^ i b)).filter fun p => p ∈ E).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ b ∈ u, 9600 * m * (box b (2 ^ i b) ∩ Y).card := by
        refine Finset.sum_le_sum fun b hb => ?_
        have h1 := hi b (Finset.mem_filter.1 (hu hb)).2
        have h2 : 1 ≤ 2 ^ i b := Nat.one_le_two_pow
        rw [box_eq_sq]
        refine (hE _ _).trans ?_
        have h3 : 240 * (2 * (2 * 2 ^ i b) + 1) ≤ 9600 * (box b (2 ^ i b) ∩ Y).card := by omega
        calc 240 * (2 * (2 * 2 ^ i b) + 1) * m
            ≤ 9600 * (box b (2 ^ i b) ∩ Y).card * m := Nat.mul_le_mul_right _ h3
          _ = 9600 * m * (box b (2 ^ i b) ∩ Y).card := by ring
    _ ≤ 9600 * m * Y.card := by
        rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hsum

/-- A function that is `c`-Lipschitz on a nonempty finite set extends to the whole grid. -/
lemma exists_extension {A : Finset (ℤ × ℤ)} (hA : A.Nonempty) {c : ℕ} {φ : ℤ × ℤ → ℤ}
    (h : ∀ p ∈ A, ∀ q ∈ A, ∀ r : ℤ, |p.1 - q.1| ≤ r → |p.2 - q.2| ≤ r → |φ p - φ q| ≤ c * r) :
    ∃ g, GridLip c g ∧ ∀ p ∈ A, g p = φ p := by
  let dist : ℤ × ℤ → ℤ × ℤ → ℤ := fun p q => max |p.1 - q.1| |p.2 - q.2|
  have hc : (0 : ℤ) ≤ c := by positivity
  have htri : ∀ p q a, dist p a ≤ dist p q + dist q a := by
    intro p q a
    refine max_le ?_ ?_
    · exact (abs_sub_le _ q.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
    · exact (abs_sub_le _ q.2 _).trans (add_le_add (le_max_right _ _) (le_max_right _ _))
  let g : ℤ × ℤ → ℤ := fun p => A.inf' hA fun a => φ a + c * dist p a
  have key : ∀ p q : ℤ × ℤ, ∀ r, dist p q ≤ r → g p ≤ g q + c * r := by
    intro p q r hr
    obtain ⟨a, ha, hga⟩ := A.exists_mem_eq_inf' hA fun a => φ a + c * dist q a
    have h1 : g p ≤ φ a + c * dist p a := Finset.inf'_le _ ha
    have h2 : g q = φ a + c * dist q a := hga
    have h3 := mul_le_mul_of_nonneg_left ((htri p q a).trans (add_le_add_left hr _)) hc
    rw [mul_add] at h3
    omega
  refine ⟨g, fun p q r h1 h2 => ?_, fun p hp => le_antisymm ?_ ?_⟩
  · have e1 := key p q r (max_le h1 h2)
    have e2 := key q p r (max_le (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]))
    exact abs_le.2 ⟨by omega, by omega⟩
  · have : g p ≤ φ p + c * dist p p := Finset.inf'_le _ hp
    simpa [dist] using this
  · refine Finset.le_inf' hA _ fun a ha => ?_
    have := abs_le.1 (h p hp a ha (dist p a) (le_max_left _ _) (le_max_right _ _))
    omega

end PlanarFanBlowups
