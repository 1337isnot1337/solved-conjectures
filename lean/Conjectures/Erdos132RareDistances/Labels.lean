import Conjectures.Erdos132RareDistances.Conic
import Mathlib.Data.Fintype.BigOperators

/-!
# Distances determined by a few labels

For every finite set `Λ` of `J` lengths there is a set of at most `15 J ^ 19` lengths which contains
the distances between contacts that are forced by their distances to several pins.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

theorem exists_param {a b c : ℂ} (hab : a ≠ b) (h : cr a b c = 0) :
    ∃ k : ℝ, c.re - a.re = k * (b.re - a.re) ∧ c.im - a.im = k * (b.im - a.im) := by
  have hpos : 0 < (b.re - a.re) ^ 2 + (b.im - a.im) ^ 2 := by
    have := ne_iff_sq_pos.1 hab; nlinarith
  unfold cr at h
  refine ⟨((c.re - a.re) * (b.re - a.re) + (c.im - a.im) * (b.im - a.im)) /
    ((b.re - a.re) ^ 2 + (b.im - a.im) ^ 2), ?_, ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']; linear_combination (-(b.im - a.im)) * h
  · rw [div_mul_eq_mul_div, eq_div_iff hpos.ne']; linear_combination (b.re - a.re) * h

/-- The distance of two of three collinear contacts, from the distances to two pins. -/
def lab1 (L : Fin 6 → ℝ) : ℝ :=
  let u : ℝ := (L 4 ^ 2 - L 5 ^ 2 - (L 0 ^ 2 - L 1 ^ 2)) / (L 2 ^ 2 - L 3 ^ 2 - (L 0 ^ 2 - L 1 ^ 2))
  √((L 4 ^ 2 - L 0 ^ 2 - u * (L 2 ^ 2 - L 0 ^ 2)) / (u ^ 2 - u))

theorem lab1_eq {x y z a b : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hc : cr x y z = 0)
    (hp : (y.re - x.re) * (b.re - a.re) + (y.im - x.im) * (b.im - a.im) ≠ 0) :
    dist x y = lab1 ![dist x a, dist x b, dist y a, dist y b, dist z a, dist z b] := by
  obtain ⟨k, hk1, hk2⟩ := exists_param hxy hc
  have k0 : k ≠ 0 := by
    rintro rfl; exact hxz (Complex.ext (by linarith) (by linarith))
  have k1 : k ≠ 1 := by
    rintro rfl; exact hyz (Complex.ext (by linarith) (by linarith))
  have kk : k ^ 2 - k ≠ 0 := by
    rw [show k ^ 2 - k = k * (k - 1) by ring]; exact mul_ne_zero k0 (sub_ne_zero.2 k1)
  set w := (y.re - x.re) * (b.re - a.re) + (y.im - x.im) * (b.im - a.im) with hw
  have zr : z.re = x.re + k * (y.re - x.re) := by linarith
  have zi : z.im = x.im + k * (y.im - x.im) := by linarith
  have e1 : dist y a ^ 2 - dist y b ^ 2 - (dist x a ^ 2 - dist x b ^ 2) = 2 * w := by
    simp only [dist_sq, hw]; ring
  have e2 : dist z a ^ 2 - dist z b ^ 2 - (dist x a ^ 2 - dist x b ^ 2) = k * (2 * w) := by
    simp only [dist_sq, hw, zr, zi]; ring
  have e3 : dist z a ^ 2 - dist x a ^ 2 - k * (dist y a ^ 2 - dist x a ^ 2) = (k ^ 2 - k) * dist x y ^ 2 := by
    simp only [dist_sq, zr, zi]; ring
  have hw' : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hp
  unfold lab1
  simp only [Matrix.cons_val]
  rw [e1, e2, mul_div_cancel_right₀ _ hw', e3, mul_div_cancel_left₀ _ kk, Real.sqrt_sq dist_nonneg]

/-- The possible distances of two points with known distances to two centers. -/
def lab2 (m : ℝ) (L : Fin 4 → ℝ) (s : Bool) : ℝ :=
  let x := (L 0 ^ 2 - L 1 ^ 2 + m ^ 2) / (2 * m)
  let x' := (L 2 ^ 2 - L 3 ^ 2 + m ^ 2) / (2 * m)
  let h := √(L 0 ^ 2 - x ^ 2)
  let h' := √(L 2 ^ 2 - x' ^ 2)
  √((x - x') ^ 2 + (if s then h - h' else h + h') ^ 2)

theorem lab2_eq {c c' : ℂ} (hc : c ≠ c') (q q' : ℂ) : ∃ s, dist q q' =
    lab2 (dist c c') ![dist q c, dist q c', dist q' c, dist q' c'] s := by
  have hm : 0 < dist c c' := dist_pos.2 hc
  set m := dist c c' with hmdef
  have hm2 : m ^ 2 = (c'.re - c.re) ^ 2 + (c'.im - c.im) ^ 2 := by rw [hmdef, dist_sq]; ring
  let X : ℂ → ℝ := fun q => ((q.re - c.re) * (c'.re - c.re) + (q.im - c.im) * (c'.im - c.im)) / m
  let H : ℂ → ℝ := fun q => cr c c' q / m
  have hX : ∀ q, (dist q c ^ 2 - dist q c' ^ 2 + m ^ 2) / (2 * m) = X q := by
    intro q; simp only [X]; rw [dist_sq, dist_sq, hm2]; field_simp; ring
  have hH : ∀ q, √(dist q c ^ 2 - X q ^ 2) = |H q| := by
    intro q
    rw [← Real.sqrt_sq_eq_abs]; congr 1
    simp only [X, H, cr]; rw [dist_sq]; field_simp
    rw [hm2]; ring
  have hd : dist q q' ^ 2 = (X q - X q') ^ 2 + (H q - H q') ^ 2 := by
    simp only [X, H, cr]; rw [dist_sq]; field_simp
    rw [hm2]; ring
  refine ⟨decide (0 ≤ H q * H q'), ?_⟩
  unfold lab2
  simp only [Matrix.cons_val]
  rw [hX, hX, hH, hH, ← Real.sqrt_sq (dist_nonneg (x := q) (y := q')), hd]
  congr 2
  rcases le_or_gt 0 (H q * H q') with h | h
  · rw [decide_eq_true h, ite_eq_left rfl, sub_sq, sub_sq, sq_abs, sq_abs, mul_assoc, mul_assoc, ← abs_mul,
      abs_of_nonneg h]
  · rw [decide_eq_false (not_le.2 h), ite_eq_right (by simp), sub_sq, add_sq, sq_abs, sq_abs, mul_assoc,
      mul_assoc, ← abs_mul, abs_of_neg h]; ring

/-- The distance of two of three collinear pins, from the distances to two contacts. -/
def lab3 (L : Fin 6 → ℝ) : ℝ :=
  let k : ℝ := (L 2 ^ 2 - L 0 ^ 2 - (L 5 ^ 2 - L 3 ^ 2)) / (L 1 ^ 2 - L 0 ^ 2 - (L 4 ^ 2 - L 3 ^ 2))
  √((L 2 ^ 2 - L 0 ^ 2 - k * (L 1 ^ 2 - L 0 ^ 2)) / (k ^ 2 - k))

theorem lab3_eq {p a b x y : ℂ} (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) (hc : cr p a b = 0)
    (hp : (y.re - x.re) * (a.re - p.re) + (y.im - x.im) * (a.im - p.im) ≠ 0) :
    dist p a = lab3 ![dist x p, dist x a, dist x b, dist y p, dist y a, dist y b] := by
  obtain ⟨k, hk1, hk2⟩ := exists_param hpa hc
  have k0 : k ≠ 0 := by
    rintro rfl; exact hpb (Complex.ext (by linarith) (by linarith))
  have k1 : k ≠ 1 := by
    rintro rfl; exact hab (Complex.ext (by linarith) (by linarith))
  have kk : k ^ 2 - k ≠ 0 := by
    rw [show k ^ 2 - k = k * (k - 1) by ring]; exact mul_ne_zero k0 (sub_ne_zero.2 k1)
  set w := (y.re - x.re) * (a.re - p.re) + (y.im - x.im) * (a.im - p.im) with hw
  have br : b.re = p.re + k * (a.re - p.re) := by linarith
  have bi : b.im = p.im + k * (a.im - p.im) := by linarith
  have e1 : dist x a ^ 2 - dist x p ^ 2 - (dist y a ^ 2 - dist y p ^ 2) = 2 * w := by
    simp only [dist_sq, hw]; ring
  have e2 : dist x b ^ 2 - dist x p ^ 2 - (dist y b ^ 2 - dist y p ^ 2) = k * (2 * w) := by
    simp only [dist_sq, hw, br, bi]; ring
  have e3 : dist x b ^ 2 - dist x p ^ 2 - k * (dist x a ^ 2 - dist x p ^ 2) = (k ^ 2 - k) * dist p a ^ 2 := by
    simp only [dist_sq, br, bi]; ring
  have hw' : 2 * w ≠ 0 := mul_ne_zero two_ne_zero hp
  unfold lab3
  simp only [Matrix.cons_val]
  rw [e1, e2, mul_div_cancel_right₀ _ hw', e3, mul_div_cancel_left₀ _ kk, Real.sqrt_sq dist_nonneg]

/-- Distances between two pins compatible with fifteen labels. -/
def pinSet (L : (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ)) : Set ℝ :=
  {m | ∃ (q : Fin 5 → ℂ) (p a b : ℂ), cr p a b ≠ 0 ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → cr (q i) (q j) (q k) ≠ 0) ∧
    (∀ i, dist (q i) p = L.1 i ∧ dist (q i) a = L.2.1 i ∧ dist (q i) b = L.2.2 i) ∧ m = dist p a}

theorem pinSet_small (L : (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ)) (T : Finset ℝ) (hT : ↑T ⊆ pinSet L) :
    T.card ≤ 3 := by
  by_contra hcard
  obtain ⟨T', hT', hc⟩ := exists_subset_card_eq (s := T) (n := 4) (by omega)
  let m : Fin 4 → ℝ := fun i => T'.orderEmbOfFin hc i
  have hm : ∀ i, m i ∈ pinSet L := fun i => hT (hT' (orderEmbOfFin_mem _ _ _))
  have hinj : Function.Injective m := (T'.orderEmbOfFin hc).injective
  choose q p a b h1 h2 h3 h4 using hm
  choose F g1 g2 g3 using fun i => exists_pin_conic (h1 i)
  let z : Fin 5 → ℂ := fun j => ⟨L.1 j ^ 2 - L.2.1 j ^ 2, L.1 j ^ 2 - L.2.2 j ^ 2⟩
  have hz : ∀ i j, diffs (p i) (a i) (b i) (q i j) = z j := by
    intro i j; simp only [diffs, z]; rw [(h3 i j).1, (h3 i j).2.1, (h3 i j).2.2]
  refine Conic.no_four z ?_ (fun j => L.1 j ^ 2) F ?_ ?_ g1
  · intro i j k hij hik hjk
    rw [← hz 0, ← hz 0, ← hz 0, cr_diffs]
    exact mul_ne_zero (mul_ne_zero four_ne_zero (h1 0)) (h2 0 i j k hij hik hjk)
  · intro i j hij
    refine hinj ?_
    have : m i ^ 2 = m j ^ 2 := by rw [h4, h4, g3, g3, hij]
    rw [h4, h4] at this ⊢
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 this
  · intro i j; rw [← hz i, g2, (h3 i j).1]

theorem pinSet_finite (L : (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ)) : (pinSet L).Finite := by
  by_contra h
  obtain ⟨T, hT, hc⟩ := (show (pinSet L).Infinite from h).exists_subset_card_eq 4
  have := pinSet_small L T hT
  omega

/-- Tuples of labels. -/
def tup (Λ : Finset ℝ) (k : ℕ) : Finset (Fin k → ℝ) := Fintype.piFinset fun _ => Λ

theorem card_tup (Λ : Finset ℝ) (k : ℕ) : (tup Λ k).card = Λ.card ^ k := by
  simp [tup, Fintype.card_piFinset]

/-- The possible distances of two pins. -/
def pinDist (Λ : Finset ℝ) : Finset ℝ :=
  ((tup Λ 6 ×ˢ tup Λ 4 ×ˢ (univ : Finset Bool)).image fun t => lab2 (lab1 t.1) t.2.1 t.2.2) ∪
  ((tup Λ 6).image lab3 ∪ (tup Λ 5 ×ˢ tup Λ 5 ×ˢ tup Λ 5).biUnion fun L => (pinSet_finite L).toFinset)

/-- The forced distances between contacts. -/
def forced (Λ : Finset ℝ) : Finset ℝ :=
  (tup Λ 6).image lab1 ∪
  (pinDist Λ ×ˢ tup Λ 4 ×ˢ (univ : Finset Bool)).image fun t => lab2 t.1 t.2.1 t.2.2

theorem card_forced (Λ : Finset ℝ) : (forced Λ).card ≤ 13 * Λ.card ^ 19 := by
  rcases Nat.eq_zero_or_pos Λ.card with h0 | hpos
  · have e : ∀ k, 0 < k → tup Λ k = ∅ := fun k hk => by
      rw [← card_eq_zero, card_tup, h0, zero_pow hk.ne']
    have : forced Λ = ∅ := by unfold forced; rw [e 6 (by norm_num), e 4 (by norm_num)]; simp
    rw [this]; simp
  have mono : ∀ i ≤ 19, Λ.card ^ i ≤ Λ.card ^ 19 := fun i hi => Nat.pow_le_pow_right hpos hi
  have c0 : ((tup Λ 5 ×ˢ tup Λ 5 ×ˢ tup Λ 5).biUnion fun L => (pinSet_finite L).toFinset).card
      ≤ Λ.card ^ 15 * 3 := by
    refine (card_biUnion_le_card_mul _ _ 3 fun L _ => pinSet_small L _ (by simp)).trans (le_of_eq ?_)
    rw [card_product, card_product, card_tup]; ring
  have c1 : (pinDist Λ).card ≤ 6 * Λ.card ^ 15 := by
    have a1 : ((tup Λ 6 ×ˢ tup Λ 4 ×ˢ (univ : Finset Bool)).image fun t => lab2 (lab1 t.1) t.2.1 t.2.2).card
        ≤ 2 * Λ.card ^ 10 := card_image_le.trans (le_of_eq (by
          rw [card_product, card_product, card_tup, card_tup, card_univ, Fintype.card_bool]; ring))
    have a2 : ((tup Λ 6).image lab3).card ≤ Λ.card ^ 6 := card_image_le.trans (card_tup _ _).le
    have b1 : Λ.card ^ 10 ≤ Λ.card ^ 15 := Nat.pow_le_pow_right hpos (by norm_num)
    have b2 : Λ.card ^ 6 ≤ Λ.card ^ 15 := Nat.pow_le_pow_right hpos (by norm_num)
    have := (card_union_le _ _).trans (Nat.add_le_add a1 ((card_union_le _ _).trans (Nat.add_le_add a2 c0)))
    exact this.trans (by omega)
  have c2 : ((pinDist Λ ×ˢ tup Λ 4 ×ˢ (univ : Finset Bool)).image fun t => lab2 t.1 t.2.1 t.2.2).card
      ≤ 12 * Λ.card ^ 19 := by
    refine card_image_le.trans ?_
    rw [card_product, card_product, card_tup, card_univ, Fintype.card_bool]
    calc (pinDist Λ).card * (Λ.card ^ 4 * 2) ≤ 6 * Λ.card ^ 15 * (Λ.card ^ 4 * 2) := Nat.mul_le_mul_right _ c1
      _ = _ := by ring
  have c3 : ((tup Λ 6).image lab1).card ≤ Λ.card ^ 6 := card_image_le.trans (card_tup Λ 6).le
  have c4 := mono 6 (by norm_num)
  have c5 := (card_union_le _ _).trans (Nat.add_le_add c3 c2)
  exact c5.trans (by omega)

/-- Three collinear contacts with labels to two pins of different projections. -/
theorem forced_line {Λ : Finset ℝ} {x y z a b : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hc : cr x y z = 0) (hp : (y.re - x.re) * (b.re - a.re) + (y.im - x.im) * (b.im - a.im) ≠ 0)
    (h1 : dist x a ∈ Λ) (h2 : dist x b ∈ Λ) (h3 : dist y a ∈ Λ) (h4 : dist y b ∈ Λ)
    (h5 : dist z a ∈ Λ) (h6 : dist z b ∈ Λ) : dist x y ∈ forced Λ := by
  refine mem_union_left _ (mem_image.2 ⟨_, ?_, (lab1_eq hxy hxz hyz hc hp).symm⟩)
  refine Fintype.mem_piFinset.2 fun i => ?_
  fin_cases i <;> assumption

/-- Five collinear points contain a point with two others on each side. -/
theorem exists_middle (S : Finset ℂ) (hS : S.card = 5) (f : ℂ → ℝ) (hf : Set.InjOn f (S : Set ℂ)) :
    ∃ m ∈ S, (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x < f m ∧ f y < f m) ∧
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f m < f x ∧ f m < f y := by
  obtain ⟨a, ha, hma⟩ := exists_min_image S f (card_pos.1 (by omega))
  have c1 : (S.erase a).card = 4 := by rw [card_erase_of_mem ha, hS]
  obtain ⟨b, hb, hmb⟩ := exists_min_image (S.erase a) f (card_pos.1 (by omega))
  have c2 : ((S.erase a).erase b).card = 3 := by rw [card_erase_of_mem hb, c1]
  obtain ⟨m, hm, hmm⟩ := exists_min_image ((S.erase a).erase b) f (card_pos.1 (by omega))
  have c3 : (((S.erase a).erase b).erase m).card = 2 := by rw [card_erase_of_mem hm, c2]
  obtain ⟨x, y, hxy, hE⟩ := card_eq_two.1 c3
  have hx : x ∈ ((S.erase a).erase b).erase m := by rw [hE]; simp
  have hy : y ∈ ((S.erase a).erase b).erase m := by rw [hE]; simp
  obtain ⟨hx1, hx2⟩ := mem_erase.1 hx; obtain ⟨hy1, hy2⟩ := mem_erase.1 hy
  have S1 : ∀ v ∈ S.erase a, v ∈ S := fun v hv => (mem_erase.1 hv).2
  have S2 : ∀ v ∈ (S.erase a).erase b, v ∈ S.erase a := fun v hv => (mem_erase.1 hv).2
  have hmS := S1 _ (S2 _ hm)
  have lt : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → f u ≤ f v → f u < f v := fun u hu v hv huv h =>
    lt_of_le_of_ne h (hf.ne hu hv huv)
  refine ⟨m, hmS, ⟨a, ha, b, S1 _ hb, (mem_erase.1 hb).1.symm, ?_, ?_⟩,
    x, S1 _ (S2 _ hx2), y, S1 _ (S2 _ hy2), hxy, ?_, ?_⟩
  · exact lt a ha m hmS (mem_erase.1 (S2 _ hm)).1.symm (hma m hmS)
  · exact lt b (S1 _ hb) m hmS (mem_erase.1 hm).1.symm (hmb m (S2 _ hm))
  · exact lt m hmS x (S1 _ (S2 _ hx2)) hx1.symm (hmm x hx2)
  · exact lt m hmS y (S1 _ (S2 _ hy2)) hy1.symm (hmm y hy2)

/-- No three points of the set are collinear. -/
def NoThreeOnLine (T : Finset ℂ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x ≠ y → x ≠ z → y ≠ z → cr x y z ≠ 0

/-- Common contacts of three pins: all their distances are forced. -/
theorem forced_common {Λ : Finset ℝ} {p a b : ℂ} (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) (Q : Finset ℂ)
    (hQ : 29 ≤ Q.card) (hlab : ∀ q ∈ Q, dist q p ∈ Λ ∧ dist q a ∈ Λ ∧ dist q b ∈ Λ)
    (hex : ∀ q ∈ Q, ∀ e : ℂ, e ≠ 0 → ∃ w : ℂ, e.re * (w.re - p.re) + e.im * (w.im - p.im) ≠ 0 ∧
      ∀ x ∈ Q, dist q w ≤ dist x w → dist x w ∈ Λ) :
    ∀ x ∈ Q, ∀ y ∈ Q, dist x y ∈ forced Λ := by
  have hm : dist p a ∈ pinDist Λ := by
    by_cases hline : ∃ S ⊆ Q, S.card = 5 ∧ ∃ u v : ℂ, u ≠ v ∧ ∀ q ∈ S, cr u v q = 0
    · obtain ⟨S, hSQ, hS, u, v, huv, hl⟩ := hline
      set e : ℂ := v - u with he
      have he0 : e ≠ 0 := sub_ne_zero.2 huv.symm
      let f : ℂ → ℝ := fun q => e.re * q.re + e.im * q.im
      have hpar : ∀ q ∈ S, ∃ k : ℝ, q.re = u.re + k * e.re ∧ q.im = u.im + k * e.im := by
        intro q hq
        obtain ⟨k, h1, h2⟩ := exists_param huv (hl q hq)
        exact ⟨k, by rw [he, Complex.sub_re]; linarith, by rw [he, Complex.sub_im]; linarith⟩
      choose! k hk1 hk2 using hpar
      have hepos : 0 < e.re ^ 2 + e.im ^ 2 := by
        have := Complex.normSq_pos.2 he0; rw [Complex.normSq_apply] at this; nlinarith
      have hfk : ∀ q ∈ S, f q = f u + k q * (e.re ^ 2 + e.im ^ 2) := by
        intro q hq; simp only [f]; rw [hk1 q hq, hk2 q hq]; ring
      have hlt : ∀ q ∈ S, ∀ q' ∈ S, f q < f q' → k q < k q' := by
        intro q hq q' hq' h
        rw [hfk q hq, hfk q' hq'] at h
        exact lt_of_mul_lt_mul_right (by linarith) hepos.le
      have hinj : Set.InjOn f (S : Set ℂ) := by
        intro q hq q' hq' h
        rw [hfk q hq, hfk q' hq'] at h
        have : k q = k q' := mul_right_cancel₀ hepos.ne' (add_left_cancel h)
        exact Complex.ext (by rw [hk1 q hq, hk1 q' hq', this]) (by rw [hk2 q hq, hk2 q' hq', this])
      obtain ⟨m, hmS, ⟨x, hx, y, hy, hxy, x1, y1⟩, x', hx', y', hy', hxy', x1', y1'⟩ := exists_middle S hS f hinj
      obtain ⟨w, hw, hwΛ⟩ := hex m (hSQ hmS) e he0
      have far : ∀ q ∈ S, 0 ≤ (k q - k m) * (e.re * (m.re - w.re) + e.im * (m.im - w.im)) → dist q w ∈ Λ := by
        intro q hq h
        refine hwΛ q (hSQ hq) ((dist_le_iff _ _ _ _).2 ?_)
        have e1 : q.re = m.re + (k q - k m) * e.re := by rw [hk1 q hq, hk1 m hmS]; ring
        have e2 : q.im = m.im + (k q - k m) * e.im := by rw [hk2 q hq, hk2 m hmS]; ring
        rw [e1, e2]
        nlinarith [mul_nonneg (sq_nonneg (k q - k m)) hepos.le]
      -- two more points on a side where the distance to `w` increases
      obtain ⟨y₁, hy₁, y₂, hy₂, hne, hm1, hm2, f1, f2⟩ : ∃ y₁ ∈ S, ∃ y₂ ∈ S, y₁ ≠ y₂ ∧ m ≠ y₁ ∧ m ≠ y₂ ∧
          dist y₁ w ∈ Λ ∧ dist y₂ w ∈ Λ := by
        rcases le_total 0 (e.re * (m.re - w.re) + e.im * (m.im - w.im)) with h | h
        · exact ⟨x', hx', y', hy', hxy', by rintro rfl; exact lt_irrefl _ x1', by rintro rfl; exact lt_irrefl _ y1',
            far _ hx' (mul_nonneg (sub_nonneg.2 (hlt _ hmS _ hx' x1').le) h),
            far _ hy' (mul_nonneg (sub_nonneg.2 (hlt _ hmS _ hy' y1').le) h)⟩
        · exact ⟨x, hx, y, hy, hxy, by rintro rfl; exact lt_irrefl _ x1, by rintro rfl; exact lt_irrefl _ y1,
            far _ hx (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hlt _ hx _ hmS x1).le) h),
            far _ hy (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hlt _ hy _ hmS y1).le) h)⟩
      have col : cr m y₁ y₂ = 0 := by
        unfold cr; rw [hk1 m hmS, hk2 m hmS, hk1 _ hy₁, hk2 _ hy₁, hk1 _ hy₂, hk2 _ hy₂]; ring
      have proj : (y₁.re - m.re) * (w.re - p.re) + (y₁.im - m.im) * (w.im - p.im) ≠ 0 := by
        have : (y₁.re - m.re) * (w.re - p.re) + (y₁.im - m.im) * (w.im - p.im)
            = (k y₁ - k m) * (e.re * (w.re - p.re) + e.im * (w.im - p.im)) := by
          rw [hk1 m hmS, hk2 m hmS, hk1 _ hy₁, hk2 _ hy₁]; ring
        rw [this]
        refine mul_ne_zero (fun h => hm1 ?_) hw
        have h := sub_eq_zero.1 h
        exact Complex.ext (by rw [hk1 m hmS, hk1 _ hy₁, h]) (by rw [hk2 m hmS, hk2 _ hy₁, h])
      have e1 := lab1_eq hm1 hm2 hne col proj
      obtain ⟨s, hs⟩ := lab2_eq hm1 p a
      refine mem_union_left _ (mem_image.2 ⟨(![dist m p, dist m w, dist y₁ p, dist y₁ w, dist y₂ p, dist y₂ w],
        ![dist p m, dist p y₁, dist a m, dist a y₁], s), mem_product.2 ⟨?_, mem_product.2 ⟨?_, mem_univ _⟩⟩, ?_⟩)
      · refine Fintype.mem_piFinset.2 fun i => ?_
        have l1 := (hlab m (hSQ hmS)).1; have l2 := (hlab _ (hSQ hy₁)).1; have l3 := (hlab _ (hSQ hy₂)).1
        have l4 : dist m w ∈ Λ := hwΛ m (hSQ hmS) le_rfl
        fin_cases i <;> assumption
      · refine Fintype.mem_piFinset.2 fun i => ?_
        have l1 := hlab m (hSQ hmS); have l2 := hlab _ (hSQ hy₁)
        fin_cases i
        · rw [dist_comm] at l1; exact l1.1
        · rw [dist_comm] at l2; exact l2.1
        · have := l1.2.1; rw [dist_comm] at this; exact this
        · have := l2.2.1; rw [dist_comm] at this; exact this
      · dsimp only; rw [← e1]; exact hs.symm
    · -- five contacts with no three collinear
      obtain ⟨T, hT, hmax⟩ := exists_max_image
        (Q.powerset.filter NoThreeOnLine) card
        ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [NoThreeOnLine]⟩⟩
      obtain ⟨hTQ, hTn⟩ := mem_filter.1 hT
      have hTQ := mem_powerset.1 hTQ
      have hT5 : 5 ≤ T.card := by
        by_contra hc
        push Not at hc hline
        have hcov : Q ⊆ T ∪ T.offDiag.biUnion fun t => Q.filter fun q => q ∉ T ∧ cr t.1 t.2 q = 0 := by
          intro q hq
          by_contra hn
          simp only [mem_union, mem_biUnion, not_or, not_exists, not_and] at hn
          obtain ⟨hqT, hn⟩ := hn
          have hn : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → cr x y q ≠ 0 := fun x hx y hy hxy h0 =>
            hn (x, y) (mem_offDiag.2 ⟨hx, hy, hxy⟩) (mem_filter.2 ⟨hq, hqT, h0⟩)
          have := hmax (insert q T) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hq hTQ), ?_⟩)
          · rw [card_insert_of_notMem hqT] at this; omega
          · intro x hx y hy z hz hxy hxz hyz h0
            rcases mem_insert.1 hx with hx' | hx'
            · rw [hx'] at h0 hxy hxz
              have hy' := (mem_insert.1 hy).resolve_left hxy.symm
              have hz' := (mem_insert.1 hz).resolve_left hxz.symm
              exact hn y hy' z hz' hyz (by unfold cr at h0 ⊢; linarith)
            rcases mem_insert.1 hy with hy' | hy'
            · rw [hy'] at h0 hyz
              have hz' := (mem_insert.1 hz).resolve_left hyz.symm
              exact hn x hx' z hz' hxz (by unfold cr at h0 ⊢; linarith)
            rcases mem_insert.1 hz with hz' | hz'
            · rw [hz'] at h0; exact hn x hx' y hy' hxy h0
            · exact hTn x hx' y hy' z hz' hxy hxz hyz h0
        have hfew : ∀ t ∈ T.offDiag, (Q.filter fun q => q ∉ T ∧ cr t.1 t.2 q = 0).card ≤ 2 := by
          intro t ht
          obtain ⟨t1, t2, t3⟩ := mem_offDiag.1 ht
          by_contra h
          obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (not_le.1 h))
          have r1 : t.2 ∉ R := fun h => (mem_filter.1 (hR h)).2.1 t2
          have r2 : t.1 ∉ insert t.2 R := by
            rw [mem_insert, not_or]; exact ⟨t3, fun h => (mem_filter.1 (hR h)).2.1 t1⟩
          obtain ⟨q, hq, hq0⟩ := hline (insert t.1 (insert t.2 R)) (insert_subset (hTQ t1)
            (insert_subset (hTQ t2) (hR.trans (filter_subset _ _))))
            (by rw [card_insert_of_notMem r2, card_insert_of_notMem r1, hRc]) t.1 t.2 t3
          refine hq0 ?_
          rcases mem_insert.1 hq with rfl | hq
          · unfold cr; ring
          rcases mem_insert.1 hq with rfl | hq
          · unfold cr; ring
          · exact (mem_filter.1 (hR hq)).2.2
        have h1 := (card_le_card hcov).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ 2 hfew) _))
        rw [offDiag_card] at h1
        have h2 : T.card * T.card ≤ T.card * 4 := Nat.mul_le_mul_left _ (by omega)
        omega
      obtain ⟨T', hT', hT'c⟩ := exists_subset_card_eq hT5
      let q : Fin 5 → ℂ := fun i => (T'.equivFinOfCardEq hT'c).symm i
      have hqT : ∀ i, q i ∈ T := fun i => hT' ((T'.equivFinOfCardEq hT'c).symm i).2
      have hqQ : ∀ i, q i ∈ Q := fun i => hTQ (hqT i)
      have hqi : Function.Injective q := Subtype.val_injective.comp (T'.equivFinOfCardEq hT'c).symm.injective
      have hqn : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → cr (q i) (q j) (q k) ≠ 0 := fun i j k hij hik hjk =>
        hTn _ (hqT i) _ (hqT j) _ (hqT k) (hqi.ne hij) (hqi.ne hik) (hqi.ne hjk)
      by_cases hcol : cr p a b = 0
      · have mem3 : ∀ i j : Fin 5, ((q j).re - (q i).re) * (a.re - p.re) + ((q j).im - (q i).im) * (a.im - p.im) ≠ 0 →
            dist p a ∈ pinDist Λ := by
          intro i j h
          refine mem_union_right _ (mem_union_left _ (mem_image.2 ⟨_, ?_, (lab3_eq hpa hpb hab hcol h).symm⟩))
          refine Fintype.mem_piFinset.2 fun k => ?_
          obtain ⟨l1, l2, l3⟩ := hlab _ (hqQ i); obtain ⟨l4, l5, l6⟩ := hlab _ (hqQ j)
          fin_cases k <;> assumption
        by_cases h1 : ((q 1).re - (q 0).re) * (a.re - p.re) + ((q 1).im - (q 0).im) * (a.im - p.im) = 0
        · by_cases h2 : ((q 2).re - (q 0).re) * (a.re - p.re) + ((q 2).im - (q 0).im) * (a.im - p.im) = 0
          · exfalso
            refine hqn 0 1 2 (by decide) (by decide) (by decide) ?_
            have hpos := (ne_iff_sq_pos.1 hpa)
            refine (mul_eq_zero.1 ?_).resolve_left hpos.ne'
            unfold cr
            linear_combination ((a.re - p.re) * ((q 2).im - (q 0).im) - (a.im - p.im) * ((q 2).re - (q 0).re)) * h1
              - ((a.re - p.re) * ((q 1).im - (q 0).im) - (a.im - p.im) * ((q 1).re - (q 0).re)) * h2
          · exact mem3 0 2 h2
        · exact mem3 0 1 h1
      · refine mem_union_right _ (mem_union_right _ (mem_biUnion.2
          ⟨(fun i => dist (q i) p, fun i => dist (q i) a, fun i => dist (q i) b), ?_, ?_⟩))
        · simp only [mem_product, tup, Fintype.mem_piFinset]
          exact ⟨fun i => (hlab _ (hqQ i)).1, fun i => (hlab _ (hqQ i)).2.1, fun i => (hlab _ (hqQ i)).2.2⟩
        · rw [Set.Finite.mem_toFinset]
          exact ⟨q, p, a, b, hcol, hqn, fun i => ⟨rfl, rfl, rfl⟩, rfl⟩
  intro x hx y hy
  obtain ⟨s, hs⟩ := lab2_eq hpa x y
  refine mem_union_right _ (mem_image.2 ⟨(dist p a, _, s), mem_product.2 ⟨hm, mem_product.2 ⟨?_, mem_univ _⟩⟩,
    hs.symm⟩)
  refine Fintype.mem_piFinset.2 fun k => ?_
  obtain ⟨l1, l2, l3⟩ := hlab _ hx; obtain ⟨l4, l5, l6⟩ := hlab _ hy
  fin_cases k <;> assumption

end

end Erdos132RareDistances
