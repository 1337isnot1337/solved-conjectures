import Conjectures.Erdos132RareDistances.Squeeze
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Pigeonhole

/-!
# No circle contains too many points

If a planar set of `n = t ^ 48` points has at most `t ^ 44` rare distances and `t` is at least an
absolute constant, then no circle contains more than `t ^ 45 = n ^ (15 / 16)` of its points.
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- The points of `P` on the circle of radius `a` about `o`. -/
def shell (P : Finset ℂ) (o : ℂ) (a : ℝ) : Finset ℂ := P.filter fun z => dist z o = a

/-- The angles of a shell. -/
def angles (P : Finset ℂ) (o : ℂ) (a : ℝ) : Finset ℝ := (shell P o a).image fun z => (z - o).arg

theorem polar (o z w : ℂ) : dist z w ^ 2 = dist z o ^ 2 + dist w o ^ 2
    - 2 * dist z o * dist w o * Real.cos ((z - o).arg - (w - o).arg) := by
  have e1 := Complex.norm_mul_cos_arg (z - o); have e2 := Complex.norm_mul_sin_arg (z - o)
  have e3 := Complex.norm_mul_cos_arg (w - o); have e4 := Complex.norm_mul_sin_arg (w - o)
  rw [← Complex.dist_eq] at e1 e2 e3 e4
  rw [Real.cos_sub, dist_sq z w, dist_sq z o, dist_sq w o]
  have : 2 * dist z o * dist w o * (Real.cos (z - o).arg * Real.cos (w - o).arg
      + Real.sin (z - o).arg * Real.sin (w - o).arg)
      = 2 * ((z - o).re * (w - o).re + (z - o).im * (w - o).im) := by
    rw [← e1, ← e2, ← e3, ← e4]; ring
  rw [this]; simp only [Complex.sub_re, Complex.sub_im]; ring

theorem card_angles (P : Finset ℂ) (o : ℂ) {a : ℝ} :
    (angles P o a).card = (shell P o a).card := by
  refine card_image_of_injOn fun z hz w hw h => ?_
  have hz := (mem_filter.1 (mem_coe.1 hz)).2; have hw := (mem_filter.1 (mem_coe.1 hw)).2
  rw [Complex.dist_eq] at hz hw
  have := Complex.ext_norm_arg (hz.trans hw.symm) h
  exact sub_left_injective this

theorem floor_arg_sub (z w : ℂ) : ⌊(z.arg - w.arg) / Real.pi⌋ ∈ Icc (-2 : ℤ) 1 := by
  have pp := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg z; have h2 := Complex.arg_le_pi z
  have h3 := Complex.neg_pi_lt_arg w; have h4 := Complex.arg_le_pi w
  rw [mem_Icc, Int.le_floor]
  constructor
  · rw [le_div_iff₀ pp]; push_cast; linarith
  · rw [← Int.lt_add_one_iff, Int.floor_lt, div_lt_iff₀ pp]; push_cast; linarith

/-- The difference set of the angles of a shell. -/
def angleDiff (P : Finset ℂ) (o : ℂ) (a : ℝ) : Finset ℝ :=
  (angles P o a ×ˢ angles P o a).image fun p => p.1 - p.2

theorem card_angleDiff (P : Finset ℂ) (o : ℂ) {a : ℝ} (ha : 0 < a) :
    (angleDiff P o a).card ≤ 4 * ((distances P).card + 1) := by
  have h : (angleDiff P o a).card ≤ ((insert 0 (distances P)) ×ˢ Icc (-2 : ℤ) 1).card := by
    refine card_le_card_of_injOn
      (fun δ => (Real.sqrt (2 * a ^ 2 * (1 - Real.cos δ)), ⌊δ / Real.pi⌋)) ?_ ?_
    · intro δ hδ
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 (mem_coe.1 hδ)
      obtain ⟨hu, hv⟩ := mem_product.1 huv
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hu
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      have hz := mem_filter.1 hz; have hw := mem_filter.1 hw
      refine mem_product.2 ⟨?_, floor_arg_sub _ _⟩
      have := polar o z w
      rw [hz.2, hw.2] at this
      have e : 2 * a ^ 2 * (1 - Real.cos ((z - o).arg - (w - o).arg)) = dist z w ^ 2 := by
        rw [this]; ring
      dsimp only
      rw [e, Real.sqrt_sq dist_nonneg, mem_insert]
      by_cases hzw : z = w
      · left; rw [hzw, dist_self]
      · right; exact dist_mem_distances hz.1 hw.1 hzw
    · intro δ _ δ' _ he
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      rw [Real.sqrt_inj (by have := Real.cos_le_one δ; have : 0 ≤ 1 - Real.cos δ := by linarith
                            positivity)
        (by have := Real.cos_le_one δ'; have : 0 ≤ 1 - Real.cos δ' := by linarith
            positivity)] at h1
      have h3 : Real.cos δ = Real.cos δ' := by
        have : 2 * a ^ 2 ≠ 0 := by positivity
        linarith [mul_left_cancel₀ this h1]
      have pp := Real.pi_pos
      have key : ∀ x : ℝ, x - ⌊x / Real.pi⌋ * Real.pi ∈ Set.Icc 0 Real.pi := by
        intro x
        have h1 := Int.floor_le (x / Real.pi); have h2 := Int.lt_floor_add_one (x / Real.pi)
        rw [le_div_iff₀ pp] at h1; rw [div_lt_iff₀ pp] at h2
        constructor <;> nlinarith
      have k1 := key δ; have k2 := key δ'
      rw [← h2] at k2
      have := Real.injOn_cos k1 k2 (by rw [Real.cos_sub_int_mul_pi, Real.cos_sub_int_mul_pi, h3])
      linarith
  rw [card_product] at h
  have := card_insert_le 0 (distances P)
  simp only [Int.card_Icc] at h
  norm_num at h
  omega

/-- Two pinned families of chords of two shells share few lengths. -/
theorem overlap (P : Finset ℂ) (o : ℂ) (n : ℕ) (hn : (distances P).card + 1 ≤ n)
    {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') {p p' : ℂ}
    (hp : dist p o = b) (hp' : dist p' o = b')
    (hab : ¬ (a * b = a' * b' ∧ a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2)) (W : Finset ℝ)
    (hW : ∀ d ∈ W, 0 ≤ d ∧ (∃ z ∈ shell P o a, dist z p = d) ∧ ∃ z ∈ shell P o a', dist z p' = d)
    (m : ℕ) (hm : 16 * m < W.card) :
    m ^ 3 * ((shell P o a).card * (shell P o a').card) ≤ 108 * (4 * n) ^ 4 := by
  choose! h0 h1 h2 using hW
  choose! z hz hzp using h1
  choose! w hw hwp using h2
  let x : ℝ → ℝ := fun d => (z d - o).arg - (p - o).arg
  let y : ℝ → ℝ := fun d => (w d - o).arg - (p' - o).arg
  have ex : ∀ d ∈ W, d ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos (x d) := by
    intro d hd
    have := polar o (z d) p
    rwa [hzp d hd, hp, (mem_filter.1 (hz d hd)).2] at this
  have ey : ∀ d ∈ W, d ^ 2 = a' ^ 2 + b' ^ 2 - 2 * a' * b' * Real.cos (y d) := by
    intro d hd
    have := polar o (w d) p'
    rwa [hwp d hd, hp', (mem_filter.1 (hw d hd)).2] at this
  obtain ⟨⟨k, l⟩, -, hkl⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := W) (t := Icc (-2 : ℤ) 1 ×ˢ Icc (-2 : ℤ) 1)
    (f := fun d => (⌊x d / Real.pi⌋, ⌊y d / Real.pi⌋)) (n := m)
    (fun d _ => mem_product.2 ⟨floor_arg_sub _ _, floor_arg_sub _ _⟩) (by simpa using hm)
  set W0 := W.filter fun d => (⌊x d / Real.pi⌋, ⌊y d / Real.pi⌋) = (k, l) with hW0
  have h00 : ∀ d ∈ W0, d ∈ W ∧ ⌊x d / Real.pi⌋ = k ∧ ⌊y d / Real.pi⌋ = l := by
    intro d hd
    have := mem_filter.1 hd
    exact ⟨this.1, congrArg Prod.fst this.2, congrArg Prod.snd this.2⟩
  let δ : ℕ → ℝ := fun i => if h : i < W0.card then W0.orderEmbOfFin rfl ⟨i, h⟩ else 0
  have hδ : ∀ i ≤ m, δ i ∈ W0 := by
    intro i hi
    have : i < W0.card := by omega
    simp only [δ, this, dite_eq_left]; exact orderEmbOfFin_mem _ _ _
  have hδlt : ∀ i < m, δ i < δ (i + 1) := by
    intro i hi
    have h1 : i < W0.card := by omega
    have h2 : i + 1 < W0.card := by omega
    simp only [δ, h1, h2, dite_eq_left]
    exact (W0.orderEmbOfFin rfl).strictMono (by rw [Fin.lt_def]; exact Nat.lt_succ_self i)
  have sqlt : ∀ i < m, δ i ^ 2 < δ (i + 1) ^ 2 := fun i hi =>
    pow_lt_pow_left₀ (hδlt i hi) (h0 _ (h00 _ (hδ i hi.le)).1) two_ne_zero
  have cx : ∀ i < m, Real.cos (x (δ (i + 1))) < Real.cos (x (δ i)) := by
    intro i hi
    have h := sqlt i hi
    rw [ex _ (h00 _ (hδ i hi.le)).1, ex _ (h00 _ (hδ (i + 1) hi)).1] at h
    have : 0 < 2 * a * b := by positivity
    exact lt_of_mul_lt_mul_left (by linarith) this.le
  have cy : ∀ i < m, Real.cos (y (δ (i + 1))) < Real.cos (y (δ i)) := by
    intro i hi
    have h := sqlt i hi
    rw [ey _ (h00 _ (hδ i hi.le)).1, ey _ (h00 _ (hδ (i + 1) hi)).1] at h
    have : 0 < 2 * a' * b' := by positivity
    exact lt_of_mul_lt_mul_left (by linarith) this.le
  have fx := fun i (hi : i ≤ m) => (h00 _ (hδ i hi)).2.1
  have fy := fun i (hi : i ≤ m) => (h00 _ (hδ i hi)).2.2
  rw [← card_angles, ← card_angles]
  have mono : ∀ (q : ℝ → ℝ) (j : ℤ), (∀ i ≤ m, ⌊q (δ i) / Real.pi⌋ = j) →
      (∀ i < m, Real.cos (q (δ (i + 1))) < Real.cos (q (δ i))) →
      (∀ i < m, q (δ i) < q (δ (i + 1))) ∨ (∀ i < m, q (δ (i + 1)) < q (δ i)) := by
    intro q j h1 h2
    rcases cos_piece j with h | h
    · exact Or.inr fun i hi => h _ _ (h1 _ hi) (h1 _ hi.le) (h2 i hi)
    · exact Or.inl fun i hi => h _ _ (h1 _ hi) (h1 _ hi.le) (h2 i hi)
  refine squeeze_signed m (4 * n) (fun i => x (δ i)) (fun i => y (δ i))
    ((angles P o a).image fun u => u - (p - o).arg) ((angles P o a').image fun u => u - (p' - o).arg)
    (angleDiff P o a) (angleDiff P o a') (mono x k fx cx) (mono y l fy cy) ?_ ?_
    ((card_angleDiff P o ha).trans (by omega)) ((card_angleDiff P o ha').trans (by omega)) ?_ |>.trans'
    (le_of_eq ?_)
  · intro i hi u hu
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    refine mem_image.2 ⟨((z (δ i) - o).arg, v), mem_product.2 ⟨mem_image_of_mem _
      (hz _ (h00 _ (hδ i hi)).1), hv⟩, ?_⟩
    simp only [x]; ring
  · intro i hi u hu
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    refine mem_image.2 ⟨((w (δ i) - o).arg, v), mem_product.2 ⟨mem_image_of_mem _
      (hw _ (h00 _ (hδ i hi)).1), hv⟩, ?_⟩
    simp only [y]; ring
  · intro h k'
    rcases Finset.eq_empty_or_nonempty ((range m).filter fun i =>
      x (δ (i + 1)) - x (δ i) = h ∧ y (δ (i + 1)) - y (δ i) = k') with he | ⟨i0, hi0⟩
    · rw [he]; simp
    obtain ⟨hi0, e1, e2⟩ := mem_filter.1 hi0
    have hi0 := mem_range.1 hi0
    have sh : Real.sin h ≠ 0 := by
      rw [← e1]; refine sin_ne_of_piece (fx i0 hi0.le) (fx _ hi0) fun he => ?_
      have := cx i0 hi0; rw [he] at this; exact lt_irrefl _ this
    have sk : Real.sin k' ≠ 0 := by
      rw [← e2]; refine sin_ne_of_piece (fy i0 hi0.le) (fy _ hi0) fun he => ?_
      have := cy i0 hi0; rw [he] at this; exact lt_irrefl _ this
    have hne : a' * b' ≠ 0 := by positivity
    obtain ⟨R, hR, hdeg, hroot⟩ := trig_poly ((a' ^ 2 + b' ^ 2 - a ^ 2 - b ^ 2) / (2 * (a' * b')))
      (a * b / (a' * b')) h k' (by positivity) (by
        rintro ⟨q1, q2⟩
        rw [div_eq_one_iff_eq hne] at q2
        rw [div_eq_zero_iff] at q1
        rcases q1 with q1 | q1
        · exact hab ⟨q2, by linarith⟩
        · exact hne (by linarith)) sh sk
    have curve : ∀ i ≤ m, Real.cos (y (δ i)) = (a' ^ 2 + b' ^ 2 - a ^ 2 - b ^ 2) / (2 * (a' * b'))
        + a * b / (a' * b') * Real.cos (x (δ i)) := by
      intro i hi
      have g1 := ex _ (h00 _ (hδ i hi)).1; have g2 := ey _ (h00 _ (hδ i hi)).1
      field_simp
      linarith
    refine (card_le_card_of_injOn (t := R.roots.toFinset) (fun i => Real.cos (x (δ i))) ?_ ?_).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' R).trans hdeg))
    · intro i hi
      obtain ⟨hi, e1, e2⟩ := mem_filter.1 (mem_coe.1 hi)
      have hi := mem_range.1 hi
      refine mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hR).2 ?_))
      refine hroot _ (y (δ i)) (curve i hi.le) ?_
      rw [← e1, ← e2, add_sub_cancel, add_sub_cancel]; exact curve _ hi
    · have anti : ∀ i ≤ m, ∀ j ≤ m, i < j → Real.cos (x (δ j)) < Real.cos (x (δ i)) := by
        intro i _ j hj hij
        induction j, hij using Nat.le_induction with
        | base => exact cx i hj
        | succ j hij ih => exact (cx j hj).trans (ih (by omega))
      intro i hi j hj he
      have hi := (mem_range.1 (mem_filter.1 (mem_coe.1 hi)).1).le
      have hj := (mem_range.1 (mem_filter.1 (mem_coe.1 hj)).1).le
      dsimp only at he
      rcases lt_trichotomy i j with h | h | h
      · exact absurd he (anti i hi j hj h).ne'
      · exact h
      · exact absurd he (anti j hj i hi h).ne
  · rw [card_image_of_injective _ sub_left_injective, card_image_of_injective _ sub_left_injective]

/-- Distances from a pin to a shell. -/
def pinned (P : Finset ℂ) (o p : ℂ) (a : ℝ) : Finset ℝ :=
  ((shell P o a).image fun z => dist z p) ∩ distances P

theorem card_shell_le_pinned (P : Finset ℂ) {o p : ℂ} (hp : p ∈ P) (hpo : p ≠ o) (a : ℝ) :
    (shell P o a).card ≤ 2 * (pinned P o p a).card + 1 := by
  have h : ((shell P o a).erase p).card ≤ 2 * (pinned P o p a).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun z => dist z p) ?_ 2 ?_
    · intro z hz
      have hz := mem_erase.1 (by simpa using hz)
      exact mem_inter.2 ⟨mem_image_of_mem _ hz.2,
        dist_mem_distances (mem_filter.1 hz.2).1 hp hz.1⟩
    · intro c _
      refine two_circles hpo _ (r := c) (s := a) fun z hz => ?_
      have hz := mem_filter.1 hz
      exact ⟨hz.2, (mem_filter.1 (mem_erase.1 hz.1).2).2⟩
  have := pred_card_le_card_erase (s := shell P o a) (a := p)
  omega

/-- Real form of the overlap bound. -/
theorem overlap_real (P : Finset ℂ) (o : ℂ) {t : ℝ} (ht : 40000 ≤ t) (hn : (P.card : ℝ) = t ^ 48)
    (hD : (distances P).card + 1 ≤ P.card)
    {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b') {p p' : ℂ}
    (hp : dist p o = b) (hp' : dist p' o = b')
    (hab : ¬ (a * b = a' * b' ∧ a ^ 2 + b ^ 2 = a' ^ 2 + b' ^ 2))
    (h1 : t ^ 39 ≤ (shell P o a).card) (h2 : t ^ 39 ≤ (shell P o a').card) :
    ((pinned P o p a ∩ pinned P o p' a').card : ℝ) ≤ 512 * t ^ 38 := by
  set W := pinned P o p a ∩ pinned P o p' a'
  have ht0 : 0 < t := by linarith
  have h38 : 1 ≤ t ^ 38 := one_le_pow₀ (by linarith)
  rcases Nat.eq_zero_or_pos W.card with h0 | h0
  · rw [h0]; push_cast; positivity
  set m := (W.card - 1) / 16 with hm
  have hm1 : 16 * m < W.card := by omega
  have hm2 : W.card ≤ 16 * m + 16 := by omega
  have key := overlap P o P.card hD ha hb ha' hb' hp hp' hab W (fun d hd => by
    obtain ⟨g1, g2⟩ := mem_inter.1 hd
    obtain ⟨z, hz, e⟩ := mem_image.1 (mem_inter.1 g1).1
    obtain ⟨w, hw, e'⟩ := mem_image.1 (mem_inter.1 g2).1
    exact ⟨(distances_pos (mem_inter.1 g1).2).le, ⟨z, hz, e⟩, w, hw, e'⟩) m hm1
  have key : (m : ℝ) ^ 3 * ((shell P o a).card * (shell P o a').card) ≤ 108 * (4 * P.card) ^ 4 := by
    exact_mod_cast key
  rw [hn] at key
  have h3 : t ^ 39 * t ^ 39 ≤ ((shell P o a).card : ℝ) * (shell P o a').card :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : (m : ℝ) ^ 3 * (t ^ 39 * t ^ 39) ≤ (31 * t ^ 38) ^ 3 * (t ^ 39 * t ^ 39) := by
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (key.trans ?_)
    have : (0 : ℝ) < t ^ 192 := by positivity
    nlinarith
  have h5 := le_of_mul_le_mul_right h4 (by positivity)
  have h6 : (m : ℝ) ≤ 31 * t ^ 38 := le_of_pow_le_pow_left₀ three_ne_zero (by positivity) h5
  have : (W.card : ℝ) ≤ 16 * m + 16 := by exact_mod_cast hm2
  linarith

theorem mem_shell {P : Finset ℂ} {o z : ℂ} {a : ℝ} : z ∈ shell P o a ↔ z ∈ P ∧ dist z o = a :=
  mem_filter

/-- No circle contains more than `n ^ (15 / 16)` of the points. -/
theorem circle_bound (P : Finset ℂ) {t : ℝ} (ht : 40000 ≤ t) (hn : (P.card : ℝ) = t ^ 48)
    (hK : ((rare P).card : ℝ) ≤ t ^ 44) (o : ℂ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ((shell P o a₀).card : ℝ) ≤ t ^ 45 := by
  by_contra hc
  push Not at hc
  have ht0 : 0 < t := by linarith
  set u := t ^ 44 with hu
  have u1 : 1 ≤ u := one_le_pow₀ (by linarith)
  have u48 : 40000 ^ 4 * u ≤ t ^ 48 := by
    rw [show t ^ 48 = t ^ 4 * u by rw [hu]; ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ht 4) (by positivity)
  have u45 : 40000 * u ≤ t ^ 45 := by
    rw [show t ^ 45 = t * u by rw [hu]; ring]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  have u42 : t ^ 42 ≤ u := pow_le_pow_right₀ (by linarith) (by norm_num)
  have u3 : t ^ 3 ≤ u := pow_le_pow_right₀ (by linarith) (by norm_num)
  have t3 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have hD0 : 2 * ((distances P).card : ℝ) ≤ P.card + 2 * (rare P).card := by
    exact_mod_cast two_mul_card_distances_le P
  have hD1 : 2 * ((distances P).card : ℝ) ≤ t ^ 48 + 2 * u := by rw [hn] at hD0; linarith
  have hD : (distances P).card + 1 ≤ P.card := by
    have : ((distances P).card : ℝ) + 1 ≤ P.card := by rw [hn]; linarith
    exact_mod_cast this
  have h39 : t ^ 39 ≤ (shell P o a₀).card :=
    (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hc.le
  set R := (P.image fun z => dist z o).filter fun a => 0 < a
  have hRmem : ∀ a ∈ R, 0 < a ∧ ∃ p ∈ P, dist p o = a := fun a ha =>
    ⟨(mem_filter.1 ha).2, mem_image.1 (mem_filter.1 ha).1⟩
  choose! hRpos pin hpinP hpin using hRmem
  have hpo : ∀ a ∈ R, pin a ≠ o := fun a ha h => by
    have := hpin a ha; rw [h, dist_self] at this; exact (hRpos a ha).ne this
  have ha₀R : a₀ ∈ R := by
    have : (shell P o a₀).Nonempty := by
      rw [← card_pos]; have : (0 : ℝ) < (shell P o a₀).card := (by positivity : (0:ℝ) < t ^ 39).trans_le h39
      exact_mod_cast this
    obtain ⟨z, hz⟩ := this
    exact mem_filter.2 ⟨mem_image.2 ⟨z, (mem_shell.1 hz).1, (mem_shell.1 hz).2⟩, ha₀⟩
  -- the union bound for a family of pin and shell radii
  have master : ∀ I : Finset (ℝ × ℝ), (∀ i ∈ I, i.1 ∈ R ∧ i.2 ∈ R ∧ t ^ 39 ≤ (shell P o i.2).card) →
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ (i.2 * i.1 = j.2 * j.1 ∧ i.2 ^ 2 + i.1 ^ 2 = j.2 ^ 2 + j.1 ^ 2)) →
      ∑ i ∈ I, (((shell P o i.2).card : ℝ) - 1) / 2 ≤ (distances P).card + I.card ^ 2 * (512 * t ^ 38) := by
    intro I hI hne
    have h := sum_card_le_biUnion I (fun i => pinned P o (pin i.1) i.2) ⌊512 * t ^ 38⌋₊ (by
      intro i hi j hj hij
      refine Nat.le_floor ?_
      exact overlap_real P o ht hn hD (hRpos _ (hI i hi).2.1) (hRpos _ (hI i hi).1)
        (hRpos _ (hI j hj).2.1) (hRpos _ (hI j hj).1) (hpin _ (hI i hi).1) (hpin _ (hI j hj).1)
        (hne i hi j hj hij) (hI i hi).2.2 (hI j hj).2.2)
    have h1 : (I.biUnion fun i => pinned P o (pin i.1) i.2).card ≤ (distances P).card :=
      card_le_card (biUnion_subset.2 fun i _ => inter_subset_right)
    have h2 : (⌊512 * t ^ 38⌋₊ : ℝ) ≤ 512 * t ^ 38 := Nat.floor_le (by positivity)
    have h3 : (∑ i ∈ I, ((pinned P o (pin i.1) i.2).card : ℝ)) ≤
        (distances P).card + I.card ^ 2 * ⌊512 * t ^ 38⌋₊ := by
      exact_mod_cast h.trans (Nat.add_le_add_right h1 _)
    refine (sum_le_sum fun i hi => ?_).trans (h3.trans ?_)
    · have := card_shell_le_pinned P (hpinP _ (hI i hi).1) (hpo _ (hI i hi).1) i.2
      have : ((shell P o i.2).card : ℝ) ≤ 2 * (pinned P o (pin i.1) i.2).card + 1 := by exact_mod_cast this
      linarith
    · gcongr
  by_cases hA : 5 * t ^ 3 < R.card
  · -- many shells
    obtain ⟨R', hR', hR'c⟩ := exists_subset_card_eq (s := R) (n := ⌈4 * t ^ 3⌉₊) (by
      have := Nat.ceil_lt_add_one (show 0 ≤ 4 * t ^ 3 by positivity)
      have : (⌈4 * t ^ 3⌉₊ : ℝ) ≤ R.card := by linarith
      exact_mod_cast this)
    have k1 : 4 * t ^ 3 ≤ (R'.card : ℝ) := by rw [hR'c]; exact Nat.le_ceil _
    have k2 : (R'.card : ℝ) ≤ 5 * t ^ 3 := by
      rw [hR'c]; have := Nat.ceil_lt_add_one (show 0 ≤ 4 * t ^ 3 by positivity); linarith
    have inj : Function.Injective fun b : ℝ => (b, a₀) := fun b b' h => congrArg Prod.fst h
    have := master (R'.image fun b => (b, a₀)) (by
      intro i hi
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hi
      exact ⟨hR' hb, ha₀R, h39⟩) (by
      intro i hi j hj hij
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hi
      obtain ⟨b', hb', rfl⟩ := mem_image.1 hj
      rintro ⟨h, -⟩
      exact hij (congrArg (fun b => (b, a₀)) (mul_left_cancel₀ ha₀.ne' h)))
    rw [sum_image (inj.injOn), card_image_of_injective _ inj] at this
    dsimp only at this
    rw [sum_const, nsmul_eq_mul] at this
    have l1 : (R'.card : ℝ) * ((t ^ 45 - 1) / 2) ≤ R'.card * (((shell P o a₀).card - 1) / 2) := by
      gcongr
    have l2 : 4 * t ^ 3 * ((t ^ 45 - 1) / 2) ≤ R'.card * ((t ^ 45 - 1) / 2) :=
      mul_le_mul_of_nonneg_right k1 (by linarith)
    have l3 : (R'.card : ℝ) ^ 2 * (512 * t ^ 38) ≤ (5 * t ^ 3) ^ 2 * (512 * t ^ 38) := by gcongr
    have l4 : 4 * t ^ 3 * ((t ^ 45 - 1) / 2) = 2 * t ^ 48 - 2 * t ^ 3 := by ring
    have l5 : (5 * t ^ 3) ^ 2 * (512 * t ^ 38) = 12800 * u := by rw [hu]; ring
    linarith
  push Not at hA
  have cover : (P.card : ℝ) ≤ 1 + ∑ a ∈ R, ((shell P o a).card : ℝ) := by
    have h1 : P ⊆ insert o (R.biUnion fun a => shell P o a) := by
      intro z hz
      by_cases h : z = o
      · rw [h]; exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_biUnion.2 ⟨dist z o, mem_filter.2 ⟨mem_image_of_mem _ hz,
          dist_pos.2 h⟩, mem_shell.2 ⟨hz, rfl⟩⟩)
    have := (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le 1))
    rw [add_comm]; exact_mod_cast this
  by_cases hone : ∃ b ∈ R, b ≠ a₀
  · obtain ⟨b, hb, hba⟩ := hone
    set L := R.filter fun a => t ^ 39 ≤ (shell P o a).card
    have inj : Function.Injective fun a : ℝ => (a, a) := fun b b' h => congrArg Prod.fst h
    have hnot : (b, a₀) ∉ L.image fun a => (a, a) := by
      intro h
      obtain ⟨a, -, h⟩ := mem_image.1 h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact hba (h1.symm.trans h2)
    have := master (insert (b, a₀) (L.image fun a => (a, a))) (by
      intro i hi
      rcases mem_insert.1 hi with rfl | hi
      · exact ⟨hb, ha₀R, h39⟩
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
        have := mem_filter.1 ha
        exact ⟨this.1, this.1, this.2⟩) (by
      have self : ∀ a : ℝ, 0 < a → a₀ * b = a * a → a₀ ^ 2 + b ^ 2 = a ^ 2 + a ^ 2 → False := by
        intro a _ h1 h2
        have : (b - a₀) ^ 2 = 0 := by nlinarith
        exact hba (by have := pow_eq_zero_iff two_ne_zero |>.1 this; linarith)
      intro i hi j hj hij
      rcases mem_insert.1 hi with rfl | hi <;> rcases mem_insert.1 hj with rfl | hj
      · exact absurd rfl hij
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hj
        rintro ⟨h1, h2⟩; exact self a (hRpos _ (mem_filter.1 ha).1) h1 h2
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
        rintro ⟨h1, h2⟩; exact self a (hRpos _ (mem_filter.1 ha).1) h1.symm h2.symm
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
        obtain ⟨a', ha', rfl⟩ := mem_image.1 hj
        rintro ⟨h1, -⟩
        have q1 := hRpos _ (mem_filter.1 ha).1; have q2 := hRpos _ (mem_filter.1 ha').1
        have : a = a' := by
          dsimp only at h1; nlinarith [mul_self_inj q1.le q2.le]
        exact hij (by rw [this]))
    rw [sum_insert hnot, sum_image inj.injOn, card_insert_of_notMem hnot,
      card_image_of_injective _ inj] at this
    dsimp only at this
    rw [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at this
    have hLc : (L.card : ℝ) ≤ 5 * t ^ 3 := by
      have : (L.card : ℝ) ≤ R.card := by exact_mod_cast card_le_card (filter_subset _ _)
      linarith
    have split := sum_filter_add_sum_filter_not R (fun a => t ^ 39 ≤ ((shell P o a).card : ℝ))
      (fun a => ((shell P o a).card : ℝ))
    have small : ∑ a ∈ R.filter (fun a => ¬ t ^ 39 ≤ ((shell P o a).card : ℝ)),
        ((shell P o a).card : ℝ) ≤ 5 * t ^ 42 := by
      calc _ ≤ ∑ a ∈ R.filter (fun a => ¬ t ^ 39 ≤ ((shell P o a).card : ℝ)), t ^ 39 :=
            sum_le_sum fun a ha => (not_le.1 (mem_filter.1 ha).2).le
        _ ≤ R.card * t ^ 39 := by
            rw [sum_const, nsmul_eq_mul]; gcongr; exact filter_subset _ _
        _ ≤ 5 * t ^ 3 * t ^ 39 := by gcongr
        _ = _ := by ring
    have l3 : ((L.card + 1 : ℕ) : ℝ) ^ 2 * (512 * t ^ 38) ≤ (6 * t ^ 3) ^ 2 * (512 * t ^ 38) := by
      push_cast; gcongr; linarith
    have l5 : (6 * t ^ 3) ^ 2 * (512 * t ^ 38) = 18432 * u := by rw [hu]; ring
    rw [hn] at cover
    linarith
  · push Not at hone
    have hR1 : R = {a₀} := eq_singleton_iff_unique_mem.2 ⟨ha₀R, hone⟩
    rw [hR1, sum_singleton, hn] at cover
    have hP : ∀ z ∈ P, z ≠ o → dist z o = a₀ := fun z hz h =>
      hone _ (mem_filter.2 ⟨mem_image_of_mem _ hz, dist_pos.2 h⟩)
    have hrare : distances P ⊆ insert a₀ (rare P) := by
      intro d hd
      by_cases hda : d = a₀
      · rw [hda]; exact mem_insert_self _ _
      refine mem_insert_of_mem (mem_rare.2 ⟨hd, ?_⟩)
      have hd0 := distances_pos hd
      rw [card_opairs, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      by_cases hxo : x = o
      · have : nbr P d x = ∅ := by
          refine filter_eq_empty_iff.2 fun y hy h => ?_
          by_cases hyo : y = o
          · rw [hxo, hyo, dist_self] at h; exact hd0.ne h
          · rw [hxo, dist_comm, hP y hy hyo] at h; exact hda h.symm
        rw [this]; simp
      · refine two_circles hxo _ (r := d) (s := a₀) fun y hy => ?_
        have hy := mem_filter.1 hy
        refine ⟨by rw [dist_comm]; exact hy.2, hP y hy.1 ?_⟩
        rintro rfl
        exact hda (hy.2.symm.trans (hP x hx hxo))
    have h1 := (card_le_card hrare).trans (card_insert_le _ _)
    have h2 := card_shell_le_pinned P (hpinP _ ha₀R) (hpo _ ha₀R) a₀
    have h3 : (pinned P o (pin a₀) a₀).card ≤ (distances P).card := card_le_card inter_subset_right
    have h4 : ((shell P o a₀).card : ℝ) ≤ 2 * ((rare P).card + 1) + 1 := by
      exact_mod_cast h2.trans (by omega)
    linarith

end

end Erdos132RareDistances
