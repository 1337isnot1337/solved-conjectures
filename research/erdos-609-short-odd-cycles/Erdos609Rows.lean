import Conjectures.Erdos609ShortOddCycles.Labels
import Erdos609Centers
import Erdos609Weights

/-!
# Signed rows from sparse centres

Within a row, at most one reachable centre uses each index. An unused
index gets a positive floor in the moment argument. A nearby centre
controls both the floor and cancellation in any other coordinate.
-/

namespace Erdos609ShortOddCycles
open Finset SimpleGraph Erdos609Moment
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {n L : ℕ} {p : ℝ}

private def mass (G : SimpleGraph V) (p : ℝ) (x z : V) : ℝ :=
  pw G p false x z ^ 2 + pw G p true x z ^ 2

/-- The two parity distances have sum greater than the excluded length. -/
private lemma pair_product (hp : 0 < p) (hp1 : p ≤ 1)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → L < c.length)
    (x z : V) :
    pw G p false x z ^ 2 * pw G p true x z ^ 2 ≤ (p ^ L) ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (pw_nonneg hp.le _ _ _) (pw_nonneg hp.le _ _ _)) ?_ 2
  by_cases h0 : PR G false x z
  · by_cases h1 : PR G true x z
    · simp only [pw, h0, h1, ite_true, ← pow_add]
      exact pow_le_pow_of_le_one hp.le hp1 (pd_sum_gt hno h0 h1).le
    · simp [pw, h1, hp.le]
  · simp [pw, h0, hp.le]

private lemma near_difference {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b ≤ (1 / 1000) ^ 2) (h : 1 / 4 ≤ a ∨ 1 / 4 ≤ b) :
    1 / 5 ≤ |a - b| ∧ a + b ≤ 10001 / 10000 * |a - b| := by
  rcases h with h | h
  · have hsmall : b ≤ 1 / 250000 := by nlinarith
    constructor <;> linarith [le_abs_self (a - b)]
  · have hsmall : a ≤ 1 / 250000 := by nlinarith
    constructor <;> linarith [neg_le_abs (a - b)]

private lemma near_center (hp : 0 < p) (hp1 : p ≤ 1) (hnear : 1 / 2 ≤ p ^ 128)
    (hδ : p ^ L ≤ 1 / 1000)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → L < c.length)
    {x y : V} (w : G.Walk x y) (hw : w.length ≤ 128) (l : V → ℝ) (hy : 1 ≤ l y) :
    1 / 5 ≤ |uv G p l x y| ∧ l y ^ 2 * mass G p x y ≤ 10001 / 10000 * |uv G p l x y| := by
  obtain ⟨hr, hd⟩ := pd_le w
  have h : (1 : ℝ) / 4 ≤ pw G p w.length.bodd x y ^ 2 := by
    simp only [pw, hr, ite_true]
    have he := hnear.trans (pow_le_pow_of_le_one hp.le hp1 (hd.trans hw))
    nlinarith
  have hmax : 1 / 4 ≤ pw G p false x y ^ 2 ∨ 1 / 4 ≤ pw G p true x y ^ 2 := by
    cases e : w.length.bodd <;> rw [e] at h
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨h₁, h₂⟩ := near_difference (sq_nonneg _) (sq_nonneg _)
    ((pair_product hp hp1 hno x y).trans (pow_le_pow_left₀ (by positivity) hδ 2)) hmax
  rw [uv, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine ⟨h₁.trans (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hy)), ?_⟩
  unfold mass
  linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (l y))]

/-- For any other centre the squared nearby label absorbs the cross term. -/
private lemma row_dominates (s : Centers G n) (x : V) (hp : 0 < p) (hp1 : p ≤ 1)
    (hnear : 1 / 2 ≤ p ^ 128) (hδ : p ^ L ≤ 1 / 1000)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → L < c.length)
    (l : V → ℝ) (hl : ∀ z ∈ s.points, 1 ≤ l z)
    (hs : ∀ z ∈ s.points, l z ^ 2 * p ^ L ≤ 1 / 16)
    (r : ℝ) (hr : 0 ≤ r) (hr2 : r ^ 2 = ∑ z, uv G p l x z ^ 2) :
    1 / 5 ≤ r ∧ ∀ z ∈ s.points, l z ^ 2 * mass G p x z ≤ 10001 / 10000 * r := by
  obtain ⟨y, hy, w, hw⟩ := s.near x
  obtain ⟨hbig, hsame⟩ := near_center hp hp1 hnear hδ hno w hw l (hl y hy)
  have hbig2 : 1 / 25 ≤ uv G p l x y ^ 2 := by
    have hb := pow_le_pow_left₀ (by norm_num) hbig 2
    rw [sq_abs] at hb
    linarith
  have hb : |uv G p l x y| ≤ r := by
    have he : uv G p l x y ^ 2 ≤ r ^ 2 := by
      rw [hr2]
      exact single_le_sum (f := fun z => uv G p l x z ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ y)
    nlinarith [sq_abs (uv G p l x y)]
  refine ⟨hbig.trans hb, ?_⟩
  intro z hz
  by_cases h : z = y
  · subst z
    exact hsame.trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hsum : uv G p l x z ^ 2 + uv G p l x y ^ 2 ≤ r ^ 2 := by
    rw [hr2, ← sum_pair (f := fun u => uv G p l x u ^ 2) h]
    exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hcross : l z ^ 4 * (pw G p false x z ^ 2 * pw G p true x z ^ 2) ≤
      (1 / 16) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (pair_product hp hp1 hno x z) (by positivity)).trans ?_
    have hpow := pow_le_pow_left₀ (by positivity) (hs z hz) 2
    linarith
  have hi : (l z ^ 2 * mass G p x z) ^ 2 ≤ r ^ 2 := by
    have he : (l z ^ 2 * mass G p x z) ^ 2 = uv G p l x z ^ 2 +
        4 * (l z ^ 4 * (pw G p false x z ^ 2 * pw G p true x z ^ 2)) := by
      unfold mass uv
      ring
    linarith
  have : l z ^ 2 * mass G p x z ≤ r := by nlinarith
  linarith

/-- Combine the raw masses with a common index before using the moment lemma.
Only one term in this sum can be nonzero. -/
private def grouped (s : Centers G n) (p : ℝ) (x : V) (j : Fin (n + 1)) : ℝ :=
  ∑ z ∈ s.points with s.idx z = j, mass G p x z

def Centers.boxWeight (s : Centers G n) (p δ : ℝ) (x : V) (j : Fin (n + 1)) : ℝ :=
  Real.sqrt (max δ (grouped s p x j))

omit [Fintype V] [DecidableEq V] in
lemma Centers.boxWeight_pos (s : Centers G n) (p : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x : V) (j : Fin (n + 1)) : 0 < s.boxWeight p δ x j :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le hδ (le_max_left _ _))

def Centers.label (s : Centers G n) (u : Fin (n + 1) → ℝ) (z : V) : ℝ :=
  if z ∈ s.points then (u (s.idx z))⁻¹ else 0

omit [Fintype V] [DecidableEq V] in
private lemma mass_zero {x z : V} (h : ¬Nonempty (G.Walk x z)) (p : ℝ) :
    mass G p x z = 0 := by
  have h0 (b : Bool) : ¬PR G b x z := by
    rintro ⟨_, _, w, _⟩
    exact h ⟨w⟩
  simp [mass, pw, h0]

omit [Fintype V] in
private lemma grouped_le (s : Centers G n) (x : V) (u : Fin (n + 1) → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ z ∈ s.points, s.label u z ^ 2 * mass G p x z ≤ b)
    (j : Fin (n + 1)) : (u j)⁻¹ ^ 2 * grouped s p x j ≤ b := by
  unfold grouped
  by_cases he : ∃ z ∈ s.points, s.idx z = j ∧ Nonempty (G.Walk x z)
  · obtain ⟨z, hz, hij, ⟨w⟩⟩ := he
    rw [sum_eq_single_of_mem z (mem_filter.mpr ⟨hz, hij⟩)]
    · simpa only [Centers.label, ite_eq_left hz, hij] using h z hz
    · intro y hy hne
      obtain ⟨hy', hyj⟩ := mem_filter.mp hy
      apply mass_zero
      rintro ⟨v⟩
      exact hne (s.unique x y z hy' hz v w (hyj.trans hij.symm))
  · have h0 : ∀ y ∈ s.points.filter (fun z => s.idx z = j), mass G p x y = 0 := by
      intro y hy
      obtain ⟨hy', hyj⟩ := mem_filter.mp hy
      exact mass_zero (fun hw => he ⟨y, hy', hyj, hw⟩) p
    rw [sum_eq_zero h0, mul_zero]
    exact hb

private lemma grouped_sum (s : Centers G n) (x : V) (p : ℝ) (u : Fin (n + 1) → ℝ) :
    ∑ z, (Fv G p (s.label u) true x z ^ 2 + Fv G p (s.label u) false x z ^ 2) =
      ∑ j, (u j)⁻¹ ^ 2 * grouped s p x j := by
  simp_rw [Fv_sq, ← mul_add, add_comm (pw G p true x _ ^ 2)]
  change ∑ z, s.label u z ^ 2 * mass G p x z = _
  rw [← sum_subset (subset_univ s.points)
    (fun z _ hz => by simp [Centers.label, hz])]
  rw [← sum_fiberwise s.points s.idx]
  refine sum_congr rfl fun j _ => ?_
  rw [grouped, Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨hz', hij⟩ := mem_filter.mp hz
  simp only [Centers.label, ite_eq_left hz', hij]

/-- A deterministic comparison with the score on the smaller box. -/
lemma Centers.row_bound (s : Centers G n) (x : V) (hp : 0 < p) (hp1 : p ≤ 1)
    (hnear : 1 / 2 ≤ p ^ 128) (hδ : p ^ L ≤ 1 / 1000)
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → L < c.length)
    (u : Fin (n + 1) → ℝ) (hu : ∀ j, 0 < u j) (hu1 : ∀ j, u j ≤ 1)
    (hs : ∀ j, (u j)⁻¹ ^ 2 * p ^ L ≤ 1 / 16)
    (r : ℝ) (hr : 0 ≤ r) (hr2 : r ^ 2 = ∑ z, uv G p (s.label u) x z ^ 2) :
    0 < r ∧ (∑ z, (Fv G p (s.label u) true x z ^ 2 +
      Fv G p (s.label u) false x z ^ 2)) / r ≤
      10001 / 10000 * score (s.boxWeight p (p ^ L) x) u := by
  have hl (z) (hz : z ∈ s.points) : 1 ≤ s.label u z := by
    rw [label, ite_eq_left hz]
    exact (one_le_inv₀ (hu _)).mpr (hu1 _)
  have hs' (z) (hz : z ∈ s.points) : s.label u z ^ 2 * p ^ L ≤ 1 / 16 := by
    rw [label, ite_eq_left hz]
    exact hs _
  obtain ⟨hr', hdom⟩ := row_dominates s x hp hp1 hnear hδ hno (s.label u) hl hs' r hr hr2
  have hr0 : 0 < r := by linarith
  let a (j : Fin (n + 1)) := (u j)⁻¹ ^ 2 * max (p ^ L) (grouped s p x j)
  let w := s.boxWeight p (p ^ L) x
  have hw (j) : 0 < w j := s.boxWeight_pos p (pow_pos hp L) x j
  have ha (j) : a j = (w j / u j) ^ 2 := by
    rw [div_pow, div_eq_mul_inv, ← inv_pow, mul_comm]
    unfold w boxWeight
    rw [Real.sq_sqrt (le_max_of_le_left (by positivity))]
  obtain ⟨j, _, hsum⟩ := score_max (Equiv.refl _) hw hu a ha
  have hm : a j ≤ 10001 / 10000 * r := by
    unfold a
    rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
    exact max_le (by linarith [hs j]) (grouped_le s x u (by positivity) hdom j)
  have hy : 0 ≤ score w u := by
    unfold score ratio
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  refine ⟨hr0, (div_le_iff₀ hr0).mpr ?_⟩
  rw [grouped_sum]
  calc
    _ ≤ ∑ t, a t := sum_le_sum fun _ _ =>
      mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _)
    _ = _ := hsum
    _ ≤ 10001 / 10000 * r * score w u := mul_le_mul_of_nonneg_right hm hy
    _ = 10001 / 10000 * score w u * r := by ring

end
end Erdos609ShortOddCycles
