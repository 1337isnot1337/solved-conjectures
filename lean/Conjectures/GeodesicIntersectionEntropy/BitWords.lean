import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-!
# Counting binary words by inversions

Section 5 of `PIECES.md`. An inversion of a binary word is a one before a zero. Families of `m`
words of length at most `n` with at most `B` inversions in total number at most
`(n + 1) ^ (2m) exp (2π √(mB/6))`. In the application `m = 6Q`.
-/

open Finset

namespace GeodesicIntersectionEntropy

/-- The number of pairs consisting of a one and a later zero. -/
def inversions : List Bool → ℕ
  | [] => 0
  | true :: w => w.count false + inversions w
  | false :: w => inversions w

/-- Words with `a` zeros and `b` ones. -/
def words : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | a + 1, 0 => (words a 0).image (false :: ·)
  | 0, b + 1 => (words 0 b).image (true :: ·)
  | a + 1, b + 1 => (words a (b + 1)).image (false :: ·) ∪ (words (a + 1) b).image (true :: ·)
termination_by a b => a + b

theorem mem_words (w : List Bool) : ∀ a b, w ∈ words a b ↔ w.count false = a ∧ w.count true = b := by
  induction w with
  | nil =>
    intro a b
    rcases a with _ | a <;> rcases b with _ | b <;> simp [words]
  | cons x w ih =>
    intro a b
    rcases a with _ | a <;> rcases b with _ | b <;> cases x <;> simp [words, ih]

theorem cons_injective (x : Bool) : Function.Injective (x :: · : List Bool → List Bool) :=
  fun _ _ h => (List.cons.inj h).2

/-- The generating function of inversions is at most the partial Euler product. -/
theorem sum_inversions_le {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∀ a b : ℕ,
    ∑ w ∈ words a b, x ^ inversions w ≤ ∏ k ∈ range a, (1 - x ^ (k + 1))⁻¹
  | 0, 0 => by simp [words, inversions]
  | a + 1, 0 => by
    rw [words, sum_image (cons_injective false).injOn, prod_range_succ]
    have ih := sum_inversions_le h0 h1 a 0
    have h2 : x ^ (a + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
    have h3 : 1 ≤ (1 - x ^ (a + 1))⁻¹ :=
      (one_le_inv₀ (by linarith)).2 (by linarith [pow_pos h0 (a + 1)])
    have h4 : 0 ≤ ∑ w ∈ words a 0, x ^ inversions w := sum_nonneg fun _ _ => by positivity
    exact ih.trans (le_mul_of_one_le_right (h4.trans ih) h3)
  | 0, b + 1 => by
    rw [words, sum_image (cons_injective true).injOn]
    refine le_trans (le_of_eq (sum_congr rfl fun w hw => ?_)) (sum_inversions_le h0 h1 0 b)
    rw [inversions, ((mem_words w 0 b).1 hw).1, zero_add]
  | a + 1, b + 1 => by
    rw [words, sum_union, sum_image (cons_injective false).injOn,
      sum_image (cons_injective true).injOn]
    · have i1 := sum_inversions_le h0 h1 a (b + 1)
      have i2 := sum_inversions_le h0 h1 (a + 1) b
      have h2 : x ^ (a + 1) < 1 := pow_lt_one₀ h0.le h1 (by omega)
      have e : ∑ w ∈ words (a + 1) b, x ^ inversions (true :: w) =
          x ^ (a + 1) * ∑ w ∈ words (a + 1) b, x ^ inversions w := by
        rw [mul_sum]
        refine sum_congr rfl fun w hw => ?_
        rw [inversions, ((mem_words w _ _).1 hw).1, pow_add]
      have e2 : ∑ w ∈ words a (b + 1), x ^ inversions (false :: w) =
          ∑ w ∈ words a (b + 1), x ^ inversions w := rfl
      rw [e, e2]
      have h5 : ∏ k ∈ range a, (1 - x ^ (k + 1))⁻¹ =
          (1 - x ^ (a + 1)) * ∏ k ∈ range (a + 1), (1 - x ^ (k + 1))⁻¹ := by
        rw [prod_range_succ]
        have : 1 - x ^ (a + 1) ≠ 0 := by linarith
        field_simp
      have h6 := mul_le_mul_of_nonneg_left i2 (pow_pos h0 (a + 1)).le
      rw [h5] at i1
      linarith
    · rw [disjoint_left]
      intro w hw hw'
      obtain ⟨u, -, rfl⟩ := mem_image.1 hw
      obtain ⟨v, -, h⟩ := mem_image.1 hw'
      simp at h
termination_by a b => a + b

/-- The Euler product at `x = e ^ (-u)` is at most `exp (π² / (6u))`. -/
theorem euler_product_le {u : ℝ} (hu : 0 < u) (a : ℕ) :
    ∏ k ∈ range a, (1 - Real.exp (-u) ^ (k + 1))⁻¹ ≤ Real.exp (Real.pi ^ 2 / (6 * u)) := by
  set x := Real.exp (-u)
  have h0 : 0 < x := Real.exp_pos _
  have h1 : x < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hxk : ∀ k : ℕ, x ^ (k + 1) < 1 := fun k => pow_lt_one₀ h0.le h1 (by omega)
  have hlog : ∀ k : ℕ, HasSum (fun j : ℕ => (x ^ (k + 1)) ^ (j + 1) / (j + 1))
      (-Real.log (1 - x ^ (k + 1))) := fun k =>
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos (by positivity)]; exact hxk k)
  have hsum := hasSum_sum (s := range a) fun k _ => hlog k
  have hzeta : HasSum (fun j : ℕ => 1 / u * (1 / ((j : ℝ) + 1) ^ 2)) (1 / u * (Real.pi ^ 2 / 6)) := by
    have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at this
    exact this.mul_left _
  have hterm : ∀ j : ℕ, ∑ k ∈ range a, (x ^ (k + 1)) ^ (j + 1) / ((j : ℝ) + 1) ≤
      1 / u * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    set y := x ^ (j + 1)
    have hy0 : 0 < y := by positivity
    have hy1 : y < 1 := hxk j
    have e : ∀ k, (x ^ (k + 1)) ^ (j + 1) = y ^ (k + 1) := fun k => by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hgeom : ∑ k ∈ range a, y ^ (k + 1) ≤ y / (1 - y) := by
      simp_rw [pow_succ']
      rw [← mul_sum, geom_sum_eq hy1.ne, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hy0.le
      rw [← div_eq_mul_inv, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
      refine mul_le_of_le_one_left (inv_nonneg.2 (by linarith)) (by linarith [pow_pos hy0 a])
    have hy : y / (1 - y) ≤ 1 / (u * (j + 1)) := by
      have h3 : y = Real.exp (-(u * (j + 1))) := by
        simp only [y, x, ← Real.exp_nat_mul]; push_cast; congr 1; ring
      have h4 := Real.add_one_le_exp (u * ((j : ℝ) + 1))
      have h5 : y * Real.exp (u * (j + 1)) = 1 := by rw [h3, ← Real.exp_add]; simp
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    simp_rw [e]
    rw [← sum_div]
    calc _ ≤ 1 / (u * ((j : ℝ) + 1)) / (j + 1) := by gcongr; exact hgeom.trans hy
      _ = _ := by field_simp
  have hle := hasSum_le hterm hsum hzeta
  have hpos : ∀ k ∈ range a, (1 - x ^ (k + 1))⁻¹ ≠ 0 := fun k _ =>
    inv_ne_zero (by linarith [hxk k])
  rw [← Real.exp_log (prod_pos fun k (_ : k ∈ range a) =>
    inv_pos.2 (show 0 < 1 - x ^ (k + 1) by linarith [hxk k])), Real.exp_le_exp, Real.log_prod hpos]
  simp_rw [Real.log_inv]
  refine hle.trans (le_of_eq ?_)
  field_simp

/-- Words of length at most `n`. -/
def shortWords (n : ℕ) : Finset (List Bool) :=
  ((range (n + 1)) ×ˢ (range (n + 1))).biUnion fun p => words p.1 p.2

theorem mem_shortWords {n : ℕ} {w : List Bool} (h : w.length ≤ n) : w ∈ shortWords n := by
  have h1 := List.count_le_length (a := false) (l := w)
  have h2 := List.count_le_length (a := true) (l := w)
  exact mem_biUnion.2 ⟨(w.count false, w.count true), by simp; omega, (mem_words _ _ _).2 ⟨rfl, rfl⟩⟩

theorem sum_shortWords_le {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ∑ w ∈ shortWords n, Real.exp (-u) ^ inversions w ≤
      ((n : ℝ) + 1) ^ 2 * Real.exp (Real.pi ^ 2 / (6 * u)) := by
  rw [shortWords, sum_biUnion]
  swap
  · rintro p - p' - hne
    rw [Function.onFun, disjoint_left]
    intro w h h'
    have h1 := (mem_words _ _ _).1 h
    have h2 := (mem_words _ _ _).1 h'
    exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  refine (sum_le_card_nsmul _ _ _ fun p _ =>
    (sum_inversions_le (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith)) p.1 p.2).trans
      (euler_product_le hu p.1)).trans (le_of_eq ?_)
  rw [card_product, card_range, nsmul_eq_mul]; push_cast; ring

variable {ι : Type*} [Fintype ι]

/-- Families of words of length at most `n` with at most `B` inversions altogether. -/
def wordFamilies (ι : Type*) [Fintype ι] (n : ℕ) (B : ℝ) : Set (ι → List Bool) :=
  {f | (∀ i, (f i).length ≤ n) ∧ ((∑ i, inversions (f i) : ℕ) : ℝ) ≤ B}

theorem wordFamilies_subset [DecidableEq ι] (n : ℕ) (B : ℝ) :
    wordFamilies ι n B ⊆ Fintype.piFinset fun _ : ι => shortWords n := fun f hf => by
  simpa using fun i => mem_shortWords (hf.1 i)

theorem wordFamilies_finite (n : ℕ) (B : ℝ) : (wordFamilies ι n B).Finite := by
  classical exact (finite_toSet _).subset (wordFamilies_subset n B)

/-- The bound before optimizing `u`. -/
theorem card_wordFamilies_le_exp {u : ℝ} (hu : 0 < u) (n : ℕ) (B : ℝ) :
    ((wordFamilies ι n B).ncard : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * Fintype.card ι) *
      Real.exp (u * B + Fintype.card ι * Real.pi ^ 2 / (6 * u)) := by
  classical
  have hf := wordFamilies_finite (ι := ι) n B
  have hsub : hf.toFinset ⊆ Fintype.piFinset fun _ : ι => shortWords n := by
    intro f h; simpa using wordFamilies_subset n B ((Set.Finite.mem_toFinset hf).1 h)
  have h1 : ((wordFamilies ι n B).ncard : ℝ) = ∑ _f ∈ hf.toFinset, (1 : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hf]; simp
  have h2 : ∀ f ∈ hf.toFinset, (1 : ℝ) ≤
      Real.exp (u * B) * ∏ i, Real.exp (-u) ^ inversions (f i) := by
    intro f h
    have hB := ((Set.Finite.mem_toFinset hf).1 h).2
    rw [prod_pow_eq_pow_sum, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.one_le_exp
    nlinarith
  rw [h1]
  refine (sum_le_sum h2).trans ?_
  rw [← mul_sum]
  have h3 : ∑ f ∈ hf.toFinset, ∏ i, Real.exp (-u) ^ inversions (f i) ≤
      (((n : ℝ) + 1) ^ 2 * Real.exp (Real.pi ^ 2 / (6 * u))) ^ Fintype.card ι := by
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
    rw [sum_prod_piFinset (shortWords n) fun _ w => Real.exp (-u) ^ inversions w, prod_const,
      card_univ]
    gcongr
    exact sum_shortWords_le hu n
  refine (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, Real.exp_add]
  have : Fintype.card ι * (Real.pi ^ 2 / (6 * u)) = Fintype.card ι * Real.pi ^ 2 / (6 * u) := by ring
  rw [this]; ring

/-- The count of bit words of Section 5 of `PIECES.md`: for `6Q` words the bound is
`(n + 1) ^ (12Q) exp (2π √(QB))`. -/
theorem card_wordFamilies_le {Q : ℝ} (hQ : 0 < Q) (hcard : (Fintype.card ι : ℝ) = 6 * Q) (n : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    ((wordFamilies ι n B).ncard : ℝ) ≤
      ((n : ℝ) + 1) ^ (2 * Fintype.card ι) * Real.exp (2 * Real.pi * √(Q * B)) := by
  have hpi := Real.pi_pos
  have h0 : ∀ u > 0, ((wordFamilies ι n B).ncard : ℝ) ≤
      ((n : ℝ) + 1) ^ (2 * Fintype.card ι) * Real.exp (u * B + Q * Real.pi ^ 2 / u) := by
    intro u hu
    refine (card_wordFamilies_le_exp hu n B).trans (le_of_eq ?_)
    rw [hcard]; congr 3; field_simp
  rcases hB.eq_or_lt with rfl | hB
  · -- let `u` tend to infinity
    have hlim : Filter.Tendsto (fun u : ℝ => ((n : ℝ) + 1) ^ (2 * Fintype.card ι) *
        Real.exp (u * 0 + Q * Real.pi ^ 2 / u)) Filter.atTop
        (nhds (((n : ℝ) + 1) ^ (2 * Fintype.card ι) * Real.exp 0)) := by
      refine Filter.Tendsto.const_mul _ ((Real.continuous_exp.tendsto 0).comp ?_)
      simpa using Filter.Tendsto.div_atTop (tendsto_const_nhds (x := Q * Real.pi ^ 2))
        Filter.tendsto_id
    have := ge_of_tendsto hlim ((Filter.eventually_gt_atTop 0).mono fun u hu => h0 u hu)
    simpa using this
  · refine (h0 (Real.pi * √(Q / B)) (by positivity)).trans (le_of_eq ?_)
    congr 2
    have h1 : √(Q / B) * B = √(Q * B) := by
      rw [Real.sqrt_div hQ.le, Real.sqrt_mul hQ.le, div_mul_eq_mul_div, div_eq_iff (by positivity),
        mul_assoc, Real.mul_self_sqrt hB.le]
    have h2 : Q / √(Q / B) = √(Q * B) := by
      rw [Real.sqrt_div hQ.le, Real.sqrt_mul hQ.le, div_div_eq_mul_div, div_eq_iff (by positivity),
        mul_right_comm, Real.mul_self_sqrt hQ.le]
    calc _ = Real.pi * (√(Q / B) * B) + Real.pi * (Q / √(Q / B)) := by field_simp
      _ = _ := by rw [h1, h2]; ring

end GeodesicIntersectionEntropy
