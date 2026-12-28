import Conjectures.InterleavingConvexCurves.Curves
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Sign.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# Alternating Tverberg partitions

Corollary 5 of the written proof. An order-type homogeneous sequence in `ℝ^d` has order at most
`d`, so Theorem 3 bounds the number of points that force an alternating Tverberg partition, also
after the removal of `t` points.
-/

open Set

namespace InterleavingConvexCurves

/-! ### Alternating subsequences -/

/-- A sign change `p` with exactly `N` other sign changes up to its end is the end of an
alternating subsequence of length `N + 2`. -/
lemma alternating_aux {n : ℕ} (a : Fin n → ℝ) (N : ℕ) : ∀ p ∈ changes a,
    ((changes a).filter fun p' => p'.2 ≤ p.2).card = N + 1 →
    ∃ g : Fin (N + 2) → Fin n, StrictMono g ∧
      (∀ k : Fin (N + 1), a (g k.castSucc) * a (g k.succ) < 0) ∧ g (Fin.last _) = p.2 := by
  classical
  induction N with
  | zero =>
    intro p hp _
    obtain ⟨h1, h2, -⟩ := mem_changes.1 hp
    refine ⟨![p.1, p.2], ?_, ?_, rfl⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      exact h1
    · intro i
      fin_cases i
      exact h2
  | succ N ih =>
    intro p hp hcard
    obtain ⟨h1, h2, h3⟩ := mem_changes.1 hp
    set C := (changes a).filter fun p' => p'.2 ≤ p.2 with hC
    have hpC : p ∈ C := Finset.mem_filter.2 ⟨hp, le_rfl⟩
    have hC' : (C.erase p).card = N + 1 := by rw [Finset.card_erase_of_mem hpC, hcard]; omega
    have hbefore : ∀ p' ∈ C.erase p, p'.2 ≤ p.1 := by
      intro p' hp'
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hp'
      obtain ⟨hch, hle⟩ := Finset.mem_filter.1 hmem
      rcases changes_separated hp hch hne.symm with h | h
      · exact absurd ((mem_changes.1 hch).1.trans_le hle) (not_lt.2 h)
      · exact h
    obtain ⟨p', hp', hmax⟩ := Finset.exists_max_image (C.erase p) (fun p => p.2)
      (Finset.card_pos.1 (by omega))
    have hp'ch : p' ∈ changes a := (Finset.mem_filter.1 (Finset.mem_erase.1 hp').2).1
    have hset : (changes a).filter (fun p'' => p''.2 ≤ p'.2) = C.erase p := by
      ext p''
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h4, h5⟩
        have h6 : p''.2 < p.2 := (h5.trans (hbefore p' hp')).trans_lt h1
        exact Finset.mem_erase.2 ⟨fun h => by simp [h] at h6, Finset.mem_filter.2 ⟨h4, h6.le⟩⟩
      · intro h4
        exact ⟨(Finset.mem_filter.1 (Finset.mem_erase.1 h4).2).1, hmax p'' h4⟩
    obtain ⟨g, hg1, hg2, hg3⟩ := ih p' hp'ch (by rw [hset, hC'])
    have hlt : p'.2 < p.2 := (hbefore p' hp').trans_lt h1
    -- the values at `p'.2` and `p.1` have the same sign
    have hsign : a p'.2 * a p.2 < 0 := by
      have n1 : a p.1 ≠ 0 := fun h0 => by simp [h0] at h2
      have n2 : a p'.2 ≠ 0 := fun h0 => by have := (mem_changes.1 hp'ch).2.1; simp [h0] at this
      have hnn : 0 < a p'.2 * a p.1 := by
        rcases (hbefore p' hp').eq_or_lt with h | h
        · rw [h]; exact mul_self_pos.2 n1
        · by_contra hcon
          obtain ⟨q, hq, h4, h5⟩ := exists_change a h
            (lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero n2 n1))
          have hq1 := (mem_changes.1 hq).1
          have hqC : q ∈ C.erase p := Finset.mem_erase.2
            ⟨fun h6 => by rw [h6] at h5; exact absurd h1 (not_lt.2 h5),
              Finset.mem_filter.2 ⟨hq, h5.trans h1.le⟩⟩
          exact absurd (hmax q hqC) (not_le.2 (h4.trans_lt hq1))
      have h7 : (a p'.2 * a p.1) * (a p.1 * a p.2) < 0 := mul_neg_of_pos_of_neg hnn h2
      have h8 : (a p'.2 * a p.1) * (a p.1 * a p.2) = (a p'.2 * a p.2) * (a p.1 * a p.1) := by ring
      rw [h8] at h7
      by_contra hcon
      exact absurd h7 (not_lt.2 (mul_nonneg (not_lt.1 hcon) (mul_self_nonneg _)))
    refine ⟨Fin.snoc g p.2, ?_, ?_, by simp⟩
    · rw [Fin.strictMono_iff_lt_succ]
      intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hg3]; exact hlt
      | cast i =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hg1 Fin.castSucc_lt_succ
    · intro i
      induction i using Fin.lastCases with
      | last => rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hg3]; exact hsign
      | cast i =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hg2 i

/-- More than `K` sign changes give an alternating subsequence of length `K + 2`. -/
lemma exists_alternating {n : ℕ} (a : Fin n → ℝ) {K : ℕ} (h : K < signChanges a) :
    ∃ g : Fin (K + 2) → Fin n, StrictMono g ∧
      ∀ k : Fin (K + 1), a (g k.castSucc) * a (g k.succ) < 0 := by
  classical
  obtain ⟨N, hN⟩ : ∃ N, signChanges a = N + 1 := ⟨signChanges a - 1, by omega⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (changes a) (fun p => p.2)
    (Finset.card_pos.1 (by unfold signChanges at h; omega))
  obtain ⟨g, hg1, hg2, -⟩ := alternating_aux a N p hp (by
    rw [Finset.filter_true_of_mem hmax]; exact hN)
  have hle : K + 2 ≤ N + 2 := by omega
  refine ⟨fun k => g (Fin.castLE hle k), hg1.comp (Fin.strictMono_castLE hle), fun k => ?_⟩
  exact hg2 ⟨k, by omega⟩

/-! ### Order-type homogeneous sequences -/

/-- The matrix with rows `(1, z_k)`, whose determinant gives the orientation of the `d + 1` points
`z_0, …, z_d` of `ℝ^d`. -/
def orientationMatrix {d : ℕ} (z : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun k => Fin.cons 1 fun j => z k j

/-- All `(d + 1)`-tuples of the sequence with increasing indices have the same nonzero
orientation. -/
def OrderTypeHomogeneous {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ ε : SignType, ε ≠ 0 ∧ ∀ g : Fin (d + 1) → Fin n, StrictMono g →
    SignType.sign (orientationMatrix fun k => x (g k)).det = ε

/-- An order-type homogeneous sequence in `ℝ^d` has order at most `d`. -/
theorem OrderTypeHomogeneous.orderAtMost {d n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin d)}
    (h : OrderTypeHomogeneous x) : OrderAtMost d x := by
  intro f
  by_contra hcon
  obtain ⟨g, hg1, hg2⟩ := exists_alternating (fun i => f (x i)) (not_le.1 hcon)
  obtain ⟨ε, hε, hor⟩ := h
  obtain ⟨c, b, hf⟩ : ∃ (c : ℝ) (b : Fin d → ℝ), ∀ z, f z = c + ∑ i, z i * b i :=
    ⟨_, _, affine_apply f⟩
  let M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
    Matrix.of fun k => Fin.cons (f (x (g k))) (Fin.cons 1 fun j => x (g k) j)
  have hdet : M.det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1
      ⟨Fin.cons (-1) (Fin.cons c b), fun h0 => ?_, ?_⟩
    · have := congrFun h0 0
      simp at this
    · ext k
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, hf, Pi.zero_apply]
      ring
  -- the values alternate along the subsequence
  have hsgn : ∀ k : Fin (d + 2), 0 < (-1) ^ (k : ℕ) * f (x (g k)) * f (x (g 0)) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have h0 := hg2 0
      have : f (x (g 0)) ≠ 0 := fun h1 => by simp [h1] at h0
      simpa using mul_self_pos.2 this
    | succ k ih =>
      have h1 : f (x (g k.castSucc)) * f (x (g k.succ)) < 0 := hg2 k
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ] at ih ⊢
      have h2 : 0 < f (x (g k.castSucc)) * f (x (g k.castSucc)) :=
        mul_self_pos.2 fun h0 => by simp [h0] at h1
      have h3 := mul_neg_of_pos_of_neg ih h1
      have h4 : (-1) ^ (k : ℕ) * f (x (g k.castSucc)) * f (x (g 0)) *
          (f (x (g k.castSucc)) * f (x (g k.succ)))
          = -(((-1) ^ (k : ℕ) * -1 * f (x (g k.succ)) * f (x (g 0))) *
            (f (x (g k.castSucc)) * f (x (g k.castSucc)))) := by ring
      rw [h4] at h3
      exact pos_of_mul_pos_left (by linarith) h2.le
  have hminor : ∀ k : Fin (d + 2),
      0 < (M.submatrix k.succAbove Fin.succ).det * ((ε : SignType) : ℝ) := by
    intro k
    have h1 : M.submatrix k.succAbove Fin.succ
        = orientationMatrix fun l => x (g (k.succAbove l)) := by
      ext i j; rfl
    have h2 := hor (fun l => g (k.succAbove l)) (hg1.comp (Fin.strictMono_succAbove k))
    rw [h1, ← h2]
    set D := (orientationMatrix fun l => x (g (k.succAbove l))).det
    have hD : D ≠ 0 := fun h0 => hε (by rw [← h2, h0, sign_zero])
    rw [mul_comm, sign_mul_self]
    exact abs_pos.2 hD
  have hsum : 0 < M.det * (f (x (g 0)) * ((ε : SignType) : ℝ)) := by
    rw [Matrix.det_succ_column_zero, Finset.sum_mul]
    refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
    have h1 := mul_pos (hsgn k) (hminor k)
    have h2 : M k 0 = f (x (g k)) := rfl
    rw [h2]
    calc (0 : ℝ) < _ := h1
      _ = _ := by ring
  rw [hdet, zero_mul] at hsum
  exact lt_irrefl _ hsum

/-! ### Corollary 5 -/

/-- **Corollary 5.** Let `x` be an order-type homogeneous sequence of `n ≥ r (t + 13d)` points in
`ℝ^d` and remove at most `t` points. Then the convex hulls of the `r` classes of remaining points
with indices congruent modulo `r` have a common point. -/
theorem alternating_tverberg {d r t n : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hn : r * (t + 13 * d) ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : OrderTypeHomogeneous x) (R : Finset (Fin n))
    (hR : R.card ≤ t) :
    ∃ p, ∀ j < r, p ∈ convexHull ℝ (x '' {i | (i : ℕ) % r = j ∧ i ∉ R}) := by
  classical
  -- the blocks that contain no removed point
  set I := (Finset.range (t + 13 * d)) \ R.image fun i : Fin n => (i : ℕ) / r with hI
  have hIcard : 13 * d ≤ I.card := by
    have h1 := Finset.le_card_sdiff (R.image fun i : Fin n => (i : ℕ) / r) (Finset.range (t + 13 * d))
    have h2 : (R.image fun i : Fin n => (i : ℕ) / r).card ≤ t := Finset.card_image_le.trans hR
    rw [Finset.card_range] at h1
    change _ ≤ I.card at h1
    omega
  let e : Fin (13 * d) → ℕ := fun k => I.orderEmbOfCardLe hIcard k
  have he : StrictMono e := (I.orderEmbOfCardLe hIcard).strictMono
  have heI : ∀ k, e k ∈ I := I.orderEmbOfCardLe_mem hIcard
  let cnt : Fin n → ℕ := fun i => (Finset.univ.filter fun k => e k < (i : ℕ) / r).card
  have hcnt : Monotone cnt := by
    intro i j hij
    refine Finset.card_le_card fun k hk => ?_
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans_le (Nat.div_le_div_right hij)⟩
  let β : Fin n → Fin (13 * d) := fun i => ⟨min (cnt i) (13 * d - 1), by omega⟩
  have hβ : Monotone β := fun i j hij => min_le_min_right _ (hcnt hij)
  have hβe : ∀ (i : Fin n) (k : Fin (13 * d)), (i : ℕ) / r = e k → β i = k := by
    intro i k hik
    have h1 : (Finset.univ.filter fun k' => e k' < (i : ℕ) / r) = Finset.Iio k := by
      ext k'
      simp [hik, he.lt_iff_lt]
    have h2 : cnt i = k := by simp only [cnt, h1, Fin.card_Iio]
    apply Fin.ext
    simp only [β, h2]
    have := k.2
    omega
  obtain ⟨p, hp⟩ := blocks_common_point hd x hx.orderAtMost β hβ le_rfl
  refine ⟨p, fun j hj => hp _ fun k => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 (heI k)
  rw [Finset.mem_range] at h1
  have hlt : r * e k + j < n := by
    calc r * e k + j < r * e k + r := by omega
      _ = r * (e k + 1) := by ring
      _ ≤ r * (t + 13 * d) := Nat.mul_le_mul_left _ h1
      _ ≤ n := hn
  have hdiv : (r * e k + j) / r = e k := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
  refine ⟨⟨r * e k + j, hlt⟩, ⟨?_, fun hmem => h2 ?_⟩, hβe _ _ hdiv⟩
  · simp [Nat.mod_eq_of_lt hj]
  · exact Finset.mem_image.2 ⟨_, hmem, hdiv⟩

/-- The number `n` forces alternating Tverberg partitions into `r` parts with tolerance `t` in
`ℝ^d`: for every order-type homogeneous sequence of length `n` and after the removal of any at most
`t` points, the convex hulls of the `r` classes of indices modulo `r` have a common point. -/
def ForcesAlternating (d r t n : ℕ) : Prop :=
  ∀ x : Fin n → EuclideanSpace ℝ (Fin d), OrderTypeHomogeneous x →
    ∀ R : Finset (Fin n), R.card ≤ t →
      ∃ p, ∀ j < r, p ∈ convexHull ℝ (x '' {i | (i : ℕ) % r = j ∧ i ∉ R})

/-- The number `c_t(d, r)`: the smallest `n` that forces alternating Tverberg partitions. -/
noncomputable def tverbergNumber (d r t : ℕ) : ℕ := sInf {n | ForcesAlternating d r t n}

/-- `c_t(d, r)` is attained: the set in its definition is not empty. -/
theorem forcesAlternating_tverbergNumber {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (t : ℕ) :
    ForcesAlternating d r t (tverbergNumber d r t) :=
  Nat.sInf_mem (s := {n | ForcesAlternating d r t n})
    ⟨r * (t + 13 * d), fun x hx R hR => alternating_tverberg hd hr le_rfl x hx R hR⟩

/-- `c_t(d, r) ≤ r (t + 13d)`. -/
theorem tverbergNumber_le {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (t : ℕ) :
    tverbergNumber d r t ≤ r * (t + 13 * d) :=
  Nat.sInf_le fun x hx R hR => alternating_tverberg hd hr le_rfl x hx R hR

/-- `c_0(d, r) ≤ 13dr`. -/
theorem tverbergNumber_zero_le {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    tverbergNumber d r 0 ≤ 13 * d * r :=
  (tverbergNumber_le hd hr 0).trans (by rw [zero_add, mul_comm])

end InterleavingConvexCurves
