import Conjectures.CosimpleZonotopeContainment
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Fermat
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Tactic

/-!
# Cosimple zonotopes of any excess containing no strong lonely runner zonotope

This file formalizes the general part of the theorem of
`results/cosimple-zonotope-containment/PROOF.md`: for every `k ≥ 2` and every `D` there are
`d ≥ D` and a reduced spanning cosimple list `U` of `d + k` vectors in `ℤ^d` such that every
spanning cosimple list of nonzero lattice vectors whose zonotope has a real translate inside
`Z[U]` is `U` up to signs and order (`cosimple_zonotope_family`). In particular no translate of
a strong lonely runner zonotope of dimension `d` with generators in `ℤ^d` lies in `Z[U]`.
The explicit example with `k = 2`, `d = 36` is in `Conjectures.CosimpleZonotopeContainment`,
from which the lemmas on signed units, the sunflower-type lemma `sunflower` and the bound
`three_le_of_cosimple` are imported. The definitions and the lemmas on widths and on strong
lonely runner lists repeat those of that module for general `d`, and the arguments on labels
are adapted from it.

For half-sides `a : Fin k → ℤ`, all at least 4, the generators are indexed by the nonzero
points of the box `B a = ∏ [-a_i, a_i]` whose first nonzero coordinate is positive (`row`), and
`U a` is written in the basis of the lattice `ℤ^S / Aℤ^k` given by the non-unit rows
(`U_dependence_iff`). The steps follow the written proof, with these differences.

* Section 1 (`fam_card`, `lab`, `vT_eq_uv`): only the bound of eight triples through a point is
  proved, which is what `sunflower` needs.
* Section 2 (`F_vanish`): the function `F` is shown to vanish by one induction on the squared
  length of `x`, splitting `x` as `(x + d)/2 + (x - d)/2` for two choices of `d`
  (`exists_two_splits`), in place of the successive enlargement of boxes.
* Section 3 (`no_grouping`): each value of the linear form is attained at a box point `q` with
  `q - z` outside the box, which gives the outer bound `∏ (2a_i + 1 - |z_i|) ≤ 2(k - 1)` of
  inequality (4) of the proof.
* Section 4 (`exists_imprimitive`): the Chinese remainder theorem is applied with Fermat numbers
  as moduli instead of distinct odd primes.
-/

open Finset
open CosimpleZonotopeContainment (absc cnt cnt_neg sum_cnt overlap_formula parity uv uv_flip
  cnt_sub uv_apply_eq sunflower common_unique abs_eq_max_sub_min three_le_of_cosimple
  val val_eq_sum val_flip val_ne_zero val_inj)

namespace CosimpleZonotopeFamily

/-- Reversal of the sign of a signed unit. -/
local notation "flipU" => CosimpleZonotopeContainment.flip

/-! ### The integer box -/

/-- Integer points. -/
abbrev P (k : ℕ) := Fin k → ℤ

/-- The integer box with half-sides `a`. -/
def B {k : ℕ} (a : P k) : Finset (P k) := Icc (-a) a

section Box

variable {k : ℕ} {a : P k}

theorem mem_B {x : P k} : x ∈ B a ↔ ∀ i, |x i| ≤ a i := by
  simp [B, Pi.le_def, abs_le, forall_and]

theorem neg_mem_B {x : P k} : -x ∈ B a ↔ x ∈ B a := by
  simp [mem_B]

theorem neg_ne_self {x : P k} (hx : x ≠ 0) : -x ≠ x := by
  intro h
  apply hx
  funext i
  have := congrFun h i
  simp only [Pi.neg_apply, Pi.zero_apply] at *
  omega

/-- The number of box points `q` for which `q - z` is a box point. -/
theorem card_shift (a z : P k) :
    ((B a).filter (fun q => q - z ∈ B a)).card = ∏ i, (2 * a i + 1 - |z i|).toNat := by
  have h : (B a).filter (fun q => q - z ∈ B a) =
      Icc (fun i => max (-a i) (z i - a i)) (fun i => min (a i) (z i + a i)) := by
    ext q
    simp only [mem_filter, mem_B, mem_Icc, Pi.le_def, Pi.sub_apply, ← forall_and]
    apply forall_congr'
    intro i
    rw [abs_le, abs_le, max_le_iff, le_min_iff]
    omega
  rw [h, Pi.card_Icc]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]
  rcases absc (z i) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega

end Box

/-! ### Section 1: width three forces an assignment of signed units -/

/-- `x, y, z` are nonzero box points with sum zero. -/
def tv {k : ℕ} (a : P k) (x y z : P k) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ∈ B a ∧ y ∈ B a ∧ z ∈ B a ∧ x + y + z = 0

section Triples

variable {k : ℕ} {a x y z : P k}

theorem tv_swap12 (h : tv a x y z) : tv a y x z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h2, h1, h3, h5, h4, h6, by rw [← h7]; abel⟩

theorem tv_swap23 (h : tv a x y z) : tv a x z y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, h3, h2, h4, h6, h5, by rw [← h7]; abel⟩

theorem tv_neg (h : tv a x y z) : tv a (-x) (-y) (-z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨neg_ne_zero.2 h1, neg_ne_zero.2 h2, neg_ne_zero.2 h3, neg_mem_B.2 h4, neg_mem_B.2 h5,
    neg_mem_B.2 h6, by rw [← neg_zero, ← h7]; abel⟩

theorem tv_third (h : tv a x y z) : z = -x - y := by
  have := h.2.2.2.2.2.2
  rw [← sub_eq_zero, ← this]; abel

/-- Two terms of a zero-sum triple are never opposite. -/
theorem tv_neg_ne (h : tv a x y z) : -x ≠ y := by
  intro e
  apply h.2.2.1
  rw [tv_third h, ← e]; abel

open Classical in
/-- The unordered zero-sum triples through `x`, indexed by the lexicographically smaller
remaining point. -/
noncomputable def fam (a x : P k) : Finset (P k) :=
  (B a).filter (fun y => tv a x y (-x - y) ∧ toLex y ≤ toLex (-x - y))

theorem mem_fam : y ∈ fam a x ↔ tv a x y (-x - y) ∧ toLex y ≤ toLex (-x - y) := by
  simp only [fam, mem_filter, and_iff_right_iff_imp]
  exact fun h => h.1.2.2.2.2.1

/-- In a box with half-sides at least four and dimension at least two, every nonzero point
lies in at least eight zero-sum triples. -/
theorem fam_card (hk : 2 ≤ k) (ha : ∀ i, 4 ≤ a i) (hx : x ≠ 0) (hxB : x ∈ B a) :
    8 ≤ (fam a x).card := by
  classical
  have h25 : 25 ≤ ((B a).filter (fun q => q - (-x) ∈ B a)).card := by
    rw [card_shift]
    have hf : ∀ i ∈ (univ : Finset (Fin k)), 5 ≤ (2 * a i + 1 - |(-x) i|).toNat := by
      intro i _
      have := mem_B.1 hxB i
      have := ha i
      rw [Pi.neg_apply, abs_neg]
      omega
    calc 25 = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      _ = ∏ _i : Fin k, 5 := by simp
      _ ≤ _ := Finset.prod_le_prod hf
  have hsub : (B a).filter (fun q => q - (-x) ∈ B a) ⊆
      insert 0 (insert (-x) (fam a x ∪ (fam a x).image (fun y => -x - y))) := by
    intro q hq
    rw [mem_filter] at hq
    obtain ⟨hq1, hq2⟩ := hq
    simp only [mem_insert, mem_union, mem_image]
    by_cases h0 : q = 0
    · exact Or.inl h0
    by_cases h1 : q = -x
    · exact Or.inr (Or.inl h1)
    right; right
    have e : -x - (-x - q) = q := by abel
    have hr : -x - q ∈ B a := by
      rw [← neg_mem_B]; convert hq2 using 1; abel
    have ht : tv a x q (-x - q) :=
      ⟨hx, h0, fun e => h1 (sub_eq_zero.1 e).symm, hxB, hq1, hr, by abel⟩
    rcases le_total (toLex q) (toLex (-x - q)) with h | h
    · exact Or.inl (mem_fam.2 ⟨ht, h⟩)
    · refine Or.inr ⟨-x - q, mem_fam.2 ?_, e⟩
      rw [e]
      exact ⟨tv_swap23 ht, h⟩
  have h1 := card_le_card hsub
  have h2 := card_insert_le (0 : P k) (insert (-x) (fam a x ∪ (fam a x).image (fun y => -x - y)))
  have h3 := card_insert_le (-x) (fam a x ∪ (fam a x).image (fun y => -x - y))
  have h4 := card_union_le (fam a x) ((fam a x).image (fun y => -x - y))
  have h5 := card_image_le (s := fam a x) (f := fun y => -x - y)
  omega

end Triples

/-- What Section 1 of the proof extracts from the containment. The vector `E x` holds the
values on the `m` generators of the candidate of a functional attached to the signed point
`x`. For a multiset `s` of box points with sum zero, `∑ E` is the vector of values of an
integral functional on the lattice, with the width bounds `upper` and `lower`. -/
structure Model {k : ℕ} (a : P k) (m : ℕ) where
  E : P k → Fin m → ℤ
  odd : ∀ x, E (-x) = -E x
  upper : ∀ s : Multiset (P k), (∀ p ∈ s, p ∈ B a) → s.sum = 0 →
    ∑ j, |(s.map E).sum j| ≤ Multiset.card s
  lower : ∀ s : Multiset (P k), (∀ p ∈ s, p ∈ B a) → s.sum = 0 → (∃ p ∈ s, -p ∉ s) →
    3 ≤ ∑ j, |(s.map E).sum j|

section Combinatorics

variable {k m : ℕ} {a : P k} (M : Model a m)

/-- The image of the triple `x, y, z`. -/
def vT (x y z : P k) : Fin m → ℤ := M.E x + M.E y + M.E z

theorem vT_neg (x y z : P k) : vT M (-x) (-y) (-z) = -vT M x y z := by
  simp only [vT, M.odd]; abel

theorem vT_perm12 (x y z : P k) : vT M x y z = vT M y x z := by
  unfold vT; rw [add_comm (M.E x)]

theorem vT_perm23 (x y z : P k) : vT M x y z = vT M x z y := by
  unfold vT; rw [add_assoc, add_comm (M.E y), ← add_assoc]

variable {x y z : P k}

theorem norm_vT (h : tv a x y z) : ∑ j, |vT M x y z j| = 3 := by
  have hs : (({x, y, z} : Multiset (P k)).map M.E).sum = vT M x y z := by
    simp [vT, add_assoc]
  have hB : ∀ p ∈ ({x, y, z} : Multiset (P k)), p ∈ B a := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro p (rfl | rfl | rfl)
    exacts [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1]
  have h0 : ({x, y, z} : Multiset (P k)).sum = 0 := by
    rw [← h.2.2.2.2.2.2]; simp [add_assoc]
  have hu := M.upper _ hB h0
  have hl := M.lower _ hB h0 ⟨x, by simp, by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or]
    exact ⟨neg_ne_self h.1, tv_neg_ne h, tv_neg_ne (tv_swap23 h)⟩⟩
  rw [hs] at hu hl
  simp at hu
  omega

theorem cnt_sum_vT (h : tv a x y z) : ∑ b, cnt (vT M x y z) b = 3 := by
  have := sum_cnt (vT M x y z)
  rw [norm_vT M h] at this
  exact_mod_cast this

theorem diff_norm {y' z' : P k} (h : tv a x y z) (h' : tv a x y' z') (hy : y ≠ y')
    (hz : y ≠ z') : ∑ j, |vT M x y z j - vT M x y' z' j| = 4 := by
  have hs : (({y, z, -y', -z'} : Multiset (P k)).map M.E).sum = vT M x y z - vT M x y' z' := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, vT, M.odd]
    abel
  have hB : ∀ p ∈ ({y, z, -y', -z'} : Multiset (P k)), p ∈ B a := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
    rintro p (rfl | rfl | rfl | rfl)
    exacts [h.2.2.2.2.1, h.2.2.2.2.2.1, neg_mem_B.2 h'.2.2.2.2.1, neg_mem_B.2 h'.2.2.2.2.2.1]
  have h0 : ({y, z, -y', -z'} : Multiset (P k)).sum = 0 := by
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    rw [tv_third h, tv_third h']; abel
  have hu := M.upper _ hB h0
  have hl := M.lower _ hB h0 ⟨y, by simp, by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or,
      neg_inj]
    exact ⟨neg_ne_self h.2.1, tv_neg_ne (tv_swap23 (tv_swap12 h)), hy, hz⟩⟩
  rw [hs] at hu hl
  simp only [Pi.sub_apply] at hu hl
  simp at hu
  have hpar := parity (vT M x y z) (vT M x y' z')
  rw [norm_vT M h, norm_vT M h'] at hpar
  omega

theorem fam_overlap (x : P k) : ∀ y ∈ fam a x, ∀ y' ∈ fam a x, y ≠ y' →
    ∑ b, min (cnt (vT M x y (-x - y)) b) (cnt (vT M x y' (-x - y')) b) = 1 := by
  intro y hy y' hy' hne
  rw [mem_fam] at hy hy'
  have hz : y ≠ -x - y' := by
    intro e
    have e' : -x - y = y' := by rw [e]; abel
    have h1 := hy.2; have h2 := hy'.2
    rw [e'] at h1; rw [← e] at h2
    exact hne (toLex.injective (le_antisymm h1 h2))
  have := overlap_formula (vT M x y (-x - y)) (vT M x y' (-x - y'))
  rw [norm_vT M hy.1, norm_vT M hy'.1, diff_norm M hy.1 hy'.1 hne hz] at this
  have : ((∑ b, min (cnt (vT M x y (-x - y)) b) (cnt (vT M x y' (-x - y')) b) : ℕ) : ℤ) = 1 := by
    omega
  exact_mod_cast this

/-- The signed unit common to every image of a triple through `x`. -/
def common (x : P k) (b : Fin m × Bool) : Prop :=
  ∀ y ∈ fam a x, 1 ≤ cnt (vT M x y (-x - y)) b

variable [NeZero m]

/-- The label `σ(x)` of the proof, a signed unit. -/
noncomputable def lab (x : P k) : Fin m × Bool := Classical.epsilon (common M x)

/-- The standing hypotheses on the box: dimension at least two and half-sides at least four. -/
structure Big (a : P k) : Prop where
  two_le : 2 ≤ k
  four_le : ∀ i, 4 ≤ a i

variable (hb : Big a)
include hb

theorem lab_common (hx : x ≠ 0) (hxB : x ∈ B a) : common M x (lab M x) := by
  classical
  exact Classical.epsilon_spec (sunflower (fam a x) (fun y => cnt (vT M x y (-x - y)))
    (fun y hy => cnt_sum_vT M (mem_fam.1 hy).1) (fam_overlap M x)
    (fam_card hb.two_le hb.four_le hx hxB))

theorem eq_lab_of_common (hx : x ≠ 0) (hxB : x ∈ B a) {b : Fin m × Bool} (h : common M x b) :
    b = lab M x :=
  common_unique (fam a x) (fun y => cnt (vT M x y (-x - y))) (fam_overlap M x)
    (le_trans (by norm_num) (fam_card hb.two_le hb.four_le hx hxB)) b (lab M x) h
    (lab_common M hb hx hxB)

theorem lab_mem (h : tv a x y z) : 1 ≤ cnt (vT M x y z) (lab M x) := by
  have hz := tv_third h
  have hc := lab_common M hb h.1 h.2.2.2.1
  subst hz
  rcases le_total (toLex y) (toLex (-x - y)) with hl | hl
  · exact hc y (mem_fam.2 ⟨h, hl⟩)
  · have e : -x - (-x - y) = y := by abel
    have := hc (-x - y) (mem_fam.2 (by rw [e]; exact ⟨tv_swap23 h, hl⟩))
    rw [e, ← vT_perm23] at this
    exact this

theorem lab_neg (hx : x ≠ 0) (hxB : x ∈ B a) : lab M (-x) = flipU (lab M x) := by
  symm
  apply eq_lab_of_common M hb (neg_ne_zero.2 hx) (neg_mem_B.2 hxB)
  intro y hy
  have h2 : tv a x (-y) (-(- -x - y)) := by simpa using tv_neg (mem_fam.1 hy).1
  have := lab_mem M hb h2
  have e : vT M x (-y) (-(- -x - y)) = -vT M (-x) y (- -x - y) := by
    rw [← vT_neg, neg_neg]
  rw [e, cnt_neg] at this
  exact this

/-- Distinct nonzero box points whose difference lies in the box have distinct labels. -/
theorem lab_ne (hx : x ≠ 0) (hy : y ≠ 0) (hxB : x ∈ B a) (hyB : y ∈ B a) (hxy : x ≠ y)
    (hc : y - x ∈ B a) : lab M x ≠ lab M y := by
  have htv : tv a x (-y) (y - x) :=
    ⟨hx, neg_ne_zero.2 hy, fun e => hxy (sub_eq_zero.1 e).symm, hxB, neg_mem_B.2 hyB, hc, by abel⟩
  have h1 := lab_mem M hb htv
  have h2 := lab_mem M hb (tv_swap12 htv)
  rw [← vT_perm12, lab_neg M hb hy hyB] at h2
  intro heq
  rw [heq] at h1
  revert h1 h2
  generalize vT M x (-y) (y - x) = v
  rcases lab M y with ⟨j, b⟩
  cases b <;> simp [cnt, CosimpleZonotopeContainment.flip] <;> omega

/-- If the three labels of a triple are distinct, they account for its entire image. -/
theorem vT_eq_uv (h : tv a x y z) (hxy : lab M x ≠ lab M y)
    (hxz : lab M x ≠ lab M z) (hyz : lab M y ≠ lab M z) :
    vT M x y z = uv (lab M x) + uv (lab M y) + uv (lab M z) := by
  set v := vT M x y z with hv
  let I : Fin m × Bool → ℕ := fun b => (if lab M x = b then 1 else 0) +
    (if lab M y = b then 1 else 0) + (if lab M z = b then 1 else 0)
  have hx1 := lab_mem M hb h
  have hy1 : 1 ≤ cnt v (lab M y) := by rw [hv, vT_perm12]; exact lab_mem M hb (tv_swap12 h)
  have hz1 : 1 ≤ cnt v (lab M z) := by
    rw [hv, vT_perm23, vT_perm12]; exact lab_mem M hb (tv_swap12 (tv_swap23 h))
  have hle : ∀ b, I b ≤ cnt v b := by
    intro b
    simp only [I]
    by_cases ha : lab M x = b
    · subst ha; simp [Ne.symm hxy, Ne.symm hxz]; exact hx1
    by_cases hb : lab M y = b
    · subst hb; simp [Ne.symm hyz, ha]; exact hy1
    by_cases hc : lab M z = b
    · subst hc; simp [ha, hb]; exact hz1
    simp [ha, hb, hc]
  have hsumI : ∑ b, I b = 3 := by
    simp only [I, sum_add_distrib, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  have hsumc : ∑ b, cnt v b = 3 := cnt_sum_vT M h
  have heq : ∀ b, I b = cnt v b := fun b =>
    (Finset.sum_eq_sum_iff_of_le (fun b _ => hle b)).1 (by omega) b (mem_univ _)
  funext j
  rw [cnt_sub v j, ← heq, ← heq]
  simp only [I, Pi.add_apply, uv_apply_eq]
  push_cast
  ring

end Combinatorics

/-! ### Section 2: the assignment determines all widths -/

section Halving

variable {k : ℕ}

/-- The squared length. -/
def nsq (x : P k) : ℤ := ∑ i, x i ^ 2

theorem nsq_pos {x : P k} (hx : x ≠ 0) : 1 ≤ nsq x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : x i ^ 2 ≤ nsq x :=
    Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  have : 0 < x i ^ 2 := by simp only [Pi.zero_apply] at hi; positivity
  omega

/-- A vector used to split `x` as `(x + d)/2 + (x - d)/2`. -/
structure Split (x d : P k) : Prop where
  ne_zero : d ≠ 0
  small : ∀ i, |d i| ≤ 2
  parity : ∀ i, 2 ∣ x i + d i
  short : nsq d ≤ nsq x

/-- The first summand of the splitting of `x` along `d`; the second is `half x (-d)`. -/
def half (x d : P k) : P k := fun i => (x i + d i) / 2

theorem Split.neg {x d : P k} (h : Split x d) : Split x (-d) := by
  refine ⟨neg_ne_zero.2 h.ne_zero, fun i => ?_, fun i => ?_, ?_⟩
  · simpa using h.small i
  · have := h.parity i; simp only [Pi.neg_apply]; omega
  · simpa [nsq] using h.short

theorem Split.two_half {x d : P k} (h : Split x d) (i : Fin k) :
    2 * half x d i = x i + d i := by
  have := h.parity i; simp only [half]; omega

theorem Split.half_ne_zero {x d : P k} (h : Split x d) (hd : d ≠ -x) : half x d ≠ 0 := by
  intro e
  apply hd
  funext i
  have h1 := h.two_half i
  rw [e] at h1
  simp only [Pi.zero_apply, Pi.neg_apply] at *
  omega

theorem Split.half_mem {a x d : P k} (h : Split x d) (ha : ∀ i, 4 ≤ a i) (hx : x ∈ B a) :
    half x d ∈ B a := by
  rw [mem_B] at *
  intro i
  have h1 := h.two_half i
  have h2 := h.small i
  have h3 := hx i
  have h4 := ha i
  rw [abs_le] at *
  omega

theorem Split.add_eq {x d : P k} (h : Split x d) : half x d + half x (-d) = x := by
  funext i
  have h1 := h.two_half i
  have h2 := h.neg.two_half i
  simp only [Pi.add_apply, Pi.neg_apply] at *
  omega

theorem Split.nsq_lt {x d : P k} (h : Split x d) (hd : d ≠ x) : nsq (half x d) < nsq x := by
  have h1 : nsq (half x (-d)) ≥ 1 := nsq_pos (h.neg.half_ne_zero (fun e => hd (neg_inj.1 e)))
  have h2 : 2 * nsq (half x d) + 2 * nsq (half x (-d)) = nsq x + nsq d := by
    simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have e1 := h.two_half i
    have e2 := h.neg.two_half i
    simp only [Pi.neg_apply] at e2
    have e3 : d i = 2 * half x d i - x i := by omega
    have e4 : half x (-d) i = x i - half x d i := by omega
    rw [e3, e4]; ring
  have := h.short
  omega

/-- Every point other than zero and the coordinate units has two essentially different
splitting vectors. -/
theorem exists_two_splits (hk : 2 ≤ k) {x : P k} (hx : x ≠ 0)
    (hu : ∀ l, x ≠ Pi.single l 1 ∧ x ≠ -Pi.single l 1) :
    ∃ d d', Split x d ∧ Split x d' ∧ d ≠ d' ∧ d ≠ -d' := by
  classical
  have hother : ∀ i : Fin k, ∃ j, j ≠ i := by
    intro i
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    exact exists_ne i
  have hsq : ∀ (f : P k) (s : Finset (Fin k)), ∑ i ∈ s, f i ^ 2 ≤ nsq f := fun f s =>
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  set e : P k := fun i => x i % 2 with he
  have he01 : ∀ i, e i = 0 ∨ e i = 1 := fun i => by simp only [he]; omega
  have hpar : ∀ i, 2 ∣ x i + e i := fun i => by simp only [he]; omega
  have hle : ∀ i, e i ^ 2 ≤ x i ^ 2 := by
    intro i
    rcases he01 i with h | h
    · rw [h]; positivity
    · have : x i ≠ 0 := by intro h0; simp [he, h0] at h
      have : 0 < x i ^ 2 := by positivity
      rw [h]; omega
  have hen : nsq e ≤ nsq x := Finset.sum_le_sum (fun i _ => hle i)
  have hsing : ∀ (i : Fin k) (c : ℤ), nsq (Pi.single i c : P k) = c ^ 2 := by
    intro i c
    simp only [nsq]
    rw [Finset.sum_eq_single i] <;> simp +contextual
  by_cases h0 : e = 0
  · -- all coordinates even
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    simp only [Pi.zero_apply] at hi
    have hev : ∀ l, x l % 2 = 0 := fun l => congrFun h0 l
    have h4 : 4 ≤ nsq x := by
      refine le_trans ?_ (hsq x {i})
      rw [sum_singleton]
      have := hev i
      rcases (show x i ≤ -2 ∨ 2 ≤ x i by omega) with h | h <;> nlinarith
    have hS : ∀ l, Split x (Pi.single l 2) := by
      intro l
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp
      · intro i; by_cases h : i = l <;> simp [h]
      · intro i
        have := hev i
        by_cases h : i = l
        · subst h; simp; omega
        · simp [h]; omega
      · rw [hsing]; omega
    obtain ⟨j, hj⟩ := hother i
    refine ⟨_, _, hS i, hS j, ?_, ?_⟩ <;>
    · intro h
      have := congrFun h i
      simp [hj.symm] at this
  · obtain ⟨o, ho⟩ := Function.ne_iff.1 h0
    have ho1 : e o = 1 := (he01 o).resolve_left ho
    have hSe : Split x e := by
      refine ⟨h0, fun i => ?_, hpar, hen⟩
      rcases he01 i with h | h <;> rw [h] <;> norm_num
    by_cases h1 : ∃ q, q ≠ o ∧ e q = 1
    · -- at least two odd coordinates
      obtain ⟨q, hqo, hq1⟩ := h1
      refine ⟨e, e - Pi.single o 2, hSe, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro h
        have := congrFun h q
        simp [hqo, hq1] at this
      · intro i
        by_cases h : i = o
        · subst h; simp [ho1]
        · rcases he01 i with h' | h' <;> simp [h, h']
      · intro i
        have := hpar i
        by_cases h : i = o
        · subst h; simp; omega
        · simpa [h] using this
      · refine le_trans (le_of_eq ?_) hen
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i = o
        · subst h; simp [ho1]
        · simp [h]
      · intro h
        have := congrFun h o
        simp only [Pi.sub_apply, Pi.single_eq_same] at this
        omega
      · intro h
        have := congrFun h q
        simp [hqo, hq1] at this
    · -- exactly one odd coordinate
      push Not at h1
      have heo : ∀ q, q ≠ o → e q = 0 := fun q hq => (he01 q).resolve_right (h1 q hq)
      obtain ⟨i, hi⟩ := hother o
      have hxo : x o % 2 = 1 := ho1
      have hx5 : 5 ≤ nsq x := by
        by_cases h3 : ∃ q, q ≠ o ∧ x q ≠ 0
        · obtain ⟨q, hq, hxq⟩ := h3
          refine le_trans ?_ (hsq x {o, q})
          rw [sum_pair hq.symm]
          have h4 : x q % 2 = 0 := heo q hq
          have h5 : 1 ≤ x o ^ 2 := by
            have : 0 < x o ^ 2 := by have : x o ≠ 0 := by omega
                                     positivity
            omega
          have h6 : 4 ≤ x q ^ 2 := by
            rcases (show x q ≤ -2 ∨ 2 ≤ x q by omega) with h | h <;> nlinarith
          omega
        · push Not at h3
          refine le_trans ?_ (hsq x {o})
          rw [sum_singleton]
          have h4 : x o ≠ 1 := by
            intro h
            apply (hu o).1
            funext q
            by_cases hq : q = o
            · subst hq; simp [h]
            · simp [hq, h3 q hq]
          have h5 : x o ≠ -1 := by
            intro h
            apply (hu o).2
            funext q
            by_cases hq : q = o
            · subst hq; simp [h]
            · simp [hq, h3 q hq]
          rcases (show x o ≤ -3 ∨ 3 ≤ x o by omega) with h | h <;> nlinarith
      refine ⟨e, e + Pi.single i 2, hSe, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro h
        have := congrFun h o
        simp [hi.symm, ho1] at this
      · intro q
        by_cases h : q = i
        · subst h; simp [heo q hi]
        · rcases he01 q with h' | h' <;> simp [h, h']
      · intro q
        have := hpar q
        by_cases h : q = i
        · subst h; simp; omega
        · simpa [h] using this
      · refine le_trans (le_of_eq ?_) hx5
        have : ∀ q, (e + Pi.single i 2 : P k) q ^ 2 =
            (Pi.single o 1 : P k) q + (Pi.single i 4 : P k) q := by
          intro q
          by_cases h : q = i
          · subst h; simp [heo q hi, hi]
          · by_cases h' : q = o
            · subst h'; simp [ho1, h]
            · simp [h, h', heo q h']
        simp only [nsq, this, sum_add_distrib]
        simp
      · intro h
        have := congrFun h i
        simp at this
      · intro h
        have := congrFun h o
        simp [hi.symm, ho1] at this

end Halving

section Vanishing

variable {k m : ℕ} {a : P k} (M : Model a m) [NeZero m] (hb : Big a) {x y z : P k}

/-- `Φ - P` on the signed coordinate vector of a point. -/
noncomputable def G (x : P k) : Fin m → ℤ := M.E x - if x = 0 then 0 else uv (lab M x)

/-- The function `F(x) = (Φ - P)(r_x)` of the proof, `r_x = e_x - ∑ₗ xₗ e_{bₗ}`. -/
noncomputable def F (x : P k) : Fin m → ℤ := G M x - ∑ l, x l • G M (Pi.single l 1)

theorem F_single (l : Fin k) : F M (Pi.single l 1) = 0 := by
  unfold F
  rw [Finset.sum_eq_single l] <;> simp +contextual

theorem F_zero : F M 0 = 0 := by
  have h0 : M.E 0 = 0 := by
    have := M.odd 0
    rw [neg_zero] at this
    funext j
    have := congrFun this j
    simp only [Pi.neg_apply, Pi.zero_apply] at *; omega
  simp [F, G, h0]

include hb

theorem G_neg (hx : x ∈ B a) : G M (-x) = -G M x := by
  by_cases h : x = 0
  · subst h
    have := F_zero M
    simp only [F, Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at this
    simp [this]
  · simp only [G, neg_eq_zero, h, ↓reduceIte, lab_neg M hb h hx, uv_flip, M.odd]; abel

theorem F_neg (hx : x ∈ B a) : F M (-x) = -F M x := by
  simp only [F, G_neg M hb hx, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]; abel

/-- Equation (3) of the proof, for a triple with distinct labels. -/
theorem F_step (h : tv a y z (-x)) (hyz : lab M y ≠ lab M z)
    (hyx : lab M y ≠ lab M (-x)) (hzx : lab M z ≠ lab M (-x))
    (hy : F M y = 0) (hz : F M z = 0) : F M x = 0 := by
  have hv := vT_eq_uv M hb h hyz hyx hzx
  have hx : x ≠ 0 := neg_ne_zero.1 h.2.2.1
  have hxB : x ∈ B a := neg_mem_B.1 h.2.2.2.2.2.1
  have hsum : x = y + z := by
    have := h.2.2.2.2.2.2
    rw [← sub_eq_add_neg, sub_eq_zero] at this; exact this.symm
  have hG : G M x = G M y + G M z := by
    simp only [G, h.1, h.2.1, hx, ↓reduceIte]
    simp only [vT, M.odd, lab_neg M hb hx hxB, uv_flip] at hv
    have h1 : M.E x = M.E y + M.E z - (M.E y + M.E z + -M.E x) := by abel
    rw [h1, hv]; abel
  have : F M x = F M y + F M z := by
    simp only [F, hG]
    simp only [hsum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  rw [this, hy, hz, add_zero]

/-- The function `F` vanishes on the whole box, by induction on the squared length. -/
theorem F_vanish (n : ℕ) : ∀ x ∈ B a, nsq x < n → F M x = 0 := by
  induction n with
  | zero =>
    intro x _ h
    have : 0 ≤ nsq x := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    simp at h; omega
  | succ n ih =>
  intro x hxB hn
  push_cast at hn
  by_cases hx : x = 0
  · rw [hx, F_zero]
  by_cases hu : ∃ l, x = Pi.single l 1 ∨ x = -Pi.single l 1
  · obtain ⟨l, h | h⟩ := hu
    · rw [h, F_single]
    · have hl : Pi.single l 1 ∈ B a := by rw [← neg_mem_B, ← h]; exact hxB
      rw [h, F_neg M hb hl, F_single, neg_zero]
  push Not at hu
  have h4 := hb.four_le
  obtain ⟨d, d', hd, hd', h1, h2⟩ := exists_two_splits hb.two_le hx hu
  -- one splitting suffices when the labels differ from the label of `-x`
  have step : ∀ d, Split x d → d ≠ x → d ≠ -x → lab M (half x d) ≠ lab M (-x) →
      lab M (half x (-d)) ≠ lab M (-x) → F M x = 0 := by
    intro d hd e1 e2 l1 l2
    have e3 : -d ≠ x := fun h => e2 (by rw [← h, neg_neg])
    have e4 : -d ≠ -x := fun h => e1 (neg_inj.1 h)
    have hB1 := hd.half_mem h4 hxB
    have hB2 := hd.neg.half_mem h4 hxB
    have n1 := hd.half_ne_zero e2
    have n2 := hd.neg.half_ne_zero e4
    have hdiff : half x (-d) - half x d = -d := by
      funext i
      have h1 := hd.two_half i
      have h2 := hd.neg.two_half i
      simp only [Pi.sub_apply, Pi.neg_apply] at *
      omega
    refine F_step M hb ⟨n1, n2, neg_ne_zero.2 hx, hB1, hB2, neg_mem_B.2 hxB, ?_⟩ ?_ l1 l2
      (ih _ hB1 (by have := hd.nsq_lt e1; omega))
      (ih _ hB2 (by have := hd.neg.nsq_lt e3; omega))
    · rw [hd.add_eq]; abel
    · apply lab_ne M hb n1 n2 hB1 hB2
      · intro e
        rw [e, sub_self] at hdiff
        exact hd.ne_zero (neg_eq_zero.1 hdiff.symm)
      · rw [hdiff, neg_mem_B, mem_B]
        intro i; have := hd.small i; have := h4 i; omega
  by_cases hbig : ∃ i, 3 ≤ |x i|
  · -- two splittings with four distinct labels
    obtain ⟨i, hi⟩ := hbig
    have far : ∀ d, Split x d → d ≠ x ∧ d ≠ -x := by
      intro d hd
      have := hd.small i
      constructor <;> rintro rfl
      · omega
      · rw [Pi.neg_apply, abs_neg] at this; omega
    have cross : ∀ d d', Split x d → Split x d' → d ≠ d' →
        lab M (half x d) ≠ lab M (half x d') := by
      intro d d' hd hd' hne
      apply lab_ne M hb (hd.half_ne_zero (far d hd).2) (hd'.half_ne_zero (far d' hd').2)
        (hd.half_mem h4 hxB) (hd'.half_mem h4 hxB)
      · intro e
        apply hne
        funext i
        have h1 := hd.two_half i
        have h2 := hd'.two_half i
        rw [e] at h1; omega
      · rw [mem_B]
        intro i
        have h1 := hd.two_half i
        have h2 := hd'.two_half i
        have h3 := hd.small i
        have h5 := hd'.small i
        have h6 := h4 i
        rw [Pi.sub_apply]
        rw [abs_le] at *
        omega
    have c1 := cross d d' hd hd' h1
    have c2 := cross d (-d') hd hd'.neg h2
    have c3 := cross (-d) d' hd.neg hd' (fun e => h2 (by rw [← e, neg_neg]))
    have c4 := cross (-d) (-d') hd.neg hd'.neg (fun e => h1 (neg_inj.1 e))
    by_cases hA : lab M (half x d) ≠ lab M (-x) ∧ lab M (half x (-d)) ≠ lab M (-x)
    · exact step d hd (far d hd).1 (far d hd).2 hA.1 hA.2
    · apply step d' hd' (far d' hd').1 (far d' hd').2
      · intro e
        rw [← e] at hA
        exact hA ⟨c1, c3⟩
      · intro e
        rw [← e] at hA
        exact hA ⟨c2, c4⟩
  · -- a single splitting with all differences in the box
    push Not at hbig
    have single : ∀ d, Split x d → d ≠ x → d ≠ -x → F M x = 0 := by
      have near : ∀ d, Split x d → d ≠ -x → lab M (half x d) ≠ lab M (-x) := by
        intro d hd e2
        apply lab_ne M hb (hd.half_ne_zero e2) (neg_ne_zero.2 hx) (hd.half_mem h4 hxB)
          (neg_mem_B.2 hxB)
        · intro e
          have h3 : ∀ i, d i = -3 * x i := by
            intro i
            have h1 := hd.two_half i
            rw [e, Pi.neg_apply] at h1; omega
          have h5 : nsq d = 9 * nsq x := by
            simp only [nsq, Finset.mul_sum, h3]
            apply Finset.sum_congr rfl; intro i _; ring
          have := hd.short
          have := nsq_pos hx
          omega
        · rw [mem_B]
          intro i
          have h1 := hd.two_half i
          have h3 := hd.small i
          have h5 := hbig i
          have h6 := h4 i
          rw [Pi.sub_apply, Pi.neg_apply]
          rw [abs_lt] at h5
          rw [abs_le] at *
          omega
      intro d hd e1 e2
      exact step d hd e1 e2 (near d hd e2) (near (-d) hd.neg (fun e => e1 (neg_inj.1 e)))
    by_cases e1 : d = x
    · apply single d' hd'
      · rintro rfl; exact h1 e1
      · rintro rfl; apply h2; rw [neg_neg]; exact e1
    · by_cases e2 : d = -x
      · apply single d' hd'
        · rintro rfl; exact h2 e2
        · rintro rfl; exact h1 e2
      · exact single d hd e1 e2

theorem F_eq_zero (hx : x ∈ B a) : F M x = 0 :=
  F_vanish M hb ((nsq x).toNat + 1) x hx (by push_cast; omega)

end Vanishing

/-! ### Lattice zonotopes, spanning and cosimple lists

The definitions repeat those of `Conjectures.CosimpleZonotopeContainment` with an arbitrary
dimension `d` in place of 36; see `definitions_agree`. -/

section Definitions

variable {d : ℕ}

/-- Real coordinates of an integer vector. -/
def toR (v : Fin d → ℤ) : Fin d → ℝ := fun i => (v i : ℝ)

/-- The lattice zonotope `Z[v] = ∑ₖ [0, vₖ] ⊆ ℝ^d` generated by integer vectors. -/
def zonotope {ι : Type*} [Fintype ι] (v : ι → Fin d → ℤ) : Set (Fin d → ℝ) :=
  {p | ∃ c : ι → ℝ, (∀ k, 0 ≤ c k ∧ c k ≤ 1) ∧ p = ∑ k, c k • toR (v k)}

/-- The generators span `ℝ^d`, equivalently the zonotope is full-dimensional. -/
def Spanning {ι : Type*} [Fintype ι] (v : ι → Fin d → ℤ) : Prop :=
  Submodule.span ℝ (Set.range fun k => toR (v k)) = ⊤

/-- Cosimple list: a real linear dependence whose coefficients are nonzero and have
pairwise distinct absolute values. -/
def Cosimple {ι : Type*} [Fintype ι] (v : ι → Fin d → ℤ) : Prop :=
  ∃ lam : ι → ℝ, ∑ k, lam k • toR (v k) = 0 ∧ (∀ k, lam k ≠ 0) ∧
    ∀ k l, k ≠ l → |lam k| ≠ |lam l|

/-- The maximal minor of a list of `d + 1` vectors in `ℤ^d` obtained by deleting the
`k`-th vector. -/
def minor (w : Fin (d + 1) → Fin d → ℤ) (k : Fin (d + 1)) : ℤ :=
  Matrix.det (Matrix.of fun a b : Fin d => w (k.succAbove a) b)

/-- A strong lonely runner list: `d + 1` vectors in `ℤ^d` whose maximal minors are nonzero
and have pairwise distinct absolute values. -/
def StrongLonelyRunner (w : Fin (d + 1) → Fin d → ℤ) : Prop :=
  (∀ k, minor w k ≠ 0) ∧ ∀ k l, k ≠ l → |minor w k| ≠ |minor w l|

/-- For `d = 36` the definitions are those of `Conjectures.CosimpleZonotopeContainment`. -/
theorem definitions_agree {ι : Type*} [Fintype ι] (v : ι → Fin 36 → ℤ)
    (w : Fin 37 → Fin 36 → ℤ) :
    zonotope v = CosimpleZonotopeContainment.zonotope v ∧
      (Spanning v ↔ CosimpleZonotopeContainment.Spanning v) ∧
      (Cosimple v ↔ CosimpleZonotopeContainment.Cosimple v) ∧
      (StrongLonelyRunner w ↔ CosimpleZonotopeContainment.StrongLonelyRunner w) :=
  ⟨rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Integer dot product: the value of the integral functional `ψ` on `v`. -/
def dotZ (ψ v : Fin d → ℤ) : ℤ := ∑ i, ψ i * v i

theorem dotZ_add (ψ ψ' v : Fin d → ℤ) : dotZ (ψ + ψ') v = dotZ ψ v + dotZ ψ' v := by
  simp [dotZ, add_mul, Finset.sum_add_distrib]

theorem dotZ_neg (ψ v : Fin d → ℤ) : dotZ (-ψ) v = -dotZ ψ v := by
  simp [dotZ]

theorem dotZ_zero (v : Fin d → ℤ) : dotZ 0 v = 0 := by simp [dotZ]

/-- Real linear form of an integral functional. -/
def lin (ψ : Fin d → ℤ) (p : Fin d → ℝ) : ℝ := ∑ i, (ψ i : ℝ) * p i

theorem lin_toR (ψ v : Fin d → ℤ) : lin ψ (toR v) = (dotZ ψ v : ℝ) := by
  simp [lin, toR, dotZ]

theorem lin_add (ψ : Fin d → ℤ) (p q : Fin d → ℝ) : lin ψ (p + q) = lin ψ p + lin ψ q := by
  simp [lin, mul_add, Finset.sum_add_distrib]

theorem lin_sum_smul {ι : Type*} [Fintype ι] (ψ : Fin d → ℤ) (c : ι → ℝ)
    (q : ι → Fin d → ℝ) : lin ψ (∑ k, c k • q k) = ∑ k, c k * lin ψ (q k) := by
  simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro i _
  ring

/-- Widths add under Minkowski sums, so containment of a translate bounds them. -/
theorem width_le {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → Fin d → ℤ)
    (u : κ → Fin d → ℤ) (t : Fin d → ℝ) (hc : ∀ p ∈ zonotope v, t + p ∈ zonotope u)
    (ψ : Fin d → ℤ) : ∑ k, |dotZ ψ (v k)| ≤ ∑ l, |dotZ ψ (u l)| := by
  have bound : ∀ q ∈ zonotope u, (∑ l, min (dotZ ψ (u l) : ℝ) 0) ≤ lin ψ q ∧
      lin ψ q ≤ ∑ l, max (dotZ ψ (u l) : ℝ) 0 := by
    rintro q ⟨c, hc01, rfl⟩
    rw [lin_sum_smul]
    constructor <;> apply Finset.sum_le_sum <;> intro l _ <;> obtain ⟨h0, h1⟩ := hc01 l <;>
      rw [lin_toR]
    · rcases le_total (dotZ ψ (u l) : ℝ) 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    · rcases le_total (dotZ ψ (u l) : ℝ) 0 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
  set b : ι → ℝ := fun k => (dotZ ψ (v k) : ℝ) with hb
  have hpp : (∑ k, (if 0 < b k then (1 : ℝ) else 0) • toR (v k)) ∈ zonotope v :=
    ⟨_, fun k => by split_ifs <;> norm_num, rfl⟩
  have hpm : (∑ k, (if b k < 0 then (1 : ℝ) else 0) • toR (v k)) ∈ zonotope v :=
    ⟨_, fun k => by split_ifs <;> norm_num, rfl⟩
  obtain ⟨-, h2⟩ := bound _ (hc _ hpp)
  obtain ⟨h3, -⟩ := bound _ (hc _ hpm)
  rw [lin_add, lin_sum_smul] at h2 h3
  simp only [lin_toR] at h2 h3
  have e1 : ∑ k, (if 0 < b k then (1 : ℝ) else 0) * (dotZ ψ (v k) : ℝ) = ∑ k, max (b k) 0 := by
    apply Finset.sum_congr rfl; intro k _
    simp only [hb]
    split_ifs with h
    · rw [max_eq_left h.le]; ring
    · rw [max_eq_right (not_lt.1 h)]; ring
  have e2 : ∑ k, (if b k < 0 then (1 : ℝ) else 0) * (dotZ ψ (v k) : ℝ) = ∑ k, min (b k) 0 := by
    apply Finset.sum_congr rfl; intro k _
    simp only [hb]
    split_ifs with h
    · rw [min_eq_left h.le]; ring
    · rw [min_eq_right (not_lt.1 h)]; ring
  rw [e1] at h2
  rw [e2] at h3
  have goalR : (∑ k, |b k|) ≤ ∑ l, |(dotZ ψ (u l) : ℝ)| := by
    simp only [abs_eq_max_sub_min, Finset.sum_sub_distrib]
    linarith
  simp only [hb] at goalR
  exact_mod_cast goalR

theorem exists_ne_zero_of_span {ι : Type*} [Fintype ι] (v : ι → Fin d → ℤ) (hs : Spanning v)
    (ψ : Fin d → ℤ) (hψ : ψ ≠ 0) : ∃ k, dotZ ψ (v k) ≠ 0 := by
  by_contra h
  push Not at h
  apply hψ
  let L : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := lin ψ
      map_add' := lin_add ψ
      map_smul' := fun r p => by
        simp only [lin, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring }
  have hle : Submodule.span ℝ (Set.range fun k => toR (v k)) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp [L, lin_toR, h k]
  rw [hs] at hle
  funext i
  have := hle (Submodule.mem_top (x := Pi.single i 1))
  simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk, lin] at this
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at this
  simpa using this

/-- The signed cofactor dependence `∑ₖ (-1)^k det(w without k) wₖ = 0`. -/
theorem cofactor_dependence (w : Fin (d + 1) → Fin d → ℤ) (b : Fin d) :
    ∑ k : Fin (d + 1), (-1 : ℤ) ^ k.val * minor w k * w k b = 0 := by
  let N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.of fun k c => Fin.cases (w k b) (fun c' => w k c') c
  have h0 : N.det = 0 := by
    apply Matrix.det_zero_of_column_eq (i := 0) (j := b.succ) (Fin.succ_ne_zero b).symm
    intro k; simp [N]
  rw [Matrix.det_succ_column_zero] at h0
  rw [← h0]
  apply Finset.sum_congr rfl
  intro k _
  simp only [N, minor, Matrix.of_apply, Fin.cases_zero]
  have : (Matrix.of fun k c => Fin.cases (w k b) (fun c' => w k c') c : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ).submatrix
      k.succAbove Fin.succ = Matrix.of fun a c : Fin d => w (k.succAbove a) c := by
    ext a c; simp
  rw [this]
  ring

theorem strongLonelyRunner_cosimple (w : Fin (d + 1) → Fin d → ℤ) (h : StrongLonelyRunner w) :
    Cosimple w := by
  obtain ⟨hne, hd⟩ := h
  refine ⟨fun k => (((-1 : ℤ) ^ k.val * minor w k : ℤ) : ℝ), ?_, ?_, ?_⟩
  · funext b
    have := cofactor_dependence w b
    simp only [Finset.sum_apply, Pi.smul_apply, toR, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast this
  · intro k
    have := hne k
    have h1 : ((-1 : ℤ) ^ k.val * minor w k) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) this
    show (((-1 : ℤ) ^ k.val * minor w k : ℤ) : ℝ) ≠ 0
    exact_mod_cast h1
  · intro k l hkl
    have := hd k l hkl
    rw [← Int.cast_abs, ← Int.cast_abs]
    intro e
    apply this
    have e' := (Int.cast_inj (α := ℝ)).1 e
    simpa [abs_mul, abs_pow] using e'

theorem strongLonelyRunner_spanning (w : Fin (d + 1) → Fin d → ℤ) (h : StrongLonelyRunner w) :
    Spanning w := by
  have h0 := h.1 0
  have hR : (Matrix.of fun a b : Fin d => ((w (Fin.succAbove 0 a) b : ℤ) : ℝ)).det ≠ 0 := by
    have : (Matrix.of fun a b : Fin d => ((w (Fin.succAbove 0 a) b : ℤ) : ℝ)) =
        (Matrix.of fun a b : Fin d => w (Fin.succAbove 0 a) b).map (Int.castRingHom ℝ) := by
      ext a b; simp
    rw [this]
    have hm := RingHom.map_det (Int.castRingHom ℝ) (Matrix.of fun a b : Fin d => w (Fin.succAbove 0 a) b)
    rw [RingHom.mapMatrix_apply] at hm
    rw [← hm]
    simpa [minor] using h0
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hR
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  rw [Spanning, eq_top_iff, ← htop]
  apply Submodule.span_mono
  rintro _ ⟨a, rfl⟩
  exact ⟨Fin.succAbove 0 a, by funext b; simp [toR]⟩

theorem strongLonelyRunner_ne_zero (hd : 1 ≤ d) (w : Fin (d + 1) → Fin d → ℤ) (h : StrongLonelyRunner w) :
    ∀ k, w k ≠ 0 := by
  intro k hk
  obtain ⟨l, hl⟩ : ∃ l : Fin (d + 1), l ≠ k := by
    have : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact exists_ne k
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hl.symm
  apply h.1 l
  apply Matrix.det_eq_zero_of_row_eq_zero a
  intro b
  simp [ha, hk]

end Definitions

/-! ### The lattice and the generators -/

section Lattice

variable {k : ℕ}

open Classical in
/-- The non-unit representatives: box points whose first nonzero coordinate is positive,
other than the coordinate units. The images of their coordinate vectors are a basis of the
lattice `ℤ^S / Aℤ^k`. -/
noncomputable def N (a : P k) : Finset (P k) :=
  (B a).filter (fun x => 0 < toLex x ∧ ∀ l, x ≠ Pi.single l 1)

/-- The rank of the lattice. -/
noncomputable def dim (a : P k) : ℕ := (N a).card

/-- An enumeration of the non-unit representatives. -/
noncomputable def pt (a : P k) (i : Fin (dim a)) : P k := ((N a).equivFin.symm i : P k)

/-- The rows of the Gale matrix `A`: the non-unit representatives, then the coordinate units. -/
noncomputable def row (a : P k) : Fin (dim a + k) → P k :=
  Fin.append (pt a) (fun l => Pi.single l 1)

/-- The generators `u_x`: a non-unit row is a coordinate vector of the lattice, and the unit
row `b_l` is minus the vector of the `l`-th coordinates of the non-unit rows. -/
noncomputable def U (a : P k) : Fin (dim a + k) → Fin (dim a) → ℤ :=
  Fin.append (fun i => Pi.single i 1) (fun l i => -pt a i l)

variable (a : P k)

@[simp] theorem row_left (i : Fin (dim a)) : row a (Fin.castAdd k i) = pt a i :=
  Fin.append_left _ _ _
@[simp] theorem row_right (l : Fin k) : row a (Fin.natAdd (dim a) l) = Pi.single l 1 :=
  Fin.append_right _ _ _
@[simp] theorem U_left (i : Fin (dim a)) : U a (Fin.castAdd k i) = Pi.single i 1 :=
  Fin.append_left _ _ _
@[simp] theorem U_right (l : Fin k) (i : Fin (dim a)) :
    U a (Fin.natAdd (dim a) l) i = -pt a i l := by
  simp [U]

theorem pt_mem (i : Fin (dim a)) : pt a i ∈ N a := ((N a).equivFin.symm i).2

theorem pt_surj {x : P k} (hx : x ∈ N a) : ∃ i, pt a i = x :=
  ⟨(N a).equivFin ⟨x, hx⟩, by simp [pt]⟩

theorem mem_N {x : P k} : x ∈ N a ↔ x ∈ B a ∧ 0 < toLex x ∧ ∀ l, x ≠ Pi.single l 1 := by
  simp [N]

theorem single_lex_pos (l : Fin k) {c : ℤ} (hc : 0 < c) : 0 < toLex (Pi.single l c : P k) := by
  have h : (0 : P k) < Pi.single l c := by simpa using hc
  exact Pi.toLex_strictMono h

theorem row_pos (s : Fin (dim a + k)) : 0 < toLex (row a s) := by
  refine Fin.addCases (fun i => ?_) (fun l => ?_) s
  · rw [row_left]; exact ((mem_N a).1 (pt_mem a i)).2.1
  · rw [row_right]; exact single_lex_pos l one_pos

theorem row_ne_zero (s : Fin (dim a + k)) : row a s ≠ 0 := by
  intro h
  have := row_pos a s
  rw [h] at this
  exact lt_irrefl _ this

theorem row_ne_neg (s s' : Fin (dim a + k)) : row a s ≠ -row a s' := by
  intro h
  have h1 := row_pos a s
  have h2 := row_pos a s'
  rw [h, toLex_neg] at h1
  exact lt_asymm h2 (neg_pos.1 h1)

theorem row_inj : Function.Injective (row a) := by
  intro s
  refine Fin.addCases (fun i => ?_) (fun l => ?_) s <;> intro s' <;>
    refine Fin.addCases (fun i' => ?_) (fun l' => ?_) s'
  · intro h
    simp only [row_left, pt] at h
    rw [(N a).equivFin.symm.injective (Subtype.ext h)]
  · intro h
    rw [row_left, row_right] at h
    exact absurd h (((mem_N a).1 (pt_mem a i)).2.2 l')
  · intro h
    rw [row_left, row_right] at h
    exact absurd h.symm (((mem_N a).1 (pt_mem a i')).2.2 l)
  · intro h
    rw [row_right, row_right] at h
    congr 1
    by_contra hne
    have := congrFun h l
    simp [hne] at this

variable {a}

theorem single_mem (ha : ∀ i, 4 ≤ a i) (l : Fin k) {c : ℤ} (hc : |c| ≤ 4) :
    Pi.single l c ∈ B a := by
  rw [mem_B]
  intro i
  have := ha i
  by_cases h : i = l
  · subst h; simp; omega
  · simp [h]; omega

theorem row_mem (ha : ∀ i, 4 ≤ a i) (s : Fin (dim a + k)) : row a s ∈ B a := by
  refine Fin.addCases (fun i => ?_) (fun l => ?_) s
  · rw [row_left]; exact ((mem_N a).1 (pt_mem a i)).1
  · rw [row_right]; exact single_mem ha l (by norm_num)

theorem row_surj {x : P k} (hx : x ∈ B a) (h : 0 < toLex x) : ∃ s, x = row a s := by
  by_cases hu : ∃ l, x = Pi.single l 1
  · obtain ⟨l, rfl⟩ := hu
    exact ⟨Fin.natAdd _ l, (row_right a l).symm⟩
  · push Not at hu
    obtain ⟨i, hi⟩ := pt_surj a ((mem_N a).2 ⟨hx, h, hu⟩)
    exact ⟨Fin.castAdd k i, by rw [row_left, hi]⟩

/-- Every box point is zero, a row or the negative of a row. -/
theorem pt_cases {x : P k} (hx : x ∈ B a) : x = 0 ∨ ∃ s, x = row a s ∨ x = -row a s := by
  rcases lt_trichotomy 0 (toLex x) with h | h | h
  · obtain ⟨s, hs⟩ := row_surj hx h; exact Or.inr ⟨s, Or.inl hs⟩
  · exact Or.inl (toLex.injective h).symm
  · obtain ⟨s, hs⟩ := row_surj (neg_mem_B.2 hx) (by rw [toLex_neg]; exact neg_pos.2 h)
    exact Or.inr ⟨s, Or.inr (by rw [← hs, neg_neg])⟩

/-- The box has `2n + 1` points, where `n = dim a + k` is the number of generators. -/
theorem card_B (ha : ∀ i, 4 ≤ a i) : (B a).card = 2 * (dim a + k) + 1 := by
  classical
  let e : Option (Fin (dim a + k) ⊕ Fin (dim a + k)) → P k := fun o =>
    match o with
    | none => 0
    | some (.inl s) => row a s
    | some (.inr s) => -row a s
  have he : Function.Injective e := by
    rintro (_ | s | s) (_ | s' | s') h <;> simp only [e] at h
    · rfl
    · exact absurd h.symm (row_ne_zero a s')
    · exact absurd (neg_eq_zero.1 h.symm) (row_ne_zero a s')
    · exact absurd h (row_ne_zero a s)
    · rw [row_inj a h]
    · exact absurd h (row_ne_neg a s s')
    · exact absurd (neg_eq_zero.1 h) (row_ne_zero a s)
    · exact absurd h.symm (row_ne_neg a s' s)
    · rw [row_inj a (neg_inj.1 h)]
  have him : B a = univ.image e := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hx
      rcases pt_cases hx with rfl | ⟨s, rfl | rfl⟩
      exacts [⟨none, rfl⟩, ⟨some (.inl s), rfl⟩, ⟨some (.inr s), rfl⟩]
    · rintro ⟨_ | s | s, rfl⟩
      · rw [mem_B]; intro i; have := ha i; simp only [e, Pi.zero_apply, abs_zero]; omega
      · exact row_mem ha s
      · exact neg_mem_B.2 (row_mem ha s)
  rw [him, card_image_of_injective _ he, card_univ]
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]; ring

theorem dim_ge (hk : 2 ≤ k) (ha : ∀ i, 4 ≤ a i) (D : ℕ) (hD : ∀ i, (D + k : ℤ) ≤ a i) :
    D ≤ dim a := by
  have h1 := card_B ha
  let l : Fin k := ⟨0, by omega⟩
  have h2 : (Icc (-(D + k : ℤ)) (D + k)).card ≤ (B a).card := by
    apply card_le_card_of_injOn (fun c => (Pi.single l c : P k))
    · intro c hc
      simp only [coe_Icc, Set.mem_Icc] at hc
      rw [mem_coe, mem_B]
      intro i
      have h4 := ha i
      have h5 := hD i
      beta_reduce
      by_cases h : i = l
      · subst h; rw [Pi.single_eq_same, abs_le]; omega
      · simp [h]; omega
    · intro c _ c' _ h
      simpa using h
  rw [Int.card_Icc] at h2
  omega

/-! ### Integral functionals -/

/-- The value `[p = x_s] - [p = -x_s]`. -/
noncomputable def sgn (a : P k) (p : P k) (s : Fin (dim a + k)) : ℤ :=
  (if p = row a s then 1 else 0) - (if p = -row a s then 1 else 0)

/-- The integral functional of a signed point, in the lattice basis. -/
noncomputable def psi (a : P k) (p : P k) : Fin (dim a) → ℤ := fun i => sgn a p (Fin.castAdd k i)

theorem sgn_neg (p : P k) (s : Fin (dim a + k)) : sgn a (-p) s = -sgn a p s := by
  simp only [sgn, neg_eq_iff_eq_neg, neg_neg]; ring

theorem psi_neg (p : P k) : psi a (-p) = -psi a p := by
  funext i; exact sgn_neg _ _

theorem sgn_row (s s' : Fin (dim a + k)) : sgn a (row a s) s' = if s' = s then 1 else 0 := by
  simp [sgn, (row_inj a).eq_iff, row_ne_neg, eq_comm]

theorem sgn_zero (s : Fin (dim a + k)) : sgn a 0 s = 0 := by
  have := sgn_neg (a := a) 0 s
  rw [neg_zero] at this; omega

/-- The functional of a signed point `p` takes the value `sgn a p s` on `u_s`, up to a
correction on the unit rows that is linear in `p`. -/
theorem psi_U {p : P k} (hp : p ∈ B a) (s : Fin (dim a + k)) :
    dotZ (psi a p) (U a s) = sgn a p s - Fin.append (fun _ => 0) p s := by
  have key : ∀ t, dotZ (psi a (row a t)) (U a s) =
      sgn a (row a t) s - Fin.append (fun _ => 0) (row a t) s := by
    intro t
    refine Fin.addCases (fun i => ?_) (fun l => ?_) s
    · simp [dotZ, psi, Pi.single_apply]
    · simp only [dotZ, psi, U_right, sgn_row, Fin.append_right]
      refine Fin.addCases (fun i => ?_) (fun l' => ?_) t
      · have h : Fin.natAdd (dim a) l ≠ Fin.castAdd k i := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [h]
      · have h : ∀ i, Fin.castAdd k i ≠ Fin.natAdd (dim a) l' := by
          intro i h; have := congrArg Fin.val h; simp at this; omega
        simp [h, Pi.single_apply]
  have neg : ∀ q : P k, Fin.append (fun _ : Fin (dim a) => (0 : ℤ)) (-q) s =
      -Fin.append (fun _ : Fin (dim a) => (0 : ℤ)) q s := by
    intro q
    refine Fin.addCases (fun i => ?_) (fun l => ?_) s <;> simp
  rcases pt_cases hp with rfl | ⟨t, rfl | rfl⟩
  · have h0 : psi a 0 = 0 := by funext i; exact sgn_zero _
    rw [h0, dotZ_zero, sgn_zero]
    refine Fin.addCases (fun i => ?_) (fun l => ?_) s <;> simp
  · exact key t
  · rw [psi_neg, dotZ_neg, key, sgn_neg, neg]; ring

theorem sum_sgn_le {p : P k} (hp : p ∈ B a) : ∑ s, |sgn a p s| ≤ 1 := by
  rcases pt_cases hp with rfl | ⟨t, rfl | rfl⟩
  · simp [sgn_zero]
  · simp [sgn_row, apply_ite abs]
  · simp [sgn_neg, sgn_row, apply_ite abs]

/-- The functional of a multiset of signed points. -/
noncomputable def psiS (a : P k) (s : Multiset (P k)) : Fin (dim a) → ℤ := (s.map (psi a)).sum

theorem dotZ_psiS (s : Multiset (P k)) (v : Fin (dim a) → ℤ) :
    dotZ (psiS a s) v = (s.map fun p => dotZ (psi a p) v).sum := by
  induction s using Multiset.induction with
  | empty => simp [psiS, dotZ]
  | cons p s ih =>
    simp only [psiS, Multiset.map_cons, Multiset.sum_cons] at *
    rw [dotZ_add, ih]

/-- For a multiset of box points with sum zero, the functional takes the value
`#x_t - #(-x_t)` on the generator `u_t`. -/
theorem key_eval (s : Multiset (P k)) (hs : ∀ p ∈ s, p ∈ B a) (h0 : s.sum = 0)
    (t : Fin (dim a + k)) :
    dotZ (psiS a s) (U a t) = (s.map fun p => sgn a p t).sum := by
  have : ∀ s : Multiset (P k), (∀ p ∈ s, p ∈ B a) → dotZ (psiS a s) (U a t) =
      (s.map fun p => sgn a p t).sum - Fin.append (fun _ => 0) s.sum t := by
    intro s
    rw [dotZ_psiS]
    induction s using Multiset.induction with
    | empty =>
      intro _
      refine Fin.addCases (fun i => ?_) (fun l => ?_) t <;> simp
    | cons p s ih =>
      intro hs
      have h1 := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
      have h2 : Fin.append (fun _ : Fin (dim a) => (0 : ℤ)) (p + s.sum) t =
          Fin.append (fun _ : Fin (dim a) => (0 : ℤ)) p t +
            Fin.append (fun _ : Fin (dim a) => (0 : ℤ)) s.sum t := by
        refine Fin.addCases (fun i => ?_) (fun l => ?_) t <;> simp
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [h1, h2, psi_U (hs p (Multiset.mem_cons_self p s))]
      ring
  rw [this s hs, h0]
  refine Fin.addCases (fun i => ?_) (fun l => ?_) t <;> simp

theorem sum_key_le (s : Multiset (P k)) (hs : ∀ p ∈ s, p ∈ B a) :
    ∑ t, |(s.map fun p => sgn a p t).sum| ≤ Multiset.card s := by
  induction s using Multiset.induction with
  | empty => simp
  | cons p s ih =>
    have h1 := ih (fun q hq => hs q (Multiset.mem_cons_of_mem hq))
    have h2 := sum_sgn_le (hs p (Multiset.mem_cons_self p s))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    push_cast
    calc _ ≤ ∑ t, (|sgn a p t| + |(s.map fun p => sgn a p t).sum|) :=
          Finset.sum_le_sum (fun t _ => abs_add_le _ _)
      _ ≤ _ := by rw [Finset.sum_add_distrib]; omega

theorem psiS_ne_zero (s : Multiset (P k)) (hs : ∀ p ∈ s, p ∈ B a) (h0 : s.sum = 0)
    (h : ∃ p ∈ s, -p ∉ s) : psiS a s ≠ 0 := by
  obtain ⟨p, hp, hn⟩ := h
  intro hz
  have hval : ∀ t, (s.map fun p => sgn a p t).sum = 0 := fun t => by
    rw [← key_eval s hs h0, hz, dotZ_zero]
  obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hp
  rcases pt_cases (hs p hp) with rfl | ⟨t, rfl | rfl⟩
  · rw [neg_zero] at hn; exact hn hp
  · have h1 := hval t
    rw [Multiset.map_cons, Multiset.sum_cons, sgn_row, ite_eq_left rfl] at h1
    have h2 : 0 ≤ (s'.map fun p => sgn a p t).sum := by
      apply Multiset.sum_nonneg
      intro c hc
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hc
      have : q ≠ -row a t := by rintro rfl; exact hn (Multiset.mem_cons_of_mem hq)
      simp only [sgn, this, ↓reduceIte]; split_ifs <;> norm_num
    omega
  · have h1 := hval t
    rw [Multiset.map_cons, Multiset.sum_cons, sgn_neg, sgn_row, ite_eq_left rfl] at h1
    have h2 : 0 ≤ (s'.map fun p => -sgn a p t).sum := by
      apply Multiset.sum_nonneg
      intro c hc
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hc
      have : q ≠ row a t := by
        rintro rfl; rw [neg_neg] at hn; exact hn (Multiset.mem_cons_of_mem hq)
      simp only [sgn, this, ↓reduceIte]; split_ifs <;> norm_num
    rw [Multiset.sum_map_neg] at h2
    omega

/-- The width model of a translate of `Z[w]` inside `Z[U]`, for a spanning cosimple
list `w`. -/
noncomputable def model {m : ℕ} (w : Fin m → Fin (dim a) → ℤ) (hspan : Spanning w)
    (hcos : Cosimple w) (hcont : ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope (U a)) : Model a m where
  E p j := dotZ (psi a p) (w j)
  odd p := by funext j; rw [psi_neg, dotZ_neg]; rfl
  upper s hs h0 := by
    obtain ⟨t, ht⟩ := hcont
    have e : ∀ j, (s.map fun p j => dotZ (psi a p) (w j)).sum j = dotZ (psiS a s) (w j) := by
      intro j; rw [dotZ_psiS, Pi.multiset_sum_apply, Multiset.map_map]; rfl
    simp only [e]
    refine le_trans (width_le w (U a) t ht _) ?_
    simp only [key_eval s hs h0]
    exact sum_key_le s hs
  lower s hs h0 h := by
    have e : ∀ j, (s.map fun p j => dotZ (psi a p) (w j)).sum j = dotZ (psiS a s) (w j) := by
      intro j; rw [dotZ_psiS, Pi.multiset_sum_apply, Multiset.map_map]; rfl
    simp only [e]
    obtain ⟨lam, hsum, hlne, hld⟩ := hcos
    have h1 : ∑ j, lam j * ((dotZ (psiS a s) (w j) : ℤ) : ℝ) = 0 := by
      have := congrArg (lin (psiS a s)) hsum
      rw [lin_sum_smul] at this
      simp only [lin_toR] at this
      rw [this]; simp [lin]
    exact three_le_of_cosimple lam hlne hld _
      (exists_ne_zero_of_span w hspan _ (psiS_ne_zero s hs h0 h)) h1

/-- Equation (1) of the proof: each candidate generator is a signed sum of the original
generators, `w_j = ∑ₓ σ(x)_j u_x`. -/
theorem eq_one {m : ℕ} [NeZero m] (hb : Big a) (w : Fin m → Fin (dim a) → ℤ) (M : Model a m)
    (hM : ∀ p j, M.E p j = dotZ (psi a p) (w j)) (i : Fin (dim a)) (j : Fin m) :
    w j i = ∑ s, uv (lab M (row a s)) j * U a s i := by
  have hE : M.E (pt a i) j = w j i := by
    rw [hM, ← row_left]
    simp only [dotZ, psi, sgn_row]
    simp
  have hE' : ∀ l, M.E (Pi.single l 1) j = 0 := by
    intro l
    have h : ∀ i, Fin.castAdd k i ≠ Fin.natAdd (dim a) l := by
      intro i h; have := congrArg Fin.val h; simp at this; omega
    rw [hM, ← row_right a]
    simp only [dotZ, psi, sgn_row, h]
    simp
  have hF := congrFun (F_eq_zero M hb ((mem_N a).1 (pt_mem a i)).1) j
  have hpt : pt a i ≠ 0 := by rw [← row_left]; exact row_ne_zero a _
  have hs1 : ∀ l : Fin k, (Pi.single l 1 : P k) ≠ 0 := fun l => by simp
  simp only [F, G, hpt, hs1, ↓reduceIte, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hE, hE', Pi.zero_apply, zero_sub, mul_neg, Finset.sum_neg_distrib] at hF
  rw [Fin.sum_univ_add]
  simp only [row_left, row_right, U_left, U_right, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, mem_univ, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
  have hcomm : ∑ l, uv (lab M (Pi.single l 1)) j * pt a i l =
      ∑ l, pt a i l * uv (lab M (Pi.single l 1)) j :=
    Finset.sum_congr rfl (fun l _ => mul_comm _ _)
  rw [hcomm]
  linarith

/-- The dependences of `U` are exactly the values of linear forms on the rows of the Gale
matrix `A`: the list `U` realizes `ℤ^S / Aℤ^k`. -/
theorem U_dependence_iff (c : Fin (dim a + k) → ℝ) :
    ∑ s, c s • toR (U a s) = 0 ↔ ∃ t : Fin k → ℝ, ∀ s, c s = ∑ l, (row a s l : ℝ) * t l := by
  have key : ∑ s, c s • toR (U a s) = 0 ↔ ∀ i, c (Fin.castAdd k i) =
      ∑ l, (pt a i l : ℝ) * c (Fin.natAdd (dim a) l) := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    rw [Fin.sum_univ_add]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, toR, smul_eq_mul, Pi.zero_apply,
      U_left, U_right, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte, Int.cast_neg, mul_neg,
      Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, sub_eq_zero]
    simp only [mul_comm]
  rw [key]
  constructor
  · intro h
    refine ⟨fun l => c (Fin.natAdd (dim a) l), fun s => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun l => ?_) s
    · rw [row_left]; exact h i
    · simp [Pi.single_apply]
  · rintro ⟨t, ht⟩ i
    simp only [ht, row_left, row_right]
    simp [Pi.single_apply]

end Lattice

/-! ### Section 3: excluding a proper grouping -/

section Grouping

variable {k : ℕ} {a : P k}

/-- The arithmetic condition on the half-sides obtained in Section 4: every nonzero
difference of box points that is within `2k - 3` of the extreme value `2a_i` in absolute
value in each coordinate has a common factor. -/
def Imprimitive (a : P k) : Prop :=
  ∀ z : P k, z ≠ 0 → (∀ i, |z i| ≤ 2 * a i) → (∀ i, 2 * a i - |z i| < 2 * k - 2) →
    ∃ p : ℤ, 2 ≤ p ∧ ∀ i, p ∣ z i

/-- A spanning list in dimension `d ≥ 1` with a dependence with nonzero coefficients has at
least `d + 1` vectors. -/
theorem card_ge {d m : ℕ} (hd : 1 ≤ d) (w : Fin m → Fin d → ℤ) (hspan : Spanning w)
    (hcos : Cosimple w) : d + 1 ≤ m := by
  obtain ⟨lam, hsum, hne, -⟩ := hcos
  by_contra hlt
  push Not at hlt
  have h1 : d ≤ m := by
    have h := finrank_range_le_card (R := ℝ) (fun k => toR (w k))
    unfold Set.finrank at h
    rw [hspan, finrank_top, Module.finrank_fin_fun] at h
    simpa using h
  have hm : m = d := by omega
  have hli : LinearIndependent ℝ (fun k => toR (w k)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by simp [hm])
  exact hne _ (Fintype.linearIndependent_iff.1 hli lam hsum ⟨0, by omega⟩)

/-- The excluded case: a cosimple list satisfying equation (1) with every coordinate used
has at least as many vectors as `U`. -/
theorem no_grouping (hb : Big a) (hI : Imprimitive a) {m : ℕ} [NeZero m] (M : Model a m)
    (w : Fin m → Fin (dim a) → ℤ) (lam : Fin m → ℝ)
    (hsum : ∑ j, lam j • toR (w j) = 0) (hne : ∀ j, lam j ≠ 0)
    (hd : ∀ j l, j ≠ l → |lam j| ≠ |lam l|)
    (h1 : ∀ i j, w j i = ∑ s, uv (lab M (row a s)) j * U a s i)
    (hsurj : Function.Surjective fun s => (lab M (row a s)).1)
    (hm : dim a + 1 ≤ m) : dim a + k ≤ m := by
  classical
  by_contra hlt
  push Not at hlt
  have ha := hb.four_le
  -- the values on the generators form a dependence of `U`, given by a linear form
  have hdep : ∑ s, val lam (lab M (row a s)) • toR (U a s) = 0 := by
    funext i
    have hi := congrFun hsum i
    simp only [Finset.sum_apply, Pi.smul_apply, toR, smul_eq_mul, Pi.zero_apply] at hi ⊢
    rw [← hi]
    simp only [val_eq_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [h1 i j]; push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _
    ring
  obtain ⟨t, ht⟩ := (U_dependence_iff _).1 hdep
  set f : P k → ℝ := fun x => ∑ l, (x l : ℝ) * t l with hf
  have hf_sub : ∀ x y, f (x - y) = f x - f y := by
    intro x y
    simp only [hf, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  have hf_0 : f 0 = 0 := by simp [hf]
  have hf_neg : ∀ x, f (-x) = -f x := by
    intro x; rw [← zero_sub, hf_sub, hf_0, zero_sub]
  have hf_lab : ∀ x ∈ B a, x ≠ 0 → f x = val lam (lab M x) := by
    intro x hx h0
    rcases pt_cases hx with rfl | ⟨s, rfl | rfl⟩
    · exact absurd rfl h0
    · exact (ht s).symm
    · rw [hf_neg, lab_neg M hb (row_ne_zero a s) (row_mem ha s), val_flip, ht s]
  -- the form takes at least `2m + 1` values on the box
  have hvals : 2 * m + 1 ≤ ((B a).image f).card := by
    let g : Option (Fin m × Bool) → ℝ := fun o => o.elim 0 (val lam)
    have hg : Function.Injective g := by
      rintro (_ | b) (_ | b') h
      · rfl
      · exact absurd h.symm (val_ne_zero lam hne b')
      · exact absurd h (val_ne_zero lam hne b)
      · rw [val_inj lam hne hd h]
    have : (univ : Finset (Option (Fin m × Bool))).card ≤ ((B a).image f).card := by
      apply card_le_card_of_injOn g _ hg.injOn
      rintro (_ | ⟨j, b⟩) -
      · refine mem_coe.2 (mem_image.2 ⟨0, ?_, hf_0⟩)
        rw [mem_B]; intro i; have := ha i; simp only [Pi.zero_apply, abs_zero]; omega
      · obtain ⟨s, hs⟩ := hsurj j
        rcases hl : lab M (row a s) with ⟨j', b'⟩
        have hj' : j' = j := by simp only [hl] at hs; exact hs
        subst hj'
        have hfs := hf_lab _ (row_mem ha s) (row_ne_zero a s)
        rw [hl] at hfs
        by_cases hbb : b' = b
        · subst hbb
          exact mem_coe.2 (mem_image.2 ⟨row a s, row_mem ha s, hfs⟩)
        · refine mem_coe.2 (mem_image.2 ⟨-row a s, neg_mem_B.2 (row_mem ha s), ?_⟩)
          rw [hf_neg, hfs]
          cases b <;> cases b' <;> simp_all [g, CosimpleZonotopeContainment.val]
    simpa [mul_comm] using this
  have hcard := card_B ha
  -- two points with the same value
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ : ∃ x ∈ B a, ∃ y ∈ B a, x ≠ y ∧ f x = f y := by
    apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (t := insert 0 ((univ : Finset (Fin m × Bool)).image (val lam)))
    · have h2 := card_insert_le (0 : ℝ) ((univ : Finset (Fin m × Bool)).image (val lam))
      have h3 := card_image_le (s := (univ : Finset (Fin m × Bool))) (f := val lam)
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h3
      omega
    · intro x hx
      by_cases h0 : x = 0
      · rw [h0, hf_0]; simp
      · rw [hf_lab x hx h0]
        exact mem_coe.2 (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  set z := x - y with hz
  have hz0 : z ≠ 0 := sub_ne_zero.2 hxy
  have hfz : f z = 0 := by rw [hz, hf_sub, hfxy, sub_self]
  have hzle : ∀ i, |z i| ≤ 2 * a i := by
    intro i
    have h2 := mem_B.1 hx i
    have h3 := mem_B.1 hy i
    rw [hz, Pi.sub_apply]
    rw [abs_le] at *
    omega
  -- each value is taken at a point `q` with `q - z` outside the box
  have hcover : (B a).image f ⊆ ((B a).filter (fun q => ¬ q - z ∈ B a)).image f := by
    intro v hv
    obtain ⟨q₀, hq₀, rfl⟩ := mem_image.1 hv
    obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image ((B a).filter (fun q => f q = f q₀))
      (fun q => ∑ i, q i * z i) ⟨q₀, mem_filter.2 ⟨hq₀, rfl⟩⟩
    obtain ⟨hqB, hqf⟩ := mem_filter.1 hq
    refine mem_image.2 ⟨q, mem_filter.2 ⟨hqB, fun hc => ?_⟩, hqf⟩
    have h2 := hmin (q - z) (mem_filter.2 ⟨hc, by rw [hf_sub, hfz, sub_zero, hqf]⟩)
    have h3 := nsq_pos hz0
    have h4 : ∑ i, (q - z) i * z i = ∑ i, q i * z i - nsq z := by
      simp only [nsq, ← Finset.sum_sub_distrib, Pi.sub_apply]
      apply Finset.sum_congr rfl; intro i _; ring
    omega
  have hprod : ∏ i, (2 * a i + 1 - |z i|).toNat ≤ 2 * (k - 1) := by
    rw [← card_shift]
    have h2 := card_le_card hcover
    have h3 := card_image_le (s := (B a).filter (fun q => ¬ q - z ∈ B a)) (f := f)
    have h4 := card_filter_add_card_filter_not (s := B a) (fun q => q - z ∈ B a)
    omega
  have hfac : ∀ i, 2 * a i - |z i| < 2 * k - 2 := by
    intro i
    have h2 : (2 * a i + 1 - |z i|).toNat ≤ ∏ i, (2 * a i + 1 - |z i|).toNat := by
      apply Nat.le_of_dvd
      · apply Finset.prod_pos
        intro i _; have := hzle i; omega
      · exact Finset.dvd_prod_of_mem _ (mem_univ i)
    have := hzle i
    omega
  -- a common factor gives a nonzero box point where the form vanishes
  obtain ⟨p, hp2, hp⟩ := hI z hz0 hzle hfac
  choose u hu using hp
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hz0
    funext i
    rw [hu i]; simp
  have huB : u ∈ B a := by
    rw [mem_B]
    intro i
    have h2 := hzle i
    rw [hu i, abs_mul, abs_of_pos (by omega : (0 : ℤ) < p)] at h2
    nlinarith [abs_nonneg (u i)]
  have hfu : f u = 0 := by
    have hpR : (p : ℝ) ≠ 0 := by
      have : p ≠ 0 := by omega
      exact_mod_cast this
    have : (p : ℝ) * f u = f z := by
      simp only [hf, hu, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      push_cast; ring
    rw [hfz] at this
    exact (mul_eq_zero.1 this).resolve_left hpR
  rw [hf_lab u huB hu0] at hfu
  exact val_ne_zero lam hne _ hfu

theorem dim_pos (hb : Big a) : 1 ≤ dim a := by
  have h0 : 0 < k := by have := hb.two_le; omega
  let l : Fin k := ⟨0, h0⟩
  apply Finset.card_pos.2
  refine ⟨Pi.single l 2, (mem_N a).2 ⟨single_mem hb.four_le l (by norm_num),
    single_lex_pos l (by norm_num), fun l' h => ?_⟩⟩
  have := congrFun h l
  by_cases hl : l = l' <;> simp [hl] at this

/-- Classification for one box: a spanning cosimple list of nonzero lattice vectors whose
zonotope has a translate inside `Z[U]` is `U` up to signs and order. -/
theorem contained_eq_up_to_signs (hb : Big a) (hI : Imprimitive a) {m : ℕ}
    (w : Fin m → Fin (dim a) → ℤ) (hw0 : ∀ j, w j ≠ 0) (hspan : Spanning w)
    (hcos : Cosimple w) (hcont : ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope (U a)) :
    ∃ e : Fin m ≃ Fin (dim a + k), ∃ ε : Fin m → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
      ∀ j, w j = ε j • U a (e j) := by
  have hm := card_ge (dim_pos hb) w hspan hcos
  have : NeZero m := ⟨by omega⟩
  set M := model w hspan hcos hcont with hM
  have h1 : ∀ i j, w j i = ∑ s, uv (lab M (row a s)) j * U a s i :=
    eq_one hb w M (fun p j => rfl)
  set τ : Fin (dim a + k) → Fin m := fun s => (lab M (row a s)).1 with hτ
  have hsurj : Function.Surjective τ := by
    intro j
    by_contra h
    push Not at h
    apply hw0 j
    funext i
    rw [h1 i j]
    apply Finset.sum_eq_zero
    intro s _
    have hs : (lab M (row a s)).1 ≠ j := h s
    have : uv (lab M (row a s)) j = 0 := by simp [uv, hs]
    simp [this]
  have hle : m ≤ dim a + k := by simpa using Fintype.card_le_of_surjective τ hsurj
  obtain ⟨lam, hsum, hne, hd⟩ := hcos
  have hge := no_grouping hb hI M w lam hsum hne hd h1 hsurj hm
  have hbij : Function.Bijective τ :=
    (Fintype.bijective_iff_surjective_and_card τ).2 ⟨hsurj, by simp; omega⟩
  let e := Equiv.ofBijective τ hbij
  refine ⟨e.symm, fun j => if (lab M (row a (e.symm j))).2 then 1 else -1, ?_, ?_⟩
  · intro j; dsimp only; split_ifs <;> simp
  · intro j
    funext i
    rw [h1 i j, Finset.sum_eq_single (e.symm j)]
    · have hj : (lab M (row a (e.symm j))).1 = j := e.apply_symm_apply j
      simp only [uv, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    · intro s _ hs
      have : (lab M (row a s)).1 ≠ j := by
        intro h
        apply hs
        rw [Equiv.eq_symm_apply]
        exact h
      simp [uv, this]
    · simp

end Grouping

/-- Changing signs and order of the generators translates the zonotope. -/
theorem zonotope_eq_translate {d m n : ℕ} (w : Fin m → Fin d → ℤ) (u : Fin n → Fin d → ℤ)
    (e : Fin m ≃ Fin n) (ε : Fin m → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (h : ∀ j, w j = ε j • u (e j)) :
    ∃ t : Fin d → ℝ, zonotope w = (fun p => t + p) '' zonotope u := by
  -- reversing the coefficient at the negative signs
  let ρ : Fin m → ℝ → ℝ := fun j c => if ε j = 1 then c else 1 - c
  have hρ : ∀ j c, 0 ≤ c ∧ c ≤ 1 → 0 ≤ ρ j c ∧ ρ j c ≤ 1 := by
    intro j c hc
    simp only [ρ]; split_ifs <;> constructor <;> linarith [hc.1, hc.2]
  let t : Fin d → ℝ := ∑ j, (if ε j = 1 then (0 : ℝ) else 1) • toR (w j)
  have key : ∀ c : Fin m → ℝ, ∑ j, c j • toR (w j) = t + ∑ j, ρ j (c j) • toR (u (e j)) := by
    intro c
    simp only [t, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, toR, h j, smul_eq_mul, ρ]
    rcases hε j with h' | h' <;> simp [h']; ring
  refine ⟨t, ?_⟩
  ext p
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ l, ρ (e.symm l) (c (e.symm l)) • toR (u l), ⟨_, fun l => hρ _ _ (hc _), rfl⟩, ?_⟩
    rw [key c, ← Equiv.sum_comp e (fun l => ρ (e.symm l) (c (e.symm l)) • toR (u l))]
    simp
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun j => ρ j (c (e j)), fun j => hρ _ _ (hc _), ?_⟩
    have h2 : ∀ j x, ρ j (ρ j x) = x := by
      intro j x; simp only [ρ]; split_ifs <;> ring
    dsimp only
    rw [key, ← Equiv.sum_comp e (fun l => c l • toR (u l))]
    simp only [h2]

/-! ### The list `U` is a reduced spanning cosimple list -/

section Generators

variable {k : ℕ} {a : P k}

theorem U_spanning : Spanning (U a) := by
  rw [Spanning, eq_top_iff]
  intro v _
  rw [pi_eq_sum_univ v]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨Fin.castAdd k i, ?_⟩
  funext i'
  simp [toR, Pi.single_apply, eq_comm]

/-- A generic linear form gives a cosimple dependence of `U`. -/
theorem U_cosimple (ha : ∀ i, 4 ≤ a i) : Cosimple (U a) := by
  let ι := {x : P k // x ∈ (Icc (-(a + a)) (a + a)).erase 0}
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun x : ι => (fun i => ((x : P k) i : ℝ))) (by
      rintro ⟨x, hx⟩ h
      apply (mem_erase.1 hx).1
      funext i
      have h1 : ((x i : ℤ) : ℝ) = 0 := congrFun h i
      exact_mod_cast h1)
  have hg' : ∀ x : P k, x ≠ 0 → (∀ i, |x i| ≤ a i + a i) → g (fun i => (x i : ℝ)) ≠ 0 := by
    intro x h0 hx
    refine hg ⟨x, mem_erase.2 ⟨h0, ?_⟩⟩
    simp only [mem_Icc, Pi.le_def, Pi.neg_apply, Pi.add_apply]
    exact ⟨fun i => (abs_le.1 (hx i)).1, fun i => (abs_le.1 (hx i)).2⟩
  have hrow : ∀ s i, |row a s i| ≤ a i := fun s => mem_B.1 (row_mem ha s)
  refine ⟨fun s => g (fun i => (row a s i : ℝ)), ?_, ?_, ?_⟩
  · refine (U_dependence_iff _).2 ⟨fun l => g (Pi.single l 1), fun s => ?_⟩
    conv_lhs => rw [pi_eq_sum_univ' (fun i => (row a s i : ℝ))]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_smul, smul_eq_mul]
  · intro s
    exact hg' _ (row_ne_zero a s) (fun i => by
      have := hrow s i; have := ha i; omega)
  · intro s s' hs h
    rcases abs_eq_abs.1 h with h | h
    · refine hg' (row a s - row a s') (sub_ne_zero.2 (fun e => hs (row_inj a e))) (fun i => ?_) ?_
      · have h1 := hrow s i; have h2 := hrow s' i
        rw [Pi.sub_apply]; rw [abs_le] at *; omega
      · rw [← sub_eq_zero, ← map_sub] at h
        rw [← h]; congr 1; funext i; simp
    · refine hg' (row a s + row a s') (fun e => row_ne_neg a s s' (eq_neg_of_add_eq_zero_left e))
        (fun i => ?_) ?_
      · have h1 := hrow s i; have h2 := hrow s' i
        rw [Pi.add_apply]; rw [abs_le] at *; omega
      · rw [← sub_eq_zero, sub_neg_eq_add, ← map_add] at h
        rw [← h]; congr 1; funext i; simp

/-- A dependence of `U` supported on at most two generators is zero: the rows
`b_l, 2b_l, 3b_l` meet every nonzero dependence in three places. -/
theorem dependence_support (ha : ∀ i, 4 ≤ a i) (c : Fin (dim a + k) → ℝ)
    (hc : ∑ s, c s • toR (U a s) = 0) (s₁ s₂ : Fin (dim a + k))
    (h0 : ∀ s, s ≠ s₁ → s ≠ s₂ → c s = 0) : ∀ s, c s = 0 := by
  obtain ⟨t, ht⟩ := (U_dependence_iff c).1 hc
  have h1 : ∀ l, t l = 0 := by
    intro l
    have hex : ∀ n : ℤ, 0 < n → n ≤ 4 → ∃ s, row a s = Pi.single l n ∧ c s = n * t l := by
      intro n h1 h2
      obtain ⟨s, hs⟩ := row_surj (single_mem ha l (by rw [abs_of_pos h1]; exact h2))
        (single_lex_pos l h1)
      refine ⟨s, hs.symm, ?_⟩
      rw [ht, ← hs, Finset.sum_eq_single l] <;> simp +contextual
    obtain ⟨p, hp, hp'⟩ := hex 1 (by norm_num) (by norm_num)
    obtain ⟨q, hq, hq'⟩ := hex 2 (by norm_num) (by norm_num)
    obtain ⟨r, hr, hr'⟩ := hex 3 (by norm_num) (by norm_num)
    have hpq : p ≠ q := by rintro rfl; rw [hp] at hq; simpa using congrFun hq l
    have hpr : p ≠ r := by rintro rfl; rw [hp] at hr; simpa using congrFun hr l
    have hqr : q ≠ r := by rintro rfl; rw [hq] at hr; simpa using congrFun hr l
    by_contra htl
    have n1 : p = s₁ ∨ p = s₂ := by
      by_contra h; push Not at h
      rw [h0 p h.1 h.2] at hp'; apply htl; push_cast at hp'; linarith
    have n2 : q = s₁ ∨ q = s₂ := by
      by_contra h; push Not at h
      rw [h0 q h.1 h.2] at hq'; apply htl; push_cast at hq'; linarith
    have n3 : r = s₁ ∨ r = s₂ := by
      by_contra h; push Not at h
      rw [h0 r h.1 h.2] at hr'; apply htl; push_cast at hr'; linarith
    rcases n1 with rfl | rfl <;> rcases n2 with rfl | rfl <;> rcases n3 with rfl | rfl <;>
      simp_all
  intro s
  rw [ht]; simp [h1]

theorem U_ne_zero (ha : ∀ i, 4 ≤ a i) (s : Fin (dim a + k)) : U a s ≠ 0 := by
  intro h
  have := dependence_support ha (Pi.single s 1) (by
    rw [Finset.sum_eq_single s]
    · rw [h]; funext i; simp [toR]
    · intro s' _ hs; simp [hs]
    · simp) s s (fun s' h1 _ => by simp [h1]) s
  simp at this

/-- The list `U` is reduced: no two distinct generators are parallel. -/
theorem U_reduced (ha : ∀ i, 4 ≤ a i) (s s' : Fin (dim a + k)) (hs : s ≠ s') :
    ¬ ∃ r : ℝ, toR (U a s) = r • toR (U a s') := by
  rintro ⟨r, hr⟩
  have := dependence_support ha (Pi.single s 1 - Pi.single s' r) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single s, Finset.sum_eq_single s']
    · simp [hr]
    · intro q _ hq; simp [hq]
    · simp
    · intro q _ hq; simp [hq]
    · simp) s s' (fun q h1 h2 => by simp [h1, h2]) s
  simp [hs] at this

end Generators

/-! ### Section 4: arbitrary excess over the dimension -/

/-- There are arbitrarily large half-sides satisfying the arithmetic condition. A tuple `b`
of residues has its own odd modulus `p_b`, a Fermat number, and `2a_i ≡ b_i` modulo `p_b`. -/
theorem exists_imprimitive (k L : ℕ) : ∃ a : P k, (∀ i, (L : ℤ) ≤ a i) ∧ Imprimitive a := by
  classical
  let ι := Fin k → Fin (2 * k - 2)
  let p : ι → ℕ := fun b => Nat.fermatNumber (Fintype.equivFin ι b)
  have hp3 : ∀ b, 3 ≤ p b := fun b => Nat.three_le_fermatNumber _
  have hcop : Set.Pairwise ((univ : Finset ι) : Set ι) (Function.onFun Nat.Coprime p) := by
    intro b _ b' _ hne
    apply Nat.coprime_fermatNumber_fermatNumber
    intro h
    exact hne ((Fintype.equivFin ι).injective (Fin.ext h))
  have hcrt : ∀ i : Fin k, ∃ r : ℕ, L ≤ r ∧ ∀ b : ι, (p b : ℤ) ∣ 2 * (r : ℤ) - (b i : ℕ) := by
    intro i
    obtain ⟨r, hr⟩ := Nat.chineseRemainderOfFinset
      (fun b : ι => (b i : ℕ) * ((p b + 1) / 2)) p univ
      (fun b _ => by have := hp3 b; omega) hcop
    refine ⟨r + L * ∏ b, p b, ?_, fun b => ?_⟩
    · have : 1 ≤ ∏ b, p b := Finset.prod_pos (fun b _ => lt_of_lt_of_le (by norm_num) (hp3 b))
      nlinarith
    · have h1 : (p b : ℤ) ∣ (((b i : ℕ) * ((p b + 1) / 2) : ℕ) : ℤ) - (r : ℤ) :=
        Nat.modEq_iff_dvd.1 (hr b (mem_univ b))
      have h2 : (p b : ℤ) ∣ ((∏ b, p b : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (mem_univ b))
      obtain ⟨q, hq⟩ := Nat.odd_fermatNumber (Fintype.equivFin ι b)
      have hq' : p b = 2 * q + 1 := hq
      have h3 : (p b + 1) / 2 = q + 1 := by omega
      rw [h3] at h1
      obtain ⟨u, hu⟩ := h1
      obtain ⟨v, hv⟩ := h2
      refine ⟨2 * L * v - 2 * u + (b i : ℕ), ?_⟩
      have h4 : (p b : ℤ) = 2 * q + 1 := by exact_mod_cast hq'
      push_cast at hu hv ⊢
      rw [hv]
      linear_combination (-2) * hu - ((b i : ℕ) : ℤ) * h4
  choose r hrL hr using hcrt
  refine ⟨fun i => (r i : ℤ), fun i => Int.ofNat_le.2 (hrL i), ?_⟩
  intro z _ hz1 hz2
  replace hz1 : ∀ i, |z i| ≤ 2 * (r i : ℤ) := hz1
  replace hz2 : ∀ i, 2 * (r i : ℤ) - |z i| < 2 * k - 2 := hz2
  let b : ι := fun i => ⟨(2 * (r i : ℤ) - |z i|).toNat, by
    have := hz1 i; have := hz2 i; omega⟩
  refine ⟨p b, by have := hp3 b; omega, fun i => ?_⟩
  have h1 := hr i b
  have h2 : (((b i : ℕ) : ℤ)) = 2 * (r i : ℤ) - |z i| := by
    have := hz1 i; simp only [b]; omega
  rw [h2, sub_sub_cancel, dvd_abs] at h1
  exact h1

/-! ### Main theorem -/

/-- **Cosimple zonotopes of arbitrary excess.** For every `k ≥ 2` and every `D` there are a
dimension `d ≥ D` and a list `U` of `d + k` vectors of `ℤ^d` that spans `ℝ^d`, is cosimple
and reduced (no zero vectors, no two parallel vectors), such that

* every finite spanning cosimple list `w` of nonzero vectors of `ℤ^d` whose zonotope has a
  real translate inside `Z[U]` is `U` up to signs and order, and `Z[w]` is a translate of
  `Z[U]`;
* no translate of a strong lonely runner zonotope of dimension `d` with generators in `ℤ^d`
  lies in `Z[U]`. -/
theorem cosimple_zonotope_family (k : ℕ) (hk : 2 ≤ k) (D : ℕ) :
    ∃ d : ℕ, D ≤ d ∧ ∃ U : Fin (d + k) → Fin d → ℤ,
      Spanning U ∧ Cosimple U ∧ (∀ s, U s ≠ 0) ∧
      (∀ s s', s ≠ s' → ¬ ∃ r : ℝ, toR (U s) = r • toR (U s')) ∧
      (∀ (m : ℕ) (w : Fin m → Fin d → ℤ), (∀ j, w j ≠ 0) → Spanning w → Cosimple w →
        (∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U) →
        (∃ e : Fin m ≃ Fin (d + k), ∃ ε : Fin m → ℤ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
          ∀ j, w j = ε j • U (e j)) ∧
        ∃ t : Fin d → ℝ, zonotope w = (fun p => t + p) '' zonotope U) ∧
      ∀ w : Fin (d + 1) → Fin d → ℤ, StrongLonelyRunner w →
        ¬ ∃ t, ∀ p ∈ zonotope w, t + p ∈ zonotope U := by
  obtain ⟨a, haL, hI⟩ := exists_imprimitive k (D + k + 4)
  push_cast at haL
  have hb : Big a := ⟨hk, fun i => by have := haL i; omega⟩
  have ha := hb.four_le
  refine ⟨dim a, dim_ge hk ha D (fun i => by have := haL i; omega), U a, U_spanning,
    U_cosimple ha, U_ne_zero ha, U_reduced ha, ?_, ?_⟩
  · intro m w hw0 hspan hcos hcont
    obtain ⟨e, ε, hε, h⟩ := contained_eq_up_to_signs hb hI w hw0 hspan hcos hcont
    exact ⟨⟨e, ε, hε, h⟩, zonotope_eq_translate w (U a) e ε hε h⟩
  · intro w hw hcont
    obtain ⟨e, -⟩ := contained_eq_up_to_signs hb hI w (strongLonelyRunner_ne_zero (dim_pos hb) w hw)
      (strongLonelyRunner_spanning w hw) (strongLonelyRunner_cosimple w hw) hcont
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega

end CosimpleZonotopeFamily
