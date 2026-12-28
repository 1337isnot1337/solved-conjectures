import Conjectures.ErdosPurdyIsoscelesTriangles.Contain
import Conjectures.ErdosPurdyIsoscelesTriangles.Polygon
import Conjectures.ErdosPurdyIsoscelesTriangles.Axial

/-!
# Exact counting on the extremal arrangements

`nc b X Y Z` counts the ordered triples of distinct points, one from each set, that are not
counted.  On circles with a common center and the line through it, every such triple lies on one
circle, on the line, or has two points on the line.
-/

namespace ErdosPurdyIsoscelesTriangles

open Finset
open scoped Classical RealInnerProductSpace

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An ordered triple of distinct points that is not counted. -/
def Nt (b : Prop) (x y z : E) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ Tri b x y z

lemma Nt.rot {b : Prop} {x y z : E} (h : Nt b x y z) : Nt b y z x :=
  ⟨h.2.2.1, h.1.symm, h.2.1.symm, fun h1 => h.2.2.2 h1.rot.rot⟩

lemma Nt.swap {b : Prop} {x y z : E} (h : Nt b x y z) : Nt b y x z :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun h1 => h.2.2.2 h1.swap⟩

/-- Ordered uncounted triples with one point in each of three sets. -/
noncomputable def nc (b : Prop) (X Y Z : Finset E) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ Y, ∑ z ∈ Z, if Nt b x y z then 1 else 0

lemma nc_rot (b : Prop) (X Y Z : Finset E) : nc b X Y Z = nc b Y Z X := by
  unfold nc
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun x _ => ?_
  have : Nt b x y z ↔ Nt b y z x := ⟨Nt.rot, fun h => h.rot.rot⟩
  simp only [this]

lemma nc_swap (b : Prop) (X Y Z : Finset E) : nc b X Y Z = nc b Y X Z := by
  unfold nc
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  have : Nt b x y z ↔ Nt b y x z := ⟨Nt.swap, Nt.swap⟩
  simp only [this]

lemma nc_union {b : Prop} {X X' : Finset E} (h : Disjoint X X') (Y Z : Finset E) :
    nc b (X ∪ X') Y Z = nc b X Y Z + nc b X' Y Z := by
  unfold nc; rw [sum_union h]

lemma nc_zero {b : Prop} {X Y Z : Finset E}
    (h : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, x ≠ y → x ≠ z → y ≠ z → Tri b x y z) : nc b X Y Z = 0 := by
  unfold nc
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => sum_eq_zero fun z hz => ?_
  exact ite_eq_right fun hn => hn.2.2.2 (h x hx y hy z hz hn.1 hn.2.1 hn.2.2.1)

lemma nc_union_self (b : Prop) {C L : Finset E} (h : Disjoint C L) :
    nc b (C ∪ L) (C ∪ L) (C ∪ L) =
      nc b C C C + 3 * nc b L C C + 3 * nc b C L L + nc b L L L := by
  have e : ∀ Y Z : Finset E, nc b Y (C ∪ L) Z = nc b Y C Z + nc b Y L Z := fun Y Z => by
    rw [nc_swap, nc_union h, nc_swap b C, nc_swap b L]
  have e' : ∀ X Y : Finset E, nc b X Y (C ∪ L) = nc b X Y C + nc b X Y L := fun X Y => by
    rw [nc_rot, e, nc_rot b X Y C, nc_rot b X Y L]
  rw [nc_union h, e, e, e', e', e', e', nc_rot b C C L, nc_swap b C L C,
    nc_rot b L C L, nc_rot b L L C, nc_swap b L C L]
  ring

lemma choose_three_int (n : ℕ) : (n : ℤ) * ((n - 1) * (n - 2)) = 6 * (n.choose 3 : ℤ) := by
  rcases n with _ | _ | _ | n
  · simp
  · simp [Nat.choose]
  · simp [Nat.choose]
  · have h1 : (n + 3).descFactorial 3 = 6 * (n + 3).choose 3 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
    have h2 : (n + 3).descFactorial 3 = (n + 1) * ((n + 2) * (n + 3)) := by
      simp [Nat.descFactorial]
    rw [h2] at h1
    zify at h1
    push_cast
    linarith

lemma ordCnt_add_nc (b : Prop) (S : Finset E) :
    ((ordCnt b S : ℕ) : ℤ) + nc b S S S = 6 * ((#S).choose 3 : ℤ) := by
  have h1 : ∀ x ∈ S, ∀ y ∈ S, (∑ z ∈ S, if x ≠ y ∧ x ≠ z ∧ y ≠ z then (1 : ℤ) else 0) =
      if x ≠ y then (#S : ℤ) - 2 else 0 := by
    intro x hx y hy
    by_cases hxy : x = y
    · simp [hxy]
    · rw [ite_eq_left hxy, ← sum_filter, sum_const, nsmul_one]
      have e : {z ∈ S | x ≠ y ∧ x ≠ z ∧ y ≠ z} = (S.erase x).erase y := by
        ext z
        simp only [mem_filter, mem_erase]
        constructor
        · rintro ⟨h1, _, h2, h3⟩; exact ⟨h3.symm, h2.symm, h1⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨h3, hxy, h2.symm, h1.symm⟩
      have hy' : y ∈ S.erase x := mem_erase.2 ⟨Ne.symm hxy, hy⟩
      rw [e, card_erase_of_mem hy', card_erase_of_mem hx]
      have := card_pos.2 ⟨y, hy'⟩
      rw [card_erase_of_mem hx] at this
      omega
  have h2 : ∀ x ∈ S, (∑ y ∈ S, if x ≠ y then (#S : ℤ) - 2 else 0) = (#S - 1) * (#S - 2) := by
    intro x hx
    have e : {y ∈ S | x ≠ y} = S.erase x := by
      ext y; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.2.symm, h.1⟩,
        fun h => ⟨h.2, h.1.symm⟩⟩
    rw [← sum_filter, sum_const, e, card_erase_of_mem hx, nsmul_eq_mul]
    have := card_pos.2 ⟨x, hx⟩
    push_cast [Nat.cast_sub this]; ring
  have h3 : ((ordCnt b S : ℕ) : ℤ) + nc b S S S =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, if x ≠ y ∧ x ≠ z ∧ y ≠ z then (1 : ℤ) else 0 := by
    rw [ordCnt_eq_sum, nc]
    push_cast
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    by_cases h : Tri b x y z
    · rw [ite_eq_left h, ite_eq_right fun h' : Nt b x y z => h'.2.2.2 h,
        ite_eq_left ⟨h.1, h.2.1, h.2.2.1⟩]; rfl
    · rw [ite_eq_right h]
      by_cases h' : x ≠ y ∧ x ≠ z ∧ y ≠ z
      · have hn : Nt b x y z := ⟨h'.1, h'.2.1, h'.2.2, h⟩
        rw [ite_eq_left hn, ite_eq_left h']; rfl
      · rw [ite_eq_right fun h'' : Nt b x y z => h' ⟨h''.1, h''.2.1, h''.2.2.1⟩, ite_eq_right h']
        rfl
  rw [h3, sum_congr rfl fun x hx => sum_congr rfl fun y hy => h1 x hx y hy, sum_congr rfl h2,
    sum_const, nsmul_eq_mul, ← choose_three_int]

/-- The count in terms of the loss. -/
lemma cnt_add_nc (b : Prop) (S : Finset E) :
    6 * ((cnt b S : ℕ) : ℤ) + nc b S S S = 6 * ((#S).choose 3 : ℤ) := by
  rw [← ordCnt_add_nc b S, ordCnt_eq]; push_cast; ring

variable [FiniteDimensional ℝ E] {p : ℕ} {P : Fin p → Submodule ℝ E} {W : Submodule ℝ E}
  {ρ : Fin p → ℝ}

/-- Uncounted triples on the union of the circles lie on one circle. -/
lemma Arr.nc_circles (h : Arr P W ρ) (b : Prop) {o : E} {C : Fin p → Finset E}
    (hC : ∀ l, ∀ x ∈ C l, OnCirc o (P l) (ρ l) x)
    (hd : (Set.univ : Set (Fin p)).PairwiseDisjoint C) :
    nc b (univ.biUnion C) (univ.biUnion C) (univ.biUnion C) = ∑ l, nc b (C l) (C l) (C l) := by
  have hd' : ((univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint C := by simpa using hd
  unfold nc
  rw [sum_biUnion hd']
  refine sum_congr rfl fun l _ => sum_congr rfl fun x hx => ?_
  rw [sum_biUnion hd', sum_eq_single l]
  · refine sum_congr rfl fun y hy => ?_
    rw [sum_biUnion hd', sum_eq_single l]
    · intro k _ hk
      refine sum_eq_zero fun z hz => ite_eq_right fun hn => hn.2.2.2 ?_
      exact h.tri_circ b (hC l x hx) (hC l y hy) (hC k z hz) hn.1 hn.2.1 hn.2.2.1 fun h' => hk h'.2
    · intro h'; exact absurd (mem_univ _) h'
  · intro i _ hi
    refine sum_eq_zero fun y hy => sum_eq_zero fun z hz => ite_eq_right fun hn => hn.2.2.2 ?_
    obtain ⟨k, _, hz⟩ := mem_biUnion.1 hz
    exact h.tri_circ b (hC l x hx) (hC i y hy) (hC k z hz) hn.1 hn.2.1 hn.2.2.1 fun h' => hi h'.1
  · intro h'; exact absurd (mem_univ _) h'

/-- The points of a circle and points of the line other than the center. -/
lemma Arr.nc_line_circles (h : Arr P W ρ) (b : Prop) {o : E} {C : Fin p → Finset E}
    (hC : ∀ l, ∀ x ∈ C l, OnCirc o (P l) (ρ l) x) {L : Finset E} (hL : ∀ x ∈ L, x - o ∈ W)
    (ho : o ∉ L) : nc b L (univ.biUnion C) (univ.biUnion C) = 0 := by
  refine nc_zero fun y hy x hx x' hx' _ _ h3 => ?_
  obtain ⟨l, _, hx⟩ := mem_biUnion.1 hx
  obtain ⟨k, _, hx'⟩ := mem_biUnion.1 hx'
  exact h.tri_line b (hC l x hx) (hC k x' hx') (hL y hy) (fun h' => ho (h' ▸ hy)) h3

/-- Triples of a circle with the center, at least diagonally. -/
lemma nc_center_ge (b : Prop) {o : E} {C : Fin p → Finset E}
    (hd : (Set.univ : Set (Fin p)).PairwiseDisjoint C) :
    ∑ l, nc b {o} (C l) (C l) ≤ nc b {o} (univ.biUnion C) (univ.biUnion C) := by
  have hd' : ((univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint C := by simpa using hd
  simp only [nc, sum_singleton]
  rw [sum_biUnion hd']
  refine sum_le_sum fun l _ => sum_le_sum fun x _ => sum_le_sum_of_subset ?_
  exact subset_biUnion_of_mem C (mem_univ l)

/-- With equal radii the triples with the center are counted unless both points are on one
circle. -/
lemma Arr.nc_center_eq (h : Arr P W ρ) (hr : ∀ l m, ρ l = ρ m) (b : Prop) {o : E}
    {C : Fin p → Finset E} (hC : ∀ l, ∀ x ∈ C l, OnCirc o (P l) (ρ l) x)
    (hd : (Set.univ : Set (Fin p)).PairwiseDisjoint C) :
    nc b {o} (univ.biUnion C) (univ.biUnion C) = ∑ l, nc b {o} (C l) (C l) := by
  have hd' : ((univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint C := by simpa using hd
  simp only [nc, sum_singleton]
  rw [sum_biUnion hd']
  refine sum_congr rfl fun l _ => sum_congr rfl fun x hx => ?_
  rw [sum_biUnion hd', sum_eq_single l]
  · intro k _ hk
    refine sum_eq_zero fun y hy => ite_eq_right fun hn => hn.2.2.2 ?_
    have h1 := hC l x hx
    have h2 := hC k y hy
    refine ⟨hn.1, hn.2.1, hn.2.2.1, (hasEqualSides_iff hn.1 hn.2.1 hn.2.2.1).2 (Or.inl ?_),
      Or.inr fun hc => ?_⟩
    · rw [dist_comm, dist_comm o y, dist_eq_norm, dist_eq_norm, h1.2, h2.2, hr l k]
    · -- the three points span two perpendicular directions
      have hset : ((({o, x, y} : Finset E)) : Set E) = {o, x, y} := by simp
      rw [hset, collinear_iff_of_mem (p₀ := o) (by simp)] at hc
      obtain ⟨d, hd'⟩ := hc
      obtain ⟨r, hr'⟩ := hd' x (by simp)
      obtain ⟨s, hs⟩ := hd' y (by simp)
      have hin := inner_zero (h.frame.ortho l k (Ne.symm hk)) h1.1 h2.1
      have e1 : x - o = r • d := by rw [hr']; simp
      have e2 : y - o = s • d := by rw [hs]; simp
      have hx0 : x - o ≠ 0 := sub_ne_zero.2 hn.1.symm
      have hy0 : y - o ≠ 0 := sub_ne_zero.2 hn.2.1.symm
      rw [e1, e2, inner_smul_left, inner_smul_right] at hin
      rw [e1] at hx0; rw [e2] at hy0
      rcases mul_eq_zero.1 hin with h3 | h3
      · exact hx0 (by simp only [conj_trivial] at h3; rw [h3, zero_smul])
      · rcases mul_eq_zero.1 h3 with h3 | h3
        · exact hy0 (by rw [h3, zero_smul])
        · exact hx0 (by rw [inner_self_eq_zero.1 h3, smul_zero])
  · intro h'; exact absurd (mem_univ _) h'

/-- With unequal radii there are uncounted triples with the center between two circles. -/
lemma Arr.nc_center_gt (h : Arr P W ρ) (b : Prop) {o : E}
    {C : Fin p → Finset E} (hC : ∀ l, ∀ x ∈ C l, OnCirc o (P l) (ρ l) x)
    (hd : (Set.univ : Set (Fin p)).PairwiseDisjoint C) {l m : Fin p} (hne : ρ l ≠ ρ m)
    (hl : (C l).Nonempty) (hm : (C m).Nonempty) :
    ∑ l, nc b {o} (C l) (C l) < nc b {o} (univ.biUnion C) (univ.biUnion C) := by
  have hlm : l ≠ m := fun h' => hne (by rw [h'])
  have hd' : ((univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint C := by simpa using hd
  obtain ⟨x, hx⟩ := hl
  obtain ⟨y, hy⟩ := hm
  simp only [nc, sum_singleton]
  rw [sum_biUnion hd']
  refine sum_lt_sum (fun l _ => sum_le_sum fun x _ => sum_le_sum_of_subset
    (subset_biUnion_of_mem C (mem_univ l))) ⟨l, mem_univ l, ?_⟩
  refine sum_lt_sum (fun x _ => sum_le_sum_of_subset
    (subset_biUnion_of_mem C (mem_univ l))) ⟨x, hx, ?_⟩
  refine sum_lt_sum_of_subset (i := y) (subset_biUnion_of_mem C (mem_univ l))
    (mem_biUnion.2 ⟨m, mem_univ m, hy⟩)
    (fun h' => disjoint_left.1 (hd (Set.mem_univ l) (Set.mem_univ m) hlm) h' hy) ?_
    fun _ _ _ => Nat.zero_le _
  have h1 := hC l x hx
  have h2 := hC m y hy
  have hox : o ≠ x := (h1.ne_center (h.pos l)).symm
  have hoy : o ≠ y := (h2.ne_center (h.pos m)).symm
  have hin := inner_zero (h.frame.ortho l m hlm) h1.1 h2.1
  have hxy : x ≠ y := by
    rintro rfl; exact h1.ne_center (h.pos l) (sub_eq_zero.1 (inner_self_eq_zero.1 hin))
  have hsq : dist x y ^ 2 = ρ l ^ 2 + ρ m ^ 2 := by
    have e : x - y = (x - o) - (y - o) := by abel
    rw [dist_eq_norm, e, norm_sub_sq_real, hin, h1.2, h2.2]; ring
  have dx : dist o x = ρ l := by rw [dist_comm, dist_eq_norm, h1.2]
  have dy : dist o y = ρ m := by rw [dist_comm, dist_eq_norm, h2.2]
  have pl := h.pos l
  have pm := h.pos m
  rw [ite_eq_left]
  · exact Nat.one_pos
  · refine ⟨hox, hoy, hxy, fun ht => ?_⟩
    rcases (hasEqualSides_iff hox hoy hxy).1 ht.2.2.2.1 with h3 | h3 | h3
    · rw [dx, dy] at h3; exact hne h3
    · rw [dist_comm x o, dx] at h3; rw [← h3] at hsq; nlinarith
    · rw [dist_comm y o, dist_comm y x, dy] at h3; rw [← h3] at hsq; nlinarith

end ErdosPurdyIsoscelesTriangles
