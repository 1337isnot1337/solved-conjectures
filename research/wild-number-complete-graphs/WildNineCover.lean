import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# A covering bound on eight vertices

For a pair Q, count triples containing Q that avoid some member of H.
After division by two, the number of members of H avoiding Q suffices
except when two disjoint triples partition the complement of Q. Count
those exceptions by the edges of a triangle-free graph on H.
-/

namespace WildFour.Factorization
open Finset

variable {V : Type*} [DecidableEq V] {O Q : Finset V} {H : Finset (Finset V)}

private def avoiding (H : Finset (Finset V)) (Q : Finset V) : Finset (Finset V) :=
  H.filter fun T => Disjoint T Q

private def covered (O : Finset V) (H : Finset (Finset V)) (Q : Finset V) :=
  (O.powersetCard 3).filter fun I => Q ⊆ I ∧ ∃ T ∈ H, Disjoint T I

private def arcs (H : Finset (Finset V)) :=
  (H ×ˢ H).filter fun e => Disjoint e.2 e.1

private def bonus (O : Finset V) (H : Finset (Finset V)) (Q : Finset V) :=
  (arcs H).filter fun e => O \ (e.1 ∪ e.2) = Q

/-- Mantel's bound by splitting at a vertex of maximum degree. The
neighbours form an independent set since three disjoint triples need
nine vertices. Count both orders of each disjoint pair. -/
private theorem arcs_lt (size : O.card = 8) (sub : H ⊆ O.powersetCard 3)
    (pos : 0 < H.card) (small : H.card ≤ 7) : (arcs H).card < 4 * H.card := by
  let d (T : Finset V) := (avoiding H T).card
  have count : (arcs H).card = ∑ T ∈ H, d T := by
    simp only [arcs, d, avoiding, card_filter, sum_product]
  obtain ⟨A, ha, top⟩ := exists_max_image H d (card_pos.mp pos)
  let N := avoiding H A
  have nh : N ⊆ H := filter_subset _ _
  have outside (T : Finset V) (ht : T ∈ N) : d T ≤ (H \ N).card := by
    apply card_le_card
    intro R hr
    obtain ⟨rh, rt⟩ := mem_filter.mp hr
    refine mem_sdiff.mpr ⟨rh, ?_⟩
    intro rn
    obtain ⟨ao, ca⟩ := mem_powersetCard.mp (sub ha)
    obtain ⟨to', ct⟩ := mem_powersetCard.mp (sub (nh ht))
    obtain ⟨ro, cr⟩ := mem_powersetCard.mp (sub rh)
    have sep : Disjoint (R ∪ T) A :=
      disjoint_union_left.mpr ⟨(mem_filter.mp rn).2, (mem_filter.mp ht).2⟩
    have bound := card_le_card (union_subset (union_subset ro to') ao)
    rw [card_union_of_disjoint sep, card_union_of_disjoint rt, cr, ct, ca, size] at bound
    omega
  have left := sum_le_card_nsmul N d (H \ N).card outside
  have right := sum_le_card_nsmul (H \ N) d N.card (fun T ht => top T (mem_sdiff.mp ht).1)
  simp only [nsmul_eq_mul, Nat.cast_id] at left right
  have split : (H \ N).card + N.card = H.card := by
    rw [card_sdiff_of_subset nh, Nat.sub_add_cancel (card_le_card nh)]
  rw [count, ← sum_sdiff nh]
  have sq := two_mul_le_add_sq (H \ N).card N.card
  have strict := Nat.mul_lt_mul_of_pos_right (show H.card < 8 by omega) pos
  rw [← split] at strict ⊢
  nlinarith

/-- Each triple avoids exactly ten pairs. -/
private theorem avoiding_total (size : O.card = 8) (sub : H ⊆ O.powersetCard 3) :
    (∑ Q ∈ O.powersetCard 2, (avoiding H Q).card) = H.card * 10 := by
  simp only [avoiding, card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro T ht
  obtain ⟨to', ct⟩ := mem_powersetCard.mp (sub ht)
  have eq : ((O.powersetCard 2).filter fun Q => Disjoint T Q) = (O \ T).powersetCard 2 := by
    ext Q
    rw [mem_filter, mem_powersetCard, mem_powersetCard, subset_sdiff, disjoint_comm]
    tauto
  rw [← card_filter, eq, card_powersetCard, card_sdiff_of_subset to', size, ct]
  decide

/-- Each ordered pair is counted at most once since it specifies Q. -/
private theorem bonus_total (O : Finset V) (H : Finset (Finset V)) :
    (∑ Q ∈ O.powersetCard 2, (bonus O H Q).card) ≤ (arcs H).card := by
  simp only [bonus, card_filter]
  rw [sum_comm]
  refine le_trans (sum_le_card_nsmul _ _ 1 ?_) (by simp)
  intro e _
  rw [sum_ite_eq]
  split <;> omega

/-- If every available witness contains F, the vertex extending Q must
lie outside both Q and F. -/
private theorem covered_le (O : Finset V) (hq : Q.card = 2) (F : Finset V)
    (common : ∀ T ∈ avoiding H Q, F ⊆ T) :
    (covered O H Q).card ≤ (O \ (Q ∪ F)).card := by
  have bound : (covered O H Q).card ≤ ((O \ (Q ∪ F)).powersetCard 1).card := by
    apply card_le_card_of_injOn (fun I => I \ Q)
    · intro I hi
      obtain ⟨it, qi, T, ht, ti⟩ := mem_filter.mp hi
      obtain ⟨io, ci⟩ := mem_powersetCard.mp it
      have ft := common T (mem_filter.mpr ⟨ht, disjoint_of_subset_right qi ti⟩)
      refine mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨sdiff_subset.trans io, ?_⟩,
        by rw [card_sdiff_of_subset qi, ci, hq]⟩
      exact disjoint_union_right.mpr ⟨sdiff_disjoint,
        disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right ft ti.symm)⟩
    · intro I hi J hj eq
      have same := congrArg (fun X : Finset V => X ∪ Q) eq
      simpa only [sdiff_union_of_subset (mem_filter.mp hi).2.1,
        sdiff_union_of_subset (mem_filter.mp hj).2.1] using same
  simpa only [card_powersetCard, Nat.choose_one_right] using bound

/-- Two disjoint witnesses give both ordered edges above Q. -/
private theorem bonus_two (size : O.card = 8) (sub : H ⊆ O.powersetCard 3)
    (qo : Q ⊆ O) (cq : Q.card = 2) {T R : Finset V} (ht : T ∈ avoiding H Q)
    (hr : R ∈ avoiding H Q) (ne : T ≠ R) (sep : Disjoint T R) :
    2 ≤ (bonus O H Q).card := by
  obtain ⟨th, tq⟩ := mem_filter.mp ht
  obtain ⟨rh, rq⟩ := mem_filter.mp hr
  obtain ⟨to', ct⟩ := mem_powersetCard.mp (sub th)
  obtain ⟨ro, cr⟩ := mem_powersetCard.mp (sub rh)
  have eq : O \ (T ∪ R) = Q := by
    symm
    apply eq_of_subset_of_card_le (subset_sdiff.mpr ⟨qo, disjoint_union_right.mpr
      ⟨tq.symm, rq.symm⟩⟩)
    rw [card_sdiff_of_subset (union_subset to' ro), size, card_union_of_disjoint sep, ct, cr, cq]
  have inc : ({(T,R), (R,T)} : Finset (Finset V × Finset V)) ⊆ bonus O H Q := by
    refine insert_subset_iff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨th, rh⟩, sep.symm⟩, eq⟩, singleton_subset_iff.mpr ?_⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨rh, th⟩, sep⟩,
      by simpa only [union_comm R T] using eq⟩
  have diff : (T,R) ≠ (R,T) := fun h => ne (congrArg Prod.fst h)
  simpa only [card_pair diff] using card_le_card inc

/-- With at most one witness, at most three extensions are possible.
With two witnesses a bonus requires all six extensions, so no vertex
can belong to both witnesses. -/
private theorem covered_pointwise (size : O.card = 8) (sub : H ⊆ O.powersetCard 3)
    (hq : Q ∈ O.powersetCard 2) :
    2 * ((covered O H Q).card / 2) ≤ 2 * (avoiding H Q).card + (bonus O H Q).card := by
  obtain ⟨qo, cq⟩ := mem_powersetCard.mp hq
  have six : (covered O H Q).card ≤ 6 := by
    have h := covered_le (H := H) O cq ∅ (fun _ _ => empty_subset _)
    rwa [union_empty, card_sdiff_of_subset qo, size, cq] at h
  by_contra fail
  have two : (avoiding H Q).card = 2 := by
    by_cases zero : (avoiding H Q).card = 0
    · have h := covered_le (H := H) O cq O (by simp [card_eq_zero.mp zero])
      rw [union_eq_right.mpr qo, sdiff_self] at h
      change (covered O H Q).card ≤ 0 at h
      omega
    by_cases one : (avoiding H Q).card = 1
    · obtain ⟨T, eq⟩ := card_eq_one.mp one
      obtain ⟨th, tq⟩ := mem_filter.mp (show T ∈ avoiding H Q by simp [eq])
      obtain ⟨to', ct⟩ := mem_powersetCard.mp (sub th)
      have h := covered_le (H := H) O cq T (by simp [eq])
      rw [card_sdiff_of_subset (union_subset qo to'), size,
        card_union_of_disjoint tq.symm, cq, ct] at h
      omega
    omega
  obtain ⟨T, R, ne, eq⟩ := card_eq_two.mp two
  have ht : T ∈ avoiding H Q := by simp [eq]
  have hr : R ∈ avoiding H Q := by simp [eq]
  have sep : Disjoint T R := by
    rw [disjoint_left]
    intro y yt yr
    obtain ⟨th, tq⟩ := mem_filter.mp ht
    have yo := (mem_powersetCard.mp (sub th)).1 yt
    have yq := disjoint_left.mp tq yt
    have h := covered_le (H := H) O cq {y} (by simp [eq, yt, yr])
    rw [card_sdiff_of_subset (union_subset qo (singleton_subset_iff.mpr yo)), size,
      card_union_of_disjoint (disjoint_singleton_right.mpr yq), cq, card_singleton] at h
    omega
  have := bonus_two size sub qo cq ht hr ne sep
  omega

/-- Each pair contributes half its number of covered extensions, rounded
down. For one to seven triples the total is strictly below twelve times
the size of the family. -/
theorem nine_cover {O : Finset V} (size : O.card = 8) {H : Finset (Finset V)}
    (sub : H ⊆ O.powersetCard 3) (pos : 0 < H.card) (small : H.card ≤ 7) :
    (∑ Q ∈ O.powersetCard 2, ((O.powersetCard 3).filter fun I =>
      Q ⊆ I ∧ ∃ T ∈ H, Disjoint T I).card / 2) < 12 * H.card := by
  have total := sum_le_sum fun Q hq => covered_pointwise (Q := Q) size sub hq
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, avoiding_total size sub] at total
  have strict := lt_of_le_of_lt (bonus_total O H) (arcs_lt size sub pos small)
  unfold covered at total
  omega

end WildFour.Factorization
