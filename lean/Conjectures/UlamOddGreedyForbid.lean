import Conjectures.UlamOddGreedyRow

namespace Ulam.Odd.Align.Greedy
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {Q R : System (Fin n)}
    {Y W T U B : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}
    {F : Fin n → System (Fin n)} {f g : Fin n → Fin n} {y w : Fin n}
    {P : Batch (Fin n)}

def forbid (R A : System (Fin n)) (l : Finset (Fin n) → Finset (Fin n))
    (P : Batch (Fin n)) (g f : Fin n → Fin n) :=
  P.biUnion fun p => p.1.image g ∪ A.biUnion fun e =>
    badPoint R l (e.image f) (l (output g f p))

theorem bad_point_size (r : Spread d n C t z N E R U l)
    {I : Finset (Fin n)} (h : (I.card:ℝ) ≤ N) (e : Finset (Fin n)) :
    ((badPoint R l e I).card:ℝ) ≤ N^2 := by
  by_cases k : e.card = d
  · rw [sq]
    exact (r.labels.bad k).trans (mul_le_mul_of_nonneg_right h ((Nat.cast_nonneg _).trans h))
  have z : badPoint R l e I = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨_,out,m,_⟩ := mem_filter.mp hx
    have sz := r.uniform _ m
    rw [card_insert_of_notMem out] at sz
    omega
  rw [z,card_empty,Nat.cast_zero]
  exact sq_nonneg _

theorem forbid_size (r : Spread d n C t z N E R U l) (p : Within Q R l T W P g f)
    (A : System (Fin n)) :
    ((forbid R A l P g f).card:ℝ) ≤ P.card*(1+A.card*N^2) := by
  unfold forbid
  refine (Nat.cast_le.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨v,_,k⟩ := p.head i hi
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine add_le_add ?_ ((Nat.cast_le.mpr card_biUnion_le).trans ?_)
  · rw [k,image_singleton,card_singleton,Nat.cast_one]
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => bad_point_size r (r.labels.light _ (p.hit i hi)) _

theorem forbidden_clear (r : Spread d n C t z N E R U l) (a : Rows d n C t N Q Y F T)
    (hy : y ∈ Y) (allow : w ∉ forbid R (F y) l P g f)
    (i) (hi : i ∈ P) (e) (he : e ∈ clean T (F y) R l w f) :
    Disjoint (i.1.image g) {w} ∧
      Disjoint (l (output g f i)) (l ({w} ∪ e.image f)) := by
  obtain ⟨m,h⟩ := mem_filter.mp (mem_filter.mp he).1
  have sz : ({w} : Finset _).card + e.card = d+1 := by
    rw [card_singleton,(a.row _ hy).uniform _ m,add_comm]
  have ne := disjoint_singleton_left.mp (hit.full r.uniform sz h).1
  refine ⟨disjoint_singleton_right.mpr (fun k => allow
    (mem_biUnion.mpr ⟨i,hi,mem_union_left _ k⟩)),?_⟩
  by_contra dis
  apply allow
  refine mem_biUnion.mpr ⟨i,hi,mem_union_right _ (mem_biUnion.mpr ⟨e,m,?_⟩)⟩
  unfold hit at h
  rw [singleton_union] at h dis
  exact mem_filter.mpr ⟨mem_univ _,ne,h,dis⟩

end
end Ulam.Odd.Align.Greedy
