import Conjectures.UlamOddHeavyDegree

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

variable [Fintype V] {H S : Finset V} {G : ↥F → Finset V}

/-- When the two extension images coincide, count possible cores by pulling back
the forbidden edges through one marked edge. -/
theorem shared_count (r : Uniform (d+1) R) (h : Labels d R l L)
    (lo : 1 ≤ j) (hi : j ≤ d) (size : H.card = d+1-j) (I : Finset V) (lite : (I.card:ℝ) ≤ L)
    (u : Uniform (d+1) F) (sub : ∀ i, G i ⊆ i.val) :
    ((univ.filter fun i => G i ∪ H ∈ R ∧ ¬ Disjoint I (l (G i ∪ H))).card:ℝ) ≤
      (Fintype.card V:ℝ)^d*L^2 := by
  let J (e : Finset V) := univ.filter fun i => e \ H ⊆ G i
  have p := (Nat.cast_nonneg _).trans lite
  have cover : (univ.filter fun i => G i ∪ H ∈ R ∧ ¬ Disjoint I (l (G i ∪ H))) ⊆
      (forbidden R l H I).biUnion J := by
    intro i hi
    obtain ⟨m,hr,f⟩ := mem_filter.mp hi
    refine mem_biUnion.mpr ⟨G i ∪ H,mem_filter.mpr ⟨hr,subset_union_right,f⟩,
      mem_filter.mpr ⟨m,?_⟩⟩
    intro x hx
    exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_right (mem_sdiff.mp hx).2
  have cap (e) (he : e ∈ forbidden R l H I) : ((J e).card:ℝ) ≤ (Fintype.card V:ℝ)^(d+1-j) := by
    obtain ⟨eR,s,_⟩ := mem_filter.mp he
    have c := count_marked sub u (e \ H)
    rw [card_sdiff_of_subset s,r _ eR,size,show d+1-(d+1-j) = j by omega] at c
    exact_mod_cast c
  refine (Nat.cast_le.mpr (card_le_card cover)).trans ((count_union _ J cap).trans ?_)
  have a := (forbidden_count r h lo hi p size I).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lite p)
      (pow_nonneg (Nat.cast_nonneg _) (j-1)))
  refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (Fintype.card V:ℝ)^(d+1-j))).trans_eq ?_
  rw [mul_right_comm,← pow_add,show j-1+(d+1-j) = d by omega,sq]

theorem bad_count (r : Uniform (d+1) R) (h : Labels d R l L)
    (lo : 1 ≤ j) (hi : j ≤ d) (size : H.card = d+1-j)
    (lite : S ∪ H ∈ R) (cs : S.card = j)
    (u : Uniform (d+1) F) (sub : ∀ i, G i ⊆ i.val) :
    ((univ.filter fun i => Bad R l S H (G i)).card:ℝ) ≤
      ((j:ℝ)+L^2)*(Fintype.card V:ℝ)^d := by
  have a := meet_count sub u S
  rw [cs] at a
  have k := shared_count r h lo hi size _ (h.light _ lite) u sub
  have t : (univ.filter fun i => Bad R l S H (G i)) ⊆
      (univ.filter fun i => ¬ Disjoint S (G i)) ∪
      (univ.filter fun i => G i ∪ H ∈ R ∧ ¬ Disjoint (l (S ∪ H)) (l (G i ∪ H))) := by
    intro i h
    rcases (mem_filter.mp h).2 with w|w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,w⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,w⟩)
  refine (Nat.cast_le.mpr ((card_le_card t).trans (card_union_le _ _))).trans ?_
  rw [Nat.cast_add,add_mul,mul_comm (L^2)]
  exact add_le_add a k

end
end Ulam.Odd.Align.Heavy
