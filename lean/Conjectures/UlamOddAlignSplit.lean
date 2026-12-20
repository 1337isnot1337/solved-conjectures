import Conjectures.UlamOddAlignDegree

namespace Ulam.Odd.Align
open Finset Function Real
open scoped Classical
noncomputable section

variable {d n K : ℕ} {C t z N : ℝ} {R : System (Fin n)}
    {l : Finset (Fin n) → Finset (Fin n)}

def Heavy (d n : ℕ) (t N : ℝ) (R : System (Fin n)) :=
  ∃ j : ℕ, 1 ≤ j ∧ j ≤ d ∧ ∃ F ⊆ R, (R.card:ℝ) ≤ 2*d*F.card ∧
    ∀ e ∈ F, ∃ b ⊆ e, b.card = j ∧ (R.card:ℝ)*(t/n)^j/N^1000 ≤ codegree R b

theorem split (s : Scale d K n C t z N) (a : Target d K C t z R l) :
    Heavy d n t N R ∨ ∃ R' U, Spread d n C t z N R.card R' U l ∧ R' ⊆ R := by
  by_cases h : Heavy d n t N R
  · exact Or.inl h
  right
  let F (i : Fin d) := R.filter fun e =>
    ∃ b ⊆ e, b.card = i.val+1 ∧ (R.card:ℝ)*(t/n)^(i.val+1)/N^1000 ≤ codegree R b
  let J := univ.biUnion F
  let R' := R \ J
  have sub : R' ⊆ R := sdiff_subset
  have one (i : Fin d) (_ : i ∈ univ) : 2*(d:ℝ)*(F i).card ≤ R.card := by
    refine le_of_not_ge ?_
    exact fun g => h ⟨i.val+1,by omega,i.isLt,F i,filter_subset _ _,g,
      fun _ m => (mem_filter.mp m).2⟩
  have half : (R.card:ℝ) ≤ 2*R'.card := by
    have b := sum_le_sum one
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at b
    have u : (J.card:ℝ) ≤ ∑ i, ((F i).card:ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr card_biUnion_le
    have g := (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*(d:ℝ))).trans b
    have p : (0:ℝ) < d := by have := s.hd; exact_mod_cast (show 0 < d by omega)
    have e : 2*(J.card:ℝ) ≤ R.card := by
      exact le_of_mul_le_mul_left (by linarith only [g]) p
    have c : (R.card:ℝ) ≤ R'.card + (J.card:ℝ) := by
      exact_mod_cast (show R.card ≤ R'.card + J.card from
        (card_le_card (show R ⊆ R' ∪ J from fun x hx => by
          by_cases m : x ∈ J
          · exact mem_union_right _ m
          exact mem_union_left _ (mem_sdiff.mpr ⟨hx,m⟩))).trans (card_union_le _ _))
    linarith
  have cap (b : Finset (Fin n)) (lo : 1 ≤ b.card) (hi : b.card ≤ d) :
      (codegree R' b:ℝ) ≤ R.card*(t/n)^b.card/N^1000 := by
    by_cases m : (R.card:ℝ)*(t/n)^b.card/N^1000 ≤ codegree R b
    · have e : R'.filter (fun e => b ⊆ e) = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr ?_
        intro e he
        obtain ⟨r,j⟩ := mem_filter.mp he
        obtain ⟨p,k⟩ := mem_sdiff.mp r
        let i : Fin d := ⟨b.card-1,by omega⟩
        apply k
        refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨p,b,j,?_,?_⟩⟩
        · exact (Nat.sub_add_cancel lo).symm
        rwa [show i.val + 1 = b.card from Nat.sub_add_cancel lo]
      rw [codegree,e,card_empty,Nat.cast_zero]
      have := s.pos
      have := s.tpos
      positivity
    exact (Nat.cast_le.mpr (codegree_mono sub b)).trans (le_of_not_ge m)
  obtain ⟨U,g⟩ := Spread.make s a sub half cap
  exact ⟨R',U,g,sub⟩

end
end Ulam.Odd.Align
