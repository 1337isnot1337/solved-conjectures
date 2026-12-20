import Conjectures.CliqueFreePackingRectangleTail

/-!
# A single failure bound for all old rectangles

Group rectangles by both side lengths. For lengths a,b with maximum h,
at most m^(2h) rectangles share those lengths. This absorbs the cost
of enumerating the choices when each failure probability is at most
twice the h-th power of a sufficiently small number.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

section Counting
variable {I J Ω : Type} {R : Finset I} {C : Finset J} {q : ℝ} {p : Ω → ℝ}

private def sizes (m : ℕ) :=
  (range (m+1) ×ˢ range (m+1)).filter fun z => 0 < max z.1 z.2

private theorem count_pair (hs : C.card = R.card) {z : ℕ × ℕ} (hz : z ∈ sizes R.card) :
    (R.powersetCard z.1 ×ˢ C.powersetCard z.2).card ≤ (R.card^2)^(max z.1 z.2) := by
  have h := hz
  simp only [sizes,mem_filter,mem_product,mem_range] at h
  have hm : 0 < R.card := by omega
  rw [card_product,card_powersetCard,card_powersetCard,hs,← pow_mul,mul_comm 2,pow_mul,sq]
  exact Nat.mul_le_mul ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hm (le_max_left _ _)))
    ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hm (le_max_right _ _)))

theorem rectangle_union (hp : ∀ ω, 0 ≤ p ω) (hs : C.card = R.card)
    (miss : Finset I → Finset J → Finset Ω) (failure : Finset Ω)
    (cover : ∀ ω ∈ failure, ∃ X ⊆ R, ∃ Y ⊆ C,
      0 < max X.card Y.card ∧ ω ∈ miss X Y)
    (hq : 0 ≤ q) (small : (R.card : ℝ)^2 * q ≤ 1)
    (bound : ∀ X ⊆ R, ∀ Y ⊆ C, 0 < max X.card Y.card →
      prob p (miss X Y) ≤ 2*q^(max X.card Y.card)) :
    prob p failure ≤ ((R.card:ℝ)+1)^2 * (2*((R.card:ℝ)^2*q)) := by
  let casesAt := fun z : ℕ × ℕ => R.powersetCard z.1 ×ˢ C.powersetCard z.2
  let level := fun z => (casesAt z).biUnion (fun xy => miss xy.1 xy.2)
  suffices prob p failure ≤ ∑ _ ∈ sizes R.card, 2*((R.card:ℝ)^2*q) by
    rw [sum_const,nsmul_eq_mul] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have h : (sizes R.card).card ≤ (R.card+1)^2 := by
      unfold sizes
      refine (card_filter_le _ _).trans ?_
      rw [card_product,card_range,sq]
    exact_mod_cast h
  apply cover_bound hp failure _ level
  · intro ω hω
    obtain ⟨X,hx,Y,hy,h,hm⟩ := cover ω hω
    refine ⟨(X.card,Y.card),?_,mem_biUnion.mpr ⟨(X,Y),?_,hm⟩⟩
    · have hx' := card_le_card hx
      have hy' := card_le_card hy
      simp only [sizes,mem_filter,mem_product,mem_range]
      omega
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨hx,rfl⟩,mem_powersetCard.mpr ⟨hy,rfl⟩⟩
  intro z hz
  have hz' : 0 < max z.1 z.2 := (mem_filter.mp hz).2
  calc
    _ ≤ ∑ _ ∈ casesAt z, 2*q^(max z.1 z.2) := by
      apply cover_bound hp _ _ (fun xy => miss xy.1 xy.2)
      · exact fun _ hω => mem_biUnion.mp hω
      intro xy hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hx,h₁⟩ := mem_powersetCard.mp hx
      obtain ⟨hy,h₂⟩ := mem_powersetCard.mp hy
      rw [← h₁,← h₂] at hz' ⊢
      exact bound _ hx _ hy hz'
    _ ≤ ((R.card:ℝ)^2)^(max z.1 z.2) * (2*q^(max z.1 z.2)) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_pair hs hz) (by positivity)
    _ ≤ _ := by
      rw [mul_left_comm,← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity) small hz'.ne') (by norm_num)

private theorem box_subset {K : Type} (S : Finset K) (r : K → I) (s : K → J)
    (X : Finset I) (Y : Finset J) : box S r s X Y ⊆ S := filter_subset _ _

theorem box_weight {K : Type} {S : Finset K} {w : K → ℝ}
    (hw : ∀ i, 0 ≤ w i) (r : K → I) (s : K → J)
    (X : Finset I) (Y : Finset J) (rows : ∀ i ∈ X, ∑ a ∈ resource S r i, w a ≤ 2) :
    ∑ i ∈ box S r s X Y, w i ≤ 2*((max X.card Y.card : ℕ) : ℝ) := by
  have h := cover_bound hw (box S r s X Y) X (resource S r) (fun _ => 2)
    (fun i hi => ⟨r i,(mem_filter.mp hi).2.1,mem_filter.mpr ⟨(mem_filter.mp hi).1,rfl⟩⟩)
    rows
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_left _ _)) (by norm_num))

end Counting

variable {A B V : Type} [Fintype A] [Fintype B] [Fintype V]
    [DecidableEq A] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {G : SimpleGraph V} {boards : B → Board k V} {t : B}
    {S : Cell B k V → Finset A} {w q : Cell B k V → ℝ}
    {p : A → ℝ} {M : Cell B k V → (A → Bool) → ℝ} {P U μ D E : ℝ}

def rectangleRate (E P U μ D : ℝ) := exp (-(E^2 / (16*P*U*μ*(8*U*D+E))))

/-- The failure set can refer to later deletions or pruning. It is
enough that each offending rectangle is dominated by its raw update. -/
theorem old_rectangles (matching : CoverMatching G boards)
    (square : (boards t).cols.card = (boards t).rows.card)
    (b : UpdateBounds (support boards t) (boardNeighbors G boards) S w q p M U μ D)
    (hm : ∀ i ∈ support boards t, mean (law p) (M i) ≤ 1)
    (count : ∀ a, readsCount (support boards t) S a ≤ P)
    (hP : 1 ≤ P) (hU : 0 < U) (hμ : 0 < μ) (hD : 0 ≤ D) (hE : 0 < E)
    (hw : ∀ i, 0 ≤ w i)
    (rows : ∀ i ∈ (boards t).rows, ∑ a ∈ resource (support boards t) row i, w a ≤ 2)
    (small : ((boards t).rows.card:ℝ)^2 * rectangleRate E P U μ D ≤ 1)
    (failure : Finset (A ⊕ Cell B k V → Bool))
    (bad : ∀ ω ∈ failure, ∃ X ⊆ (boards t).rows, ∃ Y ⊆ (boards t).cols,
      0 < max X.card Y.card ∧
      (∑ i ∈ box (support boards t) row col X Y, w i) + E*((max X.card Y.card : ℕ) : ℝ) <
        together (updateSum (boardNeighbors G boards) w q M
          (box (support boards t) row col X Y)) ω) :
    prob (law (Sum.elim p q)) failure ≤
      ((boards t).rows.card+1 : ℝ)^2 *
        (2*(((boards t).rows.card:ℝ)^2 * rectangleRate E P U μ D)) := by
  let miss := fun (X : Finset (Fin k)) (Y : Finset V) =>
    univ.filter (fun ω =>
      (∑ i ∈ box (support boards t) row col X Y, w i) + E*((max X.card Y.card : ℕ) : ℝ) <
        together (updateSum (boardNeighbors G boards) w q M
          (box (support boards t) row col X Y)) ω)
  have hp : ∀ ω, 0 ≤ law (Sum.elim p q) ω :=
    law_nonneg (Sum.rec b.p_nonneg b.q_nonneg) (Sum.rec b.p_le (fun i => (b.q_lt i).le))
  refine rectangle_union hp square miss failure ?_ (exp_pos _).le small ?_
  · intro ω hω
    obtain ⟨X,hx,Y,hy,he,h⟩ := bad ω hω
    exact ⟨X,hx,Y,hy,he,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  intro X hx Y _ hh
  have sub : box (support boards t) row col X Y ⊆ support boards t := box_subset _ _ _ _ _
  have weight := box_weight hw row col X Y (fun i hi => rows i (hx hi))
  unfold rectangleRate
  rw [← exp_nat_mul,mul_neg,← mul_div_assoc]
  exact board_update_tail matching sub b hm count hP hU hμ hD hE (by exact_mod_cast hh)
    weight (post:=together (updateSum (boardNeighbors G boards) w q M
      (box (support boards t) row col X Y))) (fun _ => le_rfl)

end
end CliqueFreePacking.Drift
