import Conjectures.CliqueFreePackingLocal
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Interval.Finset.Nat

/-! A finite union bound over the critical rectangles of one board.
The height of a rectangle is the smaller of its two dimensions. -/

namespace CliqueFreePacking.Sampling
open Finset
open scoped Classical
noncomputable section

variable {Ω I J : Type*} {p : Ω → ℝ} {R : Finset I} {C : Finset J}

/-- A union bound that allows a different budget for each index. -/
theorem cover_bound {U : Type*} (hp : ∀ ω, 0 ≤ p ω) (A : Finset Ω) (s : Finset U)
    (event : U → Finset Ω) (cost : U → ℝ)
    (cover : ∀ ω ∈ A, ∃ i ∈ s, ω ∈ event i)
    (bound : ∀ i ∈ s, prob p (event i) ≤ cost i) : prob p A ≤ ∑ i ∈ s, cost i := by
  apply le_trans _ (sum_le_sum bound)
  calc
    _ ≤ ∑ ω ∈ A, ∑ i ∈ s, if ω ∈ event i then p ω else 0 := by
      refine sum_le_sum fun ω hω => ?_
      obtain ⟨i,hi,he⟩ := cover ω hω
      simpa only [ite_eq_left he] using
        (single_le_sum (f:=fun i => if ω ∈ event i then p ω else 0)
          (fun i _ => by split <;> simp [hp]) hi)
    _ = ∑ i ∈ s, ∑ ω ∈ A.filter (· ∈ event i), p ω := by rw [sum_comm]; simp [sum_filter]
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
      (fun ω h => (mem_filter.mp h).2) (fun ω _ _ => hp ω)

def rectangles (R : Finset I) (C : Finset J) (h : ℕ) :=
  let l := R.card + 1 - h
  let pairs := (R.powersetCard h ×ˢ C.powersetCard l) ∪ (R.powersetCard l ×ˢ C.powersetCard h)
  pairs.filter fun xy => min xy.1.card xy.2.card = h

theorem rectangle_count (hs : C.card = R.card) {h : ℕ} (hh : h ∈ Icc 1 R.card) :
    (rectangles R C h).card ≤ 2 * (R.card ^ 2) ^ h := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hh
  have he := Nat.choose_symm_of_eq_add
    (show R.card = (R.card + 1 - h) + (h-1) by omega)
  have hsmall := Nat.choose_le_pow R.card h
  have hlarge : R.card.choose (R.card + 1 - h) ≤ R.card ^ h := by
    rw [he]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  unfold rectangles
  dsimp only
  apply (card_filter_le _ _).trans
  apply (card_union_le _ _).trans
  rw [card_product,card_product,card_powersetCard,card_powersetCard,
    card_powersetCard,card_powersetCard,hs,← pow_mul, mul_comm 2 h,pow_mul,sq,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hsmall hlarge) (Nat.mul_le_mul hlarge hsmall)

theorem rectangle_mem {X : Finset I} {Y : Finset J} (hs : C.card = R.card)
    (hx : X ⊆ R) (hy : Y ⊆ C) (he : X.card + Y.card = R.card + 1) :
    min X.card Y.card ∈ Icc 1 R.card ∧
    (X,Y) ∈ rectangles R C (min X.card Y.card) := by
  have a := card_le_card hx
  have b := card_le_card hy
  refine ⟨mem_Icc.mpr (by omega), mem_filter.mpr ⟨mem_union.mpr ?_,rfl⟩⟩
  simp only [mem_product,mem_powersetCard]
  rcases le_total X.card Y.card with h|h
  · exact .inl ⟨⟨hx,by omega⟩,hy,by omega⟩
  · exact .inr ⟨⟨hx,by omega⟩,hy,by omega⟩

theorem rectangle_params {h : ℕ} (hh : h ∈ Icc 1 R.card)
    {xy : Finset I × Finset J} (he : xy ∈ rectangles R C h) :
    xy.1 ⊆ R ∧ xy.2 ⊆ C ∧ xy.1.card + xy.2.card = R.card + 1 ∧
      min xy.1.card xy.2.card = h := by
  obtain ⟨hm,hn⟩ := mem_filter.mp he
  simp only [mem_union,mem_product,mem_powersetCard] at hm
  obtain ⟨_,hu⟩ := mem_Icc.mp hh
  rcases hm with ⟨⟨hx,hx'⟩,hy,hy'⟩|⟨⟨hx,hx'⟩,hy,hy'⟩ <;> exact ⟨hx,hy,by omega,hn⟩

/-- An empty rectangle probability at most q^h gives a total loss
at most 2m³q when m²q ≤ 1. This coarser bound suffices for sampling. -/
theorem empty_union (hp : ∀ ω, 0 ≤ p ω) (hs : C.card = R.card)
    (miss : Finset I → Finset J → Finset Ω) (A : Finset Ω)
    (cover : ∀ ω ∈ A, ∃ X ⊆ R, ∃ Y ⊆ C, X.card + Y.card = R.card + 1 ∧ ω ∈ miss X Y)
    {q : ℝ} (hq : 0 ≤ q) (small : (R.card:ℝ)^2 * q ≤ 1)
    (bound : ∀ X ⊆ R, ∀ Y ⊆ C, X.card + Y.card = R.card + 1 →
      prob p (miss X Y) ≤ q ^ min X.card Y.card) :
    prob p A ≤ R.card * (2 * ((R.card:ℝ)^2 * q)) := by
  let level := fun h => (rectangles R C h).biUnion (fun xy => miss xy.1 xy.2)
  suffices prob p A ≤ ∑ _ ∈ Icc 1 R.card, 2 * ((R.card:ℝ)^2 * q) by
    simpa only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using this
  apply cover_bound hp A _ level
  · intro ω hω
    obtain ⟨X,hx,Y,hy,he,hm⟩ := cover ω hω
    obtain ⟨hh,hr⟩ := rectangle_mem hs hx hy he
    exact ⟨_,hh,mem_biUnion.mpr ⟨_,hr,hm⟩⟩
  intro h hh
  calc
    _ ≤ ∑ _ ∈ rectangles R C h, q ^ h := by
      apply cover_bound hp _ _ (fun xy => miss xy.1 xy.2)
      · exact fun _ hω => mem_biUnion.mp hω
      intro xy hxy
      obtain ⟨hx,hy,he,hn⟩ := rectangle_params hh hxy
      rw [← hn]
      exact bound _ hx _ hy he
    _ ≤ (2 * ((R.card:ℝ)^2) ^ h) * q^h := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast rectangle_count hs hh) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_of_le_one (by positivity) small (Nat.ne_of_gt (mem_Icc.mp hh).1)) (by norm_num)

end
end CliqueFreePacking.Sampling
