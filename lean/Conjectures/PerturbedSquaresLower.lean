import Conjectures.PerturbedSquaresDensity

/-! An injection for a finite summand and a common lower bound for both cases. -/

namespace PerturbedSquares
open Finset
noncomputable section

open Filter
open scoped symmDiff

def errors (R : Set ℕ) (X : ℕ) := cut (R ∆ sqs) X

theorem mem_errors {s X : ℕ} {R : Set ℕ} :
    s ∈ errors R X ↔ s ≤ X ∧ (s ∈ R ∧ s ∉ sqs ∨ s ∈ sqs ∧ s ∉ R) :=
  mem_cut

lemma square_gap {i j : ℕ} (h : i < j) : i^2 + j ≤ j^2 := by
  nlinarith only [Nat.mul_le_mul_left (j+i) (show i+1 ≤ j from h), Nat.zero_le i]

lemma nearby {A B : Set ℕ} {L X i : ℕ} (hB : B.Nontrivial)
    (hb : ∀ b ∈ B, b ≤ L) (hi : L < i) (hx : i^2 + L ≤ X) :
    ∃ y ∈ errors (sums A B) X, y ≤ i^2+L ∧ i^2 ≤ y+L := by
  by_cases h : i^2 ∈ sums A B
  · obtain ⟨a,ha,b,hb',he⟩ := h
    obtain ⟨u,hu,v,hv,hne⟩ := hB
    have hex : ∃ c ∈ B, c ≠ b := by
      by_cases hh : u = b
      · exact ⟨v,hv,by omega⟩
      · exact ⟨u,hu,hh⟩
    obtain ⟨c,hc,hcb⟩ := hex
    have h₁ := hb _ hb'
    have h₂ := hb _ hc
    refine ⟨a+c,mem_errors.mpr ⟨by omega,Or.inl ⟨⟨a,ha,c,hc,rfl⟩,?_⟩⟩,by omega,by omega⟩
    rintro ⟨j,hj⟩
    rcases lt_trichotomy i j with h'|h'|h'
    · have := square_gap h'
      omega
    · subst j
      omega
    · have := square_gap h'
      omega
  · exact ⟨i^2,mem_errors.mpr ⟨by omega,Or.inr ⟨⟨i,rfl⟩,h⟩⟩,by omega,by omega⟩

lemma finite_lower (A : Set ℕ) {B : Set ℕ} (hb : B.Nontrivial) (hf : B.Finite) :
    ∀ᶠ X in atTop, ∀ i ∈ Ico (hf.toFinset.sup id+1) X.sqrt,
      ∃ y ∈ errors (sums A B) X, y ≤ i^2+hf.toFinset.sup id ∧ i^2 ≤ y+hf.toFinset.sup id := by
  apply Eventually.of_forall
  intro X i hi
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
  have hx := (square_gap h₂).trans (Nat.sqrt_le' X)
  exact nearby hb (fun b h => le_sup (f := id) (hf.mem_toFinset.mpr h)) h₁ (by omega)

lemma finite_case (A : Set ℕ) {B : Set ℕ} (hb : B.Nontrivial) (hf : B.Finite) (T : ℕ) :
    ∀ᶠ X in atTop, T*size X ≤ T*(errors (sums A B) X).card + size X := by
  let L := hf.toFinset.sup id
  filter_upwards [finite_lower A hb hf, size_tendsto.eventually (eventually_ge_atTop (T*(L+2)))]
    with X h ht
  choose! f hmem ha ha' using h
  have hinj : Set.InjOn f (↑(Ico (L+1) X.sqrt)) := by
    intro i hi j hj h'
    have h₁ := ha i hi
    have h₂ := ha' i hi
    have h₃ := ha j hj
    have h₄ := ha' j hj
    obtain hlt|he|hlt := lt_trichotomy i j
    · have := gap hlt (Nat.le_of_succ_le (mem_Ico.mp hi).1)
      omega
    · exact he
    · have := gap hlt (Nat.le_of_succ_le (mem_Ico.mp hj).1)
      omega
  have hcard := card_le_card_of_injOn f (fun i hi => hmem i hi) hinj
  rw [Nat.card_Ico] at hcard
  have hsize : size X ≤ (errors (sums A B) X).card + (L+2) := by unfold size; omega
  exact (Nat.mul_le_mul_left T hsize).trans (by rw [mul_add];exact Nat.add_le_add_left ht _)

lemma infinite_case {A B : Set ℕ} (ha : A.Infinite) (hb : B.Infinite) (T : ℕ) :
    ∀ᶠ X in atTop, T*size X ≤ T*(errors (sums A B) X).card + size X := by
  filter_upwards [sparse_hits ha hb T 2] with X hh
  let R := sums A B
  by_cases h : (cut R X).card ≤ 2*size X
  · have hsub : cut sqs X ⊆ errors R X ∪ cut (R ∩ sqs) X := by
      intro s hs
      obtain ⟨hs,hq⟩ := mem_cut.mp hs
      by_cases hr : s ∈ R
      · exact mem_union_right _ (mem_cut.mpr ⟨hs,hr,hq⟩)
      · exact mem_union_left _ (mem_errors.mpr ⟨hs,Or.inr ⟨hq,hr⟩⟩)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_squares] at hcard
    exact (Nat.mul_le_mul_left T hcard).trans (by rw [mul_add];exact Nat.add_le_add_left (hh h) _)
  · have hsub : cut R X ⊆ errors R X ∪ cut sqs X := by
      intro s hs
      obtain ⟨hs,hr⟩ := mem_cut.mp hs
      by_cases hq : s ∈ sqs
      · exact mem_union_right _ (mem_cut.mpr ⟨hs,hq⟩)
      · exact mem_union_left _ (mem_errors.mpr ⟨hs,Or.inl ⟨hr,hq⟩⟩)
    have hcard := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_squares] at hcard
    exact (Nat.mul_le_mul_left T (show size X ≤ (errors R X).card by omega)).trans
      (Nat.le_add_right _ _)

theorem lower_count {A B : Set ℕ} (ha : A.Nontrivial) (hb : B.Nontrivial) (T : ℕ) :
    ∀ᶠ X in atTop, T*size X ≤ T*(errors (sums A B) X).card + size X := by
  rcases A.finite_or_infinite with h|h
  · rw [sums_comm]
    exact finite_case _ ha h T
  rcases B.finite_or_infinite with h'|h'
  · exact finite_case _ hb h' T
  exact infinite_case h h' T

end
end PerturbedSquares
