import StarSteiner
import StarConvex

/-!
# Degrees after deleting a point of a Steiner system

The blocks through an i-set partition its complement. Deleting a point
outside that set shortens exactly one part. Counting extensions of size
one gives the total number of remaining points in the same calculation.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {B : Finset (Finset A)} {i r t : ℕ}

/-- Each surviving edge through P belongs to a unique block through P,
since it contains at least one further vertex. -/
private theorem puncture_count (design : IsSteiner B (i+1) (i+1+t)) (z : A)
    (P : Finset A) (hp : P.card = i) (out : z ∉ P) (hi : i < r) :
    linkDegree ((B.biUnion (powersetCard r)).filter fun F => z ∉ F) P =
      (linkDegree B P - 1) * (t+1).choose (r-i) + t.choose (r-i) := by
  let C := B.filter (P ⊆ ·)
  let part (X : Finset A) := (powersetCard r (X.erase z)).filter (P ⊆ ·)
  have split : ((B.biUnion (powersetCard r)).filter fun F => z ∉ F).filter (P ⊆ ·) =
      C.biUnion part := by
    ext F
    constructor
    · intro h
      obtain ⟨h, pf⟩ := mem_filter.mp h
      obtain ⟨h, zf⟩ := mem_filter.mp h
      obtain ⟨X, hx, sub⟩ := mem_biUnion.mp h
      obtain ⟨fx, sz⟩ := mem_powersetCard.mp sub
      exact mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hx, pf.trans fx⟩,
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_erase.mpr ⟨fx, zf⟩, sz⟩, pf⟩⟩
    intro h
    obtain ⟨X, hx, mem⟩ := mem_biUnion.mp h
    obtain ⟨sub, pf⟩ := mem_filter.mp mem
    obtain ⟨fx, sz⟩ := mem_powersetCard.mp sub
    obtain ⟨fx, zf⟩ := subset_erase.mp fx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨X, (mem_filter.mp hx).1, mem_powersetCard.mpr ⟨fx, sz⟩⟩, zf⟩, pf⟩
  have dis : (C : Set _).PairwiseDisjoint part := by
    apply pairwiseDisjoint_iff.mpr
    rintro X hx Y hy ⟨F, h⟩
    obtain ⟨fx, fy⟩ := mem_inter.mp h
    obtain ⟨fx, size⟩ := mem_powersetCard.mp (mem_filter.mp fx).1
    have fy := (mem_powersetCard.mp (mem_filter.mp fy).1).1
    obtain ⟨w, hw, wp⟩ := exists_mem_notMem_of_card_lt_card (show P.card < F.card by omega)
    have pw : (insert w P).card = i+1 := by rw [card_insert_of_notMem wp, hp]
    obtain ⟨bx, px⟩ := mem_filter.mp hx
    obtain ⟨by', py⟩ := mem_filter.mp hy
    exact (design.2 _ pw).unique
      ⟨bx, insert_subset (mem_of_mem_erase (fx hw)) px⟩
      ⟨by', insert_subset (mem_of_mem_erase (fy hw)) py⟩
  obtain ⟨Z, ⟨bz, sub⟩, unique⟩ := design.2 (insert z P) (by rw [card_insert_of_notMem out, hp])
  have pz : P ⊆ Z := (subset_insert _ _).trans sub
  have cz : Z ∈ C := mem_filter.mpr ⟨bz, pz⟩
  have size (X : Finset A) (px : P ⊆ X) :
      (part X).card = ((X.erase z).card-i).choose (r-i) := by
    unfold part
    rw [card_filter_powersetCard_subset P _ r (subset_erase.mpr ⟨px, out⟩) (by omega), hp]
  have full (X : Finset A) (hx : X ∈ C.erase Z) : (part X).card = (t+1).choose (r-i) := by
    obtain ⟨ne, mem⟩ := mem_erase.mp hx
    obtain ⟨bx, px⟩ := mem_filter.mp mem
    have zx : z ∉ X := fun h => ne (unique X ⟨bx, insert_subset h px⟩)
    rw [size X px, erase_eq_of_notMem zx, design.1 X bx, show i+1+t-i = t+1 by omega]
  rw [linkDegree, split, card_biUnion dis, ← sum_erase_add _ _ cz, sum_const_nat full,
    card_erase_of_mem cz, size Z pz, card_erase_of_mem (sub (mem_insert_self ..)),
    design.1 Z bz, show i+1+t-1-i = t by omega]
  rfl

variable [Fintype A]

/-- Deleting a point attains the rounded bound at every i-set avoiding it. -/
theorem IsSteiner.puncture_degree (design : IsSteiner B (i+1) (i+1+t)) (z : A)
    (gap : i+3 ≤ r) (_fit : r ≤ i+1+t) (P : Finset A) (hp : P.card = i) (out : z ∉ P) :
    linkDegree ((B.biUnion (powersetCard r)).filter fun F => z ∉ F) P =
      rounded (Fintype.card A - 1 - i) (t+1) (r-i) := by
  have all : (B.biUnion (powersetCard (i+1))).filter (fun F => z ∉ F) =
      powersetCard (i+1) (univ.erase z) := by
    ext F
    constructor
    · intro h
      obtain ⟨h, zf⟩ := mem_filter.mp h
      obtain ⟨_, _, mem⟩ := mem_biUnion.mp h
      exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ _, zf⟩, (mem_powersetCard.mp mem).2⟩
    intro h
    obtain ⟨sub, size⟩ := mem_powersetCard.mp h
    obtain ⟨X, ⟨hx, fx⟩, _⟩ := design.2 F size
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨X, hx, mem_powersetCard.mpr ⟨fx, size⟩⟩,
      (subset_erase.mp sub).2⟩
  have total := puncture_count design z P hp out (Nat.lt_succ_self i)
  rw [linkDegree, all, card_filter_powersetCard_subset P _ _ (subset_erase.mpr ⟨subset_univ _, out⟩)
    (by omega), card_erase_of_mem (mem_univ _), card_univ, hp] at total
  simp only [show i.succ - i = 1 by omega, Nat.choose_one_right] at total
  rw [puncture_count design z P hp out (by omega), total, rounded_eval (Nat.lt_succ_self t)]

end Stars
