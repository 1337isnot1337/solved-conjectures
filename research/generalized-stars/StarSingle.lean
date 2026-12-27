import StarOneSmall

/-!
# Incident blocks in a rounded design

Deleting P from its incident blocks partitions the remaining vertices.
An edge through P also belongs to exactly one incident block, so the
degree counts the subsets of size r-i in these parts.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {V P : Finset A} {B : Finset (Finset A)}
    {i t r : ℕ}

private theorem incident_partition (sub : ∀ X ∈ B, X ⊆ V)
    (cover : ∀ P : Finset A, P ⊆ V → P.card = i+1 → ∃! X, X ∈ B ∧ P ⊆ X)
    (pv : P ⊆ V) (hp : P.card = i) :
    (↑(B.filter (P ⊆ ·)) : Set _).PairwiseDisjoint (· \ P) ∧
      (B.filter (P ⊆ ·)).biUnion (· \ P) = V \ P := by
  let C := B.filter (P ⊆ ·)
  have dis : (C : Set _).PairwiseDisjoint (· \ P) := by
    apply pairwiseDisjoint_iff.mpr
    rintro X hx Y hy ⟨w, hw⟩
    obtain ⟨wx, wy⟩ := mem_inter.mp hw
    obtain ⟨wx, wp⟩ := mem_sdiff.mp wx
    obtain ⟨bx, px⟩ := mem_filter.mp hx
    obtain ⟨by', py⟩ := mem_filter.mp hy
    have size : (insert w P).card = i+1 := by rw [card_insert_of_notMem wp, hp]
    exact (cover _ (insert_subset (sub X bx wx) pv) size).unique
      ⟨bx, insert_subset wx px⟩ ⟨by', insert_subset (mem_sdiff.mp wy).1 py⟩
  have union : C.biUnion (· \ P) = V \ P := by
    ext w
    constructor
    · intro h
      obtain ⟨X, hx, hw⟩ := mem_biUnion.mp h
      obtain ⟨wx, wp⟩ := mem_sdiff.mp hw
      exact mem_sdiff.mpr ⟨sub _ (mem_filter.mp hx).1 wx, wp⟩
    intro h
    obtain ⟨wv, wp⟩ := mem_sdiff.mp h
    obtain ⟨X, ⟨bx, wx⟩, _⟩ := cover _ (insert_subset wv pv) (by rw [card_insert_of_notMem wp, hp])
    exact mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨bx, (subset_insert _ _).trans wx⟩,
      mem_sdiff.mpr ⟨wx (mem_insert_self ..), wp⟩⟩
  exact ⟨dis, union⟩

private theorem incident_degree (hp : P.card = i) (gap : i < r)
    (dis : (↑(B.filter (P ⊆ ·)) : Set _).PairwiseDisjoint (· \ P)) :
    linkDegree (B.biUnion (powersetCard r)) P =
      ∑ X ∈ B.filter (P ⊆ ·), (X \ P).card.choose (r-i) := by
  let C := B.filter (P ⊆ ·)
  let through (X : Finset A) := (powersetCard r X).filter (P ⊆ ·)
  have split : (B.biUnion (powersetCard r)).filter (P ⊆ ·) = C.biUnion through := by
    ext F
    constructor
    · intro h
      obtain ⟨h, pf⟩ := mem_filter.mp h
      obtain ⟨X, bx, fx⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨bx, pf.trans (mem_powersetCard.mp fx).1⟩,
        mem_filter.mpr ⟨fx, pf⟩⟩
    intro h
    obtain ⟨X, hx, mem⟩ := mem_biUnion.mp h
    obtain ⟨fx, pf⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨X, (mem_filter.mp hx).1, fx⟩, pf⟩
  have apart : (C : Set _).PairwiseDisjoint through := by
    apply pairwiseDisjoint_iff.mpr
    rintro X hx Y hy ⟨F, hf⟩
    obtain ⟨fx, fy⟩ := mem_inter.mp hf
    obtain ⟨fx, cardF⟩ := mem_powersetCard.mp (mem_filter.mp fx).1
    have fy := (mem_powersetCard.mp (mem_filter.mp fy).1).1
    obtain ⟨w, hw, wp⟩ := exists_mem_notMem_of_card_lt_card (show P.card < F.card by omega)
    exact pairwiseDisjoint_iff.mp dis hx hy ⟨w, mem_inter.mpr
      ⟨mem_sdiff.mpr ⟨fx hw, wp⟩, mem_sdiff.mpr ⟨fy hw, wp⟩⟩⟩
  rw [linkDegree, split, card_biUnion apart]
  refine sum_congr rfl fun X hx => ?_
  have px := (mem_filter.mp hx).2
  unfold through
  rw [card_filter_powersetCard_subset P X r px (by omega), card_sdiff_of_subset px, hp]

/-- Group a sum over incident blocks by the two available sizes. -/
private theorem incident_sum {s : ℕ} (lt : s < t+1)
    (shapes : ∀ X ∈ B, X.card = i+1+t ∨ X.card = i+s) (hp : P.card = i) (f : ℕ → ℕ) :
    (∑ X ∈ B.filter (P ⊆ ·), f (X \ P).card) =
      (B.filter fun X => P ⊆ X ∧ X.card = i+1+t).card * f (t+1) +
      (B.filter fun X => P ⊆ X ∧ X.card = i+s).card * f s := by
  let C := B.filter (P ⊆ ·)
  have short : C.filter (fun X => ¬ X.card = i+1+t) =
      B.filter (fun X => P ⊆ X ∧ X.card = i+s) := by
    ext X
    simp only [C, filter_filter, mem_filter, and_congr_right_iff]
    intro h _
    have := shapes X h
    omega
  rw [← sum_filter_add_sum_filter_not C (fun X => X.card = i+1+t)]
  congr 1
  · rw [← filter_filter]
    refine sum_const_nat fun X hx => ?_
    obtain ⟨hx, eq⟩ := mem_filter.mp hx
    rw [card_sdiff_of_subset (mem_filter.mp hx).2, hp, eq, show i+1+t-i = t+1 by omega]
  rw [short]
  refine sum_const_nat fun X hx => ?_
  obtain ⟨px, eq⟩ := (mem_filter.mp hx).2
  rw [card_sdiff_of_subset px, hp, eq, Nat.add_sub_cancel_left]

private theorem incident_size {s : ℕ} (lt : s < t+1)
    (shapes : ∀ X ∈ B, X.card = i+1+t ∨ X.card = i+s)
    (pv : P ⊆ V) (hp : P.card = i)
    (dis : (↑(B.filter (P ⊆ ·)) : Set _).PairwiseDisjoint (· \ P))
    (union : (B.filter (P ⊆ ·)).biUnion (· \ P) = V \ P) :
    (B.filter fun X => P ⊆ X ∧ X.card = i+1+t).card * (t+1) +
      (B.filter fun X => P ⊆ X ∧ X.card = i+s).card * s = V.card-i := by
  have size := incident_sum lt shapes hp id
  simp only [id_eq, ← card_biUnion dis, union, card_sdiff_of_subset pv, hp] at size
  exact size.symm

/-- At every remainder the degree at P attains the rounded bound
exactly when P has the prescribed number of full blocks. -/
theorem residue_count_iff (sub : ∀ X ∈ B, X ⊆ V)
    (shapes : ∀ X ∈ B, X.card = i+1+t ∨ X.card = i + shortWidth (V.card-i) (t+1) (r-i))
    (cover : ∀ P : Finset A, P ⊆ V → P.card = i+1 → ∃! X, X ∈ B ∧ P ⊆ X)
    (gap : i+3 ≤ r) (fit : r ≤ i+1+t) (P : Finset A) (pv : P ⊆ V) (hp : P.card = i) :
    linkDegree (B.biUnion (powersetCard r)) P = rounded (V.card-i) (t+1) (r-i) ↔
      (B.filter fun X => P ⊆ X ∧ X.card = i+1+t).card = (V.card-i)/(t+1) := by
  have lt : shortWidth (V.card-i) (t+1) (r-i) < t+1 := by
    unfold shortWidth
    split
    · omega
    exact Nat.mod_lt _ (Nat.succ_pos t)
  obtain ⟨dis, union⟩ := incident_partition sub cover pv hp
  have size := incident_size lt shapes pv hp dis union
  rw [incident_degree hp (by omega) dis, incident_sum lt shapes hp (fun x => x.choose (r-i))]
  exact full_parts_iff (by omega) (by omega) size

/-- When the remainder carries an edge, there is exactly one short
block through P, using every point left over from its full blocks. -/
theorem RoundedBlocks.unique_short (Bprop : RoundedBlocks V B i t r)
    (gap : i+3 ≤ r) (large : r-i ≤ (V.card-i)%(t+1))
    (P : Finset A) (pv : P ⊆ V) (hp : P.card = i) :
    ∃! X, X ∈ B ∧ P ⊆ X ∧ X.card = i + ((V.card-i)%(t+1)) := by
  have shapes := Bprop.shapes
  rw [shortWidth, ite_eq_right (not_lt.mpr large)] at shapes
  obtain ⟨dis, union⟩ := incident_partition Bprop.inside Bprop.cover pv hp
  have size := incident_size (Nat.mod_lt _ (Nat.succ_pos t)) shapes pv hp dis union
  rw [Bprop.count P pv hp] at size
  have eq := Nat.add_left_cancel (size.trans (Nat.div_add_mod' (V.card-i) (t+1)).symm)
  have one := Nat.mul_right_cancel (by omega : 0 < (V.card-i)%(t+1))
    (eq.trans (Nat.one_mul _).symm)
  simpa only [mem_filter, and_assoc] using card_eq_one_iff_existsUnique.mp one

/-- The points outside P and its full blocks are exactly as numerous
as the remainder, including when no short block can carry an edge. -/
theorem RoundedBlocks.leave_size (Bprop : RoundedBlocks V B i t r)
    (P : Finset A) (pv : P ⊆ V) (hp : P.card = i) :
    ((V \ P) \ (B.filter fun X => P ⊆ X ∧ X.card = i+1+t).biUnion (· \ P)).card =
      (V.card-i)%(t+1) := by
  let C := B.filter fun X => P ⊆ X ∧ X.card = i+1+t
  obtain ⟨dis, _⟩ := incident_partition Bprop.inside Bprop.cover pv hp
  have sub : C ⊆ B.filter (P ⊆ ·) := by
    intro X hx
    obtain ⟨bx, px, _⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨bx, px⟩
  have apart : (↑C : Set _).PairwiseDisjoint (· \ P) :=
    pairwiseDisjoint_iff.mpr fun _ hx _ hy => pairwiseDisjoint_iff.mp dis (sub hx) (sub hy)
  have inside : C.biUnion (· \ P) ⊆ V \ P := by
    intro x hx
    obtain ⟨X, hx, wx⟩ := mem_biUnion.mp hx
    exact sdiff_subset_sdiff (Bprop.inside X (mem_filter.mp hx).1) (Subset.refl P) wx
  have full (X : Finset A) (hx : X ∈ C) : (X \ P).card = t+1 := by
    obtain ⟨_, px, eq⟩ := mem_filter.mp hx
    rw [card_sdiff_of_subset px, hp, eq]
    omega
  have count : C.card = (V.card-i)/(t+1) := Bprop.count P pv hp
  change ((V \ P) \ C.biUnion (· \ P)).card = _
  rw [card_sdiff_of_subset inside, card_sdiff_of_subset pv, hp, card_biUnion apart,
    sum_const_nat full, count]
  have := Nat.div_add_mod' (V.card-i) (t+1)
  omega

end Stars
