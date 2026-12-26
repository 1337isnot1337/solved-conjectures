import StarResidue

/-!
# Partitions attaining the rounded vertex bound

Remove disjoint blocks of t+1 points. Keep a remainder that supports
an r-set as one block, and record a smaller remainder by its singletons.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {V X : Finset A} {B : Finset (Finset A)} {t r : ℕ}

private theorem vertex_remainder (small : V.card < t+1) (gap : 3 ≤ r) (fit : r ≤ t+1) :
    ∃ B, RoundedBlocks V B 0 t r := by
  by_cases tiny : V.card < r
  · refine ⟨powersetCard 1 V, fun _ hx => (mem_powersetCard.mp hx).1, ?_, ?_, ?_⟩
    · intro Y hy
      right
      simpa [shortWidth, Nat.mod_eq_of_lt small, tiny] using (mem_powersetCard.mp hy).2
    · intro P pv hp
      refine ⟨P, ⟨mem_powersetCard.mpr ⟨pv, hp⟩, Subset.rfl⟩, ?_⟩
      intro Y hy
      exact (eq_of_subset_of_card_le hy.2 ((mem_powersetCard.mp hy.1).2.trans_le hp.ge)).symm
    intro P _ _
    rw [Nat.sub_zero, Nat.div_eq_of_lt small, card_eq_zero]
    apply filter_eq_empty_iff.mpr
    intro Y hy h
    have := (mem_powersetCard.mp hy).2
    omega
  refine ⟨{V}, ?_, ?_, ?_, ?_⟩
  · simp
  · intro Y hy
    rw [mem_singleton.mp hy]
    right
    simp [shortWidth, Nat.mod_eq_of_lt small, tiny]
  · intro P pv _
    exact ⟨V, ⟨mem_singleton_self _, pv⟩, fun _ h => mem_singleton.mp h.1⟩
  intro P _ _
  rw [Nat.sub_zero, Nat.div_eq_of_lt small, card_eq_zero]
  apply filter_eq_empty_iff.mpr
  intro Y hy h
  have := mem_singleton.mp hy
  subst Y
  omega

private theorem insert_vertex_block (xv : X ⊆ V) (full : X.card = t+1)
    (d : RoundedBlocks (V \ X) B 0 t r) : RoundedBlocks V (insert X B) 0 t r := by
  have split : (V \ X).card + (t+1) = V.card := by
    rw [← full, card_sdiff_add_card_eq_card xv]
  have fresh (v : A) (vx : v ∈ X) (Y : Finset A) (hy : Y ∈ B) : v ∉ Y :=
    fun vy => (mem_sdiff.mp (d.inside Y hy vy)).2 vx
  have out : X ∉ B := by
    obtain ⟨v, vx⟩ := card_pos.mp (show 0 < X.card by omega)
    exact fun h => fresh v vx X h vx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y hy
    rcases mem_insert.mp hy with rfl | old
    · exact xv
    exact (d.inside Y old).trans sdiff_subset
  · intro Y hy
    rcases mem_insert.mp hy with rfl | old
    · left
      omega
    have same : V.card % (t+1) = (V \ X).card % (t+1) := by
      rw [← split, Nat.add_mod_right]
    simpa only [shortWidth, Nat.sub_zero, same] using d.shapes Y old
  · intro P pv hp
    obtain ⟨v, rfl⟩ := card_eq_one.mp hp
    by_cases vx : v ∈ X
    · refine ⟨X, ⟨mem_insert_self _ _, singleton_subset_iff.mpr vx⟩, ?_⟩
      intro Y h
      exact (mem_insert.mp h.1).resolve_right fun old =>
        fresh v vx Y old (singleton_subset_iff.mp h.2)
    have sub : {v} ⊆ V \ X :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨singleton_subset_iff.mp pv, vx⟩)
    obtain ⟨Y, hY, only⟩ := d.cover {v} sub hp
    refine ⟨Y, ⟨mem_insert_of_mem hY.1, hY.2⟩, ?_⟩
    intro Z hz
    rcases mem_insert.mp hz.1 with rfl | old
    · exact (vx (singleton_subset_iff.mp hz.2)).elim
    exact only Z ⟨old, hz.2⟩
  intro P _ hp
  have sub : P ⊆ V \ X := by rw [card_eq_zero.mp hp]; exact empty_subset _
  have count := d.count P sub hp
  have old : X ∉ B.filter (fun Y => P ⊆ Y ∧ Y.card = 0+1+t) :=
    fun h => out (mem_filter.mp h).1
  have found : P ⊆ X ∧ X.card = 0+1+t := by simp [card_eq_zero.mp hp, full, Nat.add_comm]
  rw [filter_insert, ite_eq_left found, card_insert_of_notMem old, count, Nat.sub_zero,
    Nat.sub_zero, ← split, Nat.add_div_right _ (by omega)]

/-- Every finite vertex set admits the required rounded partition. -/
theorem exists_vertex_blocks (V : Finset A) (gap : 3 ≤ r) (fit : r ≤ t+1) :
    ∃ B, RoundedBlocks V B 0 t r := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    by_cases small : V.card < t+1
    · exact vertex_remainder small gap fit
    obtain ⟨X, xv, full⟩ := exists_subset_card_eq (le_of_not_gt small)
    have less : V \ X ⊂ V := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, ?_⟩
      intro eq
      have h := card_sdiff_add_card_eq_card xv
      rw [eq] at h
      omega
    obtain ⟨B, d⟩ := ih _ less
    exact ⟨insert X B, insert_vertex_block xv full d⟩

end Stars
