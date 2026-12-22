import Conjectures.ErdosFaudreeOrdmanPackTable
import Conjectures.ErdosFaudreeOrdmanMasks

/-! A row of directed prices has a budget for disjoint neighbors.
Maximizing over ordered positive size lists permits repeated sizes.
The number of sizes is at most the size of the central type, and
their sum is at most the number of labels. -/

namespace ErdosFaudreeOrdmanRectangle.Packing
open Finset

private def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (peak f n) (f (n+1))

private theorem peak_le (f : ℕ → ℕ) {b n : ℕ} (hb : 0 < b) (hn : b ≤ n) :
    f b ≤ peak f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [peak]
    rcases Nat.eq_or_lt_of_le hn with he|he
    · rw [he]
      exact le_max_right _ _
    exact (ih (Nat.le_of_lt_succ he)).trans (le_max_left _ _)

private def budget (q a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => peak (fun b => priceCode q a b + budget q a k (n-b)) n

private theorem cost_le {X : Type} (q a : ℕ) (size : X → ℕ) (t : Finset X) (k n : ℕ)
    (pos : ∀ i ∈ t, 0 < size i) (hk : t.card ≤ k) (hn : ∑ i ∈ t, size i ≤ n) :
    ∑ i ∈ t, priceCode q a (size i) ≤ budget q a k n := by
  classical
  induction k generalizing t n with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    simp [he]
  | succ k ih =>
    rcases t.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    rw [← add_sum_erase t _ hi] at hn ⊢
    have hcard : (t.erase i).card ≤ k := by rw [card_erase_of_mem hi]; omega
    have ht := ih (t.erase i) (n-size i) (fun j hj => pos j (mem_erase.mp hj).2)
      hcard (by omega)
    rw [budget]
    exact (Nat.add_le_add_left ht _).trans (peak_le
      (fun b => priceCode q a b + budget q a k (n-b)) (pos i hi) (by omega : size i ≤ n))

private theorem seven : ∀ i : Fin 8, budget 7 i.val i.val 7 ≤ capCode 7 i.val := by
  decide +kernel

private theorem eight : ∀ i : Fin 9, budget 8 i.val i.val 8 ≤ capCode 8 i.val := by
  decide +kernel

variable {q : ℕ}

private theorem checked (hq : q = 7 ∨ q = 8) (a : ℕ) (ha : a ≤ q) :
    budget q a a q ≤ capCode q a := by
  rcases hq with rfl|rfl
  · exact seven ⟨a,Nat.lt_succ_of_le ha⟩
  exact eight ⟨a,Nat.lt_succ_of_le ha⟩

theorem price_cap (hq : q = 7 ∨ q = 8) (i : Finset (Fin q)) (t : Finset (Finset (Fin q)))
    (hi : ∀ j ∈ t, meet (Lift.masks q) i j)
    (hd : ∀ j ∈ t, ∀ k ∈ t, j ≠ k → ¬ meet (Lift.masks q) j k) :
    (∑ j ∈ t, (priceCode q i.card j.card : ℝ)/1000) ≤ (capCode q i.card : ℝ)/1000 := by
  have positive (j : Finset (Fin q)) (hj : j ∈ t) : 0 < (i ∩ j).card := by
    obtain ⟨c,h1,h2⟩ := hi j hj
    exact card_pos.mpr ⟨c,mem_inter.mpr ⟨(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩⟩
  have dis : (t : Set (Finset (Fin q))).PairwiseDisjoint (fun j => j) := by
    intro j hj k hk ne
    refine disjoint_left.mpr fun c h1 h2 => hd j hj k hk ne ⟨c,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_univ _,h1⟩
    exact mem_filter.mpr ⟨mem_univ _,h2⟩
  have parts : (t : Set (Finset (Fin q))).PairwiseDisjoint (fun j => i ∩ j) := by
    intro j hj k hk ne
    exact (dis hj hk ne).mono inter_subset_right inter_subset_right
  have hk : t.card ≤ i.card := by
    calc
      _ = ∑ _j ∈ t, 1 := by simp
      _ ≤ ∑ j ∈ t, (i ∩ j).card := sum_le_sum positive
      _ = _ := (card_biUnion parts).symm
      _ ≤ _ := card_le_card (biUnion_subset_iff_forall_subset.mpr fun _ _ => inter_subset_left)
  have hn : ∑ j ∈ t, j.card ≤ q := by
    rw [← card_biUnion dis]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have bound := cost_le q i.card Finset.card t i.card q
    (fun j hj => (positive j hj).trans_le (card_le_card inter_subset_right)) hk hn
  have h := bound.trans (checked hq i.card ((card_le_univ i).trans_eq (Fintype.card_fin _)))
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast h

end ErdosFaudreeOrdmanRectangle.Packing
