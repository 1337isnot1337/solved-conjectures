import StarFirstExposure

/-!
# Extending a minimal closed set of assigned coordinates

Take a minimal nonempty set X containing each of its members' assignments.
Every partially exposed X can grow at the cost of its largest assignment.
If X equals that assignment, use an outside coordinate
to obtain the additional exposure steps.
-/

namespace Stars
open Finset

variable {r n : ℕ} {d : ℕ → ℕ} {R : Finset (Fin r → Fin n)}

private theorem minimal_assignment_set (C : Fin r → Finset (Fin r)) (hr : 0 < r) :
    ∃ X : Finset (Fin r), X.Nonempty ∧ (∀ x ∈ X, C x ⊆ X) ∧
      ∀ W, ¬ Disjoint W X → ¬ X ⊆ W → ∃ z ∈ W ∩ X, ¬ C z ⊆ W := by
  classical
  let closed (X : Finset (Fin r)) := X.Nonempty ∧ ∀ x ∈ X, C x ⊆ X
  let candidates := univ.filter closed
  have top : univ ∈ candidates :=
    mem_filter.mpr ⟨mem_univ _, ⟨⟨0, hr⟩, mem_univ _⟩, fun _ _ => subset_univ _⟩
  obtain ⟨X, hx, minimal⟩ := exists_min_image candidates card ⟨univ, top⟩
  obtain ⟨ne, inside⟩ := (mem_filter.mp hx).2
  refine ⟨X, ne, inside, ?_⟩
  intro W meet gap
  by_contra missing
  have smaller : closed (W ∩ X) := by
    refine ⟨not_disjoint_iff_nonempty_inter.mp meet, ?_⟩
    intro z hz
    have sub : C z ⊆ W := by
      by_contra fail
      exact missing ⟨z, hz, fail⟩
    exact subset_inter sub (inside z (mem_inter.mp hz).2)
  have eq : W ∩ X = X := eq_of_subset_of_card_le inter_subset_right
    (minimal _ (mem_filter.mpr ⟨mem_univ _, smaller⟩))
  exact gap (inter_eq_right.mp eq)

/-- Start with y, adding a point of X only when Y cannot supply one. -/
private theorem outside_start {X Y : Finset (Fin r)} {x y : Fin r}
    (hx : x ∈ X) (out : y ∉ X) (hy : y ∈ Y) (lo : 2 ≤ Y.card) :
    ∃ S : Finset (Fin r), y ∈ S ∧ S ⊆ X ∪ Y ∧ (S ∩ X).card ≤ 1 ∧
      ¬ Disjoint (S ∪ Y) X ∧ X.card + S.card ≤ (X ∪ Y).card ∧
      Y.card + S.card ≤ (X ∪ Y).card + 1 := by
  by_cases dis : Disjoint Y X
  · have hcard := card_union_of_disjoint dis.symm
    have pos : 0 < X.card := card_pos.mpr ⟨x, hx⟩
    have pair : ({y, x} : Finset (Fin r)).card ≤ 2 := by
      simpa using card_insert_le y ({x} : Finset (Fin r))
    refine ⟨{y, x}, by simp, by simp [insert_subset_iff, hx, hy], ?_, ?_, by omega, by omega⟩
    · have sub : ({y, x} : Finset (Fin r)) ∩ X ⊆ {x} := by
        intro z hz
        obtain ⟨hz, mem⟩ := mem_inter.mp hz
        rcases mem_insert.mp hz with rfl | eq
        · exact (out mem).elim
        · exact eq
      simpa using card_le_card sub
    · exact not_disjoint_iff.mpr ⟨x, by simp, hx⟩
  · have bigger : X.card < (X ∪ Y).card := card_lt_card
      ((ssubset_iff_of_subset subset_union_left).mpr ⟨y, mem_union_right _ hy, out⟩)
    have size : Y.card ≤ (X ∪ Y).card := card_le_card subset_union_right
    refine ⟨{y}, by simp, by simp [hy], ?_, ?_, ?_, ?_⟩
    · exact (card_le_card inter_subset_left).trans (card_singleton y).le
    · simpa [hy] using dis
    · rw [card_singleton]
      exact bigger
    · rw [card_singleton]
      omega

/-- In addition to K−1 steps costing at most the product before level K,
there are at least max(1, j−K) steps costing at most the product before j. -/
theorem first_closure (hr : 3 ≤ r) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (assign : FirstAssignments R d) :
    ∃ K j g : ℕ, 2 ≤ K ∧ K < r ∧ K ≤ j ∧ j < r ∧ 1 ≤ g ∧ j-K ≤ g ∧ K-1+g ≤ r ∧
      R.card ≤ n^(r-(K-1+g)) * blockProduct d 1 K ^ (K-1) * blockProduct d 1 j ^ g := by
  unfold FirstAssignments at assign
  choose C mem lo hi access using assign
  obtain ⟨X, ne, inside, extend⟩ := minimal_assignment_set C (by omega)
  obtain ⟨x, hx, largest⟩ := exists_max_image X (fun z => (C z).card) ne
  let K := (C x).card
  have low : 2 ≤ K := lo x
  have high : K < r := hi x
  have size : K ≤ X.card := card_le_card (inside x hx)
  have grow : ∀ W, ¬ Disjoint W X → ¬ X ⊆ W → firstStep R W X (blockProduct d 1 K) := by
    intro W hit gap
    obtain ⟨z, hz, out⟩ := extend W hit gap
    obtain ⟨zw, zx⟩ := mem_inter.mp hz
    obtain ⟨u, hu, price⟩ := access z W zw out
    obtain ⟨uz, fresh⟩ := mem_sdiff.mp hu
    exact ⟨u, mem_sdiff.mpr ⟨inside z zx uz, fresh⟩,
      price.trans (first_prefix_mono pos (largest z zx) high.le)⟩
  rcases size.eq_or_lt with eq | lt
  · -- X has exactly K coordinates. Start at an outside coordinate y.
    obtain ⟨y, _, out⟩ := exists_mem_notMem_of_card_lt_card
      (show X.card < (univ : Finset (Fin r)).card by rw [card_fin]; omega)
    obtain ⟨S, start, sub, one, meet, extra, enough⟩ := outside_start hx out (mem y) (lo y)
    let j := max K (C y).card
    have hj : j < r := max_lt high (hi y)
    have more : ∀ W, S ⊆ W → ¬ C y ⊆ W → firstStep R W (C y) (blockProduct d 1 j) := by
      intro W sw gap
      obtain ⟨u, hu, price⟩ := access y W (sw start) gap
      exact ⟨u, hu, price.trans (first_prefix_mono pos (le_max_right _ _) hj.le)⟩
    obtain ⟨g, count, bound⟩ := first_exposure sub one meet ne grow more
    have total : (X ∪ C y).card ≤ r := by simpa using card_le_univ (X ∪ C y)
    refine ⟨K, j, g, low, high, le_max_left _ _, hj, by omega, by omega, by omega, ?_⟩
    rwa [← eq] at bound
  · -- X already supplies at least K steps after choosing x freely.
    obtain ⟨g, count, bound⟩ := first_exposure (S := {x}) (Y := ∅)
      (B := blockProduct d 1 K) (by simp [hx])
      ((card_le_card inter_subset_left).trans (card_singleton x).le) (by simp [hx]) ne grow
      (fun _ _ gap => (gap (empty_subset _)).elim)
    rw [card_singleton, union_empty] at count
    have total : X.card ≤ r := by simpa using card_le_univ X
    refine ⟨K, K, X.card-K, low, high, le_rfl, high, by omega, by omega, by omega, ?_⟩
    rw [show g = 0 by omega, pow_zero, mul_one, Nat.add_zero] at bound
    rw [mul_assoc, ← pow_add, show K-1+(X.card-K) = X.card-1 by omega]
    exact bound

end Stars
