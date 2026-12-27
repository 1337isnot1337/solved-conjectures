import StarFirstDefs

/-!
# The marked-coordinate lower bound

A choice of k marked coordinates shares one common index. At the kth
position of an ordering, either the first k coordinates are exactly the
marked ones, or a marked coordinate remains later. In the first case
the index has already been revealed by the initial coordinate. In the
second case the entire marked alphabet fits the longer test.
-/

namespace Stars
open Finset

variable {r n k : ℕ} {d : ℕ → ℕ}

private theorem marked_position {C : Finset (Fin r)} (count : C.card = k)
    (lo : 2 ≤ k) (hi : k < r) (l : List (Fin r)) (nd : l.Nodup) (all : l.toFinset = univ) :
    ∃ j, k ≤ j ∧ j ≤ r ∧ ∃ y ∈ C, l[j-1]? = some y ∧
      (j = k → ∃ z ∈ (l.take 1).toFinset, z ∈ C) := by
  have len : l.length = r := by
    rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
  by_cases sub : C ⊆ (l.take k).toFinset
  · have eq : C = (l.take k).toFinset := eq_of_subset_of_card_le sub (by
      rw [List.toFinset_card_of_nodup (show (l.take k).Nodup from nd.take), List.length_take,
        count]
      exact min_le_left _ _)
    have early (i : ℕ) (lt : i < k) : l[i]'(by omega) ∈ C := by
      rw [eq, List.mem_toFinset]
      apply List.mem_of_getElem? (i := i)
      rw [List.getElem?_take_of_lt lt, List.getElem?_eq_getElem (by omega)]
    refine ⟨k, le_rfl, hi.le, _, early (k-1) (by omega),
      List.getElem?_eq_getElem (by omega), fun _ => ⟨_, ?_, early 0 (by omega)⟩⟩
    rw [List.mem_toFinset]
    apply List.mem_of_getElem? (i := 0)
    rw [List.getElem?_take_of_lt (by decide : 0 < 1), List.getElem?_eq_getElem (by omega)]
  obtain ⟨y, yc, out⟩ := not_subset.mp sub
  have yl : y ∈ l := List.mem_toFinset.mp (by rw [all]; exact mem_univ _)
  obtain ⟨i, atY⟩ := List.mem_iff_getElem?.mp yl
  have lt := (List.getElem?_eq_some_iff.mp atY).choose
  have late : k ≤ i := by
    by_contra! h
    apply out
    exact List.mem_toFinset.mpr (List.mem_of_getElem? ((List.getElem?_take_of_lt h).trans atY))
  exact ⟨i+1, by omega, by omega, y, yc, atY, fun h => by omega⟩

/-- Give every marked coordinate an independent symbol and a common index.
The other coordinates range over the full alphabet. -/
theorem first_marked_lower {k : ℕ} (lo : 2 ≤ k) (hi : k < r) (split : 1 < d 1)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (fit : blockProduct d 1 r ≤ n) :
    ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧ R.card = markedTerm r n d k := by
  obtain ⟨C, _, count⟩ := exists_subset_card_eq
    (show k ≤ (univ : Finset (Fin r)).card by simpa using hi.le)
  let P := blockProduct d 1 k
  let Slot := Fin (d k) × Fin P
  have alphabet : Fintype.card Slot = blockProduct d 1 (k+1) := by
    simp only [Slot, P, Fintype.card_prod, Fintype.card_fin, blockProduct,
      prod_Ico_succ_top (by omega : 1 ≤ k), mul_comm]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card Slot ≤ Fintype.card (Fin n) by
      rw [alphabet, Fintype.card_fin]
      exact (first_prefix_mono pos hi le_rfl).trans fit)
  let Inputs := Fin (d k) × (↥C → Fin P) × (↥(Cᶜ) → Fin n)
  let code (a : Inputs) (y : Fin r) := if h : y ∈ C then e (a.1, a.2.1 ⟨y,h⟩)
    else a.2.2 ⟨y, mem_compl.mpr h⟩
  have inj : Function.Injective code := by
    intro a b eq
    have same (y : ↥C) : (a.1, a.2.1 y) = (b.1, b.2.1 y) := by
      apply e.injective
      simpa [code, y.property] using congrFun eq y
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < C.card by omega)
    have idx := congrArg Prod.fst (same ⟨y,hy⟩)
    refine Prod.ext idx (Prod.ext (funext fun j => congrArg Prod.snd (same j)) ?_)
    funext j
    simpa [code, mem_compl.mp j.property] using congrFun eq j
  refine ⟨univ.image code, ?_, ?_⟩
  · intro l nd all
    obtain ⟨j, kj, jr, y, yc, atY, first⟩ := marked_position count lo hi l nd all
    refine ⟨1, j, le_rfl, by omega, by simpa using jr, split, y, atY, ?_⟩
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    rcases kj.eq_or_lt with eq | lt
    · obtain ⟨z, hz, zc⟩ := first eq.symm
      let values := fun p : Fin P => e (a.1, p)
      apply le_trans _ (show (univ.image values).card ≤ blockProduct d 1 j by
        exact card_image_le.trans (by rw [card_univ, Fintype.card_fin, ← eq]))
      apply card_le_card
      intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨hw, agree⟩ := mem_fiber.mp hw
      obtain ⟨b, _, rfl⟩ := mem_image.mp hw
      have same := agree z hz
      simp only [code, zc, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq] at same
      have idx := congrArg Prod.fst same
      change a.1 = b.1 at idx
      exact mem_image.mpr ⟨b.2.1 ⟨y, yc⟩, mem_univ _, by simp [values, code, yc, idx]⟩
    apply le_trans _ (show (univ.image e).card ≤ blockProduct d 1 j from
      card_image_le.trans (by rw [card_univ, alphabet]; exact first_prefix_mono pos lt jr))
    apply card_le_card
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    obtain ⟨b, _, rfl⟩ := mem_image.mp (mem_fiber.mp hw).1
    exact mem_image.mpr ⟨(b.1, b.2.1 ⟨y, yc⟩), mem_univ _, by simp [code, yc]⟩
  · rw [card_image_of_injective _ inj, card_univ, markedTerm, ← alphabet]
    simp only [Inputs, Slot, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
      card_compl, Fintype.card_fin, count]
    have pow : P^k = P^(k-1)*P := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [pow]
    ac_rfl

end Stars
