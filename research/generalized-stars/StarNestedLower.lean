import StarNested

/-!
# The two matching relations

Use the cyclic sum in large.md and trailing.md. Taking all residues
recovers the restricted alphabet. The proof that the marked coordinates
obstruct every order adapts the argument in StarFirstLower.lean.
-/

namespace Stars.Nested
open Finset

variable {r n a b D K : ℕ} {d : ℕ → ℕ}

/-- Symbols at the marked coordinates belong to a D-letter alphabet.
Once all other marked symbols are known, a sum restriction leaves K choices. -/
private theorem cyclic (fit : D ≤ n) (pos : 0 < D) (small : K ≤ D)
    {C : Finset (Fin r)} (ne : C.Nonempty) :
    ∃ R : Finset (Fin r → Fin n), R.card = n^(r-C.card) * D^(C.card-1) * K ∧
      (∀ S y, y ∈ C → peak R S y ≤ D) ∧
      ∀ y ∈ C, peak R (C.erase y) y ≤ K := by
  let _ : NeZero D := ⟨pos.ne'⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin D) ≤ Fintype.card (Fin n) by simpa using fit)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin K) ≤ Fintype.card (Fin D) by simpa using small)
  obtain ⟨z, hz⟩ := ne
  let Input := Fin K × (↥(C.erase z) → Fin D) × (↥(Cᶜ) → Fin n)
  let value (x : Input) (y : Fin r) := if h : y ∈ C.erase z then x.2.1 ⟨y,h⟩
    else f x.1 - ∑ v, x.2.1 v
  let row (x : Input) (y : Fin r) := if h : y ∈ C then e (value x y)
    else x.2.2 ⟨y, mem_compl.mpr h⟩
  have total (x : Input) : ∑ y ∈ C, value x y = f x.1 := by
    have eq : ∑ y ∈ C.erase z, value x y = ∑ v, x.2.1 v := by
      rw [← sum_attach]
      apply sum_congr (by simp)
      intro y _
      simp only [value, y.property, ↓reduceDIte]
    rw [← add_sum_erase _ (value x) hz, eq]
    simp [value]
  have inj : Function.Injective row := by
    intro x y eq
    have same (i : Fin r) (hi : i ∈ C) : value x i = value y i := by
      apply e.injective
      simpa only [row, hi, ↓reduceDIte] using congrFun eq i
    have index : x.1 = y.1 := f.injective (by
      rw [← total x, ← total y]
      exact sum_congr rfl same)
    refine Prod.ext index (Prod.ext ?_ ?_)
    · funext i
      simpa only [value, i.property, ↓reduceDIte] using same i (mem_of_mem_erase i.property)
    · funext i
      simpa [row, mem_compl.mp i.property] using congrFun eq i.val
  refine ⟨univ.image row, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ]
    simp only [Input, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, card_compl,
      Fintype.card_fin, card_erase_of_mem hz]
    ac_rfl
  · intro S y hy
    apply Finset.sup_le
    intro x _
    apply le_trans _ (show (univ.image e).card ≤ D from card_image_le.trans (by simp))
    apply card_le_card
    intro w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
    obtain ⟨u, _, rfl⟩ := mem_image.mp (mem_fiber.mp hv).1
    exact mem_image.mpr ⟨value u y, mem_univ _, by simp [row, hy]⟩
  intro y hy
  apply Finset.sup_le
  intro x hx
  obtain ⟨u, _, rfl⟩ := mem_image.mp hx
  let choices (j : Fin K) := e (f j - ∑ i ∈ C.erase y, value u i)
  refine le_trans ?_ (show (univ.image choices).card ≤ K from card_image_le.trans (by simp))
  apply card_le_card
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
  obtain ⟨inside, agree⟩ := mem_fiber.mp hv
  obtain ⟨t, _, rfl⟩ := mem_image.mp inside
  have same : ∑ i ∈ C.erase y, value u i = ∑ i ∈ C.erase y, value t i := by
    refine sum_congr rfl fun i hi => e.injective ?_
    simpa only [row, mem_of_mem_erase hi, ↓reduceDIte] using agree i hi
  refine mem_image.mpr ⟨t.1, mem_univ _, ?_⟩
  dsimp only [choices]
  rw [same, ← total t, ← add_sum_erase _ (value t) hy, add_sub_cancel_right]
  simp [row, hy]

/-- The marked alphabet suffices beyond the second split. If the marked
set fits in the first b positions, the shorter test uses the sum. -/
private theorem marked_lower (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : b = a+1)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (fit : d a * d b ≤ n) {p K : ℕ} (bp : b ≤ p) (pr : p ≤ r)
    (small : K ≤ d a * d b) (short : p = b → K ≤ d a) :
    n^(r-p) * (d a * d b)^(p-1) * K ≤ relationMaximum r n d := by
  obtain ⟨lo, ar, first⟩ := (active a).mp (by simp)
  have second := ((active b).mp (by simp)).2.2
  obtain ⟨C, _, count⟩ := exists_subset_card_eq
    (show p ≤ (univ : Finset (Fin r)).card by simpa using pr)
  obtain ⟨R, size, wide, narrow⟩ := cyclic fit (Nat.mul_pos (by omega) (by omega)) small
    (show C.Nonempty from card_pos.mp (by omega))
  rw [count] at size
  apply (relationMaximum_isGreatest r n d ⟨a, mem_Ico.mpr ⟨lo, ar⟩, first⟩).2
  refine ⟨R, ?_, size⟩
  intro l nd all
  have len : l.length = r := by
    rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
  by_cases early : C ⊆ (l.take b).toFinset
  · have le : (l.take b).toFinset.card ≤ b := by
      rw [List.toFinset_card_of_nodup (show (l.take b).Nodup from nd.take), List.length_take]
      exact min_le_left _ _
    have peq : p = b := le_antisymm (count.ge.trans ((card_le_card early).trans le)) bp
    let y := l[a]'(by omega)
    have split : C = insert y (l.take a).toFinset := by
      rw [eq_of_subset_of_card_le early (by omega), ab,
        List.take_succ_eq_append_getElem (by omega)]
      rw [List.toFinset_append, show [y].toFinset = {y} by simp, union_singleton]
    have yc : y ∈ C := by rw [split]; exact mem_insert_self _ _
    have known : C.erase y ⊆ (l.take a).toFinset := by
      intro i hi
      obtain ⟨ne, ic⟩ := mem_erase.mp hi
      rw [split] at ic
      exact (mem_insert.mp ic).resolve_left ne
    refine ⟨a, a+1, lo, by omega, by rw [Fintype.card_fin]; omega, first, y,
      List.getElem?_eq_getElem (by omega), ?_⟩
    have cost := (peak_mono R known y).trans ((narrow _ yc).trans (short peq))
    simpa [blockProduct] using Finset.sup_le_iff.mp cost
  obtain ⟨y, yc, late⟩ := not_subset.mp early
  have tail : y ∈ l.drop b := by
    have hit : y ∈ l := List.mem_toFinset.mp (by rw [all]; exact mem_univ _)
    rw [← List.take_append_drop b l, List.mem_append] at hit
    exact hit.resolve_left (fun h => late (List.mem_toFinset.mpr h))
  obtain ⟨k, entry⟩ := List.mem_iff_getElem?.mp tail
  rw [List.getElem?_drop] at entry
  have lt := (List.getElem?_eq_some_iff.mp entry).choose
  have high : b+k+1 ≤ r := by omega
  have both : d a * d b = blockProduct d a (b+1) := by
    rw [blockProduct, prod_Ico_succ_top (by omega : a ≤ b), ab]
    simp
  have lower : d a * d b ≤ blockProduct d a (b+k+1) := by
    rw [both]
    exact (Nat.le_mul_of_pos_right _ (blockProduct_pos pos (by omega : 1 ≤ b+1) high)).trans_eq
      (prod_Ico_consecutive d (by omega) (by omega))
  refine ⟨a, b+k+1, lo, by omega, by simpa using high, first, y, entry, ?_⟩
  exact Finset.sup_le_iff.mp ((wide _ _ yc).trans lower)

/-- For D = d a · d b ≤ n the maximum over relations is exact. -/
theorem relation_exact (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : b = a+1)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (rank : 2*b < r) (fit : d a * d b ≤ n) :
    relationMaximum r n d = max (n^(r-b-1) * (d a * d b)^(b+1))
      (n^(r-b) * (d a * d b)^(b-1) * d a) := by
  apply le_antisymm (relation_upper n pos ab active rank)
  apply max_le
  · have first := marked_lower pos ab active fit (p := b+1) (by omega) (by omega)
      le_rfl (by omega)
    rwa [← Nat.sub_sub, Nat.add_sub_cancel, Nat.mul_assoc, ← pow_succ] at first
  exact marked_lower pos ab active fit le_rfl (by omega)
    (Nat.le_mul_of_pos_right _ ((active b).mp (by simp)).2.2.le) (fun _ => le_rfl)

/-- The two-sided comparison uses the rank factors of the finite reduction. -/
theorem star_bounds (room : r ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : b = a+1)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (rank : 2*b < r) (fit : d a * d b ≤ n) :
    let M := max (n^(r-b-1) * (d a * d b)^(b+1)) (n^(r-b) * (d a * d b)^(b-1) * d a)
    starMaximum r n d ≤ upperFactor r * M ∧ M ≤ realizationFactor r * starMaximum r n d := by
  obtain ⟨lo, hi, split⟩ := (active a).mp (by simp)
  have bounds := maxima_reduction r n d room pos ⟨a, mem_Ico.mpr ⟨lo, hi⟩, split⟩
  rwa [relation_exact pos ab active rank fit] at bounds

end Stars.Nested
