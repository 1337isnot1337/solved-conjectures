import GrekosDensityDefs

/-! The terminal partial grid. Missing labels may spoil a line in every direction.
A present label spoils only directions whose marks occur in its representation.
The line repair adapts the argument of GrekosGrowthGrid to this one surviving grid. -/

namespace GrekosDensity
open GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums gval gval_update gF card_filter_le_of_not_mem mem_sums_diff)
open Pointwise

/-- An obstruction in every line of direction `i` covers the entire grid when its
`i`-th coordinate can be replaced by an arbitrary value. -/
private theorem direction_count {m : ℕ} (i : Fin (d m)) (B : Finset (Grid m))
    (h : ∀ w : Grid m, ∃ r, Function.update w i r ∈ B) :
    G m ≤ (m+1) * B.card := by
  have hs : Set.SurjOn (fun p : Grid m × Fin (m+1) => Function.update p.1 i p.2)
      ↑(B ×ˢ (Finset.univ : Finset (Fin (m+1)))) ↑(Finset.univ : Finset (Grid m)) := by
    intro w _
    obtain ⟨r, hr⟩ := h w
    refine ⟨(Function.update w i r, w i), ?_, ?_⟩
    · simp [hr]
    · simp
  have hb := Finset.card_le_card_of_surjOn _ hs
  rw [Finset.card_product, Finset.card_univ, card_grid, Finset.card_univ, Fintype.card_fin,
    Nat.mul_comm] at hb
  exact hb

/-- Find a complete line free of its own mark. The summation counts labels,
even when different grid points happen to have the same group value. -/
theorem clear_line {m : ℕ} (hm : 2 ≤ m) (M : Finset (Grid m))
    (hcost : P m * (G m - M.card) ≤ (m*d m)*((m-1)*G m))
    (used : Grid m → Finset (Fin (d m))) (hused : ∀ w ∈ M, (used w).card ≤ m-1) :
    ∃ (i : Fin (d m)) (w : Grid m), ∀ r : Fin (m+1),
      Function.update w i r ∈ M ∧ i ∉ used (Function.update w i r) := by
  by_contra! hno
  have hcount : ∀ i, G m ≤ (m+1) * ((G m - M.card) +
      (M.filter (fun w => i ∈ used w)).card) := by
    intro i
    let bad := Mᶜ ∪ M.filter (fun w => i ∈ used w)
    have h : ∀ w : Grid m, ∃ r, Function.update w i r ∈ bad := by
      intro w
      obtain ⟨r, hr⟩ := hno i w
      refine ⟨r, Finset.mem_union.mpr ?_⟩
      by_cases hw : Function.update w i r ∈ M
      · exact Or.inr (Finset.mem_filter.mpr ⟨hw, hr hw⟩)
      exact Or.inl (Finset.mem_compl.mpr hw)
    apply (direction_count i bad h).trans
    apply Nat.mul_le_mul_left
    have hu := Finset.card_union_le Mᶜ (M.filter (fun w => i ∈ used w))
    rwa [Finset.card_compl, card_grid] at hu
  have hs : ∑ i, (M.filter (fun w => i ∈ used w)).card = ∑ w ∈ M, (used w).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have hmG : M.card ≤ G m := (Finset.card_le_univ M).trans_eq (card_grid m)
  have hu : ∑ w ∈ M, (used w).card ≤ (m-1) * G m := by
    have h := Finset.sum_le_card_nsmul M (fun w => (used w).card) (m-1) hused
    rw [smul_eq_mul, Nat.mul_comm] at h
    exact h.trans (Nat.mul_le_mul_left _ hmG)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcount i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hs] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at ht
  have hk : 0 < G m := Nat.pow_pos (Nat.succ_pos _)
  have hlt := line_count hm hk (M := G m - M.card)
    (hcost.trans_eq (Nat.mul_assoc _ _ _).symm)
  exact (Nat.not_le_of_lt hlt) (ht.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _)))

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m : ℕ}
  {pool guard : Finset H} {T A : Set H}

/-- The final omission cannot persist if all multiplicities through `m` can be repaired. -/
private theorem repair_contradiction (hyp : Hyp T A m pool) {c : H} (hc : Bad T A m c)
    (s : H) (hrepair : ∀ j ≤ m, s + j • c ∈ Sums (A \ {c}) (m+j)) : False := by
  obtain ⟨n, hn, hout, hmiss⟩ := hc.omit
    ((hyp.translate s).union (Set.finite_singleton (s + (m+1) • c)))
  have hns : n - s ∈ Sums A (m+1) := by
    by_contra h
    exact hout (Or.inl ⟨hn, h⟩)
  obtain ⟨r, hcard, hrA, hsum⟩ := hns
  let j := Multiset.count c r
  let q := r.filter (fun x => x ≠ c)
  have hsplit : Multiset.replicate j c + q = r := by
    rw [← Multiset.filter_eq' r c]
    exact Multiset.filter_add_not (· = c) r
  have hcq : j + q.card = m+1 := by
    have h := congrArg Multiset.card hsplit
    rwa [Multiset.card_add, Multiset.card_replicate, hcard] at h
  have hsq : j • c + q.sum = n - s := by
    have h := congrArg Multiset.sum hsplit
    rwa [Multiset.sum_add, Multiset.sum_replicate, hsum] at h
  have hj : j ≤ m := by
    by_contra! h
    have hz : q = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [hz, Multiset.sum_zero, add_zero, show j = m+1 by omega] at hsq
    apply hout
    right
    rw [Set.mem_singleton_iff, hsq]
    abel
  have hq : q.sum ∈ Sums (A \ {c}) q.card :=
    mem_sums_diff rfl (fun x hx => hrA x (Multiset.mem_of_mem_filter hx))
      (fun _ hx => (Multiset.mem_filter.mp hx).2)
  have hp := hrepair j hj
  rw [← GrekosGroupOrders.nsmul_eq_sums] at hq hp
  have hall := Set.add_mem_add hq hp
  rw [← add_smul, show q.card + (m+j) = 2*m+1 by omega, GrekosGroupOrders.nsmul_eq_sums,
    show q.sum + (s + j • c) = n by rw [← sub_add_cancel n s, ← hsq]; abel] at hall
  exact hmiss hall

/-- A translate of the grid with at most the specified loss cannot have all its
remaining entries represented outside the sums of marks in the guard. -/
theorem grid_contradiction (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (a : Fin (d m) → H) (ha : Function.Injective a) (haC : ∀ i, Bad T A m (a i))
    (hag : ∀ i, a i ∈ guard) (e : H) (he : e ∈ A) (hne : ∀ i, e ≠ a i)
    (z : H) (M : Finset (Grid m))
    (hcost : P m * (G m - M.card) ≤ (m*d m)*((m-1)*G m))
    (hrep : ∀ w ∈ M, z + gval m a e w ∈ Sums A m ∧
      z + gval m a e w ∉ Sums (↑guard : Set H) m) : False := by
  have hgood : ∀ w ∈ M, z + gval m a e w ∈ Sums A m := fun w hw => (hrep w hw).1
  choose! ρ hρ using hgood
  let used (w : Grid m) := Finset.univ.filter (fun i => a i ∈ ρ w)
  have hused : ∀ w ∈ M, (used w).card ≤ m-1 := by
    intro w hw
    obtain ⟨hc, -, hs⟩ := hρ w hw
    have hsmall := card_filter_le_of_not_mem (U := guard) hc (by rw [hs]; exact (hrep w hw).2)
    have hsub : (used w).image a ⊆ ((ρ w).filter (· ∈ guard)).toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, hag i⟩)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ ha] at hcard
    exact hcard.trans ((Multiset.toFinset_card_le _).trans hsmall)
  obtain ⟨i, w, hline⟩ := clear_line hm M hcost used hused
  apply repair_contradiction hyp (haC i) (z + gval m a e (Function.update w i (Fin.last m)))
  intro j hj
  let r : Fin (m+1) := ⟨m-j, by omega⟩
  obtain ⟨hr, hfree⟩ := hline r
  obtain ⟨hc, hA, hs⟩ := hρ (Function.update w i r) hr
  have hz := mem_sums_diff (c := a i) hc hA (by
    rintro _ hx rfl
    exact hfree (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩))
  rw [hs, ← GrekosGroupOrders.nsmul_eq_sums] at hz
  have he' : e ∈ A \ {a i} := ⟨he, hne i⟩
  rw [← GrekosGroupOrders.nsmul_eq_sums, add_smul]
  convert Set.add_mem_add hz (Set.nsmul_mem_nsmul (n := j) he') using 1
  rw [gval_update, gval_update]
  simp only [gF, Fin.val_last, r, Nat.sub_self, zero_smul, add_zero,
    show m - (m-j) = j by omega]
  rw [show m • a i = (m-j) • a i + j • a i by rw [← add_nsmul, Nat.sub_add_cancel hj]]
  abel

end GrekosDensity
