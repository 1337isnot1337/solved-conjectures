import GrekosDensityDefs

/-! A complete line with representations avoiding its own mark contradicts the
corresponding omission. Consequently the surviving labels must expand under
one-step changes of individual coordinates. The repair adapts GrekosGrowthGrid. -/

namespace GrekosDensity
open GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums gval gval_update gF card_filter_le_of_not_mem mem_sums_diff)
open Pointwise

/-- If a line through a present label never meets the outer boundary, then all of
its points are present. Move to zero first and then along the full coordinate. -/
private theorem whole_line {m : ℕ} {M : Finset (Grid m)} {w : Grid m} (hw : w ∈ M)
    (i : Fin (d m)) (h : ∀ r, Function.update w i r ∉ neighbors M \ M) :
    ∀ r, Function.update w i r ∈ M := by
  let p (r : Fin (m+1)) := Function.update w i r ∈ M
  have step (r s : Fin (m+1)) (hr : p r) (hrs : r.val ≤ s.val + 1)
      (hsr : s.val ≤ r.val + 1) : p s := by
    by_contra hs
    apply h s
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hs⟩
    refine ⟨Function.update w i r, hr, Or.inr ⟨i, s, Function.update_idem _ _ _, ?_, ?_⟩⟩
    · simpa only [Function.update_self] using hrs
    · simpa only [Function.update_self] using hsr
  have down : ∀ r, p r → p 0 := by
    intro r
    induction r using Fin.induction with
    | zero => exact id
    | succ r ih =>
      intro hnext
      exact ih (step r.succ r.castSucc hnext (by simp) (by simp; omega))
  have start : p (w i) := by simpa only [p, Function.update_eq_self] using hw
  exact Fin.induction (motive := p) (down _ start) fun r hr =>
    step r.castSucc r.succ hr (by simp; omega) (by simp)

/-- An obstruction on every line meeting M in direction i covers M when the
i-th coordinate of the obstruction is allowed to vary. -/
private theorem direction_count {m : ℕ} (i : Fin (d m)) (M B : Finset (Grid m))
    (h : ∀ w ∈ M, ∃ r, Function.update w i r ∈ B) :
    M.card ≤ (m+1) * B.card := by
  have hs : Set.SurjOn (fun p : Grid m × Fin (m+1) => Function.update p.1 i p.2)
      ↑(B ×ˢ (Finset.univ : Finset (Fin (m+1)))) ↑M := by
    intro w hw
    obtain ⟨r, hr⟩ := h w hw
    refine ⟨(Function.update w i r, w i), ?_, ?_⟩
    · simp [hr]
    · simp
  have hb := Finset.card_le_card_of_surjOn _ hs
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] at hb
  exact hb

/-- If the label set does not expand, it contains a line free of its own mark.
The counts use labels, even if group values at different labels coincide. -/
theorem clear_line {m : ℕ} (hm : 2 ≤ m) (M : Finset (Grid m))
    (hsmall : ¬ gain m * M.card ≤ P m * (neighbors M).card)
    (used : Grid m → Finset (Fin (d m))) (hused : ∀ w ∈ M, (used w).card ≤ m-1) :
    ∃ (i : Fin (d m)) (w : Grid m), ∀ r : Fin (m+1),
      Function.update w i r ∈ M ∧ i ∉ used (Function.update w i r) := by
  by_contra! hno
  let boundary := neighbors M \ M
  have hsub : M ⊆ neighbors M := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, Or.inl rfl⟩
  have hsum : boundary.card + M.card = (neighbors M).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  -- Count the boundary itself on the left. A mixed line meets M in at most m points.
  have hcount : ∀ i, (neighbors M).card ≤ (m+1) * (boundary.card +
      (M.filter (fun w => i ∈ used w)).card) := by
    intro i
    let bad := boundary ∪ M.filter (fun w => i ∈ used w)
    have h : ∀ w ∈ neighbors M, ∃ r, Function.update w i r ∈ bad := by
      intro w hw'
      by_cases hw : w ∈ M
      case neg =>
        refine ⟨w i, ?_⟩
        rw [Function.update_eq_self]
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hw', hw⟩)
      by_cases hhit : ∃ r, Function.update w i r ∈ boundary
      · obtain ⟨r, hr⟩ := hhit
        exact ⟨r, Finset.mem_union_left _ hr⟩
      obtain ⟨r, hr⟩ := hno i w
      have hmem := whole_line hw i (not_exists.mp hhit) r
      exact ⟨r, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, hr hmem⟩)⟩
    exact (direction_count i (neighbors M) bad h).trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))
  have hs : ∑ i, (M.filter (fun w => i ∈ used w)).card = ∑ w ∈ M, (used w).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp
  have hu := Finset.sum_le_card_nsmul M (fun w => (used w).card) (m-1) hused
  rw [smul_eq_mul, Nat.mul_comm] at hu
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hcount i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hs] at ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at ht
  have hlines : d m * (neighbors M).card ≤ (m+1) * (d m * boundary.card + (m-1) * M.card) :=
    ht.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hu _))
  have houter : width m * ((m-1)*M.card) ≤ m * (d m*boundary.card) := by
    rw [← hsum] at hlines
    unfold d at hlines ⊢
    nlinarith only [hlines]
  have lower : (m-1)*M.card ≤ b m*(d m*boundary.card) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < m)
    calc
      _ ≤ (b m*width m)*((m-1)*M.card) :=
        Nat.mul_le_mul_right _ (width_bounds m).1
      _ ≤ m*(b m*(d m*boundary.card)) := by
        rw [mul_assoc, mul_left_comm m]
        exact Nat.mul_le_mul_left _ houter
  apply hsmall
  rw [← hsum, gain, P]
  nlinarith only [Nat.mul_le_mul_left (2*b m+3) lower]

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

/-- The closed one-step neighborhood of the surviving labels expands by a factor
of at least `gain m / P m`. Otherwise a clear line repairs an omitted sum. -/
theorem grid_expansion (hm : 2 ≤ m) (hyp : Hyp T A m pool)
    (a : Fin (d m) → H) (ha : Function.Injective a) (haC : ∀ i, Bad T A m (a i))
    (hag : ∀ i, a i ∈ guard) (e : H) (he : e ∈ A) (hne : ∀ i, e ≠ a i)
    (z : H) (M : Finset (Grid m))
    (hrep : ∀ w ∈ M, z + gval m a e w ∈ Sums A m ∧
      z + gval m a e w ∉ Sums (↑guard : Set H) m) :
    gain m * M.card ≤ P m * (neighbors M).card := by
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
  by_contra hsmall
  obtain ⟨i, w, hline⟩ := clear_line hm M hsmall used hused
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
