import Conjectures.IntersectingFamilyDegree.Deficit

/-!
# Shifting towards the set of large degrees

A counterexample can be replaced by one that is stable under exchanging a point outside `T` for a
point of `T`.
-/

open Finset

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α]

/-- The exchange of `x` for `y` in one member, if this gives a new set. -/
def exch (F : Finset (Finset α)) (x y : α) (K : Finset α) : Finset α :=
  if x ∈ K ∧ y ∉ K ∧ insert y (K.erase x) ∉ F then insert y (K.erase x) else K

lemma exch_injOn (F : Finset (Finset α)) (x y : α) : Set.InjOn (exch F x y) F := by
  intro K hK K' hK' h
  rw [mem_coe] at hK hK'
  rw [exch, exch] at h
  split_ifs at h with h1 h2 h2
  · have e : ∀ L : Finset α, x ∈ L → y ∉ L → insert x ((insert y (L.erase x)).erase y) = L := by
      intro L hx hy
      rw [erase_insert (fun hh => hy (mem_erase.1 hh).2), insert_erase hx]
    rw [← e K h1.1 h1.2.1, h, e K' h2.1 h2.2.1]
  · exact absurd (h ▸ hK') h1.2.2
  · exact absurd (h ▸ hK) h2.2.2
  · exact h

lemma card_exch {F : Finset (Finset α)} {x y : α} (K : Finset α) : #(exch F x y K) = #K := by
  rw [exch]
  split_ifs with h
  · rw [card_insert_of_notMem (fun hh => h.2.1 (mem_erase.1 hh).2), card_erase_of_mem h.1]
    have := card_pos.2 ⟨x, h.1⟩
    omega
  · rfl

lemma exch_intersecting {F : Finset (Finset α)} (hF : (F : Set (Finset α)).Intersecting) (x y : α) :
    ((F.image (exch F x y) : Finset (Finset α)) : Set (Finset α)).Intersecting := by
  -- a changed and an unchanged member
  have key : ∀ A ∈ F, ∀ B ∈ F, x ∈ A → y ∉ A → insert y (A.erase x) ∉ F →
      ¬ (x ∈ B ∧ y ∉ B ∧ insert y (B.erase x) ∉ F) → ¬ Disjoint (insert y (A.erase x)) B := by
    intro A hA B hB hxA hyA _ hBn hd
    rw [disjoint_left] at hd
    have hyB : y ∉ B := hd (mem_insert_self _ _)
    have hAB : ∀ z ∈ A, z ∈ B → z = x := by
      intro z hz hzB
      by_contra hzx
      exact hd (mem_insert_of_mem (mem_erase.2 ⟨hzx, hz⟩)) hzB
    have hxB : x ∈ B := by
      by_contra hxB
      refine hF (mem_coe.2 hA) (mem_coe.2 hB) (disjoint_left.2 fun z hz hzB => ?_)
      exact hxB (hAB z hz hzB ▸ hzB)
    have hB' : insert y (B.erase x) ∈ F := by
      by_contra hh; exact hBn ⟨hxB, hyB, hh⟩
    refine hF (mem_coe.2 hA) (mem_coe.2 hB') (disjoint_left.2 fun z hz hzB => ?_)
    rcases mem_insert.1 hzB with rfl | hzB
    · exact hyA hz
    · exact (mem_erase.1 hzB).1 (hAB z hz (mem_erase.1 hzB).2)
  intro A' hA' B' hB'
  obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 hA')
  obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hB')
  rw [exch, exch]
  split_ifs with h1 h2 h2
  · exact fun hd => disjoint_left.1 hd (mem_insert_self y _) (mem_insert_self y _)
  · exact key A hA B hB h1.1 h1.2.1 h1.2.2 h2
  · exact fun hd => key B hB A hA h2.1 h2.2.1 h2.2.2 h1 hd.symm
  · exact hF (mem_coe.2 hA) (mem_coe.2 hB)

lemma mem_exch_of_mem {F : Finset (Finset α)} {x y : α} {K : Finset α} {z : α} (hzx : z ≠ x)
    (hz : z ∈ K) : z ∈ exch F x y K := by
  rw [exch]
  split_ifs
  · exact mem_insert_of_mem (mem_erase.2 ⟨hzx, hz⟩)
  · exact hz

lemma degree_exch (F : Finset (Finset α)) {x y z : α} (hzx : z ≠ x) :
    degree F z ≤ degree (F.image (exch F x y)) z := by
  rw [degree, degree]
  refine card_le_card_of_injOn (exch F x y) (fun K hK => ?_)
    ((exch_injOn F x y).mono (by exact_mod_cast filter_subset _ _))
  rw [mem_coe, mem_filter] at hK ⊢
  exact ⟨mem_image_of_mem _ hK.1, mem_exch_of_mem hzx hK.2⟩

variable [Fintype α]

/-- A family that contains every set obtained from a member by exchanging points outside `T` for
points of `T`. -/
def Stable (F : Finset (Finset α)) (T : Finset α) : Prop :=
  ∀ K ∈ F, ∀ x ∈ K, x ∉ T → ∀ y ∈ T, y ∉ K → insert y (K.erase x) ∈ F

/-- A counterexample can be made stable. -/
theorem Counterexample.exists_stable {F : Finset (Finset α)} {T : Finset α} {k : ℕ}
    (h : Counterexample F T k) : ∃ F', Counterexample F' T k ∧ Stable F' T := by
  classical
  obtain ⟨F', hF', hmax⟩ := exists_max_image
    ((univ : Finset (Finset (Finset α))).filter fun F' => Counterexample F' T k)
    (fun F' => ∑ K ∈ F', #(K ∩ T)) ⟨F, mem_filter.2 ⟨mem_univ _, h⟩⟩
  have hc := (mem_filter.1 hF').2
  refine ⟨F', hc, fun K hK x hx hxT y hy hyK => ?_⟩
  by_contra hh
  have hc' : Counterexample (F'.image (exch F' x y)) T k := by
    refine ⟨fun L hL => ?_, exch_intersecting hc.inter x y, hc.card_T, fun i hi => ?_⟩
    · obtain ⟨L', hL', rfl⟩ := mem_image.1 hL
      exact mem_powersetCard.2 ⟨subset_univ _, by rw [card_exch, hc.mem_card hL']⟩
    · exact (hc.large i hi).trans_le (degree_exch F' fun hix => hxT (hix ▸ hi))
  have h1 := hmax _ (mem_filter.2 ⟨mem_univ _, hc'⟩)
  rw [sum_image (exch_injOn F' x y)] at h1
  refine absurd h1 (not_le.2 (sum_lt_sum (fun L _ => ?_) ⟨K, hK, ?_⟩))
  · refine card_le_card fun z hz => ?_
    rw [mem_inter] at hz ⊢
    exact ⟨mem_exch_of_mem (fun hzx => hxT (hzx ▸ hz.2)) hz.1, hz.2⟩
  · refine card_lt_card ⟨fun z hz => ?_, fun hs => ?_⟩
    · rw [mem_inter] at hz ⊢
      exact ⟨mem_exch_of_mem (fun hzx => hxT (hzx ▸ hz.2)) hz.1, hz.2⟩
    · have : y ∈ exch F' x y K ∩ T := by
        rw [exch, ite_eq_left ⟨hx, hyK, hh⟩]
        exact mem_inter.2 ⟨mem_insert_self _ _, hy⟩
      exact hyK (mem_inter.1 (hs this)).1

omit [Fintype α] in
/-- Several exchanges at once. -/
lemma Stable.exchange {F : Finset (Finset α)} {T : Finset α} (h : Stable F T) {E : Finset α} :
    ∀ {K D : Finset α}, K ∈ F → E ⊆ K → Disjoint E T → D ⊆ T → Disjoint D K → #D = #E →
      (K \ E) ∪ D ∈ F := by
  induction E using Finset.induction_on with
  | empty =>
    intro K D hK _ _ _ _ hc
    rw [card_empty, card_eq_zero] at hc
    simpa [hc] using hK
  | insert x E hx ih =>
    intro K D hK hE hET hD hDK hc
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #D)
    rw [disjoint_left] at hET hDK
    have hxK := hE (mem_insert_self _ _)
    have h1 := h K hK x hxK (hET (mem_insert_self _ _)) y (hD hy) (hDK hy)
    have h2 := ih (K := insert y (K.erase x)) (D := D.erase y) h1
      (fun z hz => mem_insert_of_mem (mem_erase.2
        ⟨fun hzx => hx (hzx ▸ hz), hE (mem_insert_of_mem hz)⟩))
      (disjoint_left.2 fun z hz => hET (mem_insert_of_mem hz)) ((erase_subset _ _).trans hD)
      (disjoint_left.2 fun z hz hz' => by
        rcases mem_insert.1 hz' with rfl | hz'
        · exact (mem_erase.1 hz).1 rfl
        · exact hDK (mem_erase.1 hz).2 (mem_erase.1 hz').2)
      (by rw [card_erase_of_mem hy]; omega)
    convert h2 using 1
    have hyE : y ∉ E := fun hh => hDK hy (hE (mem_insert_of_mem hh))
    ext z
    simp only [mem_union, mem_sdiff, mem_insert, mem_erase]
    by_cases hzy : z = y
    · subst hzy; simp [hy, hyE]
    · simp only [hzy, false_or, ne_eq, not_false_eq_true, true_and]; tauto

end IntersectingFamilyDegree
