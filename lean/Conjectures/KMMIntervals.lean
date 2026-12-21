import Conjectures.KMMPath

/-!
# The finite family of selected intervals

A bounded selected set is grouped according to the points of the opposite set
that separate its members. The resulting intervals are finitely many, and
their reciprocal weights have a sum that does not depend on their number.
-/

namespace KMM

open Set

variable {S₀ S₁ : Set ℝ} {D : ℝ}

/-- Two intervals, given by centers and radii, at distance at least `2D`. -/
def Apart (D : ℝ) (p q : ℝ × ℝ) : Prop :=
  p.1+p.2+2*D ≤ q.1-q.2 ∨ q.1+q.2+2*D ≤ p.1-p.2

/-- The members of the selected set not separated from `s`. -/
def cell (S₀ S₁ : Set ℝ) (s : ℝ) : Set ℝ := {t ∈ S₁ | ∀ q ∈ S₀, q ∉ uIcc s t}

/-- The center and radius of the hull of a cell. -/
noncomputable def hull (S₀ S₁ : Set ℝ) (s : ℝ) : ℝ × ℝ :=
  ((sInf (cell S₀ S₁ s)+sSup (cell S₀ S₁ s))/2, (sSup (cell S₀ S₁ s)-sInf (cell S₀ S₁ s))/2)

section Cells

variable (hD : 0 < D) (hg : ∀ s ∈ S₀, ∀ t ∈ S₁, D ≤ |s-t|) {a b : ℝ} (hb : S₁ ⊆ Icc a b)
include hD hg

omit hg hD in
theorem cell_trans {s t u : ℝ} (ht : t ∈ cell S₀ S₁ s) (hu : u ∈ cell S₀ S₁ t) :
    u ∈ cell S₀ S₁ s :=
  ⟨hu.1, fun q hq h => (uIcc_subset_uIcc_union_uIcc h).elim (ht.2 q hq) (hu.2 q hq)⟩

omit hg hD in
theorem cell_symm {s t : ℝ} (hs : s ∈ S₁) (ht : t ∈ cell S₀ S₁ s) : s ∈ cell S₀ S₁ t :=
  ⟨hs, fun q hq h => ht.2 q hq (by rwa [uIcc_comm])⟩

omit hg hD in
theorem cell_eq {s t : ℝ} (hs : s ∈ S₁) (ht : t ∈ cell S₀ S₁ s) : cell S₀ S₁ t = cell S₀ S₁ s :=
  Subset.antisymm (fun _ hu => cell_trans ht hu) fun _ hu => cell_trans (cell_symm hs ht) hu

theorem self_mem_cell {s : ℝ} (hs : s ∈ S₁) : s ∈ cell S₀ S₁ s := by
  refine ⟨hs, fun q hq h => ?_⟩
  have : q = s := by simpa using h
  have := hg q hq s hs
  simp_all; linarith

include hb

omit hb in
/-- A point of the opposite set is on one side of a cell, with a gap. -/
theorem opposite_side {s q : ℝ} (hs : s ∈ S₁) (hq : q ∈ S₀) :
    q+D ≤ sInf (cell S₀ S₁ s) ∨ sSup (cell S₀ S₁ s)+D ≤ q := by
  have hne : (cell S₀ S₁ s).Nonempty := ⟨s, self_mem_cell hD hg hs⟩
  have far {t : ℝ} (ht : t ∈ cell S₀ S₁ s) := hg q hq t ht.1
  rcases lt_or_ge q s with h | h
  · left
    refine le_csInf hne fun t ht => ?_
    have h1 : q < t := by
      by_contra hc
      push Not at hc
      exact ht.2 q hq (mem_uIcc.mpr (Or.inr ⟨hc, h.le⟩))
    have h2 := far ht
    rw [abs_of_neg (by linarith)] at h2
    linarith
  · right
    refine le_sub_iff_add_le.mp (csSup_le hne fun t ht => ?_)
    have h1 : t < q := by
      by_contra hc
      push Not at hc
      exact ht.2 q hq (mem_uIcc.mpr (Or.inl ⟨h, hc⟩))
    have h2 := far ht
    rw [abs_of_pos (by linarith)] at h2
    linarith

omit hD hg in
theorem cell_between {s t : ℝ} (ht : t ∈ cell S₀ S₁ s) :
    sInf (cell S₀ S₁ s) ≤ t ∧ t ≤ sSup (cell S₀ S₁ s) :=
  ⟨csInf_le ⟨a, fun _ hu => (hb hu.1).1⟩ ht, le_csSup ⟨b, fun _ hu => (hb hu.1).2⟩ ht⟩

/-- A selected point outside a cell is separated from its hull by `2D`. -/
theorem other_side {s t : ℝ} (hs : s ∈ S₁) (ht : t ∈ S₁) (h : t ∉ cell S₀ S₁ s) :
    t+2*D ≤ sInf (cell S₀ S₁ s) ∨ sSup (cell S₀ S₁ s)+2*D ≤ t := by
  have : ∃ q ∈ S₀, q ∈ uIcc s t := by
    by_contra hc
    push Not at hc
    exact h ⟨ht, hc⟩
  obtain ⟨q, hq, hqs⟩ := this
  have hss := cell_between hb (self_mem_cell hD hg hs)
  have hd := hg q hq t ht
  rcases mem_uIcc.mp hqs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases opposite_side hD hg hs hq with h3 | h3
    · linarith
    · right
      rw [abs_of_nonpos (by linarith)] at hd
      linarith
  · rcases opposite_side hD hg hs hq with h3 | h3
    · left
      rw [abs_of_nonneg (by linarith)] at hd
      linarith
    · linarith

theorem hull_isolated {s : ℝ} (hs : s ∈ S₁) :
    Isolated S₀ S₁ D (hull S₀ S₁ s).1 (hull S₀ S₁ s).2 := by
  have hss := cell_between hb (self_mem_cell hD hg hs)
  refine ⟨by simp only [hull]; linarith, fun q hq => ?_, fun t ht => ?_⟩
  · simp only [hull]
    rcases opposite_side hD hg hs hq with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  · simp only [hull]
    by_cases h : t ∈ cell S₀ S₁ s
    · left
      have := cell_between hb h
      rw [abs_le]; constructor <;> linarith
    · right
      rcases other_side hD hg hb hs ht h with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith

theorem hull_apart {s t : ℝ} (hs : s ∈ S₁) (ht : t ∈ S₁) (h : hull S₀ S₁ s ≠ hull S₀ S₁ t) :
    Apart D (hull S₀ S₁ s) (hull S₀ S₁ t) := by
  have hne (u : ℝ) (hu : u ∈ S₁) : (cell S₀ S₁ u).Nonempty := ⟨u, self_mem_cell hD hg hu⟩
  have hn : t ∉ cell S₀ S₁ s := fun hc => h (by simp only [hull, cell_eq hs hc])
  have key (u : ℝ) (hu : u ∈ cell S₀ S₁ t) : u ∉ cell S₀ S₁ s := fun hc =>
    hn (cell_trans hc (cell_symm ht hu))
  simp only [Apart, hull]
  rcases other_side hD hg hb hs ht hn with h1 | h1
  · right
    have : sSup (cell S₀ S₁ t) ≤ sInf (cell S₀ S₁ s)-2*D := by
      refine csSup_le (hne t ht) fun u hu => ?_
      rcases other_side hD hg hb hs hu.1 (key u hu) with h2 | h2
      · linarith
      · exfalso
        have hss := cell_between hb (self_mem_cell hD hg hs)
        have hsn : s ∉ cell S₀ S₁ t := fun hc => hn (cell_symm ht hc)
        have hut := cell_between hb hu
        have htt := cell_between hb (self_mem_cell hD hg ht)
        rcases other_side hD hg hb ht hs hsn with h3 | h3 <;> linarith
    linarith
  · left
    have : sSup (cell S₀ S₁ s)+2*D ≤ sInf (cell S₀ S₁ t) := by
      refine le_csInf (hne t ht) fun u hu => ?_
      rcases other_side hD hg hb hs hu.1 (key u hu) with h2 | h2
      · exfalso
        have hss := cell_between hb (self_mem_cell hD hg hs)
        have hsn : s ∉ cell S₀ S₁ t := fun hc => hn (cell_symm ht hc)
        have hut := cell_between hb hu
        have htt := cell_between hb (self_mem_cell hD hg ht)
        rcases other_side hD hg hb ht hs hsn with h3 | h3 <;> linarith
      · exact h2
    linarith

/-- Finitely many isolated intervals cover a bounded selected set. -/
theorem exists_intervals : ∃ J : Finset (ℝ × ℝ),
    (∀ p ∈ J, Isolated S₀ S₁ D p.1 p.2) ∧ (∀ s ∈ S₁, ∃ p ∈ J, |s-p.1| ≤ p.2) ∧
    (∀ p ∈ J, ∀ q ∈ J, p ≠ q → Apart D p q) := by
  have fin : (hull S₀ S₁ '' S₁).Finite := by
    refine Set.Finite.of_injOn (f := fun p : ℝ × ℝ => ⌊(p.1-p.2)/D⌋)
      (t := Icc ⌊a/D⌋ ⌊b/D⌋) ?_ ?_ (finite_Icc _ _)
    · rintro _ ⟨s, hs, rfl⟩
      have h1 := cell_between hb (self_mem_cell hD hg hs)
      have h2 : a ≤ sInf (cell S₀ S₁ s) :=
        le_csInf ⟨s, self_mem_cell hD hg hs⟩ fun u hu => (hb hu.1).1
      have h3 := (hb hs).2
      simp only [hull]
      constructor <;> refine Int.floor_le_floor ?_ <;> gcongr <;> linarith
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
      by_contra hc
      have hs' := (hull_isolated hD hg hb hs).nonneg
      have ht' := (hull_isolated hD hg hb ht).nonneg
      have hf := Int.abs_sub_lt_one_of_floor_eq_floor h
      rw [← sub_div, abs_div, abs_of_pos hD, div_lt_one hD, abs_lt] at hf
      rcases hull_apart hD hg hb hs ht hc with h1 | h1 <;> linarith [hf.1, hf.2]
  refine ⟨fin.toFinset, ?_, fun s hs => ⟨hull S₀ S₁ s, by simpa using ⟨s, hs, rfl⟩, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨s, hs, rfl⟩ := fin.mem_toFinset.mp hp
    exact hull_isolated hD hg hb hs
  · have := cell_between hb (self_mem_cell hD hg hs)
    simp only [hull]
    rw [abs_le]; constructor <;> linarith
  · intro p hp q hq hpq
    obtain ⟨s, hs, rfl⟩ := fin.mem_toFinset.mp hp
    obtain ⟨t, ht, rfl⟩ := fin.mem_toFinset.mp hq
    exact hull_apart hD hg hb hs ht hpq

end Cells

/-- Reciprocals of the ends of disjoint intervals telescope. -/
theorem telescope {ι : Type*} [DecidableEq ι] (J : Finset ι) (α β : ι → ℝ)
    (hab : ∀ i ∈ J, α i < β i)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → β i ≤ α j ∨ β j ≤ α i) :
    ∀ m : ℝ, 0 < m → (∀ i ∈ J, m ≤ α i) → ∑ i ∈ J, ((α i)⁻¹-(β i)⁻¹) ≤ m⁻¹ := by
  induction J using Finset.induction_on_min_value α with
  | empty => intro m hm _; simpa using hm.le
  | insert i J hi hmin ih =>
    intro m hm h
    have hi' := h i (Finset.mem_insert_self _ _)
    have hiab := hab i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi]
    have := ih (fun j hj => hab j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (β i) (by linarith) (fun j hj => by
        have hij : i ≠ j := fun e => hi (e ▸ hj)
        rcases hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hij with h1 | h1
        · exact h1
        · have h2 := hab j (Finset.mem_insert_of_mem hj)
          have h3 := hmin j hj
          linarith)
    have h4 : (α i)⁻¹ ≤ m⁻¹ := inv_anti₀ hm hi'
    linarith

/-- The reciprocal weights of all other intervals have a uniform bound. -/
theorem sum_inv_wt {J : Finset (ℝ × ℝ)} (hD : 1 < D) (hr : ∀ p ∈ J, 0 ≤ p.2)
    (hJ : ∀ p ∈ J, ∀ q ∈ J, p ≠ q → Apart D p q) {s : ℝ}
    (hs : ∀ p ∈ J, p.2+2*D ≤ |s-p.1|) :
    ∑ p ∈ J, (wt p.2 (|s-p.1|))⁻¹ ≤ (2*D-1)⁻¹ := by
  classical
  have half (K : Finset (ℝ × ℝ)) (hK : K ⊆ J) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
      (h : ∀ p ∈ K, |s-p.1| = σ*(p.1-s)) :
      ∑ p ∈ K, ((|s-p.1|-p.2-1)⁻¹-(|s-p.1|+p.2+1)⁻¹) ≤ (2*D-1)⁻¹ := by
    refine telescope K (fun p => |s-p.1|-p.2-1) (fun p => |s-p.1|+p.2+1) (fun p hp => ?_)
      (fun p hp q hq hpq => ?_) _ (by linarith) (fun p hp => ?_)
    · have := hr p (hK hp); linarith
    · simp only [h p hp, h q hq]
      rcases hσ with rfl | rfl <;> rcases hJ p (hK hp) q (hK hq) hpq with h1 | h1
      · left; linarith
      · right; linarith
      · right; linarith
      · left; linarith
    · have := hs p (hK hp); linarith
  have h1 := half (J.filter fun p => s ≤ p.1) (Finset.filter_subset _ _) 1 (Or.inl rfl)
    (fun p hp => by
      have := (Finset.mem_filter.mp hp).2
      rw [abs_of_nonpos (by linarith)]; ring)
  have h2 := half (J.filter fun p => ¬ s ≤ p.1) (Finset.filter_subset _ _) (-1) (Or.inr rfl)
    (fun p hp => by
      have := (Finset.mem_filter.mp hp).2
      push Not at this
      rw [abs_of_nonneg (by linarith)]; ring)
  have h3 : ∑ p ∈ J, (wt p.2 (|s-p.1|))⁻¹ ≤
      ∑ p ∈ J, 1/2*((|s-p.1|-p.2-1)⁻¹-(|s-p.1|+p.2+1)⁻¹) :=
    Finset.sum_le_sum fun p hp => inv_wt_le (hr p hp) (by linarith [hs p hp])
  have h4 := Finset.sum_filter_add_sum_filter_not J (fun p : ℝ × ℝ => s ≤ p.1)
    fun p => (|s-p.1|-p.2-1)⁻¹-(|s-p.1|+p.2+1)⁻¹
  rw [← Finset.mul_sum, ← h4] at h3
  linarith

end KMM
