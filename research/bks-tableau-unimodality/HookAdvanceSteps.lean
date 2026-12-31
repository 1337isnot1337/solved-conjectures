import HookAdvanceParity

/-!
# Common step for the full equality problem

Use the shortest positive distance down from the maximum of X
to another element or zero. It is a common step on both sides.
-/

namespace HookAudit.Gaps
open Finset

variable {G T X Y : Finset ℕ} {N D u v m : ℕ}

private theorem closest (up : 0 < u) :
    ∃ m, 0 < m ∧ m ≤ u ∧ u-m ∈ insert 0 X ∧
      ∀ i ∈ X, i < u → m+i ≤ u := by
  let Z := (insert 0 X).filter fun i => i < u
  have h : Z.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self _ _,up⟩⟩
  let k := Z.max' h
  obtain ⟨p,l⟩ := mem_filter.mp (show k ∈ Z from max'_mem _ _)
  refine ⟨u-k,by omega,by omega,by rwa [Nat.sub_sub_self l.le],?_⟩
  intro i hi lt
  have : i ≤ k := le_max' Z i (mem_filter.mpr ⟨mem_insert_of_mem hi,lt⟩)
  omega

private theorem offset (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (high : ∀ i ∈ Y, i ≤ v)
    (fromU : u-m ∈ insert 0 X) (j) (hj : j ∈ Y) :
    u-m+j ∈ T ∧ u-m+j ≠ N := by
  rcases mem_insert.mp fromU with h|h
  · rw [h,zero_add]
    exact ⟨(a.right _ hj).1,(a.right _ hj).2.1.ne⟩
  exact ⟨a.add (a.longest hu top hv high) h hj,(a.joint _ h _ hj).1⟩

private theorem down (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (high : ∀ i ∈ Y, i ≤ v)
    (mu : m ≤ u) (fromU : u-m ∈ insert 0 X) (j) (hj : j ∈ Y) (lt : m < j) :
    j-m ∈ Y := by
  obtain ⟨h,k⟩ := offset a hu top hv high fromU j hj
  have y := a.late hu top h k (by omega)
  rwa [show j-m = u-m+j-u by omega]

private theorem divide (p : 0 < m) (low : ∀ j ∈ Y, m ≤ j)
    (pred : ∀ j ∈ Y, m < j → j-m ∈ Y) : ∀ j ∈ Y, m ∣ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases (low j hj).eq_or_lt with e|e
    · exact e ▸ dvd_refl m
    have h := dvd_add (ih _ (show j-m < j by omega) (pred j hj e)) (dvd_refl m)
    rwa [Nat.sub_add_cancel e.le] at h

theorem SpanData.common (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (high : ∀ i ∈ Y, i ≤ v) :
    ∃ m, 0 < m ∧ m ∈ T ∧ m ∣ u ∧ m ∣ v ∧
      ∀ i ∈ T, i ≠ N → m ∣ i := by
  obtain ⟨m,p,mu,x,near⟩ := closest (X := X) (a.range _ (a.left u hu).1).1
  have low (j) (hj : j ∈ Y) : m ≤ j := by
    by_contra! lt
    have pos := (a.range _ (a.right _ hj).1).1
    have z := (offset a hu top hv high x j hj).1
    have i := a.prefix hu top _ z (by omega)
    have := near _ i (by omega)
    omega
  have mv := low _ hv
  have ystep := down a hu top hv high mu x
  have y : v-m ∈ insert 0 Y := by
    rcases mv.eq_or_lt with eq|lt
    · exact mem_insert.mpr (Or.inl (by omega))
    exact mem_insert_of_mem (ystep v hv lt)
  have xstep := down a.reverse hv high hu top mv y
  have allX := divide p (Y := X) (by
    intro i hi
    by_contra! h
    exact h.not_ge (low _ (a.reverse.prefix hv high i (a.left i hi).1 (by omega)))) xstep
  have allY := divide p low ystep
  have mm : m ∈ T := by
    have least : Y.min' a.reverse.nonempty ∈ Y := min'_mem _ _
    have h := low _ least
    rcases h.eq_or_lt with e|e
    · exact e.symm ▸ (a.right _ least).1
    have := min'_le Y _ (ystep _ least e)
    omega
  refine ⟨m,p,mm,allX u hu,allY v hv,?_⟩
  intro i hi ne
  rcases a.chain hu top i hi ne with h|⟨j,hj,rfl⟩
  · exact allX i h
  exact dvd_add (allX _ hu) (allY _ hj)

end HookAudit.Gaps
