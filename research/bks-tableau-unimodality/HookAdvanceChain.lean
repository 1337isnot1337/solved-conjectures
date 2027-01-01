import HookGaps

/-!
# Consecutive blocks of matching scores

After matching the common interior with score t, X and Y are the
positive gains from the two endpoints separately. The increments T
are the positive nongap offsets above t, up to D = n - t.
-/

namespace HookAudit.Gaps
open Finset

structure SpanData (G T X Y : Finset ℕ) (N D : ℕ) : Prop where
  size : 3 ≤ N ∧ N ≤ D
  last : D ∈ T
  prev : D-1 ∈ T
  range : ∀ z ∈ T, 0 < z ∧ z ≤ D
  count : T.card ≤ X.card + Y.card + if N ∈ G then 0 else 1
  left : ∀ x ∈ X, x ∈ T ∧ x < N ∧ x+2 ≤ D
  right : ∀ y ∈ Y, y ∈ T ∧ y < N ∧ y+2 ≤ D
  joint : ∀ x ∈ X, ∀ y ∈ Y, x+y ≠ N ∧ x+y ≤ D
  second : ∀ x ∈ X, ∀ y ∈ Y, x-1 ∈ X → y-1 ∈ Y → 2*(x+y) ≤ D+N+2
  corner : N ∉ G → N ∈ T
  missed : ∀ x ∈ X, ∀ y ∈ Y, x+y ∉ T →
    N ∈ T ∧ N ∈ G ∧ x+y < N ∧ N-(x+y) ∉ G ∧
    (∀ j ∈ Y, j ≠ y → x+j ∈ T) ∧ (∀ i ∈ X, i ≠ x → i+y ∈ T)
  step : ∀ k, k ∉ G → ∀ i ∈ T, i+k ≤ D → i+k ∈ T

variable {G T X Y : Finset ℕ} {N D u : ℕ}

theorem SpanData.reverse (a : SpanData G T X Y N D) : SpanData G T Y X N D := by
  refine ⟨a.size,a.last,a.prev,a.range,by rw [add_comm Y.card]; exact a.count,
    a.right,a.left,fun y hy x hx => ?_,fun y hy x hx py px => ?_,a.corner,?_,a.step⟩
  · rw [add_comm y]
    exact a.joint x hx y hy
  · rw [add_comm y]
    exact a.second x hx y hy px py
  intro y hy x hx
  rw [add_comm y]
  intro no
  obtain ⟨b,c,d,e,f,g⟩ := a.missed x hx y hy no
  exact ⟨b,c,d,e,fun i hi he => by rw [add_comm]; exact g i hi he,
    fun j hj he => by rw [add_comm]; exact f j hj he⟩

theorem SpanData.nonempty (a : SpanData G T X Y N D) : X.Nonempty := by
  have h := a.size
  have l : insert D (insert (D-1) Y) ⊆ T := insert_subset_iff.mpr ⟨a.last,
    insert_subset_iff.mpr ⟨a.prev,fun j hj => (a.right j hj).1⟩⟩
  have s := card_le_card l
  rw [card_insert_of_notMem,card_insert_of_notMem] at s
  · have c := a.count
    apply card_pos.mp
    split at c <;> omega
  · intro hy
    have := (a.right _ hy).2.2
    omega
  simp only [mem_insert]
  rintro (e|hy)
  · omega
  have := (a.right _ hy).2.2
  omega

/-- Starting with the first block X, take as much of the shifted
second block as possible. A displaced edge can lose at most one
value. The additional value N then takes its place. -/
theorem SpanData.chain (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (z : ℕ) (hz : z ∈ T) (hne : z ≠ N) :
    z ∈ X ∨ ∃ j ∈ Y, z = u+j := by
  let B := Y.filter fun j => u+j ∈ T
  let R := B.image (fun j => u+j)
  have size : R.card = B.card := card_image_of_injOn fun _ _ _ _ h => Nat.add_left_cancel h
  have sep : Disjoint X R := by
    apply disjoint_left.mpr
    intro i hi h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := top _ hi
    have := (a.range _ (a.right _ (mem_filter.mp hj).1).1).1
    omega
  have sub : X ∪ R ⊆ T := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (a.left i h).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hj).2
  have no : N ∉ X ∪ R := by
    intro h
    rcases mem_union.mp h with k|k
    · exact lt_irrefl N (a.left N k).2.1
    obtain ⟨j,hj,e⟩ := mem_image.mp k
    exact (a.joint u hu j (mem_filter.mp hj).1).1 e
  have bound := a.count
  have get (h : N ∈ T) (c : T.card ≤ X.card + B.card + 1) : z ∈ X ∪ R := by
    have eq : insert N (X ∪ R) = T := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨h,sub⟩) (by rw [card_insert_of_notMem no,
        card_union_of_disjoint sep,size]; exact c)
    exact (mem_insert.mp (eq.symm ▸ hz)).resolve_left hne
  have cover : z ∈ X ∪ R := by
    by_cases bad : ∃ j ∈ Y, u+j ∉ T
    · obtain ⟨j,hj,e⟩ := bad
      obtain ⟨h,k,_,_,add,_⟩ := a.missed u hu j hj e
      rw [ite_eq_left k] at bound
      have l : Y.erase j ⊆ B := by
        intro i hi
        obtain ⟨ne,m⟩ := mem_erase.mp hi
        exact mem_filter.mpr ⟨m,add i m ne⟩
      have s := card_le_card l
      rw [card_erase_of_mem hj] at s
      exact get h (by omega)
    have same : B = Y := filter_eq_self.mpr fun j hj => by
      by_contra e
      exact bad ⟨j,hj,e⟩
    by_cases p : N ∈ G
    · rw [ite_eq_left p] at bound
      have eq := eq_of_subset_of_card_le sub (by
        rw [card_union_of_disjoint sep,size,same]
        omega)
      rwa [eq]
    rw [ite_eq_right p] at bound
    exact get (a.corner p) (by rwa [same])
  rcases mem_union.mp cover with e|e
  · exact Or.inl e
  obtain ⟨j,hj,rfl⟩ := mem_image.mp e
  exact Or.inr ⟨j,(mem_filter.mp hj).1,rfl⟩

theorem SpanData.prefix (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (z : ℕ) (hz : z ∈ T) (low : z ≤ u) : z ∈ X := by
  have := (a.left u hu).2.1
  rcases a.chain hu top z hz (by omega) with h|⟨j,hj,rfl⟩
  · exact h
  have := (a.range j (a.right j hj).1).1
  omega

end HookAudit.Gaps
