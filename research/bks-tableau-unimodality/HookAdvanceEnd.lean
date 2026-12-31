import HookAdvanceChain

/-!
# Maximal gains and the longest hook

If the two last scores are attained, the residual size before
adjoining the two boundary lines is at most one. A cyclic shift
by the length of a displaced edge then forces the longest hook.
-/

namespace HookAudit.Gaps
open Finset

variable {G T X Y : Finset ℕ} {N D u v : ℕ}

theorem SpanData.late (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) {z : ℕ} (hz : z ∈ T) (ne : z ≠ N)
    (big : u < z) : z-u ∈ Y := by
  rcases a.chain hu top z hz ne with h|⟨j,hj,rfl⟩
  · exact (big.not_ge (top z h)).elim
  simpa using hj

theorem SpanData.ends (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (high : ∀ i ∈ Y, i ≤ v) :
    (D = N ∧ u+v+1 = N) ∨ (D = N+1 ∧ u+v = D) := by
  obtain ⟨size,lo⟩ := a.size
  have ub := (a.left u hu).2.2
  have vb := (a.right v hv).2.2
  obtain ⟨ne,le⟩ := a.joint u hu v hv
  by_cases eq : D = N
  · have := high _ (a.late hu top a.prev (by omega) (by omega))
    omega
  have sum := high _ (a.late hu top a.last eq (by omega))
  by_contra neg
  have wide : D > N+1 := by omega
  have up := a.reverse.late hv high a.prev (by omega) (by omega)
  have vp := a.late hu top a.prev (by omega) (by omega)
  rw [show D-1-v = u-1 by omega] at up
  rw [show D-1-u = v-1 by omega] at vp
  have : u-1+v ≠ N := (a.joint _ up v hv).1
  have : u-1+(v-1) ≠ N := (a.joint _ up _ vp).1
  have := a.second _ hu _ hv up vp
  omega

private theorem crowded (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (present : N ∈ T) (absent : N ∈ G) :
    ∃ b ∈ Y, u+b ∉ T := by
  by_contra! good
  let R := Y.image (fun j => u+j)
  have size : R.card = Y.card := card_image_of_injOn fun _ _ _ _ h => Nat.add_left_cancel h
  have sep : Disjoint X R := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := top _ hz
    have := (a.range _ (a.right _ hj).1).1
    omega
  have sub : insert N (X ∪ R) ⊆ T := by
    refine insert_subset_iff.mpr ⟨present,?_⟩
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact (a.left i h).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact good j hj
  have no : N ∉ X ∪ R := by
    intro h
    rcases mem_union.mp h with k|k
    · exact lt_irrefl N (a.left N k).2.1
    obtain ⟨j,hj,e⟩ := mem_image.mp k
    exact (a.joint u hu j hj).1 e
  have b := card_le_card sub
  rw [card_insert_of_notMem no,card_union_of_disjoint sep,size] at b
  have c := a.count
  rw [ite_eq_left absent] at c
  omega

/-- Addition of the displaced length k, reduced to [1,u], maps X
injectively into X. A preimage of b contradicts the missing sum. -/
private theorem shift (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (high : ∀ i ∈ Y, i ≤ v)
    (wide : v ≤ u) : N ∉ G := by
  have e := a.ends hu top hv high
  have p : N ∈ T := by
    rcases e with h|h
    · rw [← h.1]
      exact a.last
    simpa [h.1] using a.prev
  intro m
  obtain ⟨b,hb,no⟩ := crowded a hu top p m
  obtain ⟨_,_,lt,ok,other,_⟩ := a.missed u hu b hb no
  let k := N-(u+b)
  have kp : 0 < k := by unfold k; omega
  have bp := (a.range _ (a.right _ hb).1).1
  have bu : b ≤ u := (high _ hb).trans wide
  have ku : u+k < N ∧ k ≤ u := by unfold k; omega
  let f := fun i : ℕ => if i+k ≤ u then i+k else i+k-u
  have image : X.image f ⊆ X := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have l := top i hi
    have up := a.size.2
    have nx := a.step k ok i (a.left i hi).1 (by omega)
    unfold f
    split
    · exact a.prefix hu top _ nx (by omega)
    have h := a.late hu top nx (by omega) (by omega)
    exact a.prefix hu top _ (a.right _ h).1 (by omega)
  have inj : Set.InjOn f ↑X := by
    intro i hi j hj eq
    have := top i hi
    have := top j hj
    have := (a.range _ (a.left _ hi).1).1
    have := (a.range _ (a.left _ hj).1).1
    unfold f at eq
    split at eq <;> split at eq <;> omega
  have same := eq_of_subset_of_card_le image (card_image_of_injOn inj).ge
  have mem : b ∈ X.image f := by
    rw [same]
    exact a.prefix hu top b (a.right b hb).1 bu
  obtain ⟨i,hi,eq⟩ := mem_image.mp mem
  have step := a.step k ok
  have low := a.size.2
  unfold f at eq
  split at eq
  · have h := a.reverse.prefix hv high i (a.left i hi).1 (by have := high _ hb; omega)
    have r := step _ (other i h (by omega)) (by omega)
    exact no (by rwa [show u+b = u+i+k by omega])
  have r := step i (a.left i hi).1 (by omega)
  exact no (by rwa [show u+b = i+k by omega])

theorem SpanData.longest (a : SpanData G T X Y N D) (hu : u ∈ X)
    (top : ∀ i ∈ X, i ≤ u) (hv : v ∈ Y) (high : ∀ i ∈ Y, i ≤ v) : N ∉ G := by
  rcases le_total v u with h|h
  · exact shift a hu top hv high h
  exact shift a.reverse hv high hu top h

end HookAudit.Gaps
