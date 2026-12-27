import GPPathComponentUpper
import GPExtraClique

/-!
# An induced path with only the two attachments outside

At a missing capacity the set just before the crossing has at least
four vertices. It includes the first vertex of the path, which sees
both attachments. Absence of an induced three-vertex path forces the
attachments to be adjacent. They can now be prepended to the path.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {X : Finset V}
    {s : V → ℕ} {t : ℕ} {p q : V}

omit [Fintype V] in
private theorem prepend_vertex (ord : PathOrder U X s) (out : p ∉ X)
    (first : ∀ z ∈ X, s z = 0 → U p z) :
    PathOrder U (insert p X) (fun x => if x = p then 0 else s x + 1) := by
  have size := card_insert_of_notMem out
  have diff {x} (hx : x ∈ X) : x ≠ p := fun e => out (e ▸ hx)
  constructor
  · intro u hu
    rcases mem_insert.mp hu with rfl | h
    · simp [size]
    simp [diff h, size, ord.lt _ h]
  · intro i hi
    cases i with
    | zero => exact ⟨p, mem_insert_self .., by simp⟩
    | succ j =>
      obtain ⟨u, hu, pos⟩ := ord.onto j (by omega)
      exact ⟨u, mem_insert_of_mem hu, by simp [diff hu, pos]⟩
  · intro u hu v hv eq
    rcases mem_insert.mp hu with rfl | a <;> rcases mem_insert.mp hv with rfl | b
    · rfl
    · simp [diff b] at eq
    · simp [diff a] at eq
    exact ord.inj _ a _ b (by simpa [diff a, diff b] using eq)
  intro u hu v hv step
  rcases mem_insert.mp hv with rfl | b
  · simp at step
  rcases mem_insert.mp hu with rfl | a
  · exact first _ b (by simp [diff b] at step; omega)
  exact ord.next _ a _ b (by simpa [diff a, diff b] using step)

/-- When there are no other exterior vertices, the first crossing is
a clique plus one vertex at an end of a Hamilton path. -/
theorem path_component_pair (m : MissingDegree U t) (ord : PathOrder U X s)
    (induced : ∀ z ∈ X, ∀ v ∈ X, U z v → s z + 1 = s v ∨ s v + 1 = s z)
    (pq : p ≠ q) (px : p ∉ X) (qx : q ∉ X) (outside : univ \ X = {p,q})
    (first : ∀ z ∈ X, s z = 0 → U z p ∧ U z q) : False := by
  have low := m.low
  have lo : cap U (univ \ X) < t := by
    have := capacity_le_card U (univ \ X)
    rw [outside, card_pair pq] at this
    rw [outside]
    omega
  obtain ⟨j, small, eq, no⟩ := path_component_crossing m ord induced lo
  obtain ⟨x, hx, pos⟩ := ord.onto j (by omega)
  let H := pathPrefix X s (j+1)
  have hsize : t ≤ H.card := eq.symm.trans_le (capacity_le_card U _)
  have xH : x ∈ H := mem_pathPrefix.mpr (.inr (by omega))
  have erase : pathPrefix X s j = H.erase x := pathPrefix_erase ord hx pos
  have nonzero : 0 < j := by
    have := card_erase_add_one xH
    rw [← erase] at this
    by_contra! h
    rw [show j = 0 by omega, show pathPrefix X s 0 = univ \ X by
      simp [pathPrefix, before], outside, card_pair pq] at this
    omega
  obtain ⟨z, hz, zero⟩ := ord.onto 0 (by omega)
  have both := first z hz zero
  have edge : U p q := by
    by_contra absent
    exact no ⟨p, mem_pathPrefix.mpr (.inl px), z, mem_pathPrefix.mpr (.inr (by omega)),
      q, mem_pathPrefix.mpr (.inl qx), (m.sym _ _).mp both.1, both.2, pq, absent⟩
  have cover : insert q (insert p X) = univ := by
    apply eq_univ_of_forall
    intro v
    by_cases hv : v ∈ X
    · exact mem_insert_of_mem (mem_insert_of_mem hv)
    have h : v ∈ univ \ X := mem_sdiff.mpr ⟨mem_univ _, hv⟩
    rw [outside, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl <;> simp
  have path := prepend_vertex ord px (fun a ha e => (m.sym _ _).mp (first a ha e).1)
  let r (v : V) := if v = q then 0 else (if v = p then 0 else s v + 1) + 1
  have span : PathOrder U univ r := by
    rw [← cover]
    refine prepend_vertex path (by simp [pq.symm, qx]) ?_
    intro v _ zero
    have vp : v = p := by split at zero <;> first | assumption | omega
    exact vp.symm ▸ (m.sym _ _).mp edge
  have identify (k : ℕ) : pathPrefix X s k = front r (k+2) := by
    ext v
    rw [mem_pathPrefix, mem_front]
    by_cases h : v ∈ X
    · have vp : v ≠ p := fun e => px (e ▸ h)
      have vq : v ≠ q := fun e => qx (e ▸ h)
      simp [h, r, vp, vq]
    have hv : v ∈ univ \ X := mem_sdiff.mpr ⟨mem_univ _, h⟩
    rw [outside, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [r, h, pq]
  have room : j+1+2 ≤ Fintype.card V := by
    have h := card_sdiff_of_subset (subset_univ X)
    rw [outside, card_pair pq, card_univ] at h
    omega
  have tail : HasPath U (pathPrefix X s j) := by
    rw [identify]
    exact ⟨_, front_order span _ (by omega)⟩
  have clique := (clique_or_path m.sym tail).resolve_right no
  rw [erase] at clique
  have comparable := clique_add_transitive U m.sym m.loopless _ clique x (notMem_erase x H)
  rw [insert_erase xH] at comparable
  apply m.miss
  refine suffix_comparability_band U m.sym m.loopless (reverse_order m.sym span) H ?_
    comparable t (by omega) hsize
  intro u
  have lt := span.lt u (mem_univ _)
  rw [card_univ] at lt
  rw [show H = front r (j+1+2) from identify _, card_front span _ room, mem_front]
  unfold reverseRank
  omega

end GPInterval.Rank.Pair
