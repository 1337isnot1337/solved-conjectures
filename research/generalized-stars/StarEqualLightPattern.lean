import StarEqualNonadj
import StarEqualOverlap
import StarEqualCentre
import StarEqualPaired
import StarElevenBound

/-! # Reconstruction when no point lies in eight members

Find two high points that never occur together. Their neighbourhoods
recover the two centre triples and the four middle points. Equality
ensures that all the recovered cliques are in the original family.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {E H : Finset (Finset A)} {V : Finset A}

/-- An extremal family already contains every four-clique of its shadow. -/
theorem Setup.complete (s : Setup E H V) (eq : E.card = rounded V.card 6 4) :
    E = cliques H 2 4 := by
  have inside (T) (ht : T ∈ cliques H 2 4) : T ⊆ V := by
    have four := cliques_uniform H 2 4 T ht
    intro x hx
    obtain ⟨U, xu, ut, three⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx)
      (by simp : ({x} : Finset A).card ≤ 3) (by omega)
    exact s.host_inside _ ((mem_filter.mp ht).2
      (mem_powersetCard.mpr ⟨ut, three⟩)) (singleton_subset_iff.mp xu)
  apply eq_of_subset_of_card_le s.sub
  rw [eq]
  exact delete_bound (trim s.degree Subset.rfl inside) stopped_bound

/-- At ten points and clique degree at most seven the extremal family
is given by the two partitions of the common four-set. -/
theorem light_pattern (s : Setup E H V) (ten : V.card = 10) (count : E.card = 16)
    (light : ∀ x ∈ V, linkDegree E {x} ≤ 7)
    (high : ∀ x ∈ V, 7 ≤ linkDegree E {x} → linkDegree H {x} = 11 ∧ (nbr E x).card = 6) :
    ∃ L R W M N P Q P' Q', Paired V L R W M N P Q P' Q' ∧
      E = sideFamily L W M P Q ∪ sideFamily R W N P' Q' := by
  obtain ⟨x, hx, z, hz, dx, dz, ne, apart⟩ := Light.exists_nonadj s ten count light high
  obtain ⟨ex, nx⟩ := high x hx dx.ge
  obtain ⟨ez, nz⟩ := high z hz dz.ge
  obtain ⟨tx, tz, _, _⟩ := Light.overlap s ten count light hx hz ne.symm apart
    dx dz ex ez nx nz
  let W := nbr E x ∩ nbr E z
  let L := insert x (nbr E x \ W)
  let R := insert z (nbr E z \ W)
  obtain ⟨lc, lw, M, P, Q, ml, mm, pw, pp, qw, qq, pq, hl, _⟩ := centre s tx
  obtain ⟨rc, rw', N, P', Q', nr, nn, pw', pp', qw', qq', pq', hr, _⟩ := centre s tz
  have l : Side L W M P Q := ⟨lc, lw, ml, mm, pw, pp, qw, qq, pq⟩
  have r : Side R W N P' Q' := ⟨rc, rw', nr, nn, pw', pp', qw', qq', pq'⟩
  have dis : Disjoint L R := by
    have rev : x ∉ nbr E z := by
      intro h
      obtain ⟨_, T, ht, zt, xt⟩ := mem_nbr.mp h
      exact apart (mem_nbr.mpr ⟨ne, T, ht, xt, zt⟩)
    refine disjoint_left.mpr ?_
    intro y hy hz'
    rcases mem_insert.mp hy with rfl | a
    · exact rev (mem_sdiff.mp ((mem_insert.mp hz').resolve_left ne.symm)).1
    rcases mem_insert.mp hz' with rfl | b
    · exact apart (mem_sdiff.mp a).1
    exact (mem_sdiff.mp a).2 (mem_inter.mpr ⟨(mem_sdiff.mp a).1, (mem_sdiff.mp b).1⟩)
  have four : W.card = 4 := tx.four
  have cover : L ∪ R ∪ W = V := by
    have a : L ⊆ V := insert_subset hx (sdiff_subset.trans (s.nbr_subset x))
    have b : R ⊆ V := insert_subset hz (sdiff_subset.trans (s.nbr_subset z))
    apply eq_of_subset_of_card_le (union_subset (union_subset a b)
      (inter_subset_left.trans (s.nbr_subset x)))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨l.apart, r.apart⟩),
      card_union_of_disjoint dis, l.three, r.three, four, ten]
  have p := paired s cover dis four l r hl hr
  have eq := s.complete (by rw [count, ten]; decide)
  refine ⟨L, R, W, M, N, P, Q, P', Q', p, Eq.symm ?_⟩
  apply eq_of_subset_of_card_le
  · rw [eq]
    exact union_subset hl hr
  rw [p.data.2.2, count]

end Stars.Eleven
