import StarEqualCentreLink
import StarEqualCentreDegree

/-!
# A tight link determines eight cliques

Seven members through x determine the two middle pairs. Their
opposite triples include all four triples of D ∪ P, which gives
one more clique in the host, even for an arbitrary selected family.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)}
    {V W D P Q : Finset A} {x m : A}

private theorem restore_link {T : Finset A} (mem : T ∈ linkFamily E {x}) : insert x T ∈ E := by
  obtain ⟨Y, hy, rfl⟩ := mem_image.mp mem
  obtain ⟨edge, sub⟩ := mem_filter.mp hy
  rwa [sdiff_singleton_eq_erase, insert_erase (singleton_subset_iff.mp sub)]

/-- A triple in the union of two pairs missing one point of D
is the extension of P by the other point of D. -/
private theorem triple_in_pairs {T : Finset A} (sub : T ⊆ D ∪ P) (size : T.card = 3)
    (two : D.card = 2) (pp : P.card = 2) (apart : Disjoint D P)
    (xd : x ∈ D) (out : x ∉ T) : ∃ y ∈ D, T = insert y P := by
  obtain ⟨y, hy⟩ := card_eq_one.mp (show (D.erase x).card = 1 by
    rw [card_erase_of_mem xd, two])
  have yd : y ∈ D := (mem_erase.mp (show y ∈ D.erase x by rw [hy]; simp)).2
  refine ⟨y, yd, eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    rcases mem_union.mp (sub hz) with zd | zp
    · have zy : z ∈ D.erase x := mem_erase.mpr ⟨fun e => out (e ▸ hz), zd⟩
      rw [hy, mem_singleton] at zy
      exact mem_insert.mpr (.inl zy)
    exact mem_insert_of_mem zp
  rw [card_insert_of_notMem (disjoint_left.mp apart yd), pp, size]

variable [Fintype A]

private theorem eighth_clique (s : Setup E H V) (two : D.card = 2)
    (pp : P.card = 2) (apart : Disjoint D P)
    (all : ∀ p ∈ P, insert p D ∈ linkFamily E {x})
    (both : ∀ y ∈ D, insert y P ∈ linkFamily E {x}) :
    D ∪ P ∈ cliques H 2 4 := by
  have four : (D ∪ P).card = 4 := by rw [card_union_of_disjoint apart, two, pp]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, four⟩, ?_⟩
  intro T ht
  obtain ⟨sub, size⟩ := mem_powersetCard.mp ht
  obtain ⟨y, hy, out⟩ := exists_mem_notMem_of_card_lt_card (show T.card < (D ∪ P).card by omega)
  have mem : T ∈ linkFamily E {x} := by
    rcases mem_union.mp hy with yd | yp
    · obtain ⟨z, zd, rfl⟩ := triple_in_pairs sub size two pp apart yd out
      exact both z zd
    rw [union_comm] at sub
    obtain ⟨z, zp, rfl⟩ := triple_in_pairs sub size pp two apart.symm yp out
    exact all z zp
  exact (mem_filter.mp (s.sub (restore_link mem))).2
    (mem_powersetCard.mpr ⟨subset_insert .., size⟩)

private theorem side_cliques (s : Setup E H V) (two : D.card = 2)
    (apart : Disjoint D W) (pw : P ⊆ W) (pp : P.card = 2)
    (all : ∀ w ∈ W, insert w D ∈ linkFamily E {x})
    (both : ∀ y ∈ D, insert y P ∈ linkFamily E {x})
    (use : insert m Q ∈ linkFamily E {x}) :
    sideFamily (insert x D) W {x, m} P Q ⊆ cliques H 2 4 := by
  intro T ht
  rcases mem_union.mp ht with first | last
  · rcases mem_union.mp first with h | h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      rw [insert_comm]
      exact s.sub (restore_link (all w hw))
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    obtain ⟨sub, size⟩ := mem_powersetCard.mp he
    by_cases xe : x ∈ e
    · obtain ⟨y, ey⟩ := card_eq_one.mp (show (e.erase x).card = 1 by
        rw [card_erase_of_mem xe, size])
      have yd : y ∈ D := by
        have ye : y ∈ e.erase x := by rw [ey]; simp
        exact (subset_insert_iff.mp sub) ye
      rw [← insert_erase xe, ey, insert_union, singleton_union]
      exact s.sub (restore_link (both y yd))
    have ed : e = D := eq_of_subset_of_card_le
      (fun y hy => (mem_insert.mp (sub hy)).resolve_left (fun h => xe (h ▸ hy)))
      (by rw [two, size])
    rw [ed]
    exact eighth_clique s two pp (apart.mono_right pw) (fun p hp => all p (pw hp)) both
  obtain rfl := mem_singleton.mp last
  rw [insert_union, singleton_union]
  exact s.sub (restore_link use)

/-- A tight point determines one three-point centre, a marked pair within
it and two distinct pairs of middle points. The host contains the eight
specified cliques and supplies their contributions at each middle point. -/
theorem centre (s : Setup E H V) (t : Light.Tight E H x W) :
    let C := insert x (nbr E x \ W)
    C.card = 3 ∧ Disjoint C W ∧
      ∃ M P Q : Finset A, M ⊆ C ∧ M.card = 2 ∧ P ⊆ W ∧ P.card = 2 ∧
        Q ⊆ W ∧ Q.card = 2 ∧ P ≠ Q ∧ sideFamily C W M P Q ⊆ cliques H 2 4 ∧
        (sideFamily C W M P Q).card = 8 ∧
        ∀ w ∈ W, 3 + (if w ∈ P then 3 else 0) + (if w ∈ Q then 2 else 0) ≤
          linkDegree (H.filter fun T => ¬ Disjoint T C ∧ T ⊆ C ∪ W) {w} := by
  intro C
  obtain ⟨two, apart, all, P, Q, pw, pp, qw, qq, ne, both, m, md, use⟩ :=
    Centre.tight_link s t
  have out : x ∉ nbr E x := fun h => (mem_nbr.mp h).1 rfl
  have three : C.card = 3 := by
    unfold C
    rw [card_insert_of_notMem (fun h => out (mem_sdiff.mp h).1), two]
  have dis : Disjoint C W := by
    refine disjoint_left.mpr ?_
    intro y hy hw
    rcases mem_insert.mp hy with rfl | yd
    · exact out (t.sub hw)
    exact (mem_sdiff.mp yd).2 hw
  have mark : ({x,m} : Finset A) ⊆ C := insert_subset (mem_insert_self ..)
    (singleton_subset_iff.mpr (mem_insert_of_mem md))
  have pair : ({x,m} : Finset A).card = 2 :=
    card_pair (mem_nbr.mp (mem_sdiff.mp md).1).1.symm
  have incl := side_cliques s two apart pw pp all both use
  exact ⟨three, dis, {x,m}, P, Q, mark, pair, pw, pp, qw, qq, ne, incl,
    sideFamily_card three t.four dis mark pair pw pp qw qq ne,
    sideFamily_degree three dis mark pair pw pp qw qq ne incl⟩

end Stars.Eleven
