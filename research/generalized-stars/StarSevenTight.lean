import StarFourLocal

/-!
# A fourth clique forces three through the same point onto five vertices

If the first three cliques share x and a and use at least six points,
then at least four triples through x also contain a. The three
distinct triples obtained by removing a use all the remaining room.
-/

namespace Stars
open Finset
variable {A : Type*} [DecidableEq A] [Fintype A] {H : Finset (Finset A)}
    {F G K T : Finset A} {x a : A}

omit [Fintype A] in
private theorem erase_ne (af : a ∈ F) (ag : a ∈ G) (fg : F ≠ G) :
    F.erase a ≠ G.erase a := by
  intro eq
  exact fg (by rw [← insert_erase af, eq, insert_erase ag])

/-- Four four-cliques through a point leave at most five vertices
in the union of any three that share a second point. -/
theorem seven_tight (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ 7)
    (u : x ∈ F) (v : x ∈ G) (w : x ∈ K) (z : x ∈ T)
    (f : F ∈ cliques H 2 4) (g : G ∈ cliques H 2 4) (k : K ∈ cliques H 2 4)
    (t : T ∈ cliques H 2 4) (fg : F ≠ G) (fk : F ≠ K) (gk : G ≠ K)
    (ft : F ≠ T) (gt : G ≠ T) (kt : K ≠ T) (core : 2 ≤ (F ∩ G ∩ K).card) :
    (F ∪ G ∪ K).card ≤ 5 := by
  by_contra! large
  obtain ⟨a, ha, ax⟩ := exists_mem_ne core x
  obtain ⟨ay, ak⟩ := mem_inter.mp ha
  obtain ⟨af, ag⟩ := mem_inter.mp ay
  let U := F ∪ G ∪ K
  let W := U \ {x,a}
  let B := H.filter ({x} ⊆ ·)
  let L := B.filter (a ∈ ·)
  let Q := B.filter (a ∉ ·)
  have many : 4 ≤ W.card := by
    have pair : ({x,a} : Finset A) ⊆ U :=
      (insert_subset u (singleton_subset_iff.mpr af)).trans
        (subset_union_left.trans subset_union_left)
    unfold W
    rw [card_sdiff_of_subset pair, card_pair ax.symm]
    unfold U
    omega
  have lower : W.card ≤ L.card := by
    apply card_le_card_of_injOn (fun y => {y,x,a})
    · intro y hy
      obtain ⟨yu, out⟩ := mem_sdiff.mp hy
      have hsize : ({y,x,a} : Finset A).card = 3 := by
        rw [card_insert_of_notMem out, card_pair ax.symm]
      have edge (Y) (e : Y ∈ cliques H 2 4) (yx : y ∈ Y) (xx : x ∈ Y) (ae : a ∈ Y) :
          ({y,x,a} : Finset A) ∈ H :=
        (mem_filter.mp e).2 (mem_powersetCard.mpr
          ⟨insert_subset yx (insert_subset xx (singleton_subset_iff.mpr ae)), hsize⟩)
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, by simp⟩, by simp⟩
      rcases mem_union.mp yu with yf | yk
      · exact (mem_union.mp yf).elim (fun h => edge F f h u af) (fun h => edge G g h v ag)
      exact edge K k yk w ak
    · intro y hy r _ eq
      have out := (mem_sdiff.mp hy).2
      change ({y,x,a} : Finset A) = {r,x,a} at eq
      have yy : y ∈ ({r,x,a} : Finset A) := by rw [← eq]; exact mem_insert_self _ _
      exact (mem_insert.mp yy).resolve_right out
  have small : Q.card ≤ 3 := by
    have split : L.card + Q.card = B.card :=
      card_filter_add_card_filter_not (s := B) (fun R => a ∈ R)
    have cap : B.card ≤ 7 := degree {x} (card_singleton x)
    omega
  have erase (Y) (e : Y ∈ cliques H 2 4) (xy : x ∈ Y) (ay : a ∈ Y) : Y.erase a ∈ Q := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp e).2 (mem_powersetCard.mpr
      ⟨erase_subset a Y, ?_⟩), singleton_subset_iff.mpr (mem_erase.mpr ⟨ax.symm, xy⟩)⟩,
      notMem_erase _ _⟩
    rw [card_erase_of_mem ay, cliques_uniform _ _ _ _ e]
  have ef := erase F f u af
  have eg := erase G g v ag
  have ek := erase K k w ak
  by_cases h : a ∈ T
  · have inc : ({F.erase a, G.erase a, K.erase a, T.erase a} : Finset (Finset A)) ⊆ Q :=
      insert_subset ef (insert_subset eg (insert_subset ek (singleton_subset_iff.mpr (erase T t z h))))
    have card : ({F.erase a, G.erase a, K.erase a, T.erase a} : Finset (Finset A)).card = 4 :=
      card_eq_four.mpr ⟨_, _, _, _, erase_ne af ag fg, erase_ne af ak fk, erase_ne af h ft,
        erase_ne ag ak gk, erase_ne ag h gt, erase_ne ak h kt, rfl⟩
    have count := card_le_card inc
    omega
  have inc : through x T ⊆ Q := by
    intro R hr
    obtain ⟨rt, rx⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp t).2 rt, rx⟩,
      fun ar => h ((mem_powersetCard.mp rt).1 ar)⟩
  have eq : through x T = Q := eq_of_subset_of_card_le inc (by
    rw [through_count z, cliques_uniform _ _ _ _ t]
    exact small)
  have sub (Y : Finset A) (ay : a ∈ Y) (hy : Y.erase a ∈ Q) : Y ⊆ insert a T := by
    rw [← eq] at hy
    have yt := (mem_powersetCard.mp (mem_filter.mp hy).1).1
    exact (insert_erase ay).symm.subset.trans (insert_subset_insert a yt)
  have bound := card_le_card (union_subset (union_subset (sub _ af ef) (sub _ ag eg)) (sub _ ak ek))
  have le := card_insert_le a T
  rw [cliques_uniform _ _ _ _ t] at le
  omega

end Stars
