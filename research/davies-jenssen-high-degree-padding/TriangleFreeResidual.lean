import TriangleFreeThinning

/-!
# Vertex and edge counts in the residual graph

The contribution at a vertex is exact by triangle-freeness. At an edge
we can ignore edges between the two outer sets of neighbours.
-/

open Finset SimpleGraph

namespace TriangleFreeIndependenceRatio.Thinning
noncomputable section

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

open Classical in
def closed (G : SimpleGraph V) (v : V) : Finset V :=
  univ.filter fun w => w = v ∨ G.Adj v w

lemma mem_closed {u v : V} : u ∈ closed G v ↔ u = v ∨ G.Adj v u := by
  classical
  simp [closed]

lemma closed_avoid {K : Finset V} {v : V} :
    Disjoint K (closed G v) ↔ v ∈ avail G K := by
  rw [Finset.disjoint_left, mem_avail]
  simp only [mem_closed]
  constructor
  · exact fun h => ⟨fun hv => h hv (.inl rfl), fun _ hw e => h hw (.inr e)⟩
  · rintro ⟨hv, h⟩ w hw (rfl | e)
    · exact hv hw
    · exact h w hw e

lemma vertex_ways (hG : G.CliqueFree 3) {K : Finset V} {v : V} (hv : v ∈ avail G K) :
    ways G (avail G K ∩ closed G v) = x + z ^ (nbr G K v).card := by
  have hset : choices G (avail G K ∩ closed G v) =
      insert ({v} : Finset V) (nbr G K v).powerset := by
    ext T
    simp only [mem_choices, mem_insert, mem_powerset, mem_indepSets]
    constructor
    · rintro ⟨hs, hi⟩
      by_cases ht : v ∈ T
      · left
        refine eq_singleton_iff_unique_mem.mpr ⟨ht, fun u hu => ?_⟩
        exact (mem_closed.mp (mem_inter.mp (hs hu)).2).resolve_right (hi v ht u hu)
      · right
        intro u hu
        obtain ⟨h, e⟩ := mem_inter.mp (hs hu)
        exact mem_nbr.mpr ⟨h, (mem_closed.mp e).resolve_left (by rintro rfl; exact ht hu)⟩
    · rintro (rfl | hs)
      · simp [hv, mem_closed]
      · have hn := fun u (hu : u ∈ T) => mem_nbr.mp (hs hu)
        refine ⟨fun u hu => mem_inter.mpr ⟨(hn u hu).1,
          mem_closed.mpr (.inr (hn u hu).2)⟩, ?_⟩
        intro u hu w hw e
        exact hG {v, u, w} (is3Clique_triple_iff.mpr ⟨(hn u hu).2, (hn w hw).2, e⟩)
  have hn : ({v} : Finset V) ∉ (nbr G K v).powerset := by
    simp [mem_nbr]
  rw [ways, hset, sum_insert hn, subset_sum, card_singleton, pow_one]
  rfl

omit [Fintype V] in
private lemma insert_weight {S : Finset V} {v : V} (h : v ∉ S) :
    ∑ T ∈ S.powerset.image (insert v), x ^ T.card = x * z ^ S.card := by
  have he : ∀ T ∈ S.powerset, v ∉ T := fun _ ht hv => h (mem_powerset.mp ht hv)
  have inj : Set.InjOn (insert v) (↑S.powerset : Set (Finset V)) := by
    intro A hA B hB e
    change insert v A = insert v B at e
    simpa [he A hA, he B hB] using congrArg (fun T : Finset V => T.erase v) e
  rw [sum_image inj, z, ← subset_sum, mul_sum]
  exact sum_congr rfl fun T hT => by rw [card_insert_of_notMem (he T hT), pow_succ', mul_comm x]

omit [Fintype V] in
private lemma weight_union (P Q : Finset (Finset V)) :
    ∑ T ∈ P ∪ Q, x ^ T.card ≤ (∑ T ∈ P, x ^ T.card) + ∑ T ∈ Q, x ^ T.card := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => pow_nonneg x_pos.le _)

def price (d : ℕ) : ℚ := (z ^ (d-1)) ^ 2 + 2*x*z ^ (d-1)

lemma edge_ways {K : Finset V} {u v : V} (hu : u ∈ avail G K)
    (hv : v ∈ avail G K) (e : G.Adj u v) :
    ways G (avail G K ∩ (closed G u ∪ closed G v)) ≤
      (price (nbr G K u).card + price (nbr G K v).card) / 2 := by
  let P := (nbr G K u).erase v
  let Q := (nbr G K v).erase u
  have hP : P.card = (nbr G K u).card - 1 :=
    card_erase_of_mem (mem_nbr.mpr ⟨hv, e⟩)
  have hQ : Q.card = (nbr G K v).card - 1 :=
    card_erase_of_mem (mem_nbr.mpr ⟨hu, e.symm⟩)
  let A := (P ∪ Q).powerset
  let B := Q.powerset.image (insert u)
  let C := P.powerset.image (insert v)
  have hs : choices G (avail G K ∩ (closed G u ∪ closed G v)) ⊆ A ∪ B ∪ C := by
    intro T hT
    obtain ⟨sub, hi⟩ := mem_choices.mp hT
    have ind := mem_indepSets.mp hi
    have mem (w : V) (hw : w ∈ T) :
        w ∈ avail G K ∧ ((w = u ∨ G.Adj u w) ∨ (w = v ∨ G.Adj v w)) := by
      simpa only [mem_inter, mem_union, mem_closed] using sub hw
    by_cases htu : u ∈ T
    · apply mem_union_left
      apply mem_union_right
      refine mem_image.mpr ⟨T.erase u, mem_powerset.mpr ?_, insert_erase htu⟩
      intro w hw
      obtain ⟨hne, h⟩ := mem_erase.mp hw
      obtain ⟨ha, hor⟩ := mem w h
      have hn : w ≠ v := by rintro rfl; exact ind u htu w h e
      exact mem_erase.mpr ⟨hne, mem_nbr.mpr ⟨ha,
        (hor.resolve_left (not_or.mpr ⟨hne, ind u htu w h⟩)).resolve_left hn⟩⟩
    by_cases htv : v ∈ T
    · apply mem_union_right
      refine mem_image.mpr ⟨T.erase v, mem_powerset.mpr ?_, insert_erase htv⟩
      intro w hw
      obtain ⟨hne, h⟩ := mem_erase.mp hw
      obtain ⟨ha, hor⟩ := mem w h
      have hn : w ≠ u := by rintro rfl; exact htu h
      exact mem_erase.mpr ⟨hne, mem_nbr.mpr ⟨ha,
        (hor.resolve_right (not_or.mpr ⟨hne, ind v htv w h⟩)).resolve_left hn⟩⟩
    apply mem_union_left
    apply mem_union_left
    refine mem_powerset.mpr fun w hw => ?_
    obtain ⟨ha, hor⟩ := mem w hw
    have hne : w ≠ u := by rintro rfl; exact htu hw
    have hne' : w ≠ v := by rintro rfl; exact htv hw
    rcases hor with h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨hne', mem_nbr.mpr ⟨ha, h.resolve_left hne⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne, mem_nbr.mpr ⟨ha, h.resolve_left hne'⟩⟩)
  have hA : ∑ T ∈ A, x ^ T.card ≤ z ^ P.card * z ^ Q.card := by
    unfold A
    rw [subset_sum, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num [x]) (card_union_le P Q)
  have hB : ∑ T ∈ B, x ^ T.card = x * z ^ Q.card := insert_weight (notMem_erase _ _)
  have hC : ∑ T ∈ C, x ^ T.card = x * z ^ P.card := insert_weight (notMem_erase _ _)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs fun T _ _ => pow_nonneg x_pos.le T.card)
  rw [price, price, ← hP, ← hQ]
  linarith only [weight_union (A ∪ B) C, weight_union A B, hA, hB, hC,
    sq_nonneg (z ^ P.card - z ^ Q.card)]

end
end TriangleFreeIndependenceRatio.Thinning
