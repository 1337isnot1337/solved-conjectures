import Conjectures.EvenPathPackings.Links

/-!
# The conjecture for paths of length at most eight (Theorem 2)
-/

namespace EvenPathPackings

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

/-- The constant `c_k` obtained in Theorem 2. -/
def pathConst (k : ℕ) : ℕ := 1 + 4 * k + endBound (2 * k)

/-- Theorem 2 for vertex lists. -/
theorem exists_pack [Fintype V] {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (G : SimpleGraph V) {d : ℕ}
    (hd : 1 ≤ d) (hG : DegenerateLE G d) :
    ∃ C : Finset (List V), Pack G (2 * k) C ∧
      (∀ l, PathList G (2 * k) l → ∃ l' ∈ C, ∃ e ∈ listEdges l, e ∈ listEdges l') ∧
      ∀ x, (C.filter fun l => l.head? = some x ∨ l.getLast? = some x).card ≤ pathConst k * d := by
  obtain ⟨f, hf, hout⟩ := exists_order hG
  have houtF : ∀ F ≤ G, ∀ v, (univ.filter fun w => F.Adj v w ∧ f v < f w).card ≤ d := by
    intro F hF v
    refine (card_le_card fun w hw => ?_).trans (hout v)
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _, hF h1, h2⟩
  set n := 2 * k with hn
  have hMn : n ≤ n * d := Nat.le_mul_of_pos_right _ hd
  -- stage 1
  obtain ⟨C₁, hC₁, hno₁, hcount₁⟩ := greedy f n (n * d) (by omega)
    (fun F l => ∀ x, Heavy F f (n * d) x → ¬ InEnd f x l) _ G le_rfl
  have hcount₁ := hcount₁ fun F l x hQ hx => Nat.not_lt.mp fun h => hQ x h hx
  set F := G.deleteEdges (packEdges C₁) with hF
  have hgood : NoGood F f (n * d) n := by
    intro l hl
    have := hno₁ l hl
    push Not at this
    exact this
  have hFG : F ≤ G := deleteEdges_le _
  -- stage 2
  obtain ⟨C₂, hC₂, hno₂, -⟩ := greedy f n (n * d) (by omega) (fun _ _ => True) _ F le_rfl
  have hcount₂ : ∀ x, (C₂.filter (InEnd f x)).card ≤ n * d + endBound n * d := by
    intro x
    by_cases hx : Heavy F f (n * d) x
    · refine le_trans ?_ (Nat.le_add_left _ _)
      by_cases hk : k = 1
      · -- for paths of length two there is no heavy vertex
        exfalso
        subst hk
        exact hgood.p2 (n := 0) hMn (l := [x]) ⟨.singleton _, List.nodup_singleton _, rfl⟩
          rfl rfl hx hx
      · exact card_bad_le (by omega) hd (houtF F hFG) hf hgood hC₂ hx
    · exact (hC₂.card_inEnd_le f x).trans ((Nat.not_lt.mp hx).trans (Nat.le_add_right _ _))
  have hC₂' : ∀ l ∈ C₂, PathList G n l ∧ ∀ e ∈ listEdges l, e ∉ packEdges C₁ :=
    fun l hl => pathList_deleteEdges.mp (hC₂.path l hl)
  have hpack : Pack G n (C₁ ∪ C₂) := by
    refine ⟨fun l hl => ?_, fun a ha b hb hab e hea heb => ?_⟩
    · rcases mem_union.mp hl with hl | hl
      · exact hC₁.path l hl
      · exact (hC₂' l hl).1
    · rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact hC₁.disj a ha b hb hab e hea heb
      · exact (hC₂' b hb).2 e heb ⟨a, ha, hea⟩
      · exact (hC₂' a ha).2 e hea ⟨b, hb, heb⟩
      · exact hC₂.disj a ha b hb hab e hea heb
  refine ⟨C₁ ∪ C₂, hpack, fun l hl => ?_, fun x => ?_⟩
  · by_contra hcon
    push Not at hcon
    refine hno₂ l (pathList_deleteEdges.mpr ⟨pathList_deleteEdges.mpr ⟨hl, ?_⟩, ?_⟩) trivial
    · rintro e he ⟨l', hl', he'⟩
      exact hcon l' (mem_union_left _ hl') e he he'
    · rintro e he ⟨l', hl', he'⟩
      exact hcon l' (mem_union_right _ hl') e he he'
  · -- a path that ends at `x` uses an edge directed out of `x` or into `x`
    set E := (C₁ ∪ C₂).filter fun l => l.head? = some x ∨ l.getLast? = some x with hE
    have hheads : ∀ l ∈ E, ∃ y, s(x, y) ∈ listEdges l ∧ (f y < f x → InEnd f x l) := by
      intro l hl
      obtain ⟨hl, he⟩ := mem_filter.mp hl
      have hlen := (hpack.path l hl).len
      have aux : ∀ l : List V, l.length = n + 1 → l.head? = some x →
          ∃ y, s(x, y) ∈ listEdges l ∧ (f y < f x → InHead f x l) := by
        intro l hlen hh
        obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hh
        cases t with
        | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
        | cons y t => exact ⟨y, by simp, fun h => ⟨y, t, rfl, h⟩⟩
      rcases he with he | he
      · obtain ⟨y, h1, h2⟩ := aux l hlen he
        exact ⟨y, h1, fun h => Or.inl (h2 h)⟩
      · obtain ⟨y, h1, h2⟩ := aux l.reverse (by simpa using hlen) (by rwa [List.head?_reverse])
        exact ⟨y, mem_listEdges_reverse.mp h1, fun h => Or.inr (h2 h)⟩
    have hsub : E ⊆ (E.filter fun l => ¬ InEnd f x l) ∪
        (C₁.filter (InEnd f x) ∪ C₂.filter (InEnd f x)) := by
      intro l hl
      by_cases hi : InEnd f x l
      · refine mem_union_right _ ?_
        rw [← filter_union]
        exact mem_filter.mpr ⟨(mem_filter.mp hl).1, hi⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨hl, hi⟩)
    have ho : (E.filter fun l => ¬ InEnd f x l).card ≤ d := by
      refine le_trans ?_ (hout x)
      refine card_le_of_edges hpack.disj ((filter_subset _ _).trans (filter_subset _ _)) x _ ?_
      intro l hl
      obtain ⟨hl, hi⟩ := mem_filter.mp hl
      obtain ⟨y, h1, h2⟩ := hheads l hl
      have hadj := (hpack.path l (mem_filter.mp hl).1).adj h1
      refine ⟨y, mem_filter.mpr ⟨mem_univ _, hadj, ?_⟩, h1⟩
      rcases Nat.lt_or_gt_of_ne (fun e => hadj.ne (hf e)) with h | h
      · exact h
      · exact absurd (h2 h) hi
    have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have h2 := hcount₁ x
    have h3 := hcount₂ x
    have h4 : pathConst k * d = d + n * d + (n * d + endBound n * d) := by
      unfold pathConst; rw [hn]; ring
    omega

/-- **Theorem 2.** For `1 ≤ k ≤ 4`, every finite graph `G` has a maximal collection of
edge-disjoint paths of length `2 * k` in which every vertex is an end of at most
`pathConst k * degeneracy G` paths. -/
theorem exists_maximalPacking [Finite V] {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (G : SimpleGraph V) : ∃ C : Finset (Σ u v : V, G.Walk u v), IsMaximalPacking G (2 * k) C ∧
      ∀ x, endCount C x ≤ pathConst k * degeneracy G := by
  have := Fintype.ofFinite V
  by_cases hd : 1 ≤ degeneracy G
  · obtain ⟨C, hC, hmax, hcount⟩ := exists_pack hk1 hk4 G hd (degeneracy_spec G)
    choose w hw1 hw2 hw3 using fun l : {l // l ∈ C} => (hC.path l.1 l.2).exists_walk
    refine ⟨univ.image w, ⟨?_, ?_, ?_, ?_⟩, fun x => ?_⟩
    · intro p hp
      obtain ⟨l, -, rfl⟩ := mem_image.mp hp
      exact hw1 l
    · intro p hp
      obtain ⟨l, -, rfl⟩ := mem_image.mp hp
      exact hw2 l
    · intro p hp q hq hpq e he
      obtain ⟨l, -, rfl⟩ := mem_image.mp hp
      obtain ⟨l', -, rfl⟩ := mem_image.mp hq
      rw [edges_eq_listEdges, hw3] at he ⊢
      exact hC.disj _ l.2 _ l'.2 (fun h => hpq (congrArg w (Subtype.ext h))) e he
    · refine maximal_iff.mpr fun l hl => ?_
      obtain ⟨l', hl', e, he, he'⟩ := hmax l hl
      exact ⟨w ⟨l', hl'⟩, mem_image_of_mem _ (mem_univ _), e, he, by rw [hw3]; exact he'⟩
    · refine le_trans ?_ (hcount x)
      unfold endCount
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun p => p.2.2.support) ?_ ?_ (Set.toFinite _)
      · rintro p ⟨hp, hx⟩
        obtain ⟨l, -, rfl⟩ := mem_image.mp hp
        refine mem_coe.mpr (mem_filter.mpr ⟨by rw [hw3]; exact l.2, ?_⟩)
        rw [List.head?_eq_some_head (w l).2.2.support_ne_nil,
          List.getLast?_eq_some_getLast (w l).2.2.support_ne_nil, Walk.head_support,
          Walk.getLast_support]
        simpa using hx
      · rintro p ⟨hp, -⟩ q ⟨hq, -⟩ e
        obtain ⟨l, -, rfl⟩ := mem_image.mp hp
        obtain ⟨l', -, rfl⟩ := mem_image.mp hq
        simp only [hw3] at e
        rw [Subtype.ext e]
  · -- a graph of degeneracy zero has no edges
    have h0 : DegenerateLE G 0 := by
      have := degeneracy_spec G
      rwa [show degeneracy G = 0 by omega] at this
    have hno : ∀ a b, ¬ G.Adj a b := by
      intro a b hab
      obtain ⟨v, hv, hd⟩ := h0 (G.subgraphOfAdj hab) ⟨a, by simp⟩
      have he := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hd)
      have hv : v = a ∨ v = b := by simpa using hv
      rcases hv with rfl | rfl
      · have : b ∈ (G.subgraphOfAdj hab).neighborSet v := by simp
        rw [he] at this; exact this
      · have : a ∈ (G.subgraphOfAdj hab).neighborSet v := by simp
        rw [he] at this; exact this
    refine ⟨∅, ⟨by simp, by simp, by simp, ?_⟩, fun x => by simp [endCount]⟩
    refine maximal_iff.mpr fun l hl => ?_
    exact absurd (List.isChain_iff_getElem.mp hl.chain 0 (by rw [hl.len]; omega)) (hno _ _)

end EvenPathPackings
