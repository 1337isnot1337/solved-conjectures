import Conjectures.EdgeCriticalTreeTriples.Broom
import Conjectures.EdgeCriticalTreeTriples.MatchingBound
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The graph of rich pairs outside the dominating pair
-/

namespace EdgeCriticalTreeTriples

open Finset

section
variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

omit [DecidableEq α] in
lemma nbIn_comap (Z : Finset α) (x : Z) :
    nbIn (G.comap ((↑) : Z → α)) x univ = nbIn G x Z := by
  unfold nbIn
  rw [← card_map (Function.Embedding.subtype (· ∈ Z))]
  congr 1
  ext v
  simp only [mem_map, mem_filter, mem_univ, true_and, SimpleGraph.comap_adj,
    Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun ⟨h, h'⟩ => ⟨h, h'⟩⟩

omit [DecidableRel G.Adj] in
lemma Matchable.of_comap {Z : Finset α} {S : Finset Z}
    (h : Matchable (G.comap ((↑) : Z → α)) S) : Matchable G (S.map (Function.Embedding.subtype _)) := by
  induction h with
  | empty => exact .empty
  | pair _ hx hy hxy ih =>
    rw [map_insert, map_insert]
    exact ih.pair (by simpa using hx) (by simpa using hy) hxy

/-- The edge bound on a finite set of vertices. -/
theorem degree_sum_bound_on (Z : Finset α) (hz : 10 ≤ #Z) (hdeg : ∀ x ∈ Z, nbIn G x Z ≤ 5)
    (hM : ∀ S ⊆ Z, Matchable G S → #S ≤ 8) : ∑ x ∈ Z, nbIn G x Z < 4 * #Z + 8 := by
  have h := degree_sum_bound (G := G.comap ((↑) : Z → α)) (by simpa using hz)
    (fun x => by rw [nbIn_comap]; exact hdeg x x.2) fun S hS => by
      rw [← card_map (Function.Embedding.subtype _)]
      exact hM _ (fun v hv => by
        obtain ⟨w, -, rfl⟩ := mem_map.1 hv; exact w.2) hS.of_comap
  simp only [nbIn_comap, Fintype.card_coe] at h
  rwa [← sum_coe_sort Z fun x => nbIn G x Z]

omit [DecidableEq α] in
lemma even_degree_sum (Z : Finset α) : Even (∑ x ∈ Z, nbIn G x Z) := by
  classical
  have h := (G.comap ((↑) : Z → α)).sum_degrees_eq_twice_card_edges
  rw [← sum_coe_sort Z fun x => nbIn G x Z]
  refine ⟨#(G.comap ((↑) : Z → α)).edgeFinset, ?_⟩
  rw [← two_mul, ← h]
  refine sum_congr rfl fun x _ => ?_
  rw [← nbIn_comap, ← SimpleGraph.card_neighborFinset_eq_degree]
  unfold nbIn; congr 1; ext y; simp

omit [DecidableRel G.Adj] in
lemma Matchable.exists_list {S : Finset α} (h : Matchable G S) :
    ∃ L : List (α × α), 2 * L.length = #S ∧ (flat L).Nodup ∧ (∀ v ∈ flat L, v ∈ S) ∧
      ∀ e ∈ L, G.Adj e.1 e.2 := by
  induction h with
  | empty => exact ⟨[], by simp⟩
  | @pair S x y _ hx hy hxy ih =>
    obtain ⟨L, h1, h2, h3, h4⟩ := ih
    refine ⟨(x, y) :: L, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [hxy.ne, hx]), card_insert_of_notMem hy, ← h1]
      simp; ring
    · have := fun h => hx (h3 x h)
      have := fun h => hy (h3 y h)
      have := hxy.ne
      simp_all
    · intro v hv
      simp only [flat_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv <;> simp_all
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      exacts [hxy, h4 e he]

omit [DecidableEq α] in
lemma flat_take_sublist (L : List (α × α)) (k : ℕ) : (flat (L.take k)).Sublist (flat L) := by
  induction L generalizing k with
  | nil => simp
  | cons e L ih =>
    cases k with
    | zero => simp
    | succ k => simpa using ih k

end

section
variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {K : ℕ} {Y Z : Finset V}

/-- Two vertices of `Z` are adjacent when at least `K` members of `Y` complete them. -/
def rich (H : Finset (Finset V)) (K : ℕ) (Y Z : Finset V) : SimpleGraph V where
  Adj x x' := x ≠ x' ∧ (x ∈ Z ∧ x' ∈ Z) ∧ K ≤ #{y ∈ Y | {x, x', y} ∈ H}
  symm := ⟨fun x x' h => ⟨h.1.symm, h.2.1.symm, by
    have e : ∀ y, ({x', x, y} : Finset V) = {x, x', y} := fun y => Finset.insert_comm _ _ _
    simp only [e]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel (rich H K Y Z).Adj := fun x x' =>
  inferInstanceAs (Decidable (x ≠ x' ∧ (x ∈ Z ∧ x' ∈ Z) ∧ K ≤ #{y ∈ Y | {x, x', y} ∈ H}))

/-- The rich pairs completed by a given vertex. -/
def richAt (H : Finset (Finset V)) (K : ℕ) (Y Z : Finset V) (y : V) : SimpleGraph V where
  Adj x x' := (rich H K Y Z).Adj x x' ∧ {x, x', y} ∈ H
  symm := ⟨fun x x' h => ⟨h.1.symm, by rw [Finset.insert_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1.1 rfl⟩

instance (y : V) : DecidableRel (richAt H K Y Z y).Adj := fun x x' =>
  inferInstanceAs (Decidable ((rich H K Y Z).Adj x x' ∧ {x, x', y} ∈ H))

/-- Disjoint link pairs at `x` built from rich neighbours. -/
lemma exists_ext (x : V) (ps : List V) (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, p ∉ Y ∧ K ≤ #{y ∈ Y | {x, p, y} ∈ H}) :
    ∀ S : List V, S.length + ps.length < K → ∃ L : List (V × V), L.length = ps.length ∧
      (flat L).Nodup ∧ (∀ v ∈ flat L, v ∈ ps ∨ v ∈ Y ∧ v ∉ S) ∧ ∀ e ∈ L, {x, e.1, e.2} ∈ H := by
  induction ps with
  | nil => exact fun S _ => ⟨[], by simp⟩
  | cons p ps ih =>
    intro S hS
    simp only [List.length_cons] at hS
    obtain ⟨h1, h2⟩ := hp p (by simp)
    have h3 : #S.toFinset < #{y ∈ Y | {x, p, y} ∈ H} :=
      lt_of_le_of_lt (List.toFinset_card_le S) (by omega)
    obtain ⟨y, hy, hyS⟩ := exists_mem_notMem_of_card_lt_card h3
    obtain ⟨hyY, hyH⟩ := mem_filter.1 hy
    have hyS' : y ∉ S := by simpa using hyS
    obtain ⟨L, a1, a2, a3, a4⟩ := ih (List.nodup_cons.1 hnd).2
      (fun q hq => hp q (by simp [hq])) (y :: S) (by simp only [List.length_cons]; omega)
    have hpps := (List.nodup_cons.1 hnd).1
    have n1 : p ∉ flat L := fun h => (a3 p h).elim hpps fun h => h1 h.1
    have n2 : y ∉ flat L := fun h => (a3 y h).elim
      (fun h => (hp y (by simp [h])).1 hyY) fun h => h.2 (by simp)
    refine ⟨(p, y) :: L, by simp [a1], ?_, ?_, ?_⟩
    · simp only [flat_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨fun h => h1 (h ▸ hyY), n1⟩, n2, a2⟩
    · intro v hv
      simp only [flat_cons, List.mem_cons] at hv
      rcases hv with rfl | rfl | hv
      · exact .inl (by simp)
      · exact .inr ⟨hyY, hyS'⟩
      · rcases a3 v hv with h | h
        · exact .inl (by simp [h])
        · exact .inr ⟨h.1, fun h' => h.2 (by simp [h'])⟩
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      exacts [hyH, a4 e he]

variable [Fintype V] {M : ℕ} {W : Finset V}

/-- Rich neighbours of `x` and further link pairs at `x` cannot give six disjoint pairs. -/
theorem star_contra (hfree : ExpansionFree doubleBroom H) (hY : Dominated H M W Y 32)
    (hW : #W = 2) (hK : 40 ≤ K) (hZ : ∀ z ∈ Z, z ∉ W ∧ z ∉ Y) {x : V} {A : Finset V}
    (hA : ∀ p ∈ A, (rich H K Y Z).Adj x p) (hA1 : 1 ≤ #A) (E : List (V × V)) (hE : (flat E).Nodup)
    (hAE : #A + E.length = 6) (hEW : ∀ v ∈ flat E, v ∉ W ∧ v ≠ x ∧ v ∉ A)
    (hEH : ∀ e ∈ E, {x, e.1, e.2} ∈ H) : False := by
  obtain ⟨w, w', hne, rfl⟩ := card_eq_two.1 hW
  obtain ⟨p, ps, hps⟩ : ∃ p ps, A.toList = p :: ps := by
    cases h : A.toList with
    | nil => rw [toList_eq_nil] at h; simp [h] at hA1
    | cons p ps => exact ⟨p, ps, rfl⟩
  have hnd := nodup_toList A
  have hlen := length_toList A
  rw [hps] at hnd hlen
  simp only [List.length_cons] at hlen
  have hpA : ∀ q ∈ p :: ps, q ∈ A := fun q hq => by rw [← hps] at hq; simpa using hq
  have hx := (hA p (hpA p (by simp))).2.1.1
  have hs : ∀ q ∈ p :: ps, q ∉ Y ∧ K ≤ #{y ∈ Y | {x, q, y} ∈ H} := fun q hq =>
    ⟨(hZ q (hA q (hpA q hq)).2.1.2).2, (hA q (hpA q hq)).2.2⟩
  obtain ⟨b1, b2⟩ := hs p (by simp)
  have h3 : #(flat E).toFinset < #{y ∈ Y | {x, p, y} ∈ H} :=
    lt_of_le_of_lt (List.toFinset_card_le _) (by rw [length_flat]; omega)
  obtain ⟨y, hy, hyE⟩ := exists_mem_notMem_of_card_lt_card h3
  obtain ⟨hyY, hyH⟩ := mem_filter.1 hy
  replace hyE : y ∉ flat E := by simpa using hyE
  obtain ⟨L, c1, c2, c3, c4⟩ := exists_ext (K := K) (Y := Y) (H := H) x ps
    (List.nodup_cons.1 hnd).2 (fun q hq => hs q (by simp [hq])) ([x, y] ++ flat E)
    (by simp only [List.length_append, List.length_cons, List.length_nil, length_flat]; omega)
  have hsplit : flat (L ++ E) = flat L ++ flat E := by simp [flat]
  refine no_star hfree hY (w := w) (w' := w') (by simp) (by simp) hne (x := x) (y := y) (p := p)
    (by rw [Finset.pair_comm]; exact hyH) hyY (hZ x hx).1
    (hZ p (hA p (hpA p (by simp))).2.1.2).1 (L := L ++ E)
    (by rw [List.length_append]; omega) ?_ ?_ ?_
  · rw [hsplit]
    refine List.nodup_append'.2 ⟨c2, hE, fun v hv hv' => ?_⟩
    rcases c3 v hv with h | h
    · exact (hEW v hv').2.2 (hpA v (by simp [h]))
    · exact h.2 (by simp [hv'])
  · intro v hv
    rw [hsplit, List.mem_append] at hv
    rcases hv with hv | hv
    · rcases c3 v hv with h | h
      · have h2 := hA v (hpA v (by simp [h]))
        refine ⟨(hZ v h2.2.1.2).1, h2.1.symm, fun h' => (hZ v h2.2.1.2).2 (h' ▸ hyY), ?_⟩
        rintro rfl; exact (List.nodup_cons.1 hnd).1 h
      · refine ⟨hY.notMem v h.1, fun h' => h.2 (by simp [h']), fun h' => h.2 (by simp [h']), ?_⟩
        rintro rfl; exact b1 h.1
    · refine ⟨(hEW v hv).1, (hEW v hv).2.1, fun h => hyE (h ▸ hv), ?_⟩
      rintro rfl; exact (hEW v hv).2.2 (hpA v (by simp))
  · intro e he
    rcases List.mem_append.1 he with he | he
    exacts [c4 e he, hEH e he]

/-- Rich pairs form a graph of maximum degree at most five. -/
theorem rich_degree (hfree : ExpansionFree doubleBroom H) (hY : Dominated H M W Y 32)
    (hW : #W = 2) (hK : 40 ≤ K) (hZ : ∀ z ∈ Z, z ∉ W ∧ z ∉ Y) (x : V) :
    nbIn (rich H K Y Z) x Z ≤ 5 := by
  by_contra! hcon
  obtain ⟨A, hA, hA6⟩ := exists_subset_card_eq (show 6 ≤ _ from hcon)
  exact star_contra hfree hY hW hK hZ (A := A) (fun p hp => (mem_filter.1 (hA hp)).2) (by omega)
    [] (by simp) (by simp [hA6]) (by simp) (by simp)

omit [DecidableEq V] [Fintype V] in
lemma nbIn_mono {α : Type*} {G G' : SimpleGraph α} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (h : ∀ x y, G.Adj x y → G'.Adj x y) (x : α) (A : Finset α) : nbIn G x A ≤ nbIn G' x A := by
  refine card_le_card fun y hy => ?_
  rw [mem_filter] at hy ⊢; exact ⟨hy.1, h _ _ hy.2⟩

/-- The degree sum of the pairs completed by one good vertex. -/
theorem richAt_degree_sum (hfree : ExpansionFree doubleBroom H) (hY : Dominated H M W Y 32)
    (hW : #W = 2) (hK : 40 ≤ K) (hZ : ∀ z ∈ Z, z ∉ W ∧ z ∉ Y) {y : V} (hy : y ∈ Y) :
    ∑ x ∈ Z, nbIn (richAt H K Y Z y) x Z ≤ 4 * #Z + 8 ∧
      (#Z ≠ 8 → #Z ≠ 9 → ∑ x ∈ Z, nbIn (richAt H K Y Z y) x Z ≤ 4 * #Z + 7) := by
  have hdeg : ∀ x ∈ Z, nbIn (richAt H K Y Z y) x Z ≤ 5 := fun x _ =>
    (nbIn_mono (G' := rich H K Y Z) (fun _ _ h => And.left h) x Z).trans (rich_degree hfree hY hW hK hZ x)
  have h1 : ∑ x ∈ Z, nbIn (richAt H K Y Z y) x Z ≤ #Z * 5 := sum_le_card_nsmul _ _ _ hdeg
  obtain ⟨r, h2⟩ := even_degree_sum (G := richAt H K Y Z y) Z
  by_cases hz : 10 ≤ #Z
  · have h3 := degree_sum_bound_on Z hz hdeg fun S hS hM => by
      by_contra! hcon
      obtain ⟨L, a1, a2, a3, a4⟩ := hM.exists_list
      have hsub := flat_take_sublist L 5
      obtain ⟨w, w', hne, rfl⟩ := card_eq_two.1 hW
      refine no_good_star hfree hY (w := w) (w' := w') (by simp) (by simp) hne hy
        (L := L.take 5) (by simp; omega) (hsub.nodup a2) (fun v hv => ?_) fun e he => ?_
      · have := hS (a3 v (hsub.subset hv))
        exact ⟨(hZ v this).1, fun h => (hZ v this).2 (h ▸ hy)⟩
      · have := (a4 e (List.mem_of_mem_take he)).2
        rwa [Finset.pair_comm, Finset.insert_comm] at this
    omega
  · omega

end

end EdgeCriticalTreeTriples
