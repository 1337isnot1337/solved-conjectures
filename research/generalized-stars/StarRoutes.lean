import StarDefs

namespace Stars
open Finset

def nodeProduct (d : ℕ → ℕ) (i j : ℕ) := ∏ k ∈ Ico i j, fan d k

variable {A : Type*} [DecidableEq A]

def routeUnion (C : Finset (A × Finset A)) (L : A × Finset A → Finset (List A)) :=
  C.biUnion (fun u => (L u).image (List.cons u.1))

inductive Routes (E : Finset (Finset A)) (d : ℕ → ℕ) :
    ℕ → Finset A → Finset A → Finset (List A) → Prop
  | leaf {P : Finset A} (edge : P ∈ E) : Routes E d 0 P ∅ {[]}
  | step {k : ℕ} {P : Finset A} (C : Finset (A × Finset A))
      (count : C.card = fan d P.card)
      (fresh : ∀ u ∈ C, u.1 ∉ P ∧ u.1 ∉ u.2)
      (apart : (↑C : Set (A × Finset A)).PairwiseDisjoint used)
      (L : A × Finset A → Finset (List A))
      (next : ∀ u ∈ C, Routes E d k (insert u.1 P) u.2 (L u)) :
      Routes E d (k+1) P (C.biUnion used) (routeUnion C L)

def ClassSmall (E : Finset (Finset A)) {r : ℕ} (c : A → Fin r)
    (d : ℕ → ℕ) : Prop :=
  ∀ l : List (Fin r), l.Nodup → l.toFinset = univ →
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ r ∧ 1 < d i ∧ ∃ y : Fin r, l[j-1]? = some y ∧
    ∀ P : Finset A, P.card = i → P.image c = (l.take i).toFinset →
      ∃ T : Finset A, (T.card ≤ 1 ∨ 2*r.factorial*T.card ≤ blockProduct d i j) ∧
      ∀ e ∈ E, P ⊆ e → ∀ v ∈ e, c v = y → v ∈ T

end Stars

/-! # Recording all leaf paths of a generalized star

Each step prepends the child's vertex to the paths in its subtree.
Different children have different labels, so their lists are disjoint.
-/

namespace Stars
open Finset

theorem nodeProduct_head (d : ℕ → ℕ) {i j : ℕ} (h : i < j) :
    nodeProduct d i j = fan d i * nodeProduct d (i+1) j := by
  unfold nodeProduct
  rw [← prod_Ico_consecutive (fan d) (Nat.le_succ i) h]
  simp

theorem nodeProduct_eq (d : ℕ → ℕ) {i j : ℕ} (lo : 1 ≤ i) :
    nodeProduct d i j = blockProduct d i j := by
  refine prod_congr rfl fun k hk => ?_
  have h := lo.trans (mem_Ico.mp hk).1
  rw [fan, ite_eq_right (by omega)]

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {d : ℕ → ℕ}
    {k : ℕ} {P U : Finset A} {L : Finset (List A)} {w : List A}

/-- Choose path records for the children and concatenate the resulting families. -/
theorem Branch.routes (b : Branch E d k P U) : ∃ L, Routes E d k P U L := by
  induction b with
  | leaf edge => exact ⟨{[]}, .leaf edge⟩
  | step C count fresh apart next ih =>
    choose! L path using ih
    exact ⟨routeUnion C L, .step C count fresh apart L path⟩

/-- Forgetting path records recovers a branch. -/
theorem Routes.branch (b : Routes E d k P U L) : Branch E d k P U := by
  induction b with
  | leaf edge => exact .leaf edge
  | step C count fresh apart L next ih => exact .step C count fresh apart ih

/-- A list adds exactly the remaining levels to the prefix and gives an edge. -/
theorem Routes.path (b : Routes E d k P U L) (hw : w ∈ L) :
    w.length = k ∧ w.toFinset ⊆ U ∧ P ∪ w.toFinset ∈ E := by
  induction b generalizing w with
  | leaf edge =>
    obtain rfl := mem_singleton.mp hw
    simp [edge]
  | step C count fresh apart L next ih =>
    obtain ⟨u, hu, h⟩ := mem_biUnion.mp hw
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    obtain ⟨len, sub, edge⟩ := ih u hu hv
    rw [List.length_cons, len, List.toFinset_cons, union_insert, ← insert_union]
    exact ⟨rfl, (insert_subset_insert _ sub).trans (subset_biUnion_of_mem used hu), edge⟩

/-- The initial labels separate the lists from distinct child subtrees.
This also counts arbitrary subfamilies of the paths through each child. -/
theorem card_routeUnion {C : Finset (A × Finset A)}
    (apart : (↑C : Set (A × Finset A)).PairwiseDisjoint used)
    (L : A × Finset A → Finset (List A)) :
    (routeUnion C L).card = ∑ u ∈ C, (L u).card := by
  have sep : (↑C : Set (A × Finset A)).PairwiseDisjoint
      (fun u => (L u).image (List.cons u.1)) := by
    intro u hu v hv ne
    refine disjoint_left.mpr fun w hw hw' => ?_
    obtain ⟨s, _, rfl⟩ := mem_image.mp hw
    obtain ⟨t, _, eq⟩ := mem_image.mp hw'
    have common : u.1 ∈ used v := mem_insert.mpr (.inl (List.cons.inj eq).1.symm)
    exact disjoint_left.mp (apart hu hv ne) (mem_insert_self _ _) common
  rw [routeUnion, card_biUnion sep]
  exact sum_congr rfl fun _ _ => card_image_of_injective _ List.cons_injective

/-- The number of paths is the product of the branching factors. The
factor at level zero accounts for the unique root. -/
theorem Routes.card (b : Routes E d k P U L) :
    L.card = nodeProduct d P.card (P.card+k) := by
  induction b with
  | leaf edge => simp [nodeProduct]
  | @step k P C count fresh apart L next ih =>
    have size (u) (hu : u ∈ C) :
        (L u).card = nodeProduct d (P.card+1) (P.card+(k+1)) := by
      rw [ih u hu, card_insert_of_notMem (fresh u hu).1,
        show P.card+1+k = P.card+(k+1) by omega]
    rw [card_routeUnion apart, sum_const_nat size, count,
      nodeProduct_head d (show P.card < P.card + (k+1) by omega)]

end Stars
