import Conjectures.ChromaticTuranSecondLayer.Reduce
import Conjectures.ChromaticTuranSecondLayer.Structure
import Conjectures.ChromaticTuranSecondLayer.Count

/-!
# Every forest is the forest of missing pairs of a witness

For a forest on `r` vertices with `k` edges take a vertex `(i, S)` for every root `i` and every set
`S` of edges, missing exactly the exceptional vertices in `S`, and all adjacencies allowed by the
rule. Orienting the edges by a proper coloring shows that `r + k` colors are necessary. Hence the
leading costs `k` and `k * (2 * r - 3)` are attained exactly when `k ≤ r - 1`.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

section Witness

variable {P : Type*} [Fintype P] (T : SimpleGraph P)

/-- A root with a set of missed edges. -/
abbrev Root := {x : P × Finset (Sym2 P) // x.2 ⊆ T.edgeFinset}

/-- The graph with all possible vertices for a forest. -/
noncomputable abbrev fullRule : SimpleGraph (Root T ⊕ T.edgeSet) :=
  ruleGraph T (fun x : Root T => x.1.1) fun x => x.1.2

variable {T} {m : ℕ} (hT : T.IsAcyclic) (col : (fullRule T).Coloring (Fin m))

/-- The side of `e` that contains the roots of the vertices colored like `e`. -/
def tail (col : (fullRule T).Coloring (Fin m)) (e : T.edgeSet) (j : P) : Prop :=
  ∃ x : Root T, col (Sum.inl x) = col (Sum.inr e) ∧ Avoid T {e.1} x.1.1 j

/-- The edge from `a` to `b` is oriented from `a` to `b`. -/
def Arrow (col : (fullRule T).Coloring (Fin m)) (a b : P) : Prop :=
  ∃ h : T.Adj a b, tail col ⟨s(a, b), h⟩ a ∨
    ((∀ j, ¬ tail col ⟨s(a, b), h⟩ j) ∧ a = (Quot.out s(a, b)).1)

include hT

lemma tail_avoid {e : T.edgeSet} {i j : P} (hi : tail col e i) (hj : tail col e j) :
    Avoid T {e.1} i j := by
  obtain ⟨x, hx, hxi⟩ := hi
  obtain ⟨y, hy, hyj⟩ := hj
  have h1 : ¬ (fullRule T).Adj (Sum.inl x) (Sum.inl y) := fun h => col.valid h (hx.trans hy.symm)
  rw [rule_inl_inl, not_not] at h1
  have h2 : e.1 ∈ x.1.2 := by
    by_contra h; exact col.valid (show (fullRule T).Adj (Sum.inl x) (Sum.inr e) from h) hx
  exact hxi.symm.trans ((h1.mono (singleton_subset_iff.2 (mem_union_left _ h2))).trans hyj)

lemma arrow_asymm {a b : P} (h : Arrow col a b) (h' : Arrow col b a) : False := by
  obtain ⟨hab, h⟩ := h
  obtain ⟨hba, h'⟩ := h'
  have he : (⟨s(b, a), hba⟩ : T.edgeSet) = ⟨s(a, b), hab⟩ := Subtype.ext Sym2.eq_swap
  rw [he] at h'
  rcases h with h | ⟨h, h2⟩ <;> rcases h' with h' | ⟨h', h3⟩
  · exact (avoid_adj_iff hT hab).1 (tail_avoid hT col h h') (mem_singleton_self _)
  · exact h' _ h
  · exact h _ h'
  · rw [Sym2.eq_swap (a := b)] at h3
    exact hab.ne (h2.trans h3.symm)


/-- No root is reached back along the orientation. -/
lemma reach_antisymm {i j : P} (h1 : Relation.ReflTransGen (Arrow col) i j)
    (h2 : Relation.ReflTransGen (Arrow col) j i) : i = j := by
  rcases h1.cases_head with h | ⟨a, hia, haj⟩
  · exact h
  exfalso
  have h3 := haj.trans h2
  have key : ∀ l, Relation.ReflTransGen (Arrow col) a l → Avoid T {s(i, a)} a l := by
    intro l h
    induction h with
    | refl => exact Avoid.refl _
    | @tail u w _ huw ih =>
      refine ih.trans (Avoid.of_adj huw.1 fun h4 => ?_)
      rw [mem_singleton] at h4
      rcases Sym2.eq_iff.1 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (avoid_adj_iff hT hia.1).1 ih.symm (mem_singleton_self _)
      · exact arrow_asymm hT col hia huw
  exact (avoid_adj_iff hT hia.1).1 (key i h3).symm (mem_singleton_self _)

omit hT

/-- The roots reached from `i`. -/
noncomputable def reach (col : (fullRule T).Coloring (Fin m)) (i : P) : Finset P :=
  univ.filter fun j => Relation.ReflTransGen (Arrow col) i j

/-- The edges leaving the set reached from `i`. -/
noncomputable def bdry (col : (fullRule T).Coloring (Fin m)) (i : P) : Finset (Sym2 P) :=
  T.edgeFinset.filter fun e => (∃ a ∈ e, a ∈ reach col i) ∧ ∃ b ∈ e, b ∉ reach col i

lemma mem_reach {i j : P} : j ∈ reach col i ↔ Relation.ReflTransGen (Arrow col) i j := by
  simp [reach]

lemma bdry_iff {i a b : P} (hab : T.Adj a b) (ha : a ∈ reach col i) :
    s(a, b) ∈ bdry col i ↔ b ∉ reach col i := by
  rw [bdry, mem_filter, SimpleGraph.mem_edgeFinset]
  constructor
  · rintro ⟨-, -, c, hc, h⟩
    rcases Sym2.mem_iff.1 hc with rfl | rfl
    · exact absurd ha h
    · exact h
  · exact fun h => ⟨hab, ⟨a, Sym2.mem_mk_left _ _, ha⟩, b, Sym2.mem_mk_right _ _, h⟩

lemma avoid_reach {i j : P} (h : Avoid T (bdry col i) i j) : j ∈ reach col i := by
  obtain ⟨p⟩ := h
  have key : ∀ a b, (T.deleteEdges (bdry col i : Set (Sym2 P))).Walk a b → a ∈ reach col i →
      b ∈ reach col i := by
    intro a b p
    induction p with
    | nil => exact fun h => h
    | @cons a c b h q ih =>
      intro ha
      rw [SimpleGraph.deleteEdges_adj] at h
      refine ih ?_
      by_contra hc
      exact h.2 (by exact_mod_cast (bdry_iff col h.1 ha).2 hc)
  exact key _ _ p ((mem_reach col).2 Relation.ReflTransGen.refl)

lemma reach_avoid {i j : P} {e : Sym2 P} (he : e ∈ bdry col i) (h : j ∈ reach col i) :
    Avoid T {e} i j := by
  have h := (mem_reach col).1 h
  induction h with
  | refl => exact Avoid.refl _
  | @tail u w hu huw ih =>
    refine (ih ((mem_reach col).2 hu)).trans (Avoid.of_adj huw.1 fun h4 => ?_)
    rw [← mem_singleton.1 h4, bdry_iff col huw.1 ((mem_reach col).2 hu)] at he
    exact he ((mem_reach col).2 (hu.tail huw))

/-- The vertex at `i` that no exceptional color fits. -/
noncomputable def special (col : (fullRule T).Coloring (Fin m)) (i : P) : Root T :=
  ⟨(i, bdry col i), filter_subset _ _⟩

lemma special_ne (i : P) (e : T.edgeSet) : col (Sum.inl (special col i)) ≠ col (Sum.inr e) := by
  intro h
  have h1 : e.1 ∈ bdry col i := by
    by_contra h'
    exact col.valid (show (fullRule T).Adj (Sum.inl (special col i)) (Sum.inr e) from h') h
  obtain ⟨-, ⟨a, ha, h2⟩, b, hb, h3⟩ := mem_filter.1 h1
  obtain ⟨e, he⟩ := e
  have hab : a ≠ b := fun h => h3 (h ▸ h2)
  have h4 : e = s(a, b) := ((Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩)
  subst h4
  have h5 : tail col ⟨s(a, b), he⟩ a := ⟨special col i, h, reach_avoid col h1 h2⟩
  exact h3 ((mem_reach col).2 (((mem_reach col).1 h2).tail ⟨he, Or.inl h5⟩))

include hT

lemma special_adj {i j : P} (hij : i ≠ j) :
    (fullRule T).Adj (Sum.inl (special col i)) (Sum.inl (special col j)) := by
  intro h
  have h := (avoid_union hT).1 h
  exact hij (reach_antisymm hT col ((mem_reach col).1 (avoid_reach col h.1))
    ((mem_reach col).1 (avoid_reach col h.2.symm)))

omit col in
/-- **The full rule graph of a forest needs a color for every root and every edge.** -/
theorem fullRule_chromatic : ((Fintype.card P + #T.edgeFinset : ℕ) : ℕ∞)
    ≤ (fullRule T).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_coloring]
  intro m col
  have h1 : Function.Injective fun x : P ⊕ T.edgeSet =>
      col (Sum.elim (fun i => Sum.inl (special col i)) Sum.inr x) := by
    rintro (i | e) (j | e') h
    · by_contra hne
      exact col.valid (special_adj hT col fun h => hne (congrArg _ h)) h
    · exact absurd h (special_ne col i e')
    · exact absurd h.symm (special_ne col j e)
    · by_contra hne
      exact col.valid (show (fullRule T).Adj (Sum.inr e) (Sum.inr e') from
        fun h => hne (congrArg _ h)) h
  have h2 := Fintype.card_le_of_injective _ h1
  rwa [Fintype.card_sum, Fintype.card_fin, ← SimpleGraph.edgeFinset_card] at h2

/-- The ordinary vertex of a part. -/
noncomputable def ordRoot (T : SimpleGraph P) (i : P) : Root T :=
  ⟨(i, inc T i), filter_subset _ _⟩

omit col hT in
lemma ordRoot_adj (x : Root T) {i : P} (h : x.1.1 ≠ i) :
    (fullRule T).Adj (Sum.inl x) (Sum.inl (ordRoot T i)) := by
  intro h1
  have h2 : Avoid T (inc T i) i x.1.1 := (h1.mono subset_union_right).symm
  have h3 : Avoid T (inc T i) i x.1.1 → x.1.1 = i := by
    rintro ⟨p⟩
    cases p with
    | nil => rfl
    | cons h q =>
      rw [SimpleGraph.deleteEdges_adj] at h
      refine absurd ?_ h.2
      have : s(i, _) ∈ inc T i := mem_inc.2 ⟨h.1, Sym2.mem_mk_left _ _⟩
      exact_mod_cast this
  exact h (h3 h2)

end Witness

section Frame

variable {r : ℕ} {T : SimpleGraph (Fin r)}

/-- The frame of ordinary vertices. -/
noncomputable def fullFrame (T : SimpleGraph (Fin r)) : Frame r (fullRule T) where
  c i := Sum.inl (ordRoot T i)
  frame i j h := ordRoot_adj (ordRoot T i) h
  root := Sum.elim (fun x => x.1.1) fun e => (Quot.out e.1).1
  root_spec := by
    rintro (x | e) h
    · exact (rule_inl_inl x _).1 h (Avoid.refl _)
    · exact h (mem_inc.2 ⟨e.2, Sym2.out_fst_mem _⟩)


lemma full_exc (a : Root T ⊕ T.edgeSet) : a ∈ (fullFrame T).exc ↔ ∃ e, a = Sum.inr e := by
  rw [Frame.mem_exc]
  rcases a with x | e
  · refine iff_of_false ?_ (by simp)
    rintro ⟨j, hj, h⟩
    exact h (ordRoot_adj x hj.symm)
  · refine iff_of_true ⟨(Quot.out e.1).2, ?_, fun h => h (mem_inc.2 ⟨e.2, Sym2.out_snd_mem _⟩)⟩
      ⟨e, rfl⟩
    intro h
    have h1 : e.1 = s((Quot.out e.1).1, (Quot.out e.1).2) := (Quot.out_eq e.1).symm
    have h2 := e.2
    rw [h1] at h2
    exact (show T.Adj _ _ from h2).ne h.symm

lemma full_miss (e : T.edgeSet) (i : Fin r) :
    ¬ (fullRule T).Adj (Sum.inr e) ((fullFrame T).c i) ↔ i ∈ e.1 := by
  refine not_not.trans (mem_inc.trans ⟨fun h => h.2, fun h => ⟨e.2, h⟩⟩)

lemma full_kdeg (e : T.edgeSet) : kdeg (fullRule T) (fullFrame T).c (Sum.inr e) + 2 = r := by
  have h1 : (univ.filter fun i => (fullRule T).Adj (Sum.inr e) ((fullFrame T).c i))
      = ({(Quot.out e.1).1, (Quot.out e.1).2} : Finset (Fin r))ᶜ := by
    ext i
    rw [mem_filter, mem_compl, mem_insert, mem_singleton, ← not_iff_not, not_not]
    simp only [mem_univ, true_and]
    rw [full_miss]
    have h1 : e.1 = s((Quot.out e.1).1, (Quot.out e.1).2) := (Quot.out_eq e.1).symm
    conv_lhs => rw [h1]
    exact Sym2.mem_iff
  have h2 : (Quot.out e.1).1 ≠ (Quot.out e.1).2 := by
    have h1 : e.1 = s((Quot.out e.1).1, (Quot.out e.1).2) := (Quot.out_eq e.1).symm
    have h2 := e.2
    rw [h1] at h2
    exact (show T.Adj _ _ from h2).ne
  have h3 := card_le_univ ({(Quot.out e.1).1, (Quot.out e.1).2} : Finset (Fin r))
  rw [kdeg, h1, card_compl, card_pair h2]
  rw [card_pair h2] at h3
  simp only [Fintype.card_fin] at h3 ⊢
  omega

lemma full_sharp : (fullFrame T).Sharp #T.edgeFinset := by
  constructor
  · have h1 : (fullFrame T).exc = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext a; rw [full_exc]; simp [eq_comm]
    rw [h1, card_map, card_univ, SimpleGraph.edgeFinset_card]
  · intro a ha
    obtain ⟨e, rfl⟩ := (full_exc a).1 ha
    exact full_kdeg e

end Frame

/-- In the sharp case both costs equal their lower bounds. -/
lemma costs_of_sharp {V : Type*} [Fintype V] {r k : ℕ} {G : SimpleGraph V} {F : Frame r G}
    (hF : F.Sharp k) : costL G F.c = k ∧ costW G F.c = k * (2 * r - 3) := by
  have h1 : ∀ v ∈ F.exc, r - 1 - kdeg G F.c v = 1 := fun v hv => by have := hF.two v hv; omega
  have h2 : ∀ v ∈ F.exc, (r - 1) ^ 2 - kdeg G F.c v ^ 2 = 2 * r - 3 := fun v hv => by
    have h3 := hF.two v hv
    obtain ⟨d, hd⟩ : ∃ d, kdeg G F.c v = d := ⟨_, rfl⟩
    rw [hd] at h3 ⊢
    subst h3
    have h4 : (d + 2 - 1) ^ 2 = d ^ 2 + (2 * d + 1) := by
      rw [show d + 2 - 1 = d + 1 by omega]; ring
    omega
  rw [F.costL_eq, F.costW_eq, sum_congr rfl h1, sum_congr rfl h2, sum_const, sum_const, hF.card_exc]
  simp

/-- **Every forest occurs.** A forest on `r` vertices with `k` edges is the graph of missing pairs
of an admissible graph with a distinguished clique attaining both lower bounds. -/
theorem forest_realized {r k : ℕ} (T : SimpleGraph (Fin r)) (hT : T.IsAcyclic)
    (hk : #T.edgeFinset = k) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (F : Frame r G), Admissible r (r + k) G ∧
      costL G F.c = k ∧ costW G F.c = k * (2 * r - 3) ∧
      ∀ i j, T.Adj i j ↔ i ≠ j ∧ ∃ v, ¬ G.Adj v (F.c i) ∧ ¬ G.Adj v (F.c j) := by
  subst hk
  refine ⟨_, inferInstance, fullRule T, fullFrame T, ⟨?_, ?_⟩, (costs_of_sharp (full_sharp)).1,
    (costs_of_sharp (full_sharp)).2, fun i j => ⟨fun h => ⟨h.ne, Sum.inr ⟨s(i, j), h⟩, ?_, ?_⟩, ?_⟩⟩
  · simpa only [Fintype.card_fin] using
      (ruleGraph_cliqueFree hT : (fullRule T).CliqueFree (Fintype.card (Fin r) + 1))
  · simpa only [Fintype.card_fin] using fullRule_chromatic hT
  · exact (full_miss _ i).2 (Sym2.mem_mk_left _ _)
  · exact (full_miss _ j).2 (Sym2.mem_mk_right _ _)
  · rintro ⟨hij, x | e, h1, h2⟩
    · have h3 : x.1.1 = i := by by_contra h; exact h1 (ordRoot_adj x h)
      have h4 : x.1.1 = j := by by_contra h; exact h2 (ordRoot_adj x h)
      exact absurd (h3.symm.trans h4) hij
    · have h3 := (Sym2.mem_and_mem_iff hij).1 ⟨(full_miss e i).1 h1, (full_miss e j).1 h2⟩
      have h4 := e.2
      rwa [h3] at h4

/-- The two lower bounds for the leading costs. -/
theorem cost_lower {V : Type*} [Fintype V] {r k : ℕ} {G : SimpleGraph V}
    (hG : Admissible r (r + k) G) (F : Frame r G) :
    k ≤ costL G F.c ∧ k * (2 * r - 3) ≤ costW G F.c := by
  have h1 := F.le_card_exc hG.1 hG.2
  refine ⟨h1.trans F.card_exc_le_costL, ?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ h1).trans F.card_exc_le_costW

lemma comps_card_pos {P : Type*} [Fintype P] (T : SimpleGraph P) (i : P) : 0 < #(comps T) :=
  card_pos.2 ⟨comp T i, mem_image_of_mem _ (mem_univ _)⟩

/-- A sharp frame has at most `r - 1` exceptional vertices. -/
lemma Frame.Sharp.le {V : Type*} [Fintype V] {r k : ℕ} (hr : 2 ≤ r) {G : SimpleGraph V}
    {F : Frame r G} (hF : F.Sharp k) (hG : Admissible r (r + k) G) : k ≤ r - 1 := by
  have h1 := card_comps (Frame.pairs_acyclic hF hG.1 hG.2)
  rw [Frame.card_pairs hF hG.1 hG.2, Fintype.card_fin] at h1
  have h2 : 0 < #(comps F.pairs) :=
    comps_card_pos F.pairs ⟨0, by omega⟩
  omega

lemma exists_forest {r k : ℕ} (hr : 2 ≤ r) (hk : k ≤ r - 1) :
    ∃ T : SimpleGraph (Fin r), T.IsAcyclic ∧ #T.edgeFinset = k := by
  have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  obtain ⟨T, -, hT⟩ := (SimpleGraph.connected_top : (⊤ : SimpleGraph (Fin r)).Connected).exists_isTree_le
  have h1 := hT.card_edgeFinset
  rw [Fintype.card_fin] at h1
  obtain ⟨A, hA, hAk⟩ := exists_subset_card_eq (s := T.edgeFinset) (n := k) (by omega)
  have h2 : ∀ e ∈ A, e ∈ T.edgeSet := fun e he => SimpleGraph.mem_edgeFinset.1 (hA he)
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin r), ∀ e, e ∈ H.edgeSet ↔ e ∈ A :=
    ⟨SimpleGraph.fromEdgeSet A, fun e => by
      rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
      exact ⟨fun h => h.1,
        fun h => ⟨h, fun h' => SimpleGraph.not_isDiag_of_mem_edgeSet _ (h2 e h) h'⟩⟩⟩
  refine ⟨H, hT.isAcyclic.anti fun a b h => h2 s(a, b) ((hH _).1 h), ?_⟩
  rw [← hAk]
  congr 1
  ext e
  rw [SimpleGraph.mem_edgeFinset, hH]

lemma le_minL {r k : ℕ} (hr : 2 ≤ r) : k ≤ minL r (r + k) := by
  obtain ⟨C, _, H, c, hH, hc, h⟩ := minL_spec r (r + k) hr
  obtain ⟨F, rfl⟩ := exists_frame hH.1 hc
  rw [← h]; exact (cost_lower hH F).1

lemma le_minW {r k : ℕ} (hr : 2 ≤ r) : k * (2 * r - 3) ≤ minW r (r + k) := by
  obtain ⟨C, _, H, c, hH, hc, h⟩ := minW_spec r (r + k) hr
  obtain ⟨F, rfl⟩ := exists_frame hH.1 hc
  rw [← h]; exact (cost_lower hH F).2

/-- **The linear cost attains its lower bound exactly for `k ≤ r - 1`.** -/
theorem minL_eq_iff {r k : ℕ} (hr : 2 ≤ r) : minL r (r + k) = k ↔ k ≤ r - 1 := by
  constructor
  · intro h
    obtain ⟨C, _, H, c, hH, hc, h1⟩ := minL_spec r (r + k) hr
    obtain ⟨F, rfl⟩ := exists_frame hH.1 hc
    exact (F.sharp_of_costL hH.1 hH.2 (h1.trans h).le).le hr hH
  · intro h
    obtain ⟨T, hT, hk⟩ := exists_forest hr h
    obtain ⟨V, _, G, F, hG, h1, -⟩ := forest_realized T hT hk
    exact (h1 ▸ minL_le hG F).antisymm (le_minL hr)

/-- **The quadratic cost attains its lower bound exactly for `k ≤ r - 1`.** -/
theorem minW_eq_iff {r k : ℕ} (hr : 2 ≤ r) : minW r (r + k) = k * (2 * r - 3) ↔ k ≤ r - 1 := by
  constructor
  · intro h
    obtain ⟨C, _, H, c, hH, hc, h1⟩ := minW_spec r (r + k) hr
    obtain ⟨F, rfl⟩ := exists_frame hH.1 hc
    exact (F.sharp_of_costW hr hH.1 hH.2 (h1.trans h).le).le hr hH
  · intro h
    obtain ⟨T, hT, hk⟩ := exists_forest hr h
    obtain ⟨V, _, G, F, hG, -, h1, -⟩ := forest_realized T hT hk
    exact (h1 ▸ minW_le hG F).antisymm (le_minW hr)

end ChromaticTuranSecondLayer
