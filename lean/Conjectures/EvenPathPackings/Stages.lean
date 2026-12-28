import Conjectures.EvenPathPackings.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Orientation, the two stages, and the rules (P0), (P1), (P2)

The graph is oriented by an injective function `f : V → ℕ`: an edge is directed from its end with
the smaller value to its end with the larger value.
-/

namespace EvenPathPackings

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A graph in which every nonempty subgraph has a vertex of degree at most `d` can be ordered so
that every vertex has at most `d` larger neighbours. -/
theorem exists_order {G : SimpleGraph V} {d : ℕ} (h : DegenerateLE G d) :
    ∃ f : V → ℕ, Function.Injective f ∧
      ∀ v, (univ.filter fun w => G.Adj v w ∧ f v < f w).card ≤ d := by
  have key : ∀ (n : ℕ) (s : Finset V), s.card = n → ∃ f : V → ℕ, Set.InjOn f s ∧
      ∀ v ∈ s, (s.filter fun w => G.Adj v w ∧ f v < f w).card ≤ d := by
    intro n
    induction n with
    | zero =>
      intro s hs
      rw [card_eq_zero] at hs
      subst hs
      exact ⟨fun _ => 0, by simp, by simp⟩
    | succ n ih =>
      intro s hs
      have hne : s.Nonempty := card_pos.mp (by omega)
      obtain ⟨v, hv, hd⟩ := h ((⊤ : G.Subgraph).induce s) hne
      have hv : v ∈ s := hv
      obtain ⟨f, hf, hfd⟩ := ih (s.erase v) (by rw [card_erase_of_mem hv, hs]; rfl)
      refine ⟨fun x => if x = v then 0 else f x + 1, ?_, ?_⟩
      · intro a ha b hb hab
        simp only at hab
        split_ifs at hab with h1 h2 h2
        · rw [h1, h2]
        · exact hf (mem_coe.mpr (mem_erase.mpr ⟨h1, ha⟩)) (mem_coe.mpr (mem_erase.mpr ⟨h2, hb⟩))
            (by omega)
      · intro a ha
        by_cases hav : a = v
        · subst hav
          refine le_trans ?_ hd
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _)
          have hw := mem_filter.mp (mem_coe.mp hw)
          exact ⟨ha, hw.1, by simpa using hw.2.1⟩
        · refine (card_le_card fun w hw => ?_).trans (hfd a (mem_erase.mpr ⟨hav, ha⟩))
          obtain ⟨hw, hadj, hlt⟩ := mem_filter.mp hw
          simp only [hav, ite_false] at hlt
          have hwv : w ≠ v := by
            rintro rfl
            simp at hlt
          simp only [hwv, ite_false] at hlt
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hwv, hw⟩, hadj, by omega⟩
  obtain ⟨f, hf, hd⟩ := key _ univ rfl
  exact ⟨f, fun a b hab => hf (by simp) (by simp) hab, fun v => hd v (mem_univ v)⟩

/-- The in-neighbours of `x` in `F`. -/
noncomputable def inNbrs (F : SimpleGraph V) (f : V → ℕ) (x : V) : Finset V :=
  univ.filter fun y => F.Adj x y ∧ f y < f x

/-- A vertex is heavy in `F` if its in-degree in `F` is greater than `M`. -/
def Heavy (F : SimpleGraph V) (f : V → ℕ) (M : ℕ) (x : V) : Prop := M < (inNbrs F f x).card

/-- The list starts at `x` and its first edge is directed into `x`. -/
def InHead (f : V → ℕ) (x : V) (l : List V) : Prop := ∃ y t, l = x :: y :: t ∧ f y < f x

/-- The path ends at `x` with an edge directed into `x`. -/
def InEnd (f : V → ℕ) (x : V) (l : List V) : Prop := InHead f x l ∨ InHead f x l.reverse

omit [Fintype V] in
lemma InHead.edge {f : V → ℕ} {x : V} {l : List V} (h : InHead f x l) :
    ∃ y, s(x, y) ∈ listEdges l ∧ f y < f x := by
  obtain ⟨y, t, rfl, hy⟩ := h
  exact ⟨y, by simp, hy⟩

omit [Fintype V] in
lemma InEnd.edge {f : V → ℕ} {x : V} {l : List V} (h : InEnd f x l) :
    ∃ y, s(x, y) ∈ listEdges l ∧ f y < f x := by
  rcases h with h | h
  · exact h.edge
  · obtain ⟨y, hy, hlt⟩ := h.edge
    exact ⟨y, mem_listEdges_reverse.mp hy, hlt⟩

/-- A finite set of vertex lists of edge-disjoint paths with `n` edges in `F`. -/
structure Pack (F : SimpleGraph V) (n : ℕ) (C : Finset (List V)) : Prop where
  path : ∀ l ∈ C, PathList F n l
  disj : ∀ l ∈ C, ∀ l' ∈ C, l ≠ l' → ∀ e ∈ listEdges l, e ∉ listEdges l'

/-- The edges used by a set of vertex lists. -/
def packEdges (C : Finset (List V)) : Set (Sym2 V) := {e | ∃ l ∈ C, e ∈ listEdges l}

omit [Fintype V] in
/-- Edge-disjoint paths that contain edges from `x` to a set `Y` are at most `|Y|` many. -/
lemma card_le_of_edges {C T : Finset (List V)} (hC : ∀ l ∈ C, ∀ l' ∈ C, l ≠ l' →
    ∀ e ∈ listEdges l, e ∉ listEdges l') (hT : T ⊆ C) (x : V) (Y : Finset V)
    (h : ∀ l ∈ T, ∃ y ∈ Y, s(x, y) ∈ listEdges l) : T.card ≤ Y.card := by
  have h' : ∀ l : List V, ∃ y, l ∈ T → y ∈ Y ∧ s(x, y) ∈ listEdges l := by
    intro l
    by_cases hl : l ∈ T
    · obtain ⟨y, hy⟩ := h l hl
      exact ⟨y, fun _ => hy⟩
    · exact ⟨x, fun h => absurd h hl⟩
  choose g hg using h'
  refine card_le_card_of_injOn g (fun l hl => (hg l hl).1) fun l hl l' hl' e => ?_
  by_contra hne
  refine hC l (hT hl) l' (hT hl') hne _ (hg l hl).2 ?_
  rw [e]
  exact (hg l' hl').2

lemma Pack.card_inEnd_le {F : SimpleGraph V} {n : ℕ} {C : Finset (List V)} (h : Pack F n C)
    (f : V → ℕ) (x : V) : (C.filter (InEnd f x)).card ≤ (inNbrs F f x).card := by
  refine card_le_of_edges h.disj (filter_subset _ _) x _ fun l hl => ?_
  obtain ⟨hl, he⟩ := mem_filter.mp hl
  obtain ⟨y, hy, hlt⟩ := he.edge
  exact ⟨y, mem_filter.mpr ⟨mem_univ _, (h.path l hl).adj hy, hlt⟩, hy⟩

/-- Greedy selection. Choose paths with the property `Q` one after the other, where `Q` may depend
on the graph that is left, until no such path is left. Suppose that `Q` implies that every end of
the path with an edge directed into it has in-degree at most `M` in the graph that is left. Then at
most `M` chosen paths end at any given vertex with an edge directed into it. -/
theorem greedy (f : V → ℕ) (n M : ℕ) (hn : 1 ≤ n) (Q : SimpleGraph V → List V → Prop) :
    ∀ (N : ℕ) (F : SimpleGraph V), F.edgeSet.ncard ≤ N →
      ∃ C : Finset (List V), Pack F n C ∧
        (∀ l, PathList (F.deleteEdges (packEdges C)) n l →
          ¬ Q (F.deleteEdges (packEdges C)) l) ∧
        ((∀ F l x, Q F l → InEnd f x l → (inNbrs F f x).card ≤ M) →
          ∀ x, (C.filter (InEnd f x)).card ≤ M) := by
  intro N
  induction N with
  | zero =>
    intro F hF
    refine ⟨∅, ⟨by simp, by simp⟩, ?_, by simp⟩
    intro l hl
    exfalso
    have hl := (pathList_deleteEdges.mp hl).1
    have h1 := List.isChain_iff_getElem.mp hl.chain 0 (by rw [hl.len]; omega)
    have : F.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    have h2 : s(l[0]'(by rw [hl.len]; omega), l[0 + 1]'(by rw [hl.len]; omega)) ∈ F.edgeSet := h1
    rw [this] at h2
    exact h2
  | succ N ih =>
    intro F hF
    by_cases hex : ∃ l, PathList F n l ∧ Q F l
    · obtain ⟨l, hl, hQ⟩ := hex
      have hedge : ∃ e, e ∈ listEdges l := ⟨_, mem_listEdges.mpr ⟨0, by rw [hl.len]; omega, rfl⟩⟩
      obtain ⟨e₀, he₀⟩ := hedge
      set F₁ := F.deleteEdges {e | e ∈ listEdges l} with hF₁
      have hlt : F₁.edgeSet.ncard ≤ N := by
        have : F₁.edgeSet.ncard < F.edgeSet.ncard := by
          refine Set.ncard_lt_ncard ⟨?_, ?_⟩ (Set.toFinite _)
          · rw [hF₁, edgeSet_deleteEdges]; exact Set.sdiff_subset
          · intro h
            have h1 : e₀ ∈ F.edgeSet := by
              induction e₀ using Sym2.ind with
              | _ a b => exact hl.adj he₀
            have := h h1
            rw [hF₁, edgeSet_deleteEdges] at this
            exact this.2 he₀
        omega
      obtain ⟨C, hC, hno, hcount⟩ := ih F₁ hlt
      have hC' : ∀ l' ∈ C, PathList F n l' ∧ ∀ e ∈ listEdges l', e ∉ listEdges l :=
        fun l' hl' => pathList_deleteEdges.mp (hC.path l' hl')
      have hpack : Pack F n (insert l C) := by
        refine ⟨fun a ha => ?_, fun a ha b hb hab e hea heb => ?_⟩
        · rcases mem_insert.mp ha with rfl | ha
          · exact hl
          · exact (hC' a ha).1
        · rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
          · exact hab (ha'.trans hb'.symm)
          · subst ha'; exact (hC' b hb').2 e heb hea
          · subst hb'; exact (hC' a ha').2 e hea heb
          · exact hC.disj a ha' b hb' hab e hea heb
      have hdel : F.deleteEdges (packEdges (insert l C)) = F₁.deleteEdges (packEdges C) := by
        rw [hF₁, deleteEdges_deleteEdges]
        congr 1
        ext e
        simp [packEdges]
      refine ⟨insert l C, hpack, ?_, fun hM x => ?_⟩
      · rw [hdel]; exact hno
      · by_cases hx : InEnd f x l
        · exact (hpack.card_inEnd_le f x).trans (hM F l x hQ hx)
        · rw [filter_insert, ite_eq_right hx]
          exact hcount hM x
    · push Not at hex
      refine ⟨∅, ⟨by simp, by simp⟩, ?_, by simp⟩
      have : F.deleteEdges (packEdges ∅) = F := by simp [packEdges]
      rw [this]
      exact hex

/-! ## The three rules -/

/-- `F` contains no good path of length `n`: every path of length `n` has a bad end. -/
def NoGood (F : SimpleGraph V) (f : V → ℕ) (M n : ℕ) : Prop :=
  ∀ l, PathList F n l → ∃ x, Heavy F f M x ∧ InEnd f x l

variable {F : SimpleGraph V} {f : V → ℕ} {M n : ℕ}

lemma Heavy.exists_fresh {x : V} (h : Heavy F f M x) (l : List V) (hl : l.length ≤ M) :
    ∃ u, u ∉ l ∧ F.Adj x u ∧ f u < f x := by
  have : l.toFinset.card < (inNbrs F f x).card :=
    lt_of_le_of_lt ((List.toFinset_card_le l).trans hl) h
  obtain ⟨u, hu, hn⟩ := exists_mem_notMem_of_card_lt_card this
  exact ⟨u, fun h => hn (List.mem_toFinset.mpr h), (mem_filter.mp hu).2⟩

omit [Fintype V] in
lemma InHead.head {x : V} {l : List V} (h : InHead f x l) : l.head? = some x := by
  obtain ⟨y, t, rfl, -⟩ := h; rfl

/-- (P0): every path of length `n` has a heavy end. -/
lemma NoGood.p0 (h : NoGood F f M n) {l : List V} (hl : PathList F n l) {a b : V}
    (ha : l.head? = some a) (hb : l.getLast? = some b) : Heavy F f M a ∨ Heavy F f M b := by
  obtain ⟨x, hx, hi | hi⟩ := h l hl
  · have := hi.head
    rw [ha, Option.some_inj] at this
    exact Or.inl (this ▸ hx)
  · have := hi.head
    rw [List.head?_reverse, hb, Option.some_inj] at this
    exact Or.inr (this ▸ hx)

/-- (P1): if a path of length `n - 1` has one heavy end, then its other end is heavy. -/
lemma NoGood.p1 (h : NoGood F f M (n + 1)) (hM : n + 1 ≤ M) {l : List V} (hl : PathList F n l)
    {a b : V} (ha : l.head? = some a) (hb : l.getLast? = some b) (hH : Heavy F f M a) :
    Heavy F f M b := by
  obtain ⟨u, hu, hadj, hlt⟩ := hH.exists_fresh l (by rw [hl.len]; exact hM)
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp ha
  obtain ⟨x, hx, hi | hi⟩ := h (u :: a :: t)
    ⟨List.isChain_cons_cons.mpr ⟨hadj.symm, hl.chain⟩, List.nodup_cons.mpr ⟨hu, hl.nodup⟩,
      by rw [List.length_cons, hl.len]⟩
  · obtain ⟨y, s, e, hy⟩ := hi
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    omega
  · have := hi.head
    rw [List.head?_reverse, List.getLast?_cons_cons, hb, Option.some_inj] at this
    exact this ▸ hx

/-- (P2): no path of length `n - 2` has two heavy ends. -/
lemma NoGood.p2 (h : NoGood F f M (n + 2)) (hM : n + 2 ≤ M) {l : List V} (hl : PathList F n l)
    {a b : V} (ha : l.head? = some a) (hb : l.getLast? = some b) (hHa : Heavy F f M a)
    (hHb : Heavy F f M b) : False := by
  obtain ⟨u, hu, hadj, hlt⟩ := hHa.exists_fresh l (by rw [hl.len]; omega)
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp ha
  obtain ⟨u', hu', hadj', hlt'⟩ := hHb.exists_fresh (u :: a :: t)
    (by rw [List.length_cons, hl.len]; exact hM)
  have hrev : ∃ s, (u :: a :: t ++ [u']).reverse = u' :: b :: s := by
    have : (a :: t).reverse.head? = some b := by rw [List.head?_reverse, hb]
    obtain ⟨s, hs⟩ := List.head?_eq_some_iff.mp this
    exact ⟨s ++ [u], by
      rw [List.reverse_append, List.reverse_cons (as := a :: t), hs]; simp⟩
  have hpath : PathList F (n + 2) (u :: a :: t ++ [u']) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [List.isChain_append]
      refine ⟨List.isChain_cons_cons.mpr ⟨hadj.symm, hl.chain⟩, .singleton _, ?_⟩
      intro x hx y hy
      rw [List.getLast?_cons_cons, hb, Option.mem_some_iff] at hx
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hx hy
      exact hadj'
    · rw [List.nodup_append]
      refine ⟨List.nodup_cons.mpr ⟨hu, hl.nodup⟩, List.nodup_singleton _, ?_⟩
      rintro x hx y hy rfl
      rw [List.mem_singleton] at hy
      exact hu' (hy ▸ hx)
    · rw [List.length_append, List.length_cons, hl.len]; rfl
  obtain ⟨x, -, hi | hi⟩ := h _ hpath
  · obtain ⟨y, s, e, hy⟩ := hi
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    omega
  · obtain ⟨y, s, e, hy⟩ := hi
    obtain ⟨s', hs'⟩ := hrev
    rw [hs'] at e
    simp only [List.cons.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    omega

end EvenPathPackings
