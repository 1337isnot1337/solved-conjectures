import Conjectures.ChromaticTuranSecondLayer.Rule

/-!
# The cost of a forest of missing pairs

Counting the missing cross pairs against a family of selected vertices, one vertex missing nothing
and one missing just `e` for every incident edge `e`, gives a lower bound for the net loss. All
slack terms are kept so that the equality case can be read off.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {P R : Type*} [Fintype P] [Fintype R]

section Defs

variable (T : SimpleGraph P) (root : R → P) (S : R → Finset (Sym2 P))

/-- The forest edges at `i`. -/
noncomputable def inc (i : P) : Finset (Sym2 P) := T.edgeFinset.filter fun e => i ∈ e

/-- The number of edges at the root seen by `x`. -/
noncomputable def seen (x : R) : ℕ := #((inc T (root x)).filter fun e => e ∉ S x)

/-- The number of edges away from the root that touch the subtree of `x`. -/
noncomputable def touch (x : R) : ℕ :=
  #(T.edgeFinset.filter fun e => root x ∉ e ∧ ∃ a ∈ e, a ∈ sub T root S x)

/-- The number of edges away from the root inside the subtree of `x`. -/
noncomputable def inner (x : R) : ℕ :=
  #(T.edgeFinset.filter fun e => root x ∉ e ∧ ∀ a ∈ e, a ∈ sub T root S x)

/-- The number of missed edges away from the root. -/
noncomputable def far (x : R) : ℕ := #((S x).filter fun e => root x ∉ e)

/-- Twice the number of missing cross pairs. -/
noncomputable def miss2 : ℕ :=
  ∑ i, ∑ j ∈ univ.erase i, #(univ.filter fun x => root x = i ∧ j ∈ sub T root S x)
    * #(univ.filter fun y => root y = j ∧ i ∈ sub T root S y)

/-- The gain `J` in adjacencies to the exceptional vertices. -/
noncomputable def gain : ℝ := ∑ x, ((#(inc T (root x)) : ℝ) - #(S x))

/-- The neighbors of the root across which `x` sees the edge and misses a further edge. -/
noncomputable def charged (x : R) : Finset P :=
  univ.filter fun j => T.Adj j (root x) ∧ s(j, root x) ∉ S x ∧ ∃ e ∈ S x, j ∈ e

end Defs

variable {T : SimpleGraph P} {root : R → P} {S : R → Finset (Sym2 P)}

lemma mem_inc {i : P} {e : Sym2 P} : e ∈ inc T i ↔ e ∈ T.edgeSet ∧ i ∈ e := by
  simp [inc]

lemma card_inc (i : P) : #(inc T i) = T.degree i := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree]
  congr 1
  ext e
  rw [mem_inc, SimpleGraph.mem_incidenceFinset]; rfl

lemma adj_sub_iff (hT : T.IsAcyclic) {x : R} {j : P} (hj : T.Adj (root x) j) :
    j ∈ sub T root S x ↔ s(root x, j) ∉ S x := by rw [mem_sub, avoid_adj_iff hT hj]

/-- Counting edge ends over the subtree of `x`. -/
lemma sum_degree_sub (hT : T.IsAcyclic) (x : R) :
    ∑ j ∈ (sub T root S x).erase (root x), #(inc T j)
      = seen T root S x + touch T root S x + inner T root S x := by
  have h1 : ∑ j ∈ (sub T root S x).erase (root x), #(inc T j)
      = ∑ e ∈ T.edgeFinset, #(((sub T root S x).erase (root x)).filter fun j => j ∈ e) := by
    simp only [inc, card_filter]
    exact sum_comm
  rw [h1, seen, touch, inner, inc, filter_filter, card_filter, card_filter, card_filter,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [SimpleGraph.mem_edgeFinset] at he
  by_cases hr : root x ∈ e
  · obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 hr
    have hadj : T.Adj (root x) j := he
    have h2 : ((sub T root S x).erase (root x)).filter (fun a => a ∈ s(root x, j))
        = if s(root x, j) ∉ S x then {j} else ∅ := by
      ext a
      rw [mem_filter, mem_erase, Sym2.mem_iff]
      split_ifs with h3
      · simp only [notMem_empty, iff_false]
        rintro ⟨⟨h4, h6⟩, h5 | h5⟩
        · exact h4 h5
        · subst h5; exact (adj_sub_iff hT hadj).1 h6 h3
      · rw [mem_singleton]
        constructor
        · rintro ⟨⟨h4, -⟩, h5 | h5⟩
          · exact absurd h5 h4
          · exact h5
        · rintro rfl
          exact ⟨⟨hadj.ne.symm, (adj_sub_iff hT hadj).2 h3⟩, Or.inr rfl⟩
    rw [h2]
    by_cases h3 : s(root x, j) ∈ S x <;> simp [h3]
  · induction e using Sym2.ind with
    | _ a b =>
    have hadj : T.Adj a b := he
    have ha : a ≠ root x := fun h => hr (h ▸ Sym2.mem_mk_left _ _)
    have hb : b ≠ root x := fun h => hr (h ▸ Sym2.mem_mk_right _ _)
    have h2 : ((sub T root S x).erase (root x)).filter (fun c => c ∈ s(a, b))
        = ({a, b} : Finset P).filter fun c => c ∈ sub T root S x := by
      ext c
      simp only [mem_filter, mem_erase, Sym2.mem_iff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨-, h3⟩, h4⟩; exact ⟨h4, h3⟩
      · rintro ⟨h4, h3⟩
        refine ⟨⟨?_, h3⟩, h4⟩
        rcases h4 with rfl | rfl
        · exact ha
        · exact hb
    rw [h2, card_filter, sum_pair hadj.ne]
    by_cases h3 : a ∈ sub T root S x <;> by_cases h4 : b ∈ sub T root S x <;>
      simp [hr, h3, h4]

lemma touch_le (x : R) :
    touch T root S x ≤ inner T root S x + far root S x := by
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  obtain ⟨h1, h2, a, ha, h3⟩ := mem_filter.1 he
  by_cases h4 : ∀ a ∈ e, a ∈ sub T root S x
  · exact mem_union_left _ (mem_filter.2 ⟨h1, h2, h4⟩)
  · refine mem_union_right _ (mem_filter.2 ⟨?_, h2⟩)
    push Not at h4
    obtain ⟨b, hb, h5⟩ := h4
    have hab : a ≠ b := fun h => h5 (h ▸ h3)
    have he' : e = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩
    subst he'
    by_contra h6
    exact h5 (mem_sub.2 ((mem_sub.1 h3).trans (Avoid.of_adj (by simpa using h1) h6)))

lemma seen_add (hsub : ∀ x, ∀ e ∈ S x, e ∈ T.edgeSet) (x : R) :
    #(inc T (root x)) + far root S x = #(S x) + seen T root S x := by
  have h1 := card_filter_add_card_filter_not (s := inc T (root x)) fun e => e ∈ S x
  have h2 := card_filter_add_card_filter_not (s := S x) fun e => root x ∈ e
  have h3 : (inc T (root x)).filter (fun e => e ∈ S x) = (S x).filter fun e => root x ∈ e := by
    ext e; rw [mem_filter, mem_filter, mem_inc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hsub x e h.1, h.2⟩, h.1⟩⟩
  rw [h3] at h1
  unfold seen far
  omega

lemma card_charged_le (x : R) : #(charged T root S x) ≤ seen T root S x := by
  refine card_le_card_of_injOn (fun j => s(j, root x)) (fun j hj => ?_) fun a _ b _ h => ?_
  · obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hj
    exact mem_filter.2 ⟨mem_inc.2 ⟨h1, Sym2.mem_mk_right _ _⟩, h2⟩
  · exact Sym2.congr_left.1 h

lemma sum_charged_le (hT : T.IsAcyclic) (x : R) :
    ∑ j ∈ charged T root S x, (#(inc T j) - 1) ≤ touch T root S x := by
  have h1 : ∀ j ∈ charged T root S x,
      #(inc T j) - 1 = #((inc T j).erase s(j, root x)) := fun j hj => by
    rw [card_erase_of_mem]
    exact mem_inc.2 ⟨(mem_filter.1 hj).2.1, Sym2.mem_mk_left _ _⟩
  rw [sum_congr rfl h1, ← card_biUnion]
  · refine card_le_card fun e he => ?_
    obtain ⟨j, hj, he⟩ := mem_biUnion.1 he
    obtain ⟨h2, h3⟩ := mem_erase.1 he
    obtain ⟨h4, h5⟩ := mem_inc.1 h3
    obtain ⟨-, h6, h7, -⟩ := mem_filter.1 hj
    refine mem_filter.2 ⟨by simpa using h4, fun h8 => h2 ?_, j, h5, ?_⟩
    · exact (Sym2.mem_and_mem_iff h6.ne).1 ⟨h5, h8⟩
    · rw [adj_sub_iff hT h6.symm, Sym2.eq_swap]; exact h7
  · intro a ha b hb hab
    rw [Function.onFun, disjoint_left]
    intro e he he'
    have h2 := (mem_inc.1 (mem_erase.1 he).2)
    have h3 := (mem_inc.1 (mem_erase.1 he').2)
    have h4 : e = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨h2.2, h3.2⟩
    have h5 : T.Adj a b := by rw [h4] at h2; exact h2.1
    have h6 := (mem_filter.1 ha).2.1
    have h7 := (mem_filter.1 hb).2.1
    have h8 := (avoid_adj_iff (S := {s(a, b)}) hT h5).1
      ((Avoid.of_adj h6 (by simp [h7.ne.symm, h5.ne])).trans
        (Avoid.of_adj h7.symm (by simp [h6.ne.symm, h7.ne.symm])))
    exact h8 (mem_singleton_self _)

/-- The number of vertices charged at `j`. -/
noncomputable def charges (T : SimpleGraph P) (root : R → P) (S : R → Finset (Sym2 P)) (j : P) : ℕ :=
  #(univ.filter fun x => j ∈ charged T root S x)

lemma charges_ge (h : RuleSys T root S) (j : P) : #(inc T j) - 1 ≤ charges T root S j := by
  set D := (T.neighborFinset j).filter
    fun i => ∃ x, root x = i ∧ s(j, i) ∉ S x ∧ ∃ e ∈ S x, j ∈ e with hD
  have h1 : #((T.neighborFinset j).filter
      fun i => ¬ ∃ x, root x = i ∧ s(j, i) ∉ S x ∧ ∃ e ∈ S x, j ∈ e) ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    by_contra hne
    obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
    obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    rw [SimpleGraph.mem_neighborFinset] at ha1 hb1
    rcases h.exists_witness ha1 hb1 hne with h3 | h3
    · exact ha2 h3
    · exact hb2 h3
  have h2 : #D + _ = _ := card_filter_add_card_filter_not (s := T.neighborFinset j)
    fun i => ∃ x, root x = i ∧ s(j, i) ∉ S x ∧ ∃ e ∈ S x, j ∈ e
  rw [SimpleGraph.card_neighborFinset_eq_degree, ← card_inc] at h2
  have h3 : #D ≤ charges T root S j := by
    have : D ⊆ (univ.filter fun x => j ∈ charged T root S x).image root := by
      intro i hi
      obtain ⟨hi, x, rfl, h4, h5⟩ := mem_filter.1 hi
      rw [SimpleGraph.mem_neighborFinset] at hi
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hi, h4, h5⟩⟩)
    exact (card_le_card this).trans card_image_le
  omega

/-- Selected vertices: at every root one missing nothing and one missing just `e` for every
incident edge `e`. -/
structure Picks (T : SimpleGraph P) (root : R → P) (S : R → Finset (Sym2 P)) where
  f : P → R
  g : P → Sym2 P → R
  root_f : ∀ i, root (f i) = i
  miss_f : ∀ i, S (f i) = ∅
  root_g : ∀ i, ∀ e ∈ inc T i, root (g i e) = i
  miss_g : ∀ i, ∀ e ∈ inc T i, S (g i e) = {e}

lemma exists_picks (h : RuleSys T root S) : Nonempty (Picks T root S) := by
  have h1 : ∀ i e, ∃ x, e ∈ inc T i → root x = i ∧ S x = {e} := by
    intro i e
    by_cases he : e ∈ inc T i
    · obtain ⟨he1, he2⟩ := mem_inc.1 he
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 he2
      have hj : T.Adj i j := he1
      by_cases h2 : ∃ l, T.Adj i l ∧ l ≠ j
      · obtain ⟨l, hl, hne⟩ := h2
        obtain ⟨x, hx⟩ := h.exists_single hl hj hne
        exact ⟨x, fun _ => hx⟩
      · push Not at h2
        obtain ⟨x, hx1, hx2⟩ := h.ord i
        refine ⟨x, fun _ => ⟨hx1, ?_⟩⟩
        ext e
        rw [mem_singleton]
        constructor
        · intro he
          have he' := h.sub x e he
          obtain ⟨l, rfl⟩ := Sym2.mem_iff_exists.1 ((hx2 e he').1 he)
          rw [h2 l he']
        · rintro rfl; exact (hx2 _ hj).2 (Sym2.mem_mk_left _ _)
    · obtain ⟨x, -⟩ := h.ord i
      exact ⟨x, fun h => absurd h he⟩
  choose g hg using h1
  choose f hf using h.common
  exact ⟨⟨f, g, fun i => (hf i).1, fun i => (hf i).2, fun i e he => (hg i e he).1,
    fun i e he => (hg i e he).2⟩⟩

namespace Picks

variable (p : Picks T root S)

/-- The selected vertices at a root. -/
noncomputable def sel (i : P) : Finset R := insert (p.f i) ((inc T i).image (p.g i))

/-- The vertices that are not selected. -/
noncomputable def rest : Finset R := univ.filter fun x => x ∉ p.sel (root x)

/-- The unselected vertices at `i` whose subtree contains `j`. -/
noncomputable def over (i j : P) : ℕ :=
  #(p.rest.filter fun x => root x = i ∧ j ∈ sub T root S x)

lemma g_injOn (i : P) : Set.InjOn (p.g i) (inc T i) := fun e he e' he' h => by
  have h1 := p.miss_g i e he
  rw [h, p.miss_g i e' he'] at h1
  exact (singleton_injective h1).symm

lemma f_notMem (i : P) : p.f i ∉ (inc T i).image (p.g i) := fun h => by
  obtain ⟨e, he, h1⟩ := mem_image.1 h
  have h2 := p.miss_g i e he
  rw [h1, p.miss_f] at h2
  exact (singleton_ne_empty e) h2.symm

lemma root_sel {i : P} {x : R} (hx : x ∈ p.sel i) : root x = i := by
  rcases mem_insert.1 hx with rfl | hx
  · exact p.root_f i
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hx; exact p.root_g i e he

lemma card_sel (i : P) : #(p.sel i) = #(inc T i) + 1 := by
  rw [sel, card_insert_of_notMem (p.f_notMem i), card_image_of_injOn (p.g_injOn i)]

lemma sum_sel (i : P) :
    ∑ x ∈ p.sel i, ((#(inc T (root x)) : ℝ) - #(S x)) = (#(inc T i) : ℝ) ^ 2 := by
  rw [sel, sum_insert (p.f_notMem i), sum_image (p.g_injOn i), p.root_f, p.miss_f,
    sum_congr rfl (g := fun _ => (#(inc T i) : ℝ) - 1) fun e he => by
      rw [p.root_g i e he, p.miss_g i e he]; simp]
  simp; ring

lemma sees_sel (hT : T.IsAcyclic) {i j : P} (hij : T.Reachable i j) :
    #(inc T i) ≤ #((p.sel i).filter fun x => j ∈ sub T root S x) := by
  have h1 := card_filter_add_card_filter_not (s := p.sel i) fun x => j ∈ sub T root S x
  have h2 : #((p.sel i).filter fun x => ¬ j ∈ sub T root S x) ≤ 1 := by
    have key : ∀ x ∈ (p.sel i).filter (fun x => ¬ j ∈ sub T root S x),
        ∃ a, T.Adj i a ∧ x = p.g i s(i, a) ∧ ¬ Avoid T {s(i, a)} i j := by
      intro x hx
      obtain ⟨hx, h3⟩ := mem_filter.1 hx
      rw [mem_sub, p.root_sel hx] at h3
      rcases mem_insert.1 hx with rfl | hx
      · rw [p.miss_f, avoid_empty] at h3; exact absurd hij h3
      · obtain ⟨e, he, rfl⟩ := mem_image.1 hx
        rw [p.miss_g i e he] at h3
        obtain ⟨he1, he2⟩ := mem_inc.1 he
        obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 he2
        exact ⟨a, he1, rfl, h3⟩
    rw [card_le_one]
    intro x hx y hy
    obtain ⟨a, ha, rfl, ha'⟩ := key x hx
    obtain ⟨b, hb, rfl, hb'⟩ := key y hy
    by_cases hab : a = b
    · rw [hab]
    · rcases avoid_singleton_or hT ha hb hab hij with h3 | h3
      · exact absurd h3 ha'
      · exact absurd h3 hb'
  rw [p.card_sel] at h1
  omega

lemma count_ge (hT : T.IsAcyclic) {i j : P} (hij : T.Reachable i j) :
    #(inc T i) + p.over i j ≤ #(univ.filter fun x => root x = i ∧ j ∈ sub T root S x) := by
  refine (Nat.add_le_add_right (p.sees_sel hT hij) _).trans ?_
  rw [over, ← card_union_of_disjoint]
  · refine card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx; exact ⟨p.root_sel h1, h2⟩
    · exact (mem_filter.1 hx).2
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hx'
    exact (mem_filter.1 h1).2 (h2 ▸ (mem_filter.1 hx).1)

lemma sum_split (φ : R → ℝ) : ∑ x, φ x = ∑ i, ∑ x ∈ p.sel i, φ x + ∑ x ∈ p.rest, φ x := by
  rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ p.sel (root x))]
  congr 1
  rw [← sum_fiberwise (s := univ.filter fun x => x ∈ p.sel (root x)) (g := root)]
  refine sum_congr rfl fun i _ => sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, rfl⟩; exact h1
  · intro h1; have := p.root_sel h1; subst this; exact ⟨h1, rfl⟩

/-- Counting the unselected vertices over a root, weighted by degrees. -/
lemma sum_over (hT : T.IsAcyclic) :
    ∑ i, ∑ j ∈ univ.erase i, (p.over i j : ℝ) * #(inc T j)
      = ∑ x ∈ p.rest, ((seen T root S x : ℝ) + touch T root S x + inner T root S x) := by
  have h1 : ∀ i, ∑ j ∈ univ.erase i, (p.over i j : ℝ) * #(inc T j)
      = ∑ x ∈ p.rest, if root x = i then
        ((seen T root S x : ℝ) + touch T root S x + inner T root S x) else 0 := by
    intro i
    simp only [over, card_filter, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with h2
    · have h3 := sum_degree_sub (root := root) (S := S) hT x
      subst h2
      have h4 : (sub T root S x).erase (root x)
          = (univ.erase (root x)).filter fun j => j ∈ sub T root S x := by ext; simp
      rw [h4, sum_filter] at h3
      have h5 := congrArg (Nat.cast : ℕ → ℝ) h3
      push_cast at h5
      rw [← h5]
      exact sum_congr rfl fun j _ => by split_ifs <;> simp_all
    · exact sum_eq_zero fun j _ => by simp [h2]
  simp only [h1]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp

/-- Expansion of the count of missing pairs around the selected vertices. -/
lemma miss2_ge (hT : T.IsAcyclic) :
    ∑ i, ∑ j ∈ (comp T i).erase i, (#(inc T i) : ℝ) * #(inc T j)
      + 2 * ∑ x ∈ p.rest, ((seen T root S x : ℝ) + touch T root S x + inner T root S x)
      + ∑ i, ∑ j ∈ univ.erase i, (p.over i j : ℝ) * p.over j i ≤ miss2 T root S := by
  have hzero : ∀ i j, ¬ T.Reachable i j → p.over i j = 0 := by
    intro i j hij
    rw [over, card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨rfl, h2⟩
    exact hij (mem_sub.1 h2).reachable
  have h1 : ∑ i, ∑ j ∈ univ.erase i, (p.over j i : ℝ) * #(inc T i)
      = ∑ i, ∑ j ∈ univ.erase i, (p.over i j : ℝ) * #(inc T j) := by
    have e : ∀ F : P → P → ℝ, ∑ i, ∑ j ∈ univ.erase i, F i j
        = ∑ i, ∑ j, if i ≠ j then F i j else 0 := fun F => by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext j; simp [eq_comm]
    rw [e, e, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [ne_comm]
  have h2 : ∀ i, ∑ j ∈ (comp T i).erase i, (#(inc T i) : ℝ) * #(inc T j)
      = ∑ j ∈ univ.erase i, if T.Reachable i j then (#(inc T i) : ℝ) * #(inc T j) else 0 := by
    intro i
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j; simp [mem_comp]
  simp only [h2]
  rw [two_mul, ← p.sum_over hT]
  nth_rw 2 [← h1]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, miss2, Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, Nat.cast_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : T.Reachable i j
  · have h3 := p.count_ge hT hij
    have h4 := p.count_ge hT hij.symm
    rw [ite_eq_left hij]
    have h5 := Nat.mul_le_mul h3 h4
    have h6 : (((#(inc T i) + p.over i j) * (#(inc T j) + p.over j i) : ℕ) : ℝ) ≤ _ :=
      Nat.cast_le.2 h5
    refine le_trans (le_of_eq ?_) h6
    push_cast; ring
  · rw [ite_eq_right hij, hzero i j hij, hzero j i fun h => hij h.symm]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_nonneg]

lemma charged_rest {x : R} {j : P} (hj : j ∈ charged T root S x) : x ∈ p.rest := by
  refine mem_filter.2 ⟨mem_univ _, fun h => ?_⟩
  obtain ⟨-, h1, h2, e, he, hje⟩ := mem_filter.1 hj
  rcases mem_insert.1 h with h3 | h3
  · rw [h3, p.miss_f] at he; simp at he
  · obtain ⟨e', he', h4⟩ := mem_image.1 h3
    have h5 := p.miss_g _ e' he'
    rw [h4] at h5
    rw [h5, mem_singleton] at he
    subst he
    have h6 : e = s(j, root x) := (Sym2.mem_and_mem_iff h1.ne).1 ⟨hje, (mem_inc.1 he').2⟩
    rw [h5, ← h6] at h2
    exact h2 (mem_singleton_self _)

lemma sum_charges (φ : P → ℕ) :
    ∑ x ∈ p.rest, ∑ j ∈ charged T root S x, φ j = ∑ j, charges T root S j * φ j := by
  rw [sum_subset (subset_univ p.rest) fun x _ hx => by
    rw [sum_eq_zero]; exact fun j hj => absurd (p.charged_rest hj) hx]
  simp only [charges, card_filter, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter_add_sum_filter_not univ (fun j => j ∈ charged T root S x)]
  rw [sum_eq_zero (s := univ.filter fun j => ¬ j ∈ charged T root S x) fun j hj => by
    simp [(mem_filter.1 hj).2], add_zero]
  refine sum_congr (by ext; simp) fun j hj => by simp [(mem_filter.1 hj).2]

lemma sum_seen_ge (h : RuleSys T root S) :
    ∑ j, (#(inc T j) - 1) ≤ ∑ x ∈ p.rest, seen T root S x := by
  have h1 := p.sum_charges fun _ => 1
  simp only [sum_const, smul_eq_mul, mul_one] at h1
  calc _ ≤ ∑ j, charges T root S j := sum_le_sum fun j _ => charges_ge h j
    _ = ∑ x ∈ p.rest, #(charged T root S x) := h1.symm
    _ ≤ _ := sum_le_sum fun x _ => card_charged_le x

lemma sum_touch_ge (h : RuleSys T root S) :
    ∑ j, (#(inc T j) - 1) ^ 2 ≤ ∑ x ∈ p.rest, touch T root S x := by
  calc _ ≤ ∑ j, charges T root S j * (#(inc T j) - 1) :=
        sum_le_sum fun j _ => by rw [sq]; exact Nat.mul_le_mul_right _ (charges_ge h j)
    _ = ∑ x ∈ p.rest, ∑ j ∈ charged T root S x, (#(inc T j) - 1) := (p.sum_charges _).symm
    _ ≤ _ := sum_le_sum fun x _ => sum_charged_le h.acyclic x

/-- The slack in the cost bound; all summands are nonnegative for `0 ≤ t ≤ 1`. -/
noncomputable def slack (t : ℝ) : ℝ :=
  (∑ i, ∑ j ∈ univ.erase i, (p.over i j : ℝ) * p.over j i) / 2
    + (1 - t) * ((∑ x ∈ p.rest, (seen T root S x : ℝ)) - ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ))
    + (1 + t) * ((∑ x ∈ p.rest, (touch T root S x : ℝ)) - ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ) ^ 2)
    + (1 - t) * ∑ x ∈ p.rest, (inner T root S x : ℝ)
    + t * ∑ x ∈ p.rest, ((inner T root S x : ℝ) + far root S x - touch T root S x)

/-- **The cost bound for a forest of missing pairs**, with its slack. -/
theorem cost_ge (h : RuleSys T root S) (t : ℝ) :
    (∑ i, ∑ j ∈ (comp T i).erase i, (#(inc T i) : ℝ) * #(inc T j)) / 2
      - t * ∑ i, (#(inc T i) : ℝ) ^ 2 + (1 - t) * ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ)
      + (1 + t) * ∑ j, ((#(inc T j) - 1 : ℕ) : ℝ) ^ 2 + p.slack t
      ≤ (miss2 T root S : ℝ) / 2 - t * gain T root S := by
  have h1 := p.miss2_ge h.acyclic
  have h2 : gain T root S = ∑ i, (#(inc T i) : ℝ) ^ 2
      + ∑ x ∈ p.rest, ((seen T root S x : ℝ) - far root S x) := by
    rw [gain, p.sum_split, sum_congr rfl fun i _ => p.sum_sel i]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have := congrArg (Nat.cast : ℕ → ℝ) (seen_add (root := root) h.sub x)
    push_cast at this
    linarith
  rw [h2, slack]
  simp only [sum_add_distrib, sum_sub_distrib] at h1 ⊢
  linarith

lemma slack_nonneg (h : RuleSys T root S) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ p.slack t := by
  have e1 : (∑ j, ((#(inc T j) - 1 : ℕ) : ℝ)) ≤ ∑ x ∈ p.rest, (seen T root S x : ℝ) := by
    exact_mod_cast p.sum_seen_ge h
  have e2 : (∑ j, ((#(inc T j) - 1 : ℕ) : ℝ) ^ 2) ≤ ∑ x ∈ p.rest, (touch T root S x : ℝ) := by
    exact_mod_cast p.sum_touch_ge h
  have e3 : ∀ x ∈ p.rest, 0 ≤ (inner T root S x : ℝ) + far root S x - touch T root S x :=
    fun x _ => by
      have : (touch T root S x : ℝ) ≤ inner T root S x + far root S x := by
        exact_mod_cast touch_le x
      linarith
  have e4 := sum_nonneg e3
  have e5 : 0 ≤ 1 - t := by linarith
  have e6 := sub_nonneg.2 e1
  have e7 := sub_nonneg.2 e2
  unfold slack
  positivity

end Picks

end ChromaticTuranSecondLayer
