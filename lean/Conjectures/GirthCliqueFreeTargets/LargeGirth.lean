import Conjectures.GirthCliqueFreeTargets.Henson
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# One countable target for all graphs of girth at least seven

Theorem 1 of the written proof: `target` is a countable graph without an infinite clique
(`target_free`), and every graph of girth at least `7`, in any universe, has a homomorphism to it
(`nonempty_hom_target`).

The file starts with the theorem of Erdős and Hajnal that a graph without a four-cycle has a
countable proper colouring (`exists_nat_coloring`).
-/

open Set Cardinal Filter

namespace GirthCliqueFreeTargets

universe u v

section FourCycle

variable {V : Type u}

/-- `G` has no cycle of length four. -/
def NoFourCycle (G : SimpleGraph V) : Prop := ∀ (a : V) (w : G.Walk a a), w.IsCycle → w.length ≠ 4

/-- Two distinct vertices have at most one common neighbour. -/
lemma NoFourCycle.common {G : SimpleGraph V} (hG : NoFourCycle G) {x y a b : V} (hxy : x ≠ y)
    (hxa : G.Adj x a) (hya : G.Adj y a) (hxb : G.Adj x b) (hyb : G.Adj y b) : a = b := by
  by_contra hab
  refine hG x (.cons hxa (.cons hya.symm (.cons hyb (.cons hxb.symm .nil)))) ?_ rfl
  rw [SimpleGraph.Walk.cons_isCycle_iff]
  have h1 := hxa.ne
  have h2 := hya.ne
  have h3 := hxb.ne
  have h4 := hyb.ne
  simp [SimpleGraph.Walk.cons_isPath_iff]
  tauto

lemma NoFourCycle.induce {G : SimpleGraph V} (hG : NoFourCycle G) (A : Set V) :
    NoFourCycle (G.induce A) := by
  intro a w hw h
  let f : G.induce A →g G := (SimpleGraph.Embedding.induce A).toHom
  exact hG (f a) (w.map f) (hw.map Subtype.val_injective) ((w.length_map f).trans h)

lemma noFourCycle_of_egirth {G : SimpleGraph V} (hG : 5 ≤ G.egirth) : NoFourCycle G := by
  intro a w hw h
  have := hG.trans hw.egirth_le_length
  rw [h] at this
  exact absurd this (by decide)

/-- A graph without four-cycles has a well-order in which every vertex has finitely many earlier
neighbours. -/
theorem exists_order_of_noFourCycle (κ : Cardinal.{u}) : ∀ (V : Type u) (G : SimpleGraph V),
    #V = κ → NoFourCycle G →
      ∃ t : V → V → Prop, IsWellOrder V t ∧ ∀ x, {y | G.Adj x y ∧ t y x}.Finite := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro V G hV hG
    rcases le_or_gt #V ℵ₀ with hc | hc
    · have : Countable V := mk_le_aleph0_iff.1 hc
      obtain ⟨t, ht, hfin⟩ := exists_countable_order V
      exact ⟨t, ht, fun x => (hfin x).subset fun y hy => hy.2⟩
    · let S : V → V → Set V := fun x y => {z | x ≠ y ∧ G.Adj x z ∧ G.Adj y z}
      have hS : ∀ x y, (S x y).Countable := fun x y =>
        Set.Subsingleton.countable fun a ha b hb => hG.common ha.1 ha.2.1 ha.2.2 hb.2.1 hb.2.2
      obtain ⟨ι, _, _, r, hlt, -, hsmall⟩ := exists_filtration hS hc
      choose s hs hsfin using fun α => ih _ (hV ▸ hsmall α) {v // r v = α}
        (G.induce {v | r v = α}) rfl (hG.induce _)
      obtain ⟨t, ht, -, hle, hfib⟩ := exists_glue r s hs
      refine ⟨t, ht, fun x => ?_⟩
      have h1 : {y | G.Adj x y ∧ r y < r x}.Finite := by
        refine Set.Subsingleton.finite fun y hy z hz => ?_
        by_contra hyz
        exact lt_irrefl (r x) (hlt (r x) y hy.2 z hz.2 ⟨hyz, hy.1.symm, hz.1.symm⟩)
      refine (h1.union ((hsfin (r x) ⟨x, rfl⟩).image Subtype.val)).subset ?_
      rintro y ⟨hxy, hyx⟩
      rcases (hle y x hyx).lt_or_eq with h | h
      · exact Or.inl ⟨hxy, h⟩
      · exact Or.inr ⟨⟨y, h⟩, ⟨hxy, (hfib _ ⟨y, h⟩ ⟨x, rfl⟩).1 hyx⟩, rfl⟩

/-- **Erdős–Hajnal.** A graph of any cardinality without a four-cycle has a proper colouring with
countably many colours. -/
theorem exists_nat_coloring {G : SimpleGraph V} (hG : NoFourCycle G) : Nonempty (G.Coloring ℕ) := by
  obtain ⟨t, ht, hfin⟩ := exists_order_of_noFourCycle _ V G rfl hG
  obtain ⟨c, hc⟩ := exists_greedy ht.wf (fun x => {y | G.Adj x y ∧ t y x}) hfin fun x y hy => hy.2
  refine ⟨SimpleGraph.Coloring.mk c fun {x y} hxy => ?_⟩
  rcases trichotomous_of t x y with h | h | h
  · exact (hc y x ⟨hxy.symm, h⟩).symm
  · exact absurd h hxy.ne
  · exact hc x y ⟨hxy, h⟩

end FourCycle

lemma cliqueFree_of_egirth {V : Type u} {G : SimpleGraph V} (hG : 4 ≤ G.egirth) :
    G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
  have hw : (SimpleGraph.Walk.cons hab (.cons hbc (.cons hac.symm .nil))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff]
    have h1 := hab.ne
    have h2 := hbc.ne
    have h3 := hac.ne
    simp [SimpleGraph.Walk.cons_isPath_iff]
    tauto
  have := hG.trans hw.egirth_le_length
  exact absurd this (by simp; decide)

/-- The data of the nested cells. `D x` is the number of levels of `x`, `out x i` is the
neighbour `y` with `x → y` of level `i`, if there is one, and `e` is the union of the embeddings of
the terminal cells into `R`. Levels are numbered from `0`. The third condition is (2.2). -/
theorem exists_cells (κ : Cardinal.{u}) : ∀ (V : Type u) (G : SimpleGraph V), #V = κ →
    7 ≤ G.egirth → ∃ (D : V → ℕ) (out : V → ℕ → Option V) (e : V → ℕ),
      (∀ x y, G.Adj x y → hensonGraph.Adj (e x) (e y) ∨
        ∃ i, i < D x ∧ i < D y ∧ (out x i = some y ∨ out y i = some x)) ∧
      (∀ x i y, out x i = some y → G.Adj x y) ∧
      ∀ x y w z i i', i < i' → out x i' = some y → out x i = some w → out y i = some z →
        False := by
  classical
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro V G hV hG
    have htri : G.CliqueFree 3 := cliqueFree_of_egirth (le_trans (by decide) hG)
    rcases le_or_gt #V ℵ₀ with hc | hc
    · have : Countable V := mk_le_aleph0_iff.1 hc
      obtain ⟨φ⟩ := isHenson_hensonGraph.nonempty_embedding htri
      exact ⟨fun _ => 0, fun _ _ => none, φ, fun x y h => Or.inl (φ.map_adj_iff.2 h), by simp,
        by simp⟩
    · obtain ⟨ι, _, _, r, hlt, -, hsmall⟩ :=
        exists_filtration (S := shortPaths G 3) (countable_shortPaths hG) hc
      choose D' out' e' hadj hout hcross using fun α => ih _ (hV ▸ hsmall α) {v // r v = α}
        (G.induce {v | r v = α}) rfl (le_egirth_induce hG _)
      -- (2.1): there is at most one neighbour in the earlier pieces
      have huniq : ∀ {x y y'}, G.Adj x y → r y < r x → G.Adj x y' → r y' < r x → y = y' := by
        intro x y y' h1 h2 h3 h4
        by_contra hne
        have hp : (SimpleGraph.Walk.cons h1.symm (.cons h3 .nil)).IsPath := by
          simp [SimpleGraph.Walk.cons_isPath_iff, h1.ne', h3.ne, hne]
        exact lt_irrefl (r x) (Convex.support (hlt (r x)) h2 h4 hp (by simp)
          (z := x) (by simp))
      let D : V → ℕ := fun x => D' (r x) ⟨x, rfl⟩ + 1
      let e : V → ℕ := fun x => e' (r x) ⟨x, rfl⟩
      let out : V → ℕ → Option V := fun x i => Nat.casesOn i
        (if h : ∃ y, G.Adj x y ∧ r y < r x then some h.choose else none)
        fun i => (out' (r x) ⟨x, rfl⟩ i).map Subtype.val
      have hD : ∀ α (x : {v // r v = α}), D x = D' α x + 1 := by rintro α ⟨x, rfl⟩; rfl
      have he : ∀ α (x : {v // r v = α}), e x = e' α x := by rintro α ⟨x, rfl⟩; rfl
      have ho : ∀ α (x : {v // r v = α}) i, out x (i + 1) = (out' α x i).map Subtype.val := by
        rintro α ⟨x, rfl⟩ i; rfl
      have ho0 : ∀ x y, out x 0 = some y ↔ G.Adj x y ∧ r y < r x := by
        intro x y
        by_cases h : ∃ y, G.Adj x y ∧ r y < r x
        · have : out x 0 = some h.choose := dite_eq_left h
          rw [this, Option.some_inj]
          refine ⟨fun h' => h' ▸ h.choose_spec, fun h' => ?_⟩
          exact huniq h.choose_spec.1 h.choose_spec.2 h'.1 h'.2
        · have : out x 0 = none := dite_eq_right h
          rw [this]
          exact ⟨fun h' => by simp at h', fun h' => absurd ⟨y, h'⟩ h⟩
      have hos : ∀ x i y, out x (i + 1) = some y →
          ∃ h : r y = r x, out' (r x) ⟨x, rfl⟩ i = some ⟨y, h⟩ := by
        intro x i y h
        obtain ⟨⟨y', hy'⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨hy', h1⟩
      refine ⟨D, out, e, fun x y hxy => ?_, fun x i y h => ?_, fun x y w z i i' hi h1 h2 h3 => ?_⟩
      · rcases lt_trichotomy (r x) (r y) with h | h | h
        · exact Or.inr ⟨0, Nat.succ_pos _, Nat.succ_pos _, Or.inr ((ho0 _ _).2 ⟨hxy.symm, h⟩)⟩
        · rcases hadj (r y) ⟨x, h⟩ ⟨y, rfl⟩ hxy with h' | ⟨i, h1, h2, h3⟩
          · left
            rwa [← he, ← he] at h'
          · right
            refine ⟨i + 1, ?_, ?_, ?_⟩
            · rw [hD (r y) ⟨x, h⟩]; omega
            · rw [hD (r y) ⟨y, rfl⟩]; omega
            · rw [ho (r y) ⟨x, h⟩, ho (r y) ⟨y, rfl⟩]
              rcases h3 with h3 | h3
              · left; rw [h3]; rfl
              · right; rw [h3]; rfl
        · exact Or.inr ⟨0, Nat.succ_pos _, Nat.succ_pos _, Or.inl ((ho0 _ _).2 ⟨hxy, h⟩)⟩
      · rcases i with _ | i
        · exact ((ho0 _ _).1 h).1
        · obtain ⟨hy, h'⟩ := hos _ _ _ h
          exact hout _ _ _ _ h'
      · obtain ⟨k, rfl⟩ : ∃ k, i' = k + 1 := ⟨i' - 1, by omega⟩
        obtain ⟨hy, h1'⟩ := hos _ _ _ h1
        have hxy : G.Adj x y := hout _ _ _ _ h1'
        rcases i with _ | i
        · obtain ⟨hw, hwr⟩ := (ho0 _ _).1 h2
          obtain ⟨hz, hzr⟩ := (ho0 _ _).1 h3
          rw [hy] at hzr
          by_cases hwz : w = z
          · subst hwz
            exact not_triangle htri hxy hw hz
          · have hyw : y ≠ w := by rintro rfl; exact absurd hy hwr.ne
            have hxz : x ≠ z := by rintro rfl; exact absurd rfl hzr.ne
            have hp : (SimpleGraph.Walk.cons hz.symm (.cons hxy.symm (.cons hw .nil))).IsPath := by
              simp [SimpleGraph.Walk.cons_isPath_iff, hz.ne', hxy.ne', hw.ne, Ne.symm hwz, hyw,
                hxz.symm]
            exact absurd hy (Convex.support (hlt (r x)) hzr hwr hp (by simp)
              (z := y) (by simp)).ne
        · obtain ⟨hw, h2'⟩ := hos _ _ _ h2
          rw [ho (r x) ⟨y, hy⟩] at h3
          obtain ⟨z', h3', -⟩ := Option.map_eq_some_iff.1 h3
          exact hcross _ _ _ _ _ _ _ (by omega) h1' h2' h3'

/-- The labels `(ρ, e, (ρ_i))` of the written proof. The length of the list is `D`, and its `i`-th
entry is the colour of the neighbour of level `i`, if there is one. -/
abbrev Label : Type := ℕ × ℕ × List (Option ℕ)

namespace Label

/-- The number of levels of a label. -/
def depth (a : Label) : ℕ := a.2.2.length

/-- The colour of the neighbour of level `i`, if there is one. -/
def level (a : Label) (i : ℕ) : Option ℕ := (a.2.2[i]?).join

lemma lt_depth {a : Label} {i n : ℕ} (h : a.level i = some n) : i < a.depth := by
  by_contra hi
  rw [level, List.getElem?_eq_none (not_lt.1 hi)] at h
  simp at h

/-- The label `a` can belong to a vertex `x` and `b` to a vertex `y` with `x → y`. The last
condition is (2.2). -/
def Arrow (a b : Label) : Prop :=
  ∃ i, i < b.depth ∧ a.level i = some b.1 ∧ ∀ k < i, a.level k = none ∨ b.level k = none

end Label

/-- The countable graph `H₀` of Theorem 1. Two labels are adjacent if they have different colours
and satisfy the conditions that hold for the labels of the ends of an edge. -/
def target : SimpleGraph Label where
  Adj a b := a.1 ≠ b.1 ∧ (hensonGraph.Adj a.2.1 b.2.1 ∨ a.Arrow b ∨ b.Arrow a)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp (fun h => h.symm) Or.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Theorem 1, the homomorphism.** Every graph of girth at least `7`, of any cardinality, has a
homomorphism to `target`. -/
theorem nonempty_hom_target {V : Type u} (G : SimpleGraph V) (hG : 7 ≤ G.egirth) :
    Nonempty (G →g target) := by
  obtain ⟨ρ⟩ := exists_nat_coloring (noFourCycle_of_egirth (le_trans (by decide) hG))
  obtain ⟨D, out, e, h1, h2, h3⟩ := exists_cells _ V G rfl hG
  let f : V → Label := fun x => (ρ x, e x, List.ofFn fun i : Fin (D x) => (out x i).map ρ)
  have hd : ∀ x, (f x).depth = D x := fun x => List.length_ofFn
  have hl : ∀ x i, i < D x → (f x).level i = (out x i).map ρ := by
    intro x i hi
    simp [f, Label.level, hi]
  have hl' : ∀ x i, out x i = none → (f x).level i = none := by
    intro x i h
    by_cases hi : i < D x
    · rw [hl x i hi, h]; rfl
    · by_contra hne
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hne
      exact hi (hd x ▸ Label.lt_depth hn)
  have harrow : ∀ x y i, i < D x → i < D y → out x i = some y → (f x).Arrow (f y) := by
    intro x y i hx hy h
    refine ⟨i, by rwa [hd], by rw [hl x i hx, h]; rfl, fun k hk => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (mt (hl' x k) hne.1)
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (mt (hl' y k) hne.2)
    exact h3 x y w z k i hk h hw hz
  refine ⟨f, fun {x y} hxy => ⟨ρ.valid hxy, ?_⟩⟩
  rcases h1 x y hxy with h | ⟨i, hx, hy, h | h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (harrow x y i hx hy h))
  · exact Or.inr (Or.inr (harrow y x i hy hx h))

/-- **Theorem 1, no infinite clique.** The graph `target` does not contain the countably infinite
complete graph. -/
theorem target_free : (⊤ : SimpleGraph ℕ).Free target := by
  rintro ⟨⟨a, ha⟩⟩
  have hadj : ∀ i j, i ≠ j → target.Adj (a i) (a j) := fun i j h => a.map_adj h
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hne : ∀ i, ∀ᶠ j in (U : Filter ℕ), j ≠ i := fun i =>
    (Set.finite_singleton i).compl_mem_hyperfilter
  -- the type of the pair `(i, j)` is constant for almost all `j`
  have htype : ∀ i, (∀ᶠ j in (U : Filter ℕ), hensonGraph.Adj (a i).2.1 (a j).2.1) ∨
      ∃ δ, ∀ᶠ j in (U : Filter ℕ), (a j).level δ = some (a i).1 ∧
        ∀ k < δ, (a j).level k = none ∨ (a i).level k = none := by
    intro i
    have h1 : ∀ᶠ j in (U : Filter ℕ), hensonGraph.Adj (a i).2.1 (a j).2.1 ∨ (a i).Arrow (a j) ∨
        (a j).Arrow (a i) := (hne i).mono fun j hj => (hadj i j hj.symm).2
    rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or] at h1
    rcases h1 with h1 | h1 | h1
    · exact Or.inl h1
    · -- case (b): the colours of almost all `a j` lie in a finite set
      exfalso
      have h2 : ∀ᶠ j in (U : Filter ℕ), ∃ k ∈ Set.Iio (a i).depth, (a i).level k = some (a j).1 :=
        h1.mono fun j ⟨k, _, hk, _⟩ => ⟨k, Label.lt_depth hk, hk⟩
      rw [Ultrafilter.eventually_exists_mem_iff (Set.finite_Iio _)] at h2
      obtain ⟨k, -, hk⟩ := h2
      obtain ⟨j, hj⟩ := hk.exists
      obtain ⟨j', hj', hjj'⟩ := (hk.and (hne j)).exists
      exact (hadj j' j hjj').1 (Option.some_inj.1 (hj'.symm.trans hj))
    · right
      have h2 : ∀ᶠ j in (U : Filter ℕ), ∃ k ∈ Set.Iio (a i).depth, (a j).level k = some (a i).1 ∧
          ∀ l < k, (a j).level l = none ∨ (a i).level l = none :=
        h1.mono fun j ⟨k, hd, hk⟩ => ⟨k, hd, hk⟩
      rw [Ultrafilter.eventually_exists_mem_iff (Set.finite_Iio _)] at h2
      obtain ⟨k, -, hk⟩ := h2
      exact ⟨k, hk⟩
  have h1 := Filter.Eventually.of_forall (f := (U : Filter ℕ)) htype
  rw [Ultrafilter.eventually_or] at h1
  rcases h1 with h1 | h1
  · -- case (a): a triangle in Henson's graph
    obtain ⟨i, hi⟩ := h1.exists
    obtain ⟨j, hj, hij⟩ := (h1.and hi).exists
    obtain ⟨k, hik, hjk⟩ := (hi.and hj).exists
    exact not_triangle isHenson_hensonGraph.cliqueFree hij hik hjk
  · -- case (c)
    obtain ⟨i, δ, hδ⟩ := h1.exists
    have hinf : {j | (∃ δ', ∀ᶠ l in (U : Filter ℕ), (a l).level δ' = some (a j).1 ∧
        ∀ k < δ', (a l).level k = none ∨ (a j).level k = none) ∧
          (a j).level δ = some (a i).1}.Infinite := by
      intro hfin
      have h2 : ∀ᶠ j in (U : Filter ℕ), _ := h1.and hδ
      obtain ⟨j, hj, hj'⟩ := (h2.and hfin.compl_mem_hyperfilter).exists
      exact hj' ⟨hj.1, hj.2.1⟩
    -- the levels of these `j` are distinct, so one of them exceeds `δ`
    choose! d hd using fun j (hj : ∃ δ', ∀ᶠ l in (U : Filter ℕ), (a l).level δ' = some (a j).1 ∧
        ∀ k < δ', (a l).level k = none ∨ (a j).level k = none) => hj
    have hinj : Set.InjOn d {j | (∃ δ', ∀ᶠ l in (U : Filter ℕ), (a l).level δ' = some (a j).1 ∧
        ∀ k < δ', (a l).level k = none ∨ (a j).level k = none) ∧
          (a j).level δ = some (a i).1} := by
      intro j hj j' hj' hjj'
      by_contra hne'
      obtain ⟨l, hl, hl'⟩ := ((hd j hj.1).and (hd j' hj'.1)).exists
      rw [← hjj'] at hl'
      exact (hadj j j' hne').1 (Option.some_inj.1 (hl.1.symm.trans hl'.1))
    obtain ⟨n, ⟨j, hj, rfl⟩, hn⟩ := (hinf.image hinj).exists_gt δ
    obtain ⟨l, hl, hl'⟩ := ((hd j hj.1).and hδ).exists
    rcases hl.2 δ hn with h | h
    · rw [hl'.1] at h; exact absurd h (by simp)
    · rw [hj.2] at h; exact absurd h (by simp)

end GirthCliqueFreeTargets
