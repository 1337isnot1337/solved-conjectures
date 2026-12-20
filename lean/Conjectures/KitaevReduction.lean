import Conjectures.KitaevFourLetters

/-!
# Iterating the four-letter reduction

Trim a tight set whenever strict Hall fails. Otherwise use the four
letters as long as at least two letters are free and the induced order
pattern persists. Every deletion strictly reduces the independent set.
The resulting derivation retains the groups in their removal order.
-/

namespace KitaevTours.Surplus
open Finset Exposure
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {D : SemiTransitive G} {X Y Z U S : Finset V}

private theorem pair_image {f : U → V} (inj : Function.Injective f)
    (edges : ∀ u : U, G.Adj u.val (f u)) (hd : Disjoint (univ.image f) U) :
    ∃ m, MatchingOn G (univ.image f ∪ U) m := by
  have choice (v : V) : ∃ x : V, ∀ u : U, f u = v → x = u.val := by
    by_cases h : ∃ u, f u = v
    · obtain ⟨u,rfl⟩ := h
      exact ⟨u.val,fun w he => congrArg Subtype.val (inj he.symm)⟩
    exact ⟨v,fun u he => (h ⟨u,he⟩).elim⟩
  choose g hg using choice
  let m (v : V) := if h : v ∈ U then f ⟨v,h⟩ else g v
  have img (u : U) : f u ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
  have forward (u : U) : m u.val = f u := by simp [m,u.property]
  have back (u : U) : m (f u) = u.val := by
    rw [show m (f u) = g (f u) from dite_eq_right (disjoint_left.mp hd (img u))]
    exact hg _ _ rfl
  refine ⟨m,?_⟩
  intro v hv
  rcases mem_union.mp hv with left|right
  · obtain ⟨u,_,rfl⟩ := mem_image.mp left
    rw [back,forward]
    exact ⟨mem_union_right _ u.property,rfl,(edges u).symm⟩
  let u : U := ⟨v,right⟩
  change m u.val ∈ _ ∧ m (m u.val) = u.val ∧ G.Adj u.val (m u.val)
  rw [forward,back]
  exact ⟨mem_union_left _ (img u),rfl,edges u⟩

variable [Fintype V]

/-- The independent set and its matching after some removals. -/
structure Stage (G : SimpleGraph V) (X : Finset V) : Prop where
  independent : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y
  matching : ∃ f : neighbors G X → V, Function.Injective f ∧
    ∀ s, f s ∈ X ∧ G.Adj s.val (f s)

theorem Optimum.stage (h : Optimum G X) : Stage G X :=
  ⟨h.independent,h.matching⟩

omit [DecidableEq V] in
theorem Stage.disjoint (h : Stage G X) : Disjoint X (neighbors G X) := by
  refine disjoint_left.mpr fun x hx hs => ?_
  obtain ⟨v,hv,e⟩ := mem_neighbors.mp hs
  exact h.independent v hv x hx e

theorem Stage.remaining (h : Stage G X) (remove : Removal G X (neighbors G X) Y U) :
    Stage G (X \ Y) := by
  refine ⟨fun x hx y hy => h.independent x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1,?_⟩
  rw [remove.neighborhood rfl]
  exact remove.residual

/-- The removed vertices in a trim are paired by the original matching. -/
structure Trim (G : SimpleGraph V) (Y U : Finset V) : Prop where
  nonempty : U.Nonempty
  size : Y.card = U.card
  paired : ∃ m, MatchingOn G (Y ∪ U) m

/-- A nonempty label set failing strict Hall can be trimmed at zero
surplus cost. Every available neighbor has to be used. -/
theorem Stage.trim (h : Stage G X) (hu : U ⊆ neighbors G X)
    (ne : U.Nonempty) (le : (neighborsIn G X U).card ≤ U.card) :
    ∃ Y, Removal G X (neighbors G X) Y U ∧ Trim G Y U := by
  obtain ⟨f,inj,edges⟩ := h.matching
  let g (u : U) := f ⟨u.val,hu u.property⟩
  have hi : Function.Injective g := fun _ _ e =>
    Subtype.ext (congrArg (fun s : neighbors G X => s.val) (inj e))
  let Y := univ.image g
  have size : Y.card = U.card := by
    unfold Y
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
  have sub : Y ⊆ neighborsIn G X U := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    have e := edges ⟨u.val,hu u.property⟩
    exact mem_within.mpr ⟨e.1,_,u.property,e.2⟩
  have yx : Y ⊆ X := sub.trans (filter_subset _ _)
  have eq := eq_of_subset_of_card_le sub (le.trans_eq size.symm)
  have adj (u : U) : G.Adj u.val (g u) := (edges ⟨u.val,hu u.property⟩).2
  refine ⟨Y,⟨yx,hu,eq.ge,?_⟩,ne,size,pair_image hi adj (h.disjoint.mono yx hu)⟩
  let j (s : ↥(neighbors G X \ U)) : ↥(neighbors G X) := ⟨s.val,(mem_sdiff.mp s.property).1⟩
  refine ⟨f ∘ j,inj.comp (fun _ _ he => Subtype.ext (congrArg (fun t : neighbors G X => t.val) he)),?_⟩
  intro s
  refine ⟨mem_sdiff.mpr ⟨(edges (j s)).1,?_⟩,(edges (j s)).2⟩
  intro hs
  obtain ⟨u,_,he⟩ := mem_image.mp hs
  have hv : u.val = s.val := congrArg (fun t : neighbors G X => t.val) (inj he)
  exact (mem_sdiff.mp s.property).2 (hv ▸ u.property)

def NoTwoTwo (D : SemiTransitive G) (X : Finset V) : Prop :=
  ∀ a b c d, [a,b,c,d].toFinset ⊆ X → ¬TwoTwo D a b c d

structure Terminal (D : SemiTransitive G) (X : Finset V) : Prop extends Stage G X where
  strict : ∀ U ⊆ neighbors G X, U.Nonempty → U.card < (neighborsIn G X U).card
  stop : X.card ≤ (neighbors G X).card + 1 ∨ NoTwoTwo D X

/-- A derivation in removal order. Induction on this object processes
the deleted regions in reverse order. -/
inductive Run (D : SemiTransitive G) : Finset V → Finset V → Prop
  | done {X : Finset V} (final : Terminal D X) : Run D X X
  | step {X Y U Z : Finset V} (start : Stage G X) (remove : Removal G X (neighbors G X) Y U)
      (piece : Trim G Y U ∨ Drop D Y U) (tail : Run D (X \ Y) Z) : Run D X Z

theorem Run.terminal (r : Run D X Z) : Terminal D Z := by
  induction r with
  | done h => exact h
  | step _ _ _ _ ih => exact ih

theorem Run.subset (r : Run D X Z) : Z ⊆ X := by
  induction r with
  | done => exact Subset.rfl
  | step _ _ _ _ ih => exact ih.trans sdiff_subset

theorem Stage.reduce (D : SemiTransitive G) (h : Stage G X) :
    ∃ Z, Run D X Z := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have next {Y U : Finset V} (remove : Removal G X (neighbors G X) Y U)
        (piece : Trim G Y U ∨ Drop D Y U) : ∃ Z, Run D X Z := by
      have size : 0 < Y.card := by
        rcases piece with trim|drop
        · rw [trim.size]
          exact card_pos.mpr trim.nonempty
        have := drop.bounds
        omega
      obtain ⟨Z,tail⟩ := ih _ (sdiff_ssubset remove.letters (card_pos.mp size)) (h.remaining remove)
      exact ⟨Z,.step h remove piece tail⟩
    by_cases hall : ∀ U ⊆ neighbors G X, U.Nonempty → U.card < (neighborsIn G X U).card
    · by_cases stop : X.card ≤ (neighbors G X).card + 1 ∨ NoTwoTwo D X
      · exact ⟨X,.done ⟨h,hall,stop⟩⟩
      have large : (neighbors G X).card + 2 ≤ X.card := by omega
      have order : ¬NoTwoTwo D X := fun no => stop (.inr no)
      unfold NoTwoTwo at order
      push Not at order
      obtain ⟨a,b,c,d,sub,pattern⟩ := order
      obtain ⟨Y,U,rem,drop⟩ := pattern.reduce sub h.disjoint h.independent hall large
      exact next rem (.inr drop)
    push Not at hall
    obtain ⟨U,sub,ne,le⟩ := hall
    obtain ⟨Y,rem,trim⟩ := h.trim sub ne le
    exact next rem (.inl trim)

/-- The five possible outcomes after the deletions have stopped. -/
inductive Outcome (D : SemiTransitive G) (X : Finset V) : Prop
  | matched (size : X.card = (neighbors G X).card)
      (paired : ∃ m, MatchingOn G (X ∪ neighbors G X) m)
  | sources (lo : (neighbors G X).card + 1 ≤ X.card)
      (hi : X.card ≤ (neighbors G X).card + 2) (admissible : Admissible D.costs X)
  | odd (size : X.card = (neighbors G X).card + 1)
      (tour : Covered (crossing G X) D.costs (X ∪ neighbors G X))
  | even (size : X.card = (neighbors G X).card + 2)
      (trees : Drop D X (neighbors G X))
  | large (size : (neighbors G X).card + 3 ≤ X.card) (order : NoTwoTwo D X)

theorem Terminal.outcome (final : Terminal D X) : Outcome D X := by
  obtain ⟨f,inj,edges⟩ := final.matching
  let S := neighbors G X
  let R := X \ univ.image f
  have forest : Grown G R X S := forest_of_matching final.strict inj edges
  have size := forest.size
  have apart : Disjoint X S := final.toStage.disjoint
  by_cases zero : R.card = 0
  · have sub : univ.image f ⊆ X := by
      intro x hx
      obtain ⟨s,_,rfl⟩ := mem_image.mp hx
      exact (edges s).1
    have eq : univ.image f = X := by
      apply eq_of_subset_of_card_le sub
      rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
      change X.card ≤ S.card
      omega
    apply Outcome.matched (show X.card = S.card by omega)
    have paired := pair_image inj (fun u => (edges u).2) (apart.mono_left sub)
    rwa [eq] at paired
  by_cases big : 3 ≤ R.card
  · have large : (neighbors G X).card + 3 ≤ X.card := by change S.card + 3 ≤ _; omega
    exact .large large (final.stop.resolve_left (by omega))
  by_cases admissible : Admissible D.costs X
  · exact .sources (show S.card + 1 ≤ _ by omega) (show X.card ≤ S.card + 2 by omega) admissible
  by_cases one : R.card = 1
  · obtain ⟨r,hr⟩ := card_eq_one.mp one
    rw [hr] at forest
    apply Outcome.odd (show X.card = S.card + 1 by omega)
    rcases forest.cross_outcomes D apart Subset.rfl final.independent with cover|potential
    · exact cover
    exact (admissible potential).elim
  have two : R.card = 2 := by omega
  have count : X.card = S.card + 2 := by omega
  exact .even count (.two count admissible ⟨R,two,forest⟩
    (forest.two_trees D two apart final.independent admissible))

theorem Run.smaller (run : Run D X Z) :
    neighbors G Z ⊆ neighbors G X ∧
      Z.card - (neighbors G Z).card ≤ X.card - (neighbors G X).card := by
  induction run with
  | done => exact ⟨Subset.rfl,le_rfl⟩
  | @step X Y U Z _ rem piece _ ih =>
    rw [rem.neighborhood rfl] at ih
    refine ⟨ih.1.trans sdiff_subset,ih.2.trans ?_⟩
    rcases piece with trim|drop
    · have := card_le_card rem.labels
      have := card_le_card rem.letters
      rw [card_sdiff_of_subset rem.letters,card_sdiff_of_subset rem.labels,trim.size]
      have := trim.size
      omega
    have := rem.decrease drop
    omega

/-- Start at a smallest maximum-surplus set, and retain a complete
derivation to one of the terminal cases. -/
theorem reduction (D : SemiTransitive G) :
    ∃ X Z, Optimum G X ∧ Run D X Z ∧ Outcome D Z := by
  obtain ⟨X,opt⟩ := exists_optimum G
  obtain ⟨Z,run⟩ := opt.stage.reduce D
  exact ⟨X,Z,opt,run,run.terminal.outcome⟩

end
end KitaevTours.Surplus
