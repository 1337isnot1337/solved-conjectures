import WildProjection

/-!
# Team conditions stated on the original edge colours

The set U consists of the 21 ordinary vertices. A colour is regular
when it pairs the two teams opposite its missed point across. In a
completed factorization these pairs exhaust both teams, leaving the
home team and the root paired internally.
-/

namespace WildFour
open Finset Factorization

variable {V W C : Type*} [DecidableEq V]

/-- The ordinary vertices are partitioned into three teams of seven. -/
structure TeamPartition (U A B D : Finset V) : Prop where
  sizeA : A.card = 7
  sizeB : B.card = 7
  sizeD : D.card = 7
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D
  cover : A ∪ B ∪ D = U

/-- A vertex of H is missed by c on the ordinary vertices U.
The diagonal entries of the colour function are immaterial. -/
def HomeColour (col : V → V → C) (U H : Finset V) (c : C) : Prop :=
  ∃ x ∈ H, ∀ y ∈ U, x ≠ y → col x y ≠ c

/-- Each point on one side has a partner on the opposite side. -/
def CrossColour (col : V → V → C) (B D : Finset V) (c : C) : Prop :=
  ∀ x ∈ B, ∃ y ∈ D, col x y = c

def TeamRegular (col : V → V → C) (U A B D : Finset V) (c : C) : Prop :=
  (HomeColour col U A c → CrossColour col B D c) ∧
  (HomeColour col U B c → CrossColour col D A c) ∧
  (HomeColour col U D c → CrossColour col A B c)

/-- At least eighteen colours are regular. The three exceptions, if
present, may have missed points on three different teams. -/
def TeamCondition (col : V → V → C) (U A B D : Finset V) : Prop :=
  ∃ X : Finset C, (∀ c ∉ X, TeamRegular col U A B D c) ∧ X.card ≤ 3

variable [DecidableEq W] {U A B D : Finset V} {z : W}
    {F : Factorization W C} {col : V → V → C} {i : V → W}

private theorem mapped_teams (t : TeamPartition U A B D) (inj : Function.Injective i)
    (cover : ∀ y, y ≠ z ↔ y ∈ U.image i) :
    ThreeTeams z (A.image i) (B.image i) (D.image i) := by
  have sep {X Y : Finset V} (h : Disjoint X Y) : Disjoint (X.image i) (Y.image i) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨x',hx',eq⟩ := mem_image.mp hy'
    exact disjoint_left.mp h hx (inj eq ▸ hx')
  refine ⟨(card_image_of_injective _ inj).trans t.sizeA,
    (card_image_of_injective _ inj).trans t.sizeB,
    (card_image_of_injective _ inj).trans t.sizeD, sep t.ab, sep t.ad, sep t.bd, ?_⟩
  intro y
  rw [cover, ← t.cover, image_union, image_union]

private theorem from_cross {X Y Z : Finset W} {c : C} (t : ThreeTeams z X Y Z)
    (cross : ∀ y ∈ Y, F.mate c y ∈ Z) : F.RegularHome z X Y Z c := by
  have eq : Y.image (F.mate c) = Z := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr cross
    rw [card_image_of_injective _ (F.mate_inj c), t.sizeB, t.sizeD]
  have back (w : W) (hw : w ∈ Z) : F.mate c w ∈ Y := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (show w ∈ Y.image (F.mate c) by rwa [eq])
    rwa [F.invol]
  refine ⟨?_,cross,back⟩
  intro x hx
  have outside : x ∉ Y ∧ x ∉ Z := by
    rcases mem_insert.mp hx with rfl | h
    · exact ⟨t.rootB,t.rootD⟩
    exact ⟨disjoint_left.mp t.ab h,disjoint_left.mp t.ad h⟩
  rcases t.cases (F.mate c x) with h | h | h | h
  · exact mem_insert.mpr (.inl h)
  · exact mem_insert_of_mem h
  · exact (outside.2 (F.invol c x ▸ cross _ h)).elim
  exact (outside.1 (F.invol c x ▸ back _ h)).elim

/-- Pass from the original colour data to the two established
upper bounds on a completion. Only the ordinary vertices have to
agree with the given colouring. -/
theorem TeamCondition.completed [Fintype W] [Fintype C]
    (condition : TeamCondition col U A B D) (teams : TeamPartition U A B D)
    (inj : Function.Injective i) (cover : ∀ y, y ≠ z ↔ y ∈ U.image i)
    (same : ∀ x y, F.colour (i x) (i y) = col x y) :
    F.Winning14 z ∧ F.FullWinning14 := by
  classical
  have t := mapped_teams teams inj cover
  have home {H : Finset V} {c : C} (hc : F.mate c z ∈ H.image i) :
      HomeColour col U H c := by
    obtain ⟨x,hx,h⟩ := mem_image.mp hc
    refine ⟨x,hx,?_⟩
    intro y hy ne eq
    have arc := (F.edge c _ _ (inj.ne ne)).mp ((same x y).trans eq)
    rw [h,F.invol] at arc
    exact (cover _).mpr (mem_image_of_mem i hy) arc.symm
  have cross {X Y : Finset V} {c : C} (dis : Disjoint (X.image i) (Y.image i))
      (hc : CrossColour col X Y c) : ∀ x ∈ X.image i, F.mate c x ∈ Y.image i := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨y,hy,eq⟩ := hc x hx
    have ne : i x ≠ i y := fun h => disjoint_left.mp dis (h ▸ hw) (mem_image_of_mem i hy)
    exact mem_image.mpr ⟨y,hy,((F.edge c _ _ ne).mp ((same x y).trans eq)).symm⟩
  obtain ⟨X,ok,cap⟩ := condition
  have reg (c : C) (hc : c ∉ X) :
      F.RegularThree z (A.image i) (B.image i) (D.image i) c := by
    obtain ⟨ra,rb,rd⟩ := ok c hc
    exact ⟨fun h => from_cross t (cross t.bd (ra (home h))),
      fun h => from_cross t.rotate (cross t.ad.symm (rb (home h))),
      fun h => from_cross t.rotate.rotate (cross t.ab (rd (home h)))⟩
  have sub {P Q R : Finset W} (regular : ∀ c ∉ X, F.RegularThree z P Q R c) :
      univ.filter (fun c => ¬ F.RegularThree z P Q R c) ⊆ X := by
    intro c h
    exact by_contra (fun hc => (mem_filter.mp h).2 (regular c hc))
  exact t.fourteen_projection ((card_le_card (sub reg)).trans cap)

end WildFour
