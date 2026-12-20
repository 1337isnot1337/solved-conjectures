import Conjectures.KitaevForest

/-!
# Exposing four independent letters

For a prescribed set J of letters, maximize the Hall deficit after J
is forbidden. The labels outside a maximizing set can be matched outside
its neighbors and J. This gives the two-root reduction directly. For the
three-unit drop, a smallest maximizer supplies the reversed tree.
-/

namespace KitaevTours.Surplus
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y S U J K : Finset V}

/-- The matching leaves every member of J exposed. -/
def Exposes (G : SimpleGraph V) (X S J : Finset V) : Prop :=
  ∃ f : S → V, Function.Injective f ∧ ∀ s, f s ∈ X \ J ∧ G.Adj s.val (f s)

namespace Exposure

def block (G : SimpleGraph V) (X J U : Finset V) :=
  J ∪ neighborsIn G X U

private theorem block_sub (hJ : J ⊆ X) : block G X J U ⊆ X :=
  union_subset hJ (filter_subset _ _)

private theorem restricted (G : SimpleGraph V) (X J U : Finset V) :
    neighborsIn G (X \ J) U = neighborsIn G X U \ J := by
  ext v
  simp only [mem_within,mem_sdiff]
  tauto

private theorem block_size (G : SimpleGraph V) (X J U : Finset V) :
    (block G X J U).card = J.card + (neighborsIn G (X \ J) U).card := by
  have eq : block G X J U = J ∪ neighborsIn G (X \ J) U := by
    rw [block,restricted]
    ext v
    simp only [mem_union,mem_sdiff]
    tauto
  rw [eq,restricted,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx

private theorem test : Exposes G X S J ↔
    ∀ U ⊆ S, U.card + J.card ≤ (block G X J U).card := by
  constructor
  · rintro ⟨f,inj,edges⟩ U hU
    let g (u : U) := f ⟨u.val,hU u.property⟩
    have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun v : S => v.val) (inj h))
    have sub : univ.image g ⊆ neighborsIn G (X \ J) U := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      have e := edges ⟨u.val,hU u.property⟩
      exact mem_within.mpr ⟨e.1,u.val,u.property,e.2⟩
    have hc := card_le_card sub
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at hc
    rw [block_size]
    omega
  intro hall
  apply hall_matching
  intro U hU
  specialize hall U hU
  rw [block_size] at hall
  omega

private structure Best (G : SimpleGraph V) (X S J U : Finset V) : Prop where
  sub : U ⊆ S
  optimal : ∀ W ⊆ S, W.card + (block G X J U).card ≤ U.card + (block G X J W).card
  least : ∀ W ⊆ S, U.card + (block G X J W).card ≤ W.card + (block G X J U).card →
    U.card ≤ W.card

private theorem exists_best (G : SimpleGraph V) (X S J : Finset V) :
    ∃ U, Best G X S J U := by
  let score (W : Finset V) : ℤ := (W.card : ℤ) - (block G X J W).card
  obtain ⟨W,hw,maximal⟩ := exists_max_image S.powerset score ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  let top := S.powerset.filter fun Z => score W ≤ score Z
  have hn : top.Nonempty := ⟨W,mem_filter.mpr ⟨hw,le_rfl⟩⟩
  obtain ⟨U,hu,least⟩ := exists_min_image top card hn
  obtain ⟨sub,he⟩ := mem_filter.mp hu
  refine ⟨U,mem_powerset.mp sub,?_,?_⟩
  · intro Z hZ
    have h := (maximal Z (mem_powerset.mpr hZ)).trans he
    unfold score at h
    omega
  intro Z hZ h
  refine least Z (mem_filter.mpr ⟨mem_powerset.mpr hZ,he.trans ?_⟩)
  unfold score
  omega

private theorem Best.deficient (h : Best G X S J U) (no : ¬Exposes G X S J) :
    (block G X J U).card < U.card + J.card := by
  by_contra! ge
  apply no
  apply test.mpr
  intro W hW
  have := h.optimal W hW
  omega

private theorem Best.residual (h : Best G X S J U) :
    Exposes G X (S \ U) (block G X J U) := by
  apply hall_matching
  intro W sub
  have hd : Disjoint U W := disjoint_left.mpr fun _ hu hw => (mem_sdiff.mp (sub hw)).2 hu
  have eq : block G X J (U ∪ W) = block G X J U ∪ neighborsIn G (X \ block G X J U) W := by
    ext x
    rw [restricted]
    have split : (∃ v, (v ∈ U ∨ v ∈ W) ∧ G.Adj v x) ↔
        (∃ v ∈ U, G.Adj v x) ∨ (∃ v ∈ W, G.Adj v x) := by
      constructor
      · rintro ⟨v,hu|hw,e⟩
        · exact .inl ⟨v,hu,e⟩
        exact .inr ⟨v,hw,e⟩
      rintro (⟨v,hv,e⟩|⟨v,hv,e⟩)
      · exact ⟨v,.inl hv,e⟩
      exact ⟨v,.inr hv,e⟩
    simp only [block,mem_union,mem_sdiff,mem_within,split]
    have logic (p q r s : Prop) : (p ∨ q ∧ (r ∨ s)) ↔
        (p ∨ q ∧ r) ∨ (q ∧ s) ∧ ¬(p ∨ q ∧ r) := by tauto
    exact logic _ _ _ _
  have disj : Disjoint (block G X J U) (neighborsIn G (X \ block G X J U) W) :=
    disjoint_left.mpr fun _ hx he => (mem_sdiff.mp (mem_within.mp he).1).2 hx
  have hm := h.optimal _ (union_subset h.sub (sub.trans sdiff_subset))
  rw [eq,card_union_of_disjoint disj,card_union_of_disjoint hd] at hm
  omega

end Exposure

/-- Delete letters Y and labels U. Each deleted label has all its
old neighbors in Y, and the other labels still have a matching. -/
structure Removal (G : SimpleGraph V) (X S Y U : Finset V) : Prop where
  letters : Y ⊆ X
  labels : U ⊆ S
  covered : neighborsIn G X U ⊆ Y
  residual : Exposes G X (S \ U) Y

theorem Removal.neighborhood [Fintype V] (h : Removal G X S Y U)
    (eq : S = neighbors G X) : neighbors G (X \ Y) = S \ U := by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,e⟩ := mem_neighbors.mp hv
    obtain ⟨xx,xy⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨by rw [eq]; exact mem_neighbors.mpr ⟨x,xx,e⟩,?_⟩
    exact fun hu => xy (h.covered (mem_within.mpr ⟨xx,v,hu,e.symm⟩))
  intro hv
  obtain ⟨f,_,edges⟩ := h.residual
  have e := edges ⟨v,hv⟩
  exact mem_neighbors.mpr ⟨f ⟨v,hv⟩,e.1,e.2.symm⟩

theorem Removal.strict (h : Removal G X S Y U)
    (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (W : Finset V) (hw : W ⊆ U) (ne : W.Nonempty) :
    W.card < (neighborsIn G Y W).card := by
  refine (hall W (hw.trans h.labels) ne).trans_le (card_le_card ?_)
  intro x hx
  obtain ⟨xx,v,hv,e⟩ := mem_within.mp hx
  exact mem_within.mpr ⟨h.covered (mem_within.mpr ⟨xx,v,hw hv,e⟩),v,hv,e⟩

namespace Exposure

private theorem grow_roots
    (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card) :
    ∃ R, Grown G R X S ∧ X.card = R.card + S.card := by
  obtain ⟨f,inj,edges⟩ := hall_matching (G := G) (X := X) (S := S) (by
    intro W hw
    by_cases ne : W.Nonempty
    · exact (hall W hw ne).le
    simp [not_nonempty_iff_eq_empty.mp ne])
  have h := forest_of_matching hall inj edges
  exact ⟨_,h,h.size⟩

private theorem add_spare (h : Exposes G X (S \ U) Y)
    (hy : Y ⊆ X) (hu : U ⊆ S) (d : S.card + 2 ≤ X.card)
    (small : Y.card = U.card + 1) :
    ∃ Z : Finset V, Y ⊆ Z ∧ Z ⊆ X ∧ Z.card = U.card + 2 ∧ Exposes G X (S \ U) Z := by
  obtain ⟨f,inj,edges⟩ := h
  let M := univ.image f
  have size : M.card = S.card - U.card := by
    unfold M
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,card_sdiff_of_subset hu]
  have spare : ∃ z ∈ X, z ∉ Y ∪ M := by
    by_contra! full
    have sub : X ⊆ Y ∪ M := full
    have := (card_le_card sub).trans (card_union_le _ _)
    have := card_le_card hu
    omega
  obtain ⟨z,hz,h⟩ := spare
  have fresh := fun (hy' : z ∈ Y) => h (mem_union_left _ hy')
  refine ⟨insert z Y,subset_insert _ _,insert_subset hz hy,by rw [card_insert_of_notMem fresh]; omega,
    f,inj,?_⟩
  intro t
  obtain ⟨ht,e⟩ := edges t
  obtain ⟨tx,ty⟩ := mem_sdiff.mp ht
  refine ⟨mem_sdiff.mpr ⟨tx,?_⟩,e⟩
  intro he
  have eq := (mem_insert.mp he).resolve_right ty
  exact h (mem_union_right _ (eq ▸ mem_image_of_mem f (mem_univ t)))

/-- If a triple cannot be exposed, remove a region containing the
triple with exactly two roots. -/
theorem two (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (d : S.card + 2 ≤ X.card) (sub : J ⊆ X) (three : J.card = 3)
    (no : ¬Exposes G X S J) :
    ∃ Y U R : Finset V, J ⊆ Y ∧ Removal G X S Y U ∧ Y.card = U.card + 2 ∧
      R.card = 2 ∧ Grown G R Y U := by
  obtain ⟨U,best⟩ := exists_best G X S J
  let B := block G X J U
  have jb : J ⊆ B := subset_union_left
  have nb : neighborsIn G X U ⊆ B := subset_union_right
  have bx : B ⊆ X := block_sub sub
  have upper : B.card < U.card + J.card := best.deficient no
  have ne : U.Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty,card_empty] at upper
    have := card_le_card jb
    omega
  have lower := (hall _ best.sub ne).trans_le (card_le_card nb)
  have region : ∃ Y : Finset V, B ⊆ Y ∧ Y ⊆ X ∧ Y.card = U.card + 2 ∧
      Exposes G X (S \ U) Y := by
    by_cases eq : B.card = U.card + 2
    · exact ⟨B,Subset.rfl,bx,eq,best.residual⟩
    exact add_spare best.residual bx best.sub d (show B.card = U.card + 1 by omega)
  obtain ⟨Y,by',yx,size,left⟩ := region
  have remove : Removal G X S Y U := ⟨yx,best.sub,nb.trans by',left⟩
  obtain ⟨R,tree,hR⟩ := grow_roots (remove.strict hall)
  exact ⟨Y,U,R,jb.trans by',remove,size,by omega,tree⟩

private theorem Best.reverse_hall (h : Best G X S K U) :
    ∀ W ⊆ block G X K U \ K, W.Nonempty → W.card < (neighborsIn G U W).card := by
  intro W sub ne
  let B := neighborsIn G U W
  let Y := block G X K U
  have wy : W ⊆ Y := sub.trans sdiff_subset
  have bu : B ⊆ U := filter_subset _ _
  have bn : B.Nonempty := by
    obtain ⟨v,hv⟩ := ne
    obtain ⟨hy,nk⟩ := mem_sdiff.mp (sub hv)
    obtain ⟨_,u,hu,e⟩ := mem_within.mp ((mem_union.mp hy).resolve_left nk)
    exact ⟨u,mem_within.mpr ⟨hu,v,hv,e.symm⟩⟩
  have lost : block G X K (U \ B) ⊆ Y \ W := by
    intro x hx
    rcases mem_union.mp hx with hk|hx
    · exact mem_sdiff.mpr ⟨mem_union_left _ hk,fun hw => (mem_sdiff.mp (sub hw)).2 hk⟩
    obtain ⟨xx,u,hu,e⟩ := mem_within.mp hx
    obtain ⟨uu,no⟩ := mem_sdiff.mp hu
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_within.mpr ⟨xx,u,uu,e⟩),
      fun hw => no (mem_within.mpr ⟨uu,x,hw,e.symm⟩)⟩
  have sz := card_le_card lost
  rw [card_sdiff_of_subset wy] at sz
  have hp := card_pos.mpr bn
  have := card_le_card bu
  have := card_le_card wy
  change W.card < B.card
  by_contra! small
  have hh := h.least (U \ B) (sdiff_subset.trans h.sub) (by
    change _ ≤ _ + Y.card
    rw [card_sdiff_of_subset bu]
    omega)
  rw [card_sdiff_of_subset bu] at hh
  omega

/-- When every triple can be exposed but the whole four-set cannot,
the removed labels form a tree whose own edge labels are Y minus K. -/
theorem three (sub : K ⊆ X) (four : K.card = 4)
    (every : ∀ J ⊆ K, J.card = 3 → Exposes G X S J)
    (no : ¬Exposes G X S K) :
    ∃ Y U : Finset V, K ⊆ Y ∧ Y = neighborsIn G X U ∧ Removal G X S Y U ∧
      Y.card = U.card + 3 ∧ ∃ r, Grown G {r} U (Y \ K) := by
  obtain ⟨U,best⟩ := exists_best G X S K
  let Y := block G X K U
  have ky : K ⊆ Y := subset_union_left
  have ny : neighborsIn G X U ⊆ Y := subset_union_right
  have upper : Y.card < U.card + K.card := best.deficient no
  have lower (v) (hv : v ∈ K) :
      U.card + 3 ≤ (block G X (K.erase v) U).card := by
    have size : (K.erase v).card = 3 := by rw [card_erase_of_mem hv,four]
    have h := test.mp (every _ (erase_subset _ _) size) U best.sub
    rwa [size] at h
  have inc (v) : block G X (K.erase v) U ⊆ Y :=
    union_subset ((erase_subset _ _).trans ky) ny
  have size : Y.card = U.card + 3 := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < K.card by omega)
    have := (lower _ hv).trans (card_le_card (inc v))
    omega
  have eq : Y = neighborsIn G X U := by
    refine Subset.antisymm ?_ ny
    intro v hv
    by_contra bad
    have vk := (mem_union.mp hv).resolve_right bad
    have strict : block G X (K.erase v) U ⊂ Y := by
      refine ⟨inc v,fun h => ?_⟩
      exact (mem_erase.mp ((mem_union.mp (h hv)).resolve_right bad)).1 rfl
    have := card_lt_card strict
    have := lower v vk
    omega
  have rel : Removal G X S Y U := ⟨block_sub sub,best.sub,ny,best.residual⟩
  obtain ⟨R,tree,card⟩ := grow_roots best.reverse_hall
  change U.card = R.card + (Y \ K).card at card
  rw [card_sdiff_of_subset ky] at card
  have := card_le_card ky
  obtain ⟨r,hr⟩ := card_eq_one.mp (show R.card = 1 by omega)
  exact ⟨Y,U,ky,eq,rel,size,r,hr ▸ tree⟩

/-- The three alternatives for a four-set in the independent side.
The labels still to be processed retain a matching in each case. -/
theorem four (hall : ∀ W ⊆ S, W.Nonempty → W.card < (neighborsIn G X W).card)
    (d : S.card + 2 ≤ X.card) (sub : K ⊆ X) (size : K.card = 4) :
    Exposes G X S K ∨
    (∃ Y U : Finset V, K ⊆ Y ∧ Y = neighborsIn G X U ∧ Removal G X S Y U ∧
      Y.card = U.card + 3 ∧ ∃ r, Grown G {r} U (Y \ K)) ∨
    (∃ J ⊆ K, J.card = 3 ∧ ∃ Y U R : Finset V, J ⊆ Y ∧ Removal G X S Y U ∧
      Y.card = U.card + 2 ∧ R.card = 2 ∧ Grown G R Y U) := by
  by_cases all : Exposes G X S K
  · exact .inl all
  by_cases triples : ∀ J ⊆ K, J.card = 3 → Exposes G X S J
  · exact .inr (.inl (three sub size triples all))
  push Not at triples
  obtain ⟨J,hj,hc,no⟩ := triples
  exact .inr (.inr ⟨J,hj,hc,two hall d (hj.trans sub) hc no⟩)

end Exposure
end
end KitaevTours.Surplus
