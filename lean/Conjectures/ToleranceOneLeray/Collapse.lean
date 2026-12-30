import Conjectures.ToleranceOneLeray.Bounds
import Mathlib.Logic.Relation

/-!
# Collapsible complexes

Elementary collapses, collapsible complexes, and the theorem of Wegner that a `d`-collapsible
complex is `d`-Leray.
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

section Defs

variable {V : Type*}

/-- An elementary `e`-collapse: `α` has at most `e` elements, the faces of `K` that contain `α`
are exactly the sets between `α` and `β`, and `K'` is `K` without these faces. -/
def ElemCollapse (e : ℕ) (K K' : Set (Finset V)) : Prop :=
  ∃ α β : Finset V, α ⊆ β ∧ #α ≤ e ∧ (∀ ρ, ρ ∈ K ∧ α ⊆ ρ ↔ α ⊆ ρ ∧ ρ ⊆ β) ∧ K' = K \ {ρ | α ⊆ ρ}

/-- A sequence of elementary `e`-collapses leads from `K` to `K'`. -/
def Collapses (e : ℕ) : Set (Finset V) → Set (Finset V) → Prop :=
  Relation.ReflTransGen (ElemCollapse e)

/-- The complex `K` is `e`-collapsible: elementary `e`-collapses lead to the void complex. -/
def IsCollapsible (e : ℕ) (K : Set (Finset V)) : Prop := Collapses e K ∅

theorem ElemCollapse.mono {e e' : ℕ} (h : e ≤ e') {K K' : Set (Finset V)}
    (hK : ElemCollapse e K K') : ElemCollapse e' K K' := by
  obtain ⟨α, β, h1, h2, h3⟩ := hK
  exact ⟨α, β, h1, h2.trans h, h3⟩

theorem Collapses.mono {e e' : ℕ} (h : e ≤ e') {K K' : Set (Finset V)} (hK : Collapses e K K') :
    Collapses e' K K' := Relation.ReflTransGen.mono (fun _ _ => ElemCollapse.mono h) _ _ hK

theorem ElemCollapse.down {e : ℕ} {K K' : Set (Finset V)} (h : ElemCollapse e K K')
    (hK : Down K) : Down K' := by
  obtain ⟨α, β, -, -, -, rfl⟩ := h
  exact fun F hF G hG => ⟨hK _ hF.1 _ hG, fun h => hF.2 (Set.mem_ofPred_eq ▸ h.trans hG)⟩

theorem ElemCollapse.subset {e : ℕ} {K K' : Set (Finset V)} (h : ElemCollapse e K K') :
    K' ⊆ K := by
  obtain ⟨α, β, -, -, -, rfl⟩ := h
  exact Set.sdiff_subset

theorem Collapses.subset {e : ℕ} {K K' : Set (Finset V)} (h : Collapses e K K') : K' ⊆ K := by
  induction h with
  | refl => exact subset_rfl
  | tail _ h ih => exact h.subset.trans ih

/-- The steps for the members of a finite set, one after another. -/
theorem collapses_finset {ι : Type*} [DecidableEq ι] {e : ℕ} (f : Finset ι → Set (Finset V))
    (T : Finset ι)
    (h : ∀ S ⊆ T, ∀ i ∈ T, i ∉ S → Collapses e (f S) (f (insert i S))) :
    Collapses e (f ∅) (f T) := by
  suffices ∀ S ⊆ T, Collapses e (f ∅) (f S) from this T subset_rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => Relation.ReflTransGen.refl
  | insert i S hi ih =>
    intro hS
    have h1 : S ⊆ T := (subset_insert _ _).trans hS
    exact (ih h1).trans (h S h1 i (hS (mem_insert_self _ _)) hi)

/-- Collapses in a family of sets that do not meet `b` give collapses in a complex `L`, after `b`
has been added to all sets. The face `ν` must have no faces above `b ∪ ν` in `L` that do not come
from the family. -/
theorem Collapses.lift [DecidableEq V] {e : ℕ} {J J' : Set (Finset V)} (h : Collapses e J J')
    (b : Finset V) (hJ : ∀ ν ∈ J, Disjoint ν b) :
    ∀ L : Set (Finset V), (∀ ν ∈ J, ν ∉ J' → b ∪ ν ∈ L ∧ ∀ F ∈ L, b ∪ ν ⊆ F → F \ b ∈ J) →
      Collapses (e + #b) L (L \ {F | b ⊆ F ∧ F \ b ∈ J ∧ F \ b ∉ J'}) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro L _
    have : L \ {F | b ⊆ F ∧ F \ b ∈ J' ∧ F \ b ∉ J'} = L := by ext; simp
    rw [this]; exact Relation.ReflTransGen.refl
  | head h1 h2 ih =>
    rename_i J J₁
    intro L hL
    have hs := h1.subset
    have hs2 := Collapses.subset h2
    obtain ⟨α, β, hαβ, hα, hint, rfl⟩ := h1
    have hαJ : α ∈ J := ((hint α).mpr ⟨subset_rfl, hαβ⟩).1
    have hαb : Disjoint α b := hJ α hαJ
    have hαJ' : α ∉ J' := fun h => (hs2 h).2 (subset_rfl : α ⊆ α)
    have hβb : Disjoint β b := hJ β ((hint β).mpr ⟨hαβ, subset_rfl⟩).1
    have hsub : ∀ F : Finset V, b ∪ α ⊆ F ↔ b ⊆ F ∧ α ⊆ F \ b := fun F => by
      rw [union_subset_iff, subset_sdiff]; tauto
    have step : ElemCollapse (e + #b) L (L \ {F | b ∪ α ⊆ F}) := by
      refine ⟨b ∪ α, b ∪ β, union_subset_union_right hαβ, ?_, fun ρ => ?_, rfl⟩
      · exact (card_union_le _ _).trans (by omega)
      · constructor
        · rintro ⟨h3, h4⟩
          refine ⟨h4, ?_⟩
          have h5 := (hL α hαJ hαJ').2 ρ h3 h4
          have h6 := ((hint _).mp ⟨h5, ((hsub ρ).mp h4).2⟩).2
          rw [← union_sdiff_of_subset ((hsub ρ).mp h4).1]
          exact union_subset_union_right h6
        · rintro ⟨h3, h4⟩
          refine ⟨?_, h3⟩
          obtain ⟨h5, h6⟩ := (hsub ρ).mp h3
          have h7 : ρ \ b ⊆ β := fun x hx => by
            obtain ⟨h8, h9⟩ := mem_sdiff.mp hx
            exact (mem_union.mp (h4 h8)).resolve_left h9
          have h8 := (hint _).mpr ⟨h6, h7⟩
          have h9 := (hL _ h8.1 fun h => (hs2 h).2 h6).1
          rwa [union_sdiff_of_subset h5] at h9
    refine Relation.ReflTransGen.head step ?_
    have h3 := ih (fun ν hν => hJ ν (hs hν)) (L \ {F | b ∪ α ⊆ F}) (by
      intro ν hν hν'
      obtain ⟨h4, h5⟩ := hL ν (hs hν) hν'
      refine ⟨⟨h4, fun h => hν.2 ?_⟩, fun F hF hF' => ⟨h5 F hF.1 hF', fun h => hF.2 ?_⟩⟩
      · have := ((hsub _).mp h).2
        rwa [union_sdiff_left, sdiff_eq_self_of_disjoint (hJ ν (hs hν))] at this
      · exact (hsub F).mpr ⟨subset_union_left.trans hF', h⟩)
    suffices e : L \ {F | b ⊆ F ∧ F \ b ∈ J ∧ F \ b ∉ J'} = (L \ {F | b ∪ α ⊆ F}) \
        {F | b ⊆ F ∧ F \ b ∈ J \ {ρ | α ⊆ ρ} ∧ F \ b ∉ J'} by rw [e]; exact h3
    ext F
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, hsub]
    have h4 : α ⊆ F \ b → F \ b ∉ J' := fun h h' => (hs2 h').2 h
    constructor
    · rintro ⟨h5, h6⟩
      refine ⟨⟨h5, fun ⟨h7, h8⟩ => h6 ⟨h7, ?_, h4 h8⟩⟩, fun h7 => h6 ⟨h7.1, h7.2.1.1, h7.2.2⟩⟩
      exact (hL α hαJ hαJ').2 F h5 ((hsub F).mpr ⟨h7, h8⟩)
    · rintro ⟨⟨h5, h6⟩, h7⟩
      exact ⟨h5, fun h8 => h7 ⟨h8.1, ⟨h8.2.1, fun h9 => h6 ⟨h8.1, h9⟩⟩, h8.2.2⟩⟩

/-- A complex with a single maximal face collapses in one step. -/
theorem collapses_simplex (e : ℕ) (U : Finset V) : Collapses e {F | F ⊆ U} ∅ :=
  Relation.ReflTransGen.single ⟨∅, U, empty_subset _, by simp, fun ρ => by simp, by ext; simp⟩

/-- A complex on a finite set whose faces have at most `e` elements is `e`-collapsible. -/
theorem isCollapsible_of_card_le [Finite V] {e : ℕ} {K : Set (Finset V)}
    (he : ∀ F ∈ K, #F ≤ e) : IsCollapsible e K := by
  induction hn : K.ncard generalizing K with
  | zero =>
    rw [(Set.ncard_eq_zero K.toFinite).mp hn]; exact Relation.ReflTransGen.refl
  | succ n ih =>
    have hne : K.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h] at hn; simp at hn
    obtain ⟨F, hF, hmax⟩ := K.toFinite.exists_maximalFor (fun F : Finset V => #F) K hne
    have h1 : ∀ ρ ∈ K, F ⊆ ρ → ρ = F := fun ρ hρ h =>
      (eq_of_subset_of_card_le h (hmax hρ (card_le_card h))).symm
    have h2 : K \ {ρ | F ⊆ ρ} = K \ {F} := by
      ext ρ
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact and_congr_right fun hρ => not_congr ⟨h1 ρ hρ, fun h => h ▸ subset_rfl⟩
    refine Relation.ReflTransGen.head ⟨F, F, subset_rfl, he F hF, fun ρ => ?_, rfl⟩ ?_
    · exact ⟨fun h => ⟨h.2, (h1 ρ h.1 h.2).subset⟩, fun h =>
        ⟨subset_antisymm h.2 h.1 ▸ hF, h.1⟩⟩
    · rw [h2]
      exact ih (fun G hG => he G hG.1) (by rw [Set.ncard_sdiff_singleton_of_mem hF, hn]; rfl)

end Defs

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k] {ε : V → Finset V → k}

theorem regLE_simplex (hε : Inc ε) (U : Finset V) : RegLE ε {F | F ⊆ U} 0 := fun W s hs => by
  have hd : Down (res {F | F ⊆ U} W) := fun F hF G hG => ⟨hG.trans hF.1, hG.trans hF.2⟩
  rw [relExact_iff_exactAt hd]
  rcases (U ∩ W).eq_empty_or_nonempty with h | ⟨v, hv⟩
  · refine exactAt_of_large fun F hF => ?_
    have : F ⊆ U ∩ W := subset_inter hF.1 hF.2
    rw [h, subset_empty] at this
    rwa [this, card_empty]
  · obtain ⟨h1, h2⟩ := mem_inter.mp hv
    have hc : ∀ F ∈ res {F | F ⊆ U} W, insert v F ∈ res {F | F ⊆ U} W := fun F hF =>
      ⟨insert_subset h1 hF.1, insert_subset h2 hF.2⟩
    exact exactAt_cone hε hc s

theorem RegLE.of_isCollapsible (hε : Inc ε) {d : ℕ} {K : Set (Finset V)} (hK : Down K)
    (h : IsCollapsible d K) : RegLE ε K d := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro W s _
    convert relExact_empty (ε := ε) s
    ext F; simp [res]
  | head h1 hrest ih =>
    rename_i K K₁
    have h2 := h1.down hK
    refine RegLE.extension hε (down_ordConnected hK) h1.subset (down_downIn h2 _) (ih h2) ?_
    obtain ⟨α, β, hαβ, hα, hint, rfl⟩ := h1
    have e : K \ (K \ {ρ | α ⊆ ρ}) = shift α {F | F ⊆ β \ α} := by
      ext F
      have : F ∈ K \ (K \ {ρ | α ⊆ ρ}) ↔ F ∈ K ∧ α ⊆ F := by
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
      rw [this, hint]
      refine and_congr_right fun h => ⟨fun h' => sdiff_subset_sdiff h' subset_rfl, fun h' => ?_⟩
      rw [← union_sdiff_of_subset h]
      exact union_subset hαβ ((h' : F \ α ⊆ β \ α).trans sdiff_subset)
    rw [e]
    refine RegLE.mono ((regLE_simplex hε _).shift_points hε α fun F hF => ?_) (by omega)
    exact (sdiff_disjoint.mono_left hF).symm

/-- A `d`-collapsible complex is `d`-Leray over every field (Wegner). -/
theorem IsCollapsible.isLeray {d : ℕ} {K : Set (Finset V)} (hK : Down K)
    (h : IsCollapsible d K) : IsLeray k K d := by
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  exact (isLeray_iff (inc_orderSign o) hK).mpr (RegLE.of_isCollapsible (inc_orderSign o) hK h)

/-- Conjecture 5.2 of Kim and Lew for tolerance one: the Leray bound for the tolerance complex of a
`d`-collapsible complex. -/
theorem conjecture_5_2_tolerance_one {K : Set (Finset V)} (hK : Down K) {d : ℕ}
    (h : IsCollapsible d K) : lerayNumber k (tolerance K 1) ≤ (d + 3) ^ 2 / 4 - 1 :=
  theorem_two hK (h.isLeray hK)

/-- A minimal nonface of a `d`-Leray complex has at most `d + 1` points. -/
theorem card_minimal_nonface (hε : Inc ε) {X : Set (Finset V)} (hX : Down X) {d : ℕ}
    (h : RegLE ε X d) {F : Finset V} (hF : F ∉ X) (hmin : ∀ x ∈ F, F.erase x ∈ X) :
    #F ≤ d + 1 := by
  by_contra hc
  have h1 := (relExact_iff_exactAt (down_res hX F)).mp (h F (#F - 1) (by omega))
  have h2 : IsChainOn Set.univ (#F - 1 + 1) (Pi.single F 1 : Finset V → k) := fun G hG => by
    have : G = F := by by_contra h'; simp [h'] at hG
    subst this; exact ⟨trivial, by omega⟩
  obtain ⟨g, hg, h3⟩ := h1 (boundary ε (Pi.single F 1))
    (isChainOn_boundary _ _ h2 fun G hG => by
      obtain ⟨x, hx, rfl⟩ := (boundary_single hε F G).mp hG
      exact ⟨hmin x hx, erase_subset _ _⟩) (boundary_boundary hε _)
  have h4 : g = 0 := funext fun G => by
    by_contra h'
    obtain ⟨⟨h5, h6⟩, h7⟩ := hg G h'
    exact hF (eq_of_subset_of_card_le h6 (by omega) ▸ h5)
  obtain ⟨x, hx⟩ : F.Nonempty := card_pos.mp (by omega)
  refine (boundary_single hε F (F.erase x)).mpr ⟨x, hx, rfl⟩ ?_
  rw [← h3, h4, map_zero]; rfl

omit [Fintype V] in
/-- Every nonface contains a minimal nonface. -/
theorem exists_minimal_nonface {X : Set (Finset V)} {F : Finset V} (hF : F ∉ X) :
    ∃ G ⊆ F, G ∉ X ∧ ∀ x ∈ G, G.erase x ∈ X := by
  obtain ⟨G, ⟨hG, hGX⟩, hmin⟩ := exists_minimal_member (A := {G | G ⊆ F ∧ G ∉ X})
    ⟨F, subset_rfl, hF⟩
  refine ⟨G, hG, hGX, fun x hx => ?_⟩
  by_contra h
  have := hmin _ ⟨(erase_subset _ _).trans hG, h⟩ (erase_subset _ _)
  exact notMem_erase x G (this.symm ▸ hx)

end ToleranceOneLeray
