import Mathlib.Tactic
import Mathlib.Data.Finset.Interval
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Maximal unions of intersecting families: definitions and Section 1

Definitions of maximal intersecting families, of `M_k(n)` and of `W_n`, the two descriptions of
Section 1 of the written proof, and estimates for the central binomial coefficient.
-/

set_option linter.unusedSectionVars false

namespace ErdosKleitmanMaximalUnions

open Finset Filter
open scoped Topology

section Defs

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family is intersecting if no two members (equal ones allowed) are disjoint. -/
def IsIntersecting (F : Finset (Finset α)) : Prop := ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B

/-- Inclusion-maximal intersecting families. -/
def IsMaxInt (F : Finset (Finset α)) : Prop :=
  IsIntersecting F ∧ ∀ G : Finset (Finset α), IsIntersecting G → F ⊆ G → G = F

/-- Unions of `k` different maximal intersecting families. -/
def IsKUnion (k : ℕ) (U : Finset (Finset α)) : Prop :=
  ∃ S : Finset (Finset (Finset α)), S.card = k ∧ (∀ F ∈ S, IsMaxInt F) ∧ U = S.sup id

/-- Inclusion-maximal unions of `k` different maximal intersecting families. -/
def IsMaxKUnion (k : ℕ) (U : Finset (Finset α)) : Prop :=
  IsKUnion k U ∧ ∀ V : Finset (Finset α), IsKUnion k V → U ⊆ V → V = U

/-- Families whose members can be coloured with `k` colours, disjoint members differently. -/
def Colorable (k : ℕ) (A : Finset (Finset α)) : Prop :=
  ∃ col : Finset α → Fin k, ∀ X ∈ A, ∀ Y ∈ A, Disjoint X Y → col X ≠ col Y

open Classical in
/-- The number of maximal unions on the ground set `α`. -/
noncomputable def unionCount (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : ℕ :=
  (univ.filter fun U : Finset (Finset α) => IsMaxKUnion k U).card

/-- Increasing and self-dual families. -/
def IsDual (F : Finset (Finset α)) : Prop :=
  IsUpperSet (F : Set (Finset α)) ∧ ∀ X : Finset α, Xᶜ ∈ F ↔ X ∉ F

end Defs

/-- `M_k(n)`. -/
noncomputable def M (k n : ℕ) : ℕ := unionCount (Fin n) k

/-- `W_n`, the central binomial coefficient. -/
def W (n : ℕ) : ℕ := n.choose (n / 2)

/-! ## Section 1: the two descriptions -/

section One

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma IsIntersecting.coe {F : Finset (Finset α)} (h : IsIntersecting F) :
    (F : Set (Finset α)).Intersecting := fun _ ha _ hb => h _ ha _ hb

lemma univ_mem_of_isMaxInt [Nonempty α] {F : Finset (Finset α)} (h : IsMaxInt F) :
    (univ : Finset α) ∈ F := by
  have hne : ∀ A ∈ F, A.Nonempty := by
    intro A hA
    rcases A.eq_empty_or_nonempty with rfl | h'
    · exact absurd (disjoint_empty_left _) (h.1 _ hA _ hA)
    · exact h'
  have : IsIntersecting (insert univ F) := by
    intro A hA B hB hd
    rcases mem_insert.1 hA with rfl | hA'
    · rcases mem_insert.1 hB with rfl | hB'
      · exact (univ_nonempty (α := α)).ne_empty (disjoint_self.1 hd)
      · exact (hne _ hB').ne_empty (by rw [← top_eq_univ, top_disjoint] at hd; simpa using hd)
    · rcases mem_insert.1 hB with rfl | hB'
      · exact (hne _ hA').ne_empty (by rw [← top_eq_univ, disjoint_top] at hd; simpa using hd)
      · exact h.1 _ hA' _ hB' hd
  rw [← h.2 _ this (subset_insert _ _)]
  exact mem_insert_self _ _

/-- A maximal intersecting family is the same as an increasing self-dual family. -/
theorem isMaxInt_iff_isDual [Nonempty α] (F : Finset (Finset α)) : IsMaxInt F ↔ IsDual F := by
  constructor
  · intro h
    have hup : IsUpperSet (F : Set (Finset α)) := by
      refine h.1.coe.isUpperSet' fun t ht hsub => ?_
      have := h.2 t (fun a ha b hb => ht ha hb) hsub
      rw [this]
    refine ⟨hup, fun X => ⟨fun hc hX => h.1 _ hX _ hc disjoint_compl_right, fun hX => ?_⟩⟩
    by_contra hc
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · rw [compl_empty] at hc
      exact hc (univ_mem_of_isMaxInt h)
    have hmeet : ∀ B ∈ F, ¬ Disjoint X B := by
      intro B hB hd
      exact hc (hup (a := B) (b := Xᶜ) (le_compl_iff_disjoint_left.2 hd) hB)
    have : IsIntersecting (insert X F) := by
      intro A hA B hB hd
      rcases mem_insert.1 hA with rfl | hA'
      · rcases mem_insert.1 hB with rfl | hB'
        · exact hXne.ne_empty (by simpa using hd)
        · exact hmeet _ hB' hd
      · rcases mem_insert.1 hB with rfl | hB'
        · exact hmeet _ hA' hd.symm
        · exact h.1 _ hA' _ hB' hd
    have h2 := h.2 _ this (subset_insert _ _)
    exact hX (h2 ▸ mem_insert_self _ _)
  · rintro ⟨hup, hd⟩
    have hint : IsIntersecting F := by
      intro A hA B hB hAB
      have : Aᶜ ∈ F := hup (a := B) (b := Aᶜ) (le_compl_iff_disjoint_left.2 hAB) hB
      exact (hd A).1 this hA
    refine ⟨hint, fun G hG hsub => Finset.Subset.antisymm (fun X hX => ?_) hsub⟩
    by_contra hXF
    exact hG _ hX _ (hsub ((hd X).2 hXF)) disjoint_compl_right

/-- The star of a point. -/
def star (i : α) : Finset (Finset α) := univ.filter fun X => i ∈ X

lemma star_isMaxInt (i : α) : IsMaxInt (star i) := by
  have : Nonempty α := ⟨i⟩
  rw [isMaxInt_iff_isDual]
  refine ⟨fun a b hab ha => ?_, fun X => by simp [star]⟩
  simp only [star, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
  exact hab ha

lemma star_injective : Function.Injective (star (α := α)) := by
  intro i j h
  have : ({i} : Finset α) ∈ star j := h ▸ by simp [star]
  have : j = i := by simpa [star] using this
  exact this.symm

lemma exists_isMaxInt_superset (A : Finset (Finset α)) (hA : IsIntersecting A) :
    ∃ G, IsMaxInt G ∧ A ⊆ G := by
  classical
  obtain ⟨G, hG, hmax⟩ := exists_max_image
    (univ.filter fun G : Finset (Finset α) => IsIntersecting G ∧ A ⊆ G) card
    ⟨A, by simp [hA]⟩
  simp only [mem_filter, mem_univ, true_and] at hG hmax
  refine ⟨G, ⟨hG.1, fun H hH hGH => ?_⟩, hG.2⟩
  exact (eq_of_subset_of_card_le hGH (hmax H ⟨hH, hG.2.trans hGH⟩)).symm

lemma IsKUnion.colorable {k : ℕ} (hk : 0 < k) {U : Finset (Finset α)} (h : IsKUnion k U) :
    Colorable k U := by
  obtain ⟨S, hS, hmax, rfl⟩ := h
  have e : S ≃ Fin k := S.equivFinOfCardEq hS
  have hex : ∀ X : Finset α, ∃ c : Fin k, X ∈ S.sup id → X ∈ (e.symm c).1 := by
    intro X
    by_cases hX : X ∈ S.sup id
    · obtain ⟨F, hF, hXF⟩ := mem_sup.1 hX
      exact ⟨e ⟨F, hF⟩, fun _ => by simpa using hXF⟩
    · exact ⟨⟨0, hk⟩, fun h => absurd h hX⟩
  choose col hcol using hex
  refine ⟨col, fun X hX Y hY hd heq => ?_⟩
  have h1 := hcol X hX
  have h2 := hcol Y hY
  rw [← heq] at h2
  exact (hmax _ (e.symm (col X)).2).1 _ h1 _ h2 hd

/-- Every colourable family lies in a union of `k` different maximal intersecting families. -/
lemma Colorable.exists_isKUnion {k : ℕ} (hk : k ≤ Fintype.card α) {A : Finset (Finset α)}
    (h : Colorable k A) : ∃ U, IsKUnion k U ∧ A ⊆ U := by
  classical
  obtain ⟨col, hcol⟩ := h
  have hcl : ∀ c : Fin k, ∃ G, IsMaxInt G ∧ A.filter (fun X => col X = c) ⊆ G := by
    intro c
    refine exists_isMaxInt_superset _ fun X hX Y hY hd => ?_
    rw [mem_filter] at hX hY
    exact hcol X hX.1 Y hY.1 hd (hX.2.trans hY.2.symm)
  choose G hG hsub using hcl
  have h1 : (univ.image G).card ≤ k := card_image_le.trans (by simp)
  have h2 : k ≤ (univ.image G ∪ univ.image (star (α := α))).card := by
    refine le_trans ?_ (card_le_card subset_union_right)
    rw [card_image_of_injective _ star_injective]
    simpa using hk
  obtain ⟨S, hS1, hS2, hSk⟩ := exists_subsuperset_card_eq
    (subset_union_left (s₁ := univ.image G) (s₂ := univ.image (star (α := α)))) h1 h2
  refine ⟨S.sup id, ⟨S, hSk, fun F hF => ?_, rfl⟩, fun X hX => ?_⟩
  · rcases mem_union.1 (hS2 hF) with h | h
    · obtain ⟨c, _, rfl⟩ := mem_image.1 h
      exact hG c
    · obtain ⟨i, _, rfl⟩ := mem_image.1 h
      exact star_isMaxInt i
  · exact mem_sup.2 ⟨G (col X), hS1 (mem_image_of_mem _ (mem_univ _)),
      hsub _ (mem_filter.2 ⟨hX, rfl⟩)⟩

lemma Colorable.mono {k : ℕ} {A B : Finset (Finset α)} (h : Colorable k B) (hs : A ⊆ B) :
    Colorable k A := by
  obtain ⟨col, hc⟩ := h
  exact ⟨col, fun X hX Y hY => hc X (hs hX) Y (hs hY)⟩

/-- Maximal unions are exactly the maximal `k`-colourable families. -/
theorem isMaxKUnion_iff_maximal_colorable {k : ℕ} (hk : 0 < k) (hn : k ≤ Fintype.card α)
    (U : Finset (Finset α)) :
    IsMaxKUnion k U ↔
      Colorable k U ∧ ∀ V : Finset (Finset α), Colorable k V → U ⊆ V → V = U := by
  constructor
  · rintro ⟨hU, hmax⟩
    refine ⟨hU.colorable hk, fun V hV hUV => Finset.Subset.antisymm ?_ hUV⟩
    obtain ⟨V', hV', hVV'⟩ := hV.exists_isKUnion hn
    rw [← hmax V' hV' (hUV.trans hVV')]
    exact hVV'
  · rintro ⟨hU, hmax⟩
    obtain ⟨V, hV, hUV⟩ := hU.exists_isKUnion hn
    have := hmax V (hV.colorable hk) hUV
    subst this
    exact ⟨hV, fun V' hV' h => hmax V' (hV'.colorable hk) h⟩

lemma exists_maximal_colorable {k : ℕ} {A : Finset (Finset α)} (h : Colorable k A) :
    ∃ U, A ⊆ U ∧ Colorable k U ∧
      ∀ V : Finset (Finset α), Colorable k V → U ⊆ V → V = U := by
  classical
  obtain ⟨U, hU, hmax⟩ := exists_max_image
    (univ.filter fun U : Finset (Finset α) => Colorable k U ∧ A ⊆ U) card ⟨A, by simp [h]⟩
  simp only [mem_filter, mem_univ, true_and] at hU hmax
  refine ⟨U, hU.2, hU.1, fun V hV hUV => ?_⟩
  exact (eq_of_subset_of_card_le hUV (hmax V ⟨hV, hU.2.trans hUV⟩)).symm

lemma unionCount_pos {k : ℕ} (hk : 0 < k) (hn : k ≤ Fintype.card α) : 0 < unionCount α k := by
  classical
  have : Colorable k (∅ : Finset (Finset α)) := ⟨fun _ => ⟨0, hk⟩, by simp⟩
  obtain ⟨U, _, hU, hmax⟩ := exists_maximal_colorable this
  exact card_pos.2 ⟨U, mem_filter.2 ⟨mem_univ _,
    (isMaxKUnion_iff_maximal_colorable hk hn U).2 ⟨hU, hmax⟩⟩⟩

/-- Testing one-set additions suffices: a `k`-union properly contained in another one can be
enlarged by a single set so as to remain a `k`-union. -/
theorem exists_insert_isKUnion [Nonempty α] {k : ℕ} (hk : 0 < k) {U V : Finset (Finset α)}
    (hU : IsKUnion k U) (hV : IsKUnion k V) (hUV : U ⊂ V) :
    ∃ X ∈ V, X ∉ U ∧ IsKUnion k (insert X U) := by
  classical
  obtain ⟨X, hX, hXmax⟩ := exists_max_image (V \ U) card (sdiff_nonempty.2 hUV.not_subset)
  obtain ⟨hXV, hXU⟩ := mem_sdiff.1 hX
  refine ⟨X, hXV, hXU, ?_⟩
  have hVup : IsUpperSet (V : Set (Finset α)) := by
    obtain ⟨T, _, hmax, rfl⟩ := hV
    intro a b hab ha
    obtain ⟨F, hF, haF⟩ := mem_sup.1 ha
    exact mem_sup.2 ⟨F, hF, ((isMaxInt_iff_isDual F).1 (hmax F hF)).1 hab haF⟩
  have hVcol := hV.colorable hk
  obtain ⟨S, hSk, hSmax, rfl⟩ := hU
  have hSup : IsUpperSet ((insert X (S.sup id) : Finset (Finset α)) : Set (Finset α)) := by
    rw [coe_insert]
    intro a b hab ha
    rcases ha with ha | ha
    · subst a
      by_cases hb : b ∈ S.sup id
      · exact Or.inr hb
      · left
        have hbV : b ∈ V := hVup hab hXV
        exact (eq_of_subset_of_card_le hab (hXmax b (mem_sdiff.2 ⟨hbV, hb⟩))).symm
    · obtain ⟨F, hF, haF⟩ := mem_sup.1 ha
      exact Or.inr (mem_sup.2 ⟨F, hF, ((isMaxInt_iff_isDual F).1 (hSmax F hF)).1 hab haF⟩)
  set T := insert X (S.sup id) with hT
  have hTV : T ⊆ V := insert_subset hXV hUV.subset
  obtain ⟨col, hcol⟩ := hVcol.mono hTV
  have hpair : ∀ Y : Finset α, Y ∈ T ∨ Yᶜ ∈ T := by
    intro Y
    obtain ⟨F, hF⟩ := card_pos.1 (lt_of_lt_of_eq hk hSk.symm)
    have hd := (isMaxInt_iff_isDual F).1 (hSmax F hF)
    by_cases hY : Y ∈ F
    · exact Or.inl (mem_insert_of_mem (mem_sup.2 ⟨F, hF, hY⟩))
    · exact Or.inr (mem_insert_of_mem (mem_sup.2 ⟨F, hF, (hd.2 Y).2 hY⟩))
  have hcl : ∀ c : Fin k, ∃ G, IsMaxInt G ∧ G ⊆ T ∧ T.filter (fun X => col X = c) ⊆ G := by
    intro c
    have hA : IsIntersecting (T.filter fun X => col X = c) := by
      intro A hA B hB hd
      rw [mem_filter] at hA hB
      exact hcol A hA.1 B hB.1 hd (hA.2.trans hB.2.symm)
    obtain ⟨G, hG, hmax⟩ := exists_max_image
      (univ.filter fun G : Finset (Finset α) => IsIntersecting G ∧
        T.filter (fun X => col X = c) ⊆ G ∧ G ⊆ T) card
      ⟨_, mem_filter.2 ⟨mem_univ _, hA, Finset.Subset.refl _, filter_subset _ _⟩⟩
    simp only [mem_filter, mem_univ, true_and] at hG hmax
    obtain ⟨hGi, hGs, hGT⟩ := hG
    have hadd : ∀ Y ∈ T, (∀ B ∈ G, ¬ Disjoint Y B) → Y ∈ G := by
      intro Y hY hm
      have hYne : Y.Nonempty := by
        obtain ⟨c', hc'⟩ : ∃ c', col Y = c' := ⟨_, rfl⟩
        rcases Y.eq_empty_or_nonempty with rfl | h
        · exact absurd rfl (hcol ∅ hY ∅ hY (disjoint_empty_left _))
        · exact h
      have hi : IsIntersecting (insert Y G) := by
        intro A hA' B hB hd
        rcases mem_insert.1 hA' with rfl | hA''
        · rcases mem_insert.1 hB with rfl | hB'
          · exact hYne.ne_empty (by simpa using hd)
          · exact hm _ hB' hd
        · rcases mem_insert.1 hB with rfl | hB'
          · exact hm _ hA'' hd.symm
          · exact hGi _ hA'' _ hB' hd
      have := eq_of_subset_of_card_le (subset_insert Y G)
        (hmax _ ⟨hi, hGs.trans (subset_insert _ _), insert_subset hY hGT⟩)
      rw [this]
      exact mem_insert_self _ _
    have hGup : IsUpperSet (G : Set (Finset α)) := by
      intro a b hab ha
      refine hadd b (by simpa [hT] using hSup hab (by simpa [hT] using hGT ha)) fun B hB hd => ?_
      exact hGi a ha B hB (hd.mono_left hab)
    have hone : ∀ Y : Finset α, Y ∈ G ∨ Yᶜ ∈ G := by
      intro Y
      by_contra hcon
      rw [not_or] at hcon
      have key : ∀ Z : Finset α, Z ∉ G → Zᶜ ∉ G → Z ∈ T → False := by
        intro Z hZ hZc hZT
        refine hZ (hadd Z hZT fun B hB hd => hZc ?_)
        exact hGup (a := B) (b := Zᶜ) (le_compl_iff_disjoint_left.2 hd) hB
      rcases hpair Y with h | h
      · exact key Y hcon.1 hcon.2 h
      · exact key Yᶜ hcon.2 (by rw [compl_compl]; exact hcon.1) h
    refine ⟨G, (isMaxInt_iff_isDual G).2 ⟨hGup, fun Y => ⟨fun h h' => ?_, fun h => ?_⟩⟩,
      hGT, hGs⟩
    · exact hGi _ h' _ h disjoint_compl_right
    · exact (hone Y).resolve_left h
  choose G hG hGT hsub using hcl
  have h1 : (univ.image G).card ≤ k := card_image_le.trans (by simp)
  have h2 : k ≤ (univ.image G ∪ S).card :=
    le_of_eq_of_le hSk.symm (card_le_card subset_union_right)
  obtain ⟨S', hS1, hS2, hS'k⟩ := exists_subsuperset_card_eq
    (subset_union_left (s₁ := univ.image G) (s₂ := S)) h1 h2
  refine ⟨S', hS'k, fun F hF => ?_, Finset.Subset.antisymm (fun Y hY => ?_) fun Y hY => ?_⟩
  · rcases mem_union.1 (hS2 hF) with h | h
    · obtain ⟨c, _, rfl⟩ := mem_image.1 h
      exact hG c
    · exact hSmax F h
  · exact mem_sup.2 ⟨G (col Y), hS1 (mem_image_of_mem _ (mem_univ _)),
      hsub _ (mem_filter.2 ⟨hY, rfl⟩)⟩
  · obtain ⟨F, hF, hYF⟩ := mem_sup.1 hY
    rcases mem_union.1 (hS2 hF) with h | h
    · obtain ⟨c, _, rfl⟩ := mem_image.1 h
      exact hGT c hYF
    · exact mem_insert_of_mem (mem_sup.2 ⟨F, h, hYF⟩)

end One

/-! ### Transport along equivalences of the ground set -/

section Transport

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Relabelling of families. -/
def famEquiv (e : α ≃ β) : Finset (Finset α) ≃ Finset (Finset β) := e.finsetCongr.finsetCongr

lemma mem_famEquiv (e : α ≃ β) (F : Finset (Finset α)) (X : Finset α) :
    e.finsetCongr X ∈ famEquiv e F ↔ X ∈ F := by
  rw [famEquiv, Equiv.finsetCongr_apply (e := e.finsetCongr), mem_map_equiv,
    Equiv.symm_apply_apply]

lemma famEquiv_subset (e : α ≃ β) (F G : Finset (Finset α)) :
    famEquiv e F ⊆ famEquiv e G ↔ F ⊆ G := by
  simp only [famEquiv, Equiv.finsetCongr_apply (e := e.finsetCongr), map_subset_map]

lemma colorable_famEquiv {k : ℕ} (e : α ≃ β) (A : Finset (Finset α)) :
    Colorable k (famEquiv e A) ↔ Colorable k A := by
  have hd : ∀ X Y : Finset α, Disjoint (e.finsetCongr X) (e.finsetCongr Y) ↔ Disjoint X Y := by
    intro X Y
    simp only [Equiv.finsetCongr_apply, Finset.disjoint_map]
  have hm : ∀ Z, Z ∈ famEquiv e A ↔ e.finsetCongr.symm Z ∈ A := by
    intro Z
    rw [← mem_famEquiv e A, Equiv.apply_symm_apply]
  constructor
  · rintro ⟨col, h⟩
    refine ⟨fun X => col (e.finsetCongr X), fun X hX Y hY hXY => ?_⟩
    exact h _ ((mem_famEquiv e A X).2 hX) _ ((mem_famEquiv e A Y).2 hY) ((hd X Y).2 hXY)
  · rintro ⟨col, h⟩
    refine ⟨fun Z => col (e.finsetCongr.symm Z), fun X hX Y hY hXY => ?_⟩
    refine h _ ((hm X).1 hX) _ ((hm Y).1 hY) ((hd _ _).1 ?_)
    simpa only [Equiv.apply_symm_apply] using hXY

/-- A maximal colourable family gives distinct counted unions. -/
lemma card_le_unionCount {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) (e : α ≃ Fin n)
    {ι : Type*} [Fintype ι] (f : ι → Finset (Finset α)) (hf : Function.Injective f)
    (hmax : ∀ i, Colorable k (f i) ∧
      ∀ V : Finset (Finset α), Colorable k V → f i ⊆ V → V = f i) :
    Fintype.card ι ≤ M k n := by
  classical
  rw [M, unionCount, ← card_univ]
  refine card_le_card_of_injOn (fun i => famEquiv e (f i)) (fun i _ => ?_)
    ((famEquiv e).injective.comp hf).injOn
  rw [coe_filter]
  refine ⟨mem_univ _, (isMaxKUnion_iff_maximal_colorable hk (by simpa using hn) _).2
    ⟨(colorable_famEquiv e _).2 (hmax i).1, fun V hV hsub => ?_⟩⟩
  obtain ⟨V', rfl⟩ := (famEquiv e).surjective V
  rw [(hmax i).2 V' ((colorable_famEquiv e _).1 hV) ((famEquiv_subset e _ _).1 hsub)]

end Transport

/-! ## Estimates for the central binomial coefficient -/

lemma W_pos (n : ℕ) : 0 < W n := Nat.choose_pos (Nat.div_le_self _ _)

lemma centralBinom_sq_lower (m : ℕ) (hm : 1 ≤ m) : 16 ^ m ≤ m.centralBinom ^ 2 * (4 * m) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h1 : 16 * ((m + 1) * m) ≤ 4 * (2 * m + 1) ^ 2 := by nlinarith
    have key : (m + 1) * 16 ^ (m + 1) * m
        ≤ (m + 1) * ((m + 1).centralBinom ^ 2 * (4 * (m + 1))) * m := by
      calc (m + 1) * 16 ^ (m + 1) * m = 16 ^ m * (16 * ((m + 1) * m)) := by ring
        _ ≤ (m.centralBinom ^ 2 * (4 * m)) * (4 * (2 * m + 1) ^ 2) := Nat.mul_le_mul ih h1
        _ = 4 * (2 * (2 * m + 1) * m.centralBinom) ^ 2 * m := by ring
        _ = 4 * ((m + 1) * (m + 1).centralBinom) ^ 2 * m := by rw [h]
        _ = (m + 1) * ((m + 1).centralBinom ^ 2 * (4 * (m + 1))) * m := by ring
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right key (by omega)) (by omega)

lemma centralBinom_sq_upper (m : ℕ) : m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h1 : 4 * ((2 * m + 1) * (2 * m + 3)) ≤ 16 * (m + 1) ^ 2 := by nlinarith
    have key : (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1))
        ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1))
          = ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * m + 3) := by ring
        _ = (2 * (2 * m + 1) * m.centralBinom) ^ 2 * (2 * m + 3) := by rw [h]
        _ = (m.centralBinom ^ 2 * (2 * m + 1)) * (4 * ((2 * m + 1) * (2 * m + 3))) := by ring
        _ ≤ 16 ^ m * (16 * (m + 1) ^ 2) := Nat.mul_le_mul ih h1
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left key (by positivity)

lemma W_even (m : ℕ) : W (2 * m) = m.centralBinom := by
  rw [W, Nat.centralBinom_eq_two_mul_choose]
  congr 1
  omega

lemma W_odd (m : ℕ) : 2 * W (2 * m + 1) = (m + 1).centralBinom := by
  rw [W, Nat.centralBinom_eq_two_mul_choose, show (2 * m + 1) / 2 = m by omega,
    show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ',
    Nat.choose_symm_half]
  ring

lemma four_pow_le_W {n : ℕ} (hn : 1 ≤ n) : 4 ^ n ≤ W n ^ 2 * (4 * n) := by
  have h16 : ∀ m : ℕ, 4 ^ (2 * m) = 16 ^ m := fun m => by rw [pow_mul]; norm_num
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [W_even, h16]
    exact (centralBinom_sq_lower m (by omega)).trans (Nat.mul_le_mul_left _ (by omega))
  · have h := centralBinom_sq_lower (m + 1) (by omega)
    rw [← W_odd, pow_succ 16] at h
    have : 4 ^ (2 * m + 1) * 4 = 16 ^ m * 16 := by rw [pow_succ, h16]; ring
    have h2 : (2 * W (2 * m + 1)) ^ 2 * (4 * (m + 1))
        = (W (2 * m + 1) ^ 2 * (4 * (m + 1))) * 4 := by ring
    rw [h2] at h
    have h3 : 4 ^ (2 * m + 1) ≤ W (2 * m + 1) ^ 2 * (4 * (m + 1)) :=
      Nat.le_of_mul_le_mul_right (this.le.trans h) (by norm_num)
    exact h3.trans (Nat.mul_le_mul_left _ (by omega))

lemma W_sq_le {n : ℕ} (hn : 1 ≤ n) : W n ^ 2 * n ≤ 4 ^ n := by
  have h16 : ∀ m : ℕ, 4 ^ (2 * m) = 16 ^ m := fun m => by rw [pow_mul]; norm_num
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [W_even, h16]
    exact (Nat.mul_le_mul_left _ (by omega)).trans (centralBinom_sq_upper m)
  · have h := centralBinom_sq_upper (m + 1)
    rw [← W_odd, pow_succ 16] at h
    have h2 : (2 * W (2 * m + 1)) ^ 2 * (2 * (m + 1) + 1)
        = (W (2 * m + 1) ^ 2 * (2 * m + 3)) * 4 := by ring
    have h3 : 4 ^ (2 * m + 1) * 4 = 16 ^ m * 16 := by rw [pow_succ, h16]; ring
    rw [h2, ← h3] at h
    exact (Nat.mul_le_mul_left _ (by omega)).trans
      (Nat.le_of_mul_le_mul_right h (by norm_num))

lemma two_pow_le_W {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) ^ n ≤ 2 * √n * W n := by
  have h : ((2 : ℝ) ^ n) ^ 2 ≤ (2 * √n * W n) ^ 2 := by
    have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [h4, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have := (Nat.cast_le (α := ℝ)).2 (four_pow_le_W hn)
    push_cast at this
    linarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 h

lemma W_div_two_pow_tendsto : Tendsto (fun n : ℕ => (W n : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => 1 / √(n : ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h0
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hs : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [div_le_div_iff₀ (by positivity) hs, one_mul]
  have h : ((W n : ℝ) * √n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    have h4 : ((2 : ℝ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rw [h4, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact_mod_cast W_sq_le hn
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 h

end ErdosKleitmanMaximalUnions
