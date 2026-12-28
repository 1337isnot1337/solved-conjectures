import Conjectures.EssentialCrMatrixPreimages.Defs
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# CR sets and J-sets: partition regularity and idempotent ultrafilters

Partition regularity is proved from the Hales–Jewett theorem in any commutative semigroup. It gives
idempotent ultrafilters all of whose members are CR sets, or J-sets, below suitable filters.
-/

open Finset Filter Combinatorics

namespace EssentialCrMatrixPreimages

open SplittingRichSets (coe_shiftSum shiftSum_shift)

variable {G : Type*} [AddCommSemigroup G]

/-- Some nonempty set of rows of the array `x` works for `B`. -/
def Good (B : Set G) {α κ : Type*} (x : α → κ → G) : Prop :=
  ∃ (a : G) (H : Finset α), H.Nonempty ∧ ∀ j, shiftSum a (fun t => x t j) H ∈ B

/-- An additive map to a commutative monoid turns `shiftSum` into a sum. -/
theorem map_shiftSum {M : Type*} [AddCommMonoid M] (φ : G → M) (h : ∀ a b, φ (a + b) = φ a + φ b)
    {ρ : Type*} (a : G) (f : ρ → G) (H : Finset ρ) :
    φ (shiftSum a f H) = φ a + ∑ t ∈ H, φ (f t) := by
  classical
  induction H using Finset.induction_on with
  | empty => simp [shiftSum]
  | insert t H ht ih =>
    rw [SplittingRichSets.shiftSum_insert a f ht, h, ih, sum_insert ht]
    abel

theorem Good.mono {B C : Set G} (h : B ⊆ C) {α κ : Type*} {x : α → κ → G} (hx : Good B x) :
    Good C x :=
  let ⟨a, H, hH, h1⟩ := hx
  ⟨a, H, hH, fun j => h (h1 j)⟩

theorem Good.comp {B : Set G} {α κ μ : Type*} {x : α → κ → G} (h : Good B x) (g : μ → κ) :
    Good B fun t j => x t (g j) :=
  let ⟨a, H, hH, h1⟩ := h
  ⟨a, H, hH, fun j => h1 (g j)⟩

theorem Good.of_rows {B : Set G} {α β κ : Type*} {x : β → κ → G} (e : α ↪ β)
    (h : Good B fun t => x (e t)) : Good B x := by
  obtain ⟨a, H, hH, h1⟩ := h
  refine ⟨a, H.map e, hH.map, fun j => ?_⟩
  convert h1 j using 1
  rw [← WithZero.coe_inj, coe_shiftSum, coe_shiftSum, sum_map]

theorem _root_.SplittingRichSets.IsCR.exists_good {B : Set G} (h : IsCR B) (κ : Type*) [Finite κ]
    [Nonempty κ] : ∃ R, 1 ≤ R ∧ ∀ x : Fin R → κ → G, Good B x := by
  have := Fintype.ofFinite κ
  obtain ⟨R, hR, h1⟩ := h (Fintype.card κ) Fintype.card_pos
  refine ⟨R, hR, fun x => ?_⟩
  have h2 : Good B fun t j => x t ((Fintype.equivFin κ).symm j) := h1 _
  simpa using h2.comp (Fintype.equivFin κ)

theorem isCR_of_good {B : Set G} (h : ∀ k, 1 ≤ k → ∃ (α : Type) (_ : Finite α) (_ : Nonempty α),
    ∀ x : α → Fin k → G, Good B x) : IsCR B := by
  intro k hk
  obtain ⟨α, _, _, h1⟩ := h k hk
  have := Fintype.ofFinite α
  refine ⟨Fintype.card α, Fintype.card_pos, fun x => ?_⟩
  exact (h1 fun t => x (Fintype.equivFin α t)).of_rows (Fintype.equivFin α).toEmbedding

theorem IsJSet.good {B : Set G} (h : IsJSet B) {κ : Type*} [Finite κ] [Nonempty κ]
    (x : ℕ → κ → G) : Good B x := by
  have := Fintype.ofFinite κ
  have h2 : Good B fun t j => x t ((Fintype.equivFin κ).symm j) :=
    h (Fintype.card κ) Fintype.card_pos _
  simpa using h2.comp (Fintype.equivFin κ)

theorem _root_.SplittingRichSets.IsCR.isJSet {B : Set G} (h : IsCR B) : IsJSet B := by
  intro k hk x
  obtain ⟨R, -, h1⟩ := h k hk
  have h2 : Good B fun t : Fin R => x t := h1 _
  exact h2.of_rows (x := x) Fin.valEmbedding

/-- One part of a set passes the test of an array if the whole set passes that of the array of the
sums over blocks of rows in which the columns are chosen by words. -/
theorem exists_words (κ : Type) [Finite κ] : ∃ (η : Type) (_ : Fintype η) (_ : Nonempty η),
    ∀ (B C : Set G) {α : Type} (x : α × η → κ → G) (y : α → (η → κ) → G),
      (∀ t w, (y t w : WithZero G) = ∑ s, (x (t, s) (w s) : WithZero G)) →
      Good (B ∪ C) y → Good B x ∨ Good C x := by
  classical
  obtain ⟨η, _, hη⟩ := Line.exists_mono_in_high_dimension κ Bool
  refine ⟨η, inferInstance, ?_, ?_⟩
  · obtain ⟨l, -⟩ := hη fun _ => true
    exact ⟨l.proper.choose⟩
  rintro B C α x y hy ⟨a, H, hH, h1⟩
  obtain ⟨l, c, hc⟩ := hη fun w => decide (shiftSum a (fun t => y t w) H ∈ B)
  let J : Finset η := univ.filter fun s => l.idxFun s = none
  let a' : G := shiftSum a (fun q : α × η => (l.idxFun q.2).elim a (x q))
    (H ×ˢ univ.filter fun s => ¬ l.idxFun s = none)
  have hne : (H ×ˢ J).Nonempty := by
    obtain ⟨i, hi⟩ := l.proper
    exact hH.product ⟨i, by simp [J, hi]⟩
  have key : ∀ j, shiftSum a' (fun q => x q j) (H ×ˢ J) = shiftSum a (fun t => y t (l j)) H := by
    intro j
    rw [← WithZero.coe_inj, coe_shiftSum, coe_shiftSum, coe_shiftSum, add_assoc, sum_product,
      sum_product, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [hy, ← sum_filter_add_sum_filter_not univ (fun s => l.idxFun s = none), add_comm]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      simp [(mem_filter.1 hs).2]
    · refine sum_congr rfl fun s hs => ?_
      obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hs).2
      simp [hz]
  cases c with
  | true =>
    exact Or.inl ⟨a', _, hne, fun j => by rw [key]; exact of_decide_eq_true (hc j)⟩
  | false =>
    refine Or.inr ⟨a', _, hne, fun j => ?_⟩
    rw [key]
    exact (h1 _).resolve_left (of_decide_eq_false (hc j))

/-- The array of sums over blocks of rows. -/
theorem exists_blockSum {α η κ : Type*} [Fintype η] [Nonempty η] (x : α × η → κ → G) :
    ∃ y : α → (η → κ) → G, ∀ t w, (y t w : WithZero G) = ∑ s, (x (t, s) (w s) : WithZero G) := by
  classical
  let s₀ : η := Classical.arbitrary η
  refine ⟨fun t w => shiftSum (x (t, s₀) (w s₀)) (fun s => x (t, s) (w s)) (univ.erase s₀),
    fun t w => ?_⟩
  rw [coe_shiftSum, add_sum_erase univ (fun s => (x (t, s) (w s) : WithZero G)) (mem_univ s₀)]

/-- The properties of the families of CR sets and of J-sets that are used to find idempotent
ultrafilters. -/
structure Regular (L : Set G → Prop) : Prop where
  empty : ¬ L ∅
  split : ∀ {A B C : Set G}, L A → A ⊆ B ∪ C → L B ∨ L C
  shift : ∀ (x : G) (C : Set G), L {y | x + y ∈ C} → L C

theorem Regular.mono {L : Set G → Prop} (hL : Regular L) {A B : Set G} (hA : L A) (h : A ⊆ B) :
    L B :=
  (hL.split hA (by simpa using h : A ⊆ B ∪ ∅)).resolve_right hL.empty

theorem Good.shift {x : G} {C : Set G} {α κ : Type*} {f : α → κ → G}
    (h : Good {y | x + y ∈ C} f) : Good C f := by
  obtain ⟨a, H, hH, h⟩ := h
  exact ⟨x + a, H, hH, fun i => by rw [shiftSum_shift]; exact h i⟩

/-- J-sets are partition regular. -/
theorem regular_isJSet [Nonempty G] : Regular (IsJSet (G := G)) where
  empty h := by
    obtain ⟨a, H, -, h⟩ := h 1 le_rfl fun _ _ => Classical.arbitrary G
    exact h 0
  split {A B C} hA h := by
    by_contra hBC
    simp only [IsJSet, not_or, not_forall] at hBC
    obtain ⟨⟨k, hk, x, h1⟩, l, hl, x', h2⟩ := hBC
    have : Nonempty (Fin k ⊕ Fin l) := ⟨Sum.inl ⟨0, hk⟩⟩
    obtain ⟨η, _, _, hw⟩ := exists_words (G := G) (Fin k ⊕ Fin l)
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ × η) (β := ℕ)
    let z : ℕ × η → Fin k ⊕ Fin l → G := fun q => Sum.elim (x (e q)) (x' (e q))
    obtain ⟨y, hy⟩ := exists_blockSum z
    rcases hw B C z y hy ((hA.good y).mono h) with h3 | h3
    · exact h1 ((h3.comp Sum.inl).of_rows (x := x) e.toEmbedding)
    · exact h2 ((h3.comp Sum.inr).of_rows (x := x') e.toEmbedding)
  shift _ _ h k hk x := (show Good _ x from h k hk x).shift

/-- Combinatorially rich sets are partition regular. -/
theorem regular_isCR [Nonempty G] : Regular (IsCR (S := G)) where
  empty := SplittingRichSets.not_isCR_empty
  split {A B C} hA h := by
    by_contra hBC
    simp only [IsCR, not_or, not_forall] at hBC
    obtain ⟨⟨k, hk, h1⟩, l, hl, h2⟩ := hBC
    have : Nonempty (Fin k ⊕ Fin l) := ⟨Sum.inl ⟨0, hk⟩⟩
    obtain ⟨η, _, _, hw⟩ := exists_words (G := G) (Fin k ⊕ Fin l)
    obtain ⟨R, hR, hA⟩ := hA.exists_good (η → Fin k ⊕ Fin l)
    have : Nonempty (Fin R) := ⟨⟨0, hR⟩⟩
    let e := Fintype.equivFin (Fin R × η)
    have hN : 1 ≤ Fintype.card (Fin R × η) := Fintype.card_pos
    simp only [not_exists, not_and, RowBound, not_forall] at h1 h2
    obtain ⟨x, h1⟩ := h1 _ hN
    obtain ⟨x', h2⟩ := h2 _ hN
    let z : Fin R × η → Fin k ⊕ Fin l → G := fun q => Sum.elim (x (e q)) (x' (e q))
    obtain ⟨y, hy⟩ := exists_blockSum z
    rcases hw B C z y hy ((hA y).mono h) with h3 | h3
    · obtain ⟨a, H, h4, h5⟩ := (h3.comp Sum.inl).of_rows (x := x) e.toEmbedding
      exact (h1 a H h4).elim fun j hj => hj (h5 j)
    · obtain ⟨a, H, h4, h5⟩ := (h3.comp Sum.inr).of_rows (x := x') e.toEmbedding
      exact (h2 a H h4).elim fun j hj => hj (h5 j)
  shift _ _ h k hk := (h k hk).imp fun _ hR => ⟨hR.1, fun x =>
    (show Good _ x from hR.2 x).shift⟩

theorem isCR_univ : IsCR (Set.univ : Set G) := SplittingRichSets.thick_univ.isCR

/-- A filter all of whose members belong to `L` lies above an ultrafilter with this property. -/
theorem Regular.exists_ultrafilter {L : Set G → Prop} (hL : Regular L) (𝓕 : Filter G)
    (h𝓕 : ∀ V ∈ 𝓕, L V) : ∃ p : Ultrafilter G, (p : Filter G) ≤ 𝓕 ∧ ∀ B ∈ p, L B := by
  let F : Filter G :=
    { sets := {S | ∃ V ∈ 𝓕, ¬ L (V \ S)}
      univ_sets := ⟨Set.univ, univ_mem, by simpa using hL.empty⟩
      sets_of_superset := by
        rintro S T ⟨V, hV, hS⟩ hST
        exact ⟨V, hV, fun h => hS (hL.mono h (Set.sdiff_subset_sdiff_right hST))⟩
      inter_sets := by
        rintro S T ⟨V, hV, hS⟩ ⟨W, hW, hT⟩
        refine ⟨V ∩ W, inter_mem hV hW, fun h => ?_⟩
        rcases hL.split (B := V \ S) (C := W \ T) h (by
          rintro x ⟨hx, hx'⟩
          by_cases h : x ∈ S
          · exact Or.inr ⟨hx.2, fun h' => hx' ⟨h, h'⟩⟩
          · exact Or.inl ⟨hx.1, h⟩) with h | h
        exacts [hS h, hT h] }
  have hF : F.NeBot := by
    refine neBot_iff.2 fun h => ?_
    obtain ⟨V, hV, hm⟩ : (∅ : Set G) ∈ F := h ▸ mem_bot
    exact hm (by simpa using h𝓕 V hV)
  obtain ⟨p, hp⟩ := F.exists_ultrafilter_le
  refine ⟨p, hp.trans fun V hV => ⟨V, hV, by simpa using hL.empty⟩, fun B hB => ?_⟩
  by_contra hLB
  have : Bᶜ ∈ F := ⟨Set.univ, univ_mem, fun h => hLB (hL.mono h fun x hx => not_not.1 hx.2)⟩
  exact Ultrafilter.compl_notMem_iff.2 hB (hp this)

/-- Every member of `L` belongs to an ultrafilter all of whose members belong to `L`. -/
theorem Regular.exists_ultrafilter_mem {L : Set G → Prop} (hL : Regular L) {B : Set G} (hB : L B) :
    ∃ p : Ultrafilter G, B ∈ p ∧ ∀ D ∈ p, L D := by
  obtain ⟨p, hp, h⟩ := hL.exists_ultrafilter (𝓟 B) fun V hV => hL.mono hB hV
  exact ⟨p, hp (mem_principal_self B), h⟩

section Idempotent

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- The ultrafilters all of whose members belong to `L` are closed under addition. -/
theorem Regular.add {L : Set G → Prop} (hL : Regular L) {q r : Ultrafilter G}
    (hr : ∀ B ∈ r, L B) : ∀ B ∈ q + r, L B := by
  intro B hB
  change ∀ᶠ x in (q + r : Ultrafilter G), x ∈ B at hB
  rw [Ultrafilter.eventually_add] at hB
  obtain ⟨x, hx⟩ := hB.exists
  exact hL.shift x B (hr _ hx)

omit [AddCommSemigroup G] in
/-- The ultrafilters all of whose members belong to `L` form a closed set. -/
theorem isClosed_family (L : Set G → Prop) : IsClosed {q : Ultrafilter G | ∀ B ∈ q, L B} := by
  have : {q : Ultrafilter G | ∀ B ∈ q, L B} =
      ⋂ (B : Set G) (_ : ¬ L B), {q : Ultrafilter G | Bᶜ ∈ q} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Ultrafilter.compl_mem_iff_notMem]
    exact forall_congr' fun B => not_imp_not.symm
  rw [this]
  exact isClosed_iInter fun B => isClosed_iInter fun _ => ultrafilter_isClosed_basic _

/-- A filter of members of `L` with the concatenation property lies above an idempotent ultrafilter
all of whose members belong to `L`. -/
theorem Regular.exists_idempotent {L : Set G → Prop} (hL : Regular L) (𝓕 : Filter G)
    (h𝓕 : ∀ V ∈ 𝓕, L V) (hadd : ∀ V ∈ 𝓕, ∀ᶠ x in 𝓕, ∀ᶠ y in 𝓕, x + y ∈ V) :
    ∃ p : Ultrafilter G, p + p = p ∧ (p : Filter G) ≤ 𝓕 ∧ ∀ B ∈ p, L B := by
  obtain ⟨p, hp, hp'⟩ := hL.exists_ultrafilter 𝓕 h𝓕
  have hS : {q : Ultrafilter G | (q : Filter G) ≤ 𝓕} = ⋂ V ∈ 𝓕, {q : Ultrafilter G | V ∈ q} := by
    ext q
    simp [Filter.le_def]
  obtain ⟨q, hq, hid⟩ := exists_idempotent_in_compact_add_subsemigroup
    (Ultrafilter.continuous_add_left (M := G))
    ({q : Ultrafilter G | (q : Filter G) ≤ 𝓕} ∩ {q : Ultrafilter G | ∀ B ∈ q, L B})
    ⟨p, hp, hp'⟩
    (by
      rw [hS]
      exact ((isClosed_biInter fun V _ => ultrafilter_isClosed_basic _).inter
        (isClosed_family L)).isCompact)
    (by
      rintro q ⟨hq, -⟩ r ⟨hr, hr'⟩
      refine ⟨fun V hV => ?_, hL.add hr'⟩
      change ∀ᶠ x in (q + r : Ultrafilter G), x ∈ V
      rw [Ultrafilter.eventually_add]
      filter_upwards [hq (hadd V hV)] with x hx using hr hx)
  exact ⟨q, hid, hq.1, hq.2⟩

/-- For a member `C` of an idempotent ultrafilter, the points that move `C` to a member form a
member. -/
theorem star_mem {p : Ultrafilter G} (hp : p + p = p) {C : Set G} (hC : C ∈ p) :
    {t | t ∈ C ∧ {y | t + y ∈ C} ∈ p} ∈ p := by
  have h : ∀ᶠ x in (p + p : Ultrafilter G), x ∈ C := by rw [hp]; exact hC
  rw [Ultrafilter.eventually_add] at h
  exact inter_mem hC h

end Idempotent

theorem Essential.mono {L M : Set G → Prop} (h : ∀ B, L B → M B) {B : Set G}
    (hB : Essential L B) : Essential M B :=
  let ⟨p, hp, h1, h2⟩ := hB
  ⟨p, hp, h1, fun D hD => h D (h2 D hD)⟩

theorem Essential.mem {L : Set G → Prop} {B : Set G} (hB : Essential L B) : L B :=
  let ⟨_, _, h1, h2⟩ := hB
  h2 _ h1

/-- An essential CR set is a C-set. -/
theorem IsEssentialCR.isCSet {B : Set G} (h : IsEssentialCR B) : IsCSet B :=
  Essential.mono (fun _ h => h.isJSet) h

/-- The image of a CR set under a surjective additive map is CR. -/
theorem isCR_image {G' : Type*} [AddCommSemigroup G'] {f : G → G'}
    (hf : ∀ a b, f (a + b) = f a + f b) (hs : Function.Surjective f) {B : Set G} (hB : IsCR B) :
    IsCR (f '' B) := by
  classical
  intro k hk
  obtain ⟨R, hR, h⟩ := hB k hk
  refine ⟨R, hR, fun x => ?_⟩
  choose g hg using hs
  obtain ⟨a, H, hH, h1⟩ := h fun t j => g (x t j)
  refine ⟨f a, H, hH, fun j => ⟨_, h1 j, ?_⟩⟩
  rw [← WithZero.coe_inj, coe_shiftSum, map_shiftSum (fun y => (f y : WithZero G')) fun a b => by
    rw [hf, WithZero.coe_add]]
  simp [hg]

end EssentialCrMatrixPreimages
