import Conjectures.PolynomialRemovalThresholdsDense.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Equiv.Set
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The function `δ(ε, H; γ)`: basic facts

The supremum in the definition of `δ(ε, H; γ)` is a maximum, the defining inequality holds for
graphs on arbitrary finite vertex sets, and `γ = 1` belongs to the set that defines `δ_poly(H)`.
We also count maps with a prescribed restriction.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

/-- The number of maps `y : B → V` whose restriction along an injection `A → B` satisfies `P`. -/
theorem card_filter_comp {A B V : Type*} [Fintype A] [Fintype B] [Fintype V] [DecidableEq A]
    [DecidableEq B] (i : A → B) (hi : Function.Injective i) (P : (A → V) → Prop)
    [DecidablePred P] :
    (univ.filter fun y : B → V => P (y ∘ i)).card =
      (univ.filter P).card * Fintype.card V ^ (Fintype.card B - Fintype.card A) := by
  classical
  let E : A ⊕ ↥(Set.range i)ᶜ ≃ B :=
    (Equiv.sumCongr (Equiv.ofInjective i hi) (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  have hE : ∀ a, E (.inl a) = i a := fun a => rfl
  let F : (B → V) ≃ (A → V) × (↥(Set.range i)ᶜ → V) :=
    (Equiv.arrowCongr E.symm (Equiv.refl V)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hF : ∀ y, (F y).1 = y ∘ i := fun y => funext fun a => congrArg y (hE a)
  have hc : Fintype.card ↥(Set.range i)ᶜ = Fintype.card B - Fintype.card A := by
    have := Fintype.card_congr E
    rw [Fintype.card_sum] at this
    omega
  rw [← hc, ← Fintype.card_fun, ← card_univ, ← card_product]
  refine card_equiv F fun y => ?_
  simp [hF]

section

variable {W : Type*} [Fintype W] {H : SimpleGraph W} {ε γ : ℝ}

theorem zero_mem_removalSet : (0 : ℝ) ∈ removalSet ε H γ :=
  ⟨le_rfl, zero_le_one, fun n G _ _ => by rw [zero_mul]; exact Nat.cast_nonneg _⟩

/-- The largest `δ` in the definition of `δ(ε, H; γ)` exists. -/
theorem isGreatest_removalDensity (ε : ℝ) (H : SimpleGraph W) (γ : ℝ) :
    IsGreatest (removalSet ε H γ) (removalDensity ε H γ) := by
  classical
  have hb : BddAbove (removalSet ε H γ) := ⟨1, fun δ h => h.2.1⟩
  refine ⟨⟨le_csSup hb zero_mem_removalSet, csSup_le ⟨0, zero_mem_removalSet⟩ fun δ h => h.2.1,
    fun n G h1 h2 => ?_⟩, fun δ h => le_csSup hb h⟩
  rcases (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ Fintype.card W).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact Nat.cast_nonneg _
  · rw [← le_div_iff₀ h0]
    refine csSup_le ⟨0, zero_mem_removalSet⟩ fun δ h => ?_
    rw [le_div_iff₀ h0]
    convert h.2.2 n G (by convert h1) h2

omit [Fintype W] in
theorem copyEdges_comp {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (φ : Copy G G')
    (f : Copy H G) : copyEdges (φ.comp f) = Sym2.map φ '' copyEdges f := by
  rw [copyEdges, copyEdges, Set.image_image]
  refine Set.image_congr fun e _ => ?_
  rw [Sym2.map_map]
  rfl

omit [Fintype W] in
theorem HasDisjointCopies.map {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (φ : Copy G G') {t : ℝ} (h : HasDisjointCopies H G t) : HasDisjointCopies H G' t := by
  classical
  obtain ⟨C, hC, ht⟩ := h
  have hinj : Function.Injective fun f : Copy H G => φ.comp f := fun f f' he => by
    ext x
    have := DFunLike.congr_fun he x
    exact φ.injective this
  refine ⟨C.image fun f => φ.comp f, ?_, by rwa [card_image_of_injective _ hinj]⟩
  rw [coe_image]
  rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩ hne
  rw [Function.onFun, copyEdges_comp, copyEdges_comp]
  exact (Set.disjoint_image_iff (Sym2.map.injective φ.injective)).2
    (hC hf hf' fun h => hne (h ▸ rfl))

theorem labelledCopyCount_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.labelledCopyCount H = Nat.card (Copy H G) := by
  classical
  rw [labelledCopyCount, Nat.card_eq_fintype_card]

open Classical in
/-- The defining inequality for a graph on any finite vertex set. -/
theorem removalDensity_mul_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hd : γ * Fintype.card V ≤ G.minDegree)
    (hc : HasDisjointCopies H G (ε * (Fintype.card V : ℝ) ^ 2)) :
    removalDensity ε H γ * (Fintype.card V : ℝ) ^ Fintype.card W ≤ G.labelledCopyCount H := by
  let e := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let i : G' ≃g G := Iso.comap e.symm G
  have h1 := (isGreatest_removalDensity ε H γ).1.2.2 (Fintype.card V) G' (by
    refine hd.trans (le_of_eq ?_)
    norm_cast
    symm
    convert i.minDegree_eq) (hc.map i.symm.toCopy)
  refine h1.trans ?_
  have : G'.labelledCopyCount H ≤ G.labelledCopyCount H := by
    rw [labelledCopyCount_eq, labelledCopyCount_eq]
    refine Nat.card_le_card_of_injective (fun f : Copy H G' => i.toCopy.comp f) fun f f' he => ?_
    refine DFunLike.ext _ _ fun x => ?_
    have := DFunLike.congr_fun he x
    exact (i.toCopy.injective this)
  exact_mod_cast this

theorem one_mem_polyRemovalSet (H : SimpleGraph W) : (1 : ℝ) ∈ polyRemovalSet H := by
  classical
  refine ⟨zero_le_one, le_rfl, 1, one_pos, fun ε h0 h1 => ?_⟩
  rw [div_one, Real.rpow_one, one_mul]
  refine h1.trans ((isGreatest_removalDensity ε H 1).2 ⟨zero_le_one, le_rfl, fun n G hd _ => ?_⟩)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [one_mul]
    rcases Nat.eq_zero_or_pos (Fintype.card W) with hW | hW
    · have := Fintype.card_eq_zero_iff.1 hW
      simp
    · rw [Nat.cast_zero, zero_pow hW.ne']
      exact Nat.cast_nonneg _
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h2 := G.minDegree_lt_card
    rw [Fintype.card_fin] at h2
    rw [one_mul] at hd
    have : n ≤ G.minDegree := by
      convert (by exact_mod_cast hd)
    exact absurd h2 (not_lt.2 (by convert this))

theorem polyRemovalThreshold_le_one (H : SimpleGraph W) : polyRemovalThreshold H ≤ 1 :=
  csInf_le ⟨0, fun _ h => h.1⟩ (one_mem_polyRemovalSet H)

end

end PolynomialRemovalThresholdsDense
