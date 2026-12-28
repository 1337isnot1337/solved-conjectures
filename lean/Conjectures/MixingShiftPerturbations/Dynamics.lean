import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Mixing operators

Definitions of mixing, topological ergodicity, hypercyclicity and mild mixing for a bounded
operator, as in Li and Liao, arXiv:2609.10957v2, Section 2, and the implications used in the first
remark of the written proof.
-/

open Set Filter Topology TopologicalSpace

universe v

namespace MixingShiftPerturbations

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The return time set `N(U, V)`: all `n ≥ 0` for which `T ^ n U` meets `V`. -/
def returnTimes (T : X →L[𝕜] X) (U V : Set X) : Set ℕ := {n | ((T ^ n) '' U ∩ V).Nonempty}

/-- `T` is mixing: for non-empty open `U`, `V` all but finitely many `n` are return times. -/
def IsMixing (T : X →L[𝕜] X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty → (returnTimes T U V)ᶜ.Finite

/-- A set of natural numbers with bounded gaps. -/
def IsSyndetic (F : Set ℕ) : Prop := ∃ L : ℕ, ∀ n : ℕ, ∃ m ∈ F, n ≤ m ∧ m ≤ n + L

/-- `T` is topologically ergodic: all return time sets of non-empty open sets are syndetic. -/
def IsTopologicallyErgodic (T : X →L[𝕜] X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty → IsSyndetic (returnTimes T U V)

/-- `T` is hypercyclic: some orbit is dense. -/
def IsHypercyclic (T : X →L[𝕜] X) : Prop := ∃ x : X, Dense (range fun n : ℕ ↦ (T ^ n) x)

/-- `T` is mildly mixing: `T ⊕ S` is hypercyclic for every hypercyclic operator `S` on a Banach
space `Y`. -/
def IsMildlyMixing (T : X →L[𝕜] X) : Prop :=
  ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (S : Y →L[𝕜] Y),
    IsHypercyclic S → IsHypercyclic (T.prodMap S)

lemma IsMixing.eventually {T : X →L[𝕜] X} (hT : IsMixing T) {U V : Set X} (hU : IsOpen U)
    (hU' : U.Nonempty) (hV : IsOpen V) (hV' : V.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, n ∈ returnTimes T U V := by
  obtain ⟨N, hN⟩ := (hT U V hU hU' hV hV').bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra h
  have := hN h
  omega

/-- A mixing operator is topologically ergodic. -/
theorem IsMixing.isTopologicallyErgodic {T : X →L[𝕜] X} (hT : IsMixing T) :
    IsTopologicallyErgodic T := by
  intro U V hU hU' hV hV'
  obtain ⟨N, hN⟩ := hT.eventually hU hU' hV hV'
  exact ⟨N, fun n ↦ ⟨n + N, hN _ (by omega), by omega, le_rfl⟩⟩

/-- A hypercyclic operator has arbitrarily large return times. -/
lemma IsHypercyclic.exists_returnTime_ge {T : X →L[𝕜] X} (hT : IsHypercyclic T) {U V : Set X}
    (hU : IsOpen U) (hU' : U.Nonempty) (hV : IsOpen V) (hV' : V.Nonempty) (N : ℕ) :
    ∃ n ≥ N, n ∈ returnTimes T U V := by
  rcases subsingleton_or_nontrivial X with h | h
  · obtain ⟨u, hu⟩ := hU'
    obtain ⟨v, hv⟩ := hV'
    exact ⟨N, le_rfl, v, ⟨u, hu, Subsingleton.elim _ _⟩, hv⟩
  · obtain ⟨x, hx⟩ := hT
    obtain ⟨_, ha, a, rfl⟩ := hx.inter_open_nonempty U hU hU'
    have hnb : ∀ y : X, (𝓝[≠] y).NeBot := fun y ↦ Module.punctured_nhds_neBot 𝕜 X y
    have hd := hx.sdiff_finite ((finite_lt_nat (a + N)).image fun n ↦ (T ^ n) x)
    obtain ⟨_, hb, ⟨b, rfl⟩, hb'⟩ := hd.inter_open_nonempty V hV hV'
    have hab : a + N ≤ b := by
      by_contra hlt
      exact hb' ⟨b, by simpa using hlt, rfl⟩
    refine ⟨b - a, by omega, (T ^ b) x, ⟨(T ^ a) x, ha, ?_⟩, hb⟩
    rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel (by omega)]

/-- A mixing operator on a separable Banach space is mildly mixing. -/
theorem IsMixing.isMildlyMixing [CompleteSpace X] [SeparableSpace X] {T : X →L[𝕜] X}
    (hT : IsMixing T) : IsMildlyMixing.{v} T := by
  intro Y _ _ _ S hS
  have hsep : SeparableSpace Y := by
    obtain ⟨y, hy⟩ := hS
    exact ⟨_, countable_range _, hy⟩
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  have : SecondCountableTopology Y := UniformSpace.secondCountable_of_separable Y
  set R := T.prodMap S with hR
  have hRpow : ∀ (n : ℕ) (x : X) (y : Y), (R ^ n) (x, y) = ((T ^ n) x, (S ^ n) y) := by
    intro n
    induction n with
    | zero => intro x y; rfl
    | succ n ih => intro x y; simp only [pow_succ, mul_apply_eq_comp, ← ih]; rfl
  let B := TopologicalSpace.countableBasis (X × Y)
  let G : Set (X × Y) → Set (X × Y) := fun W ↦ ⋃ n : ℕ, (R ^ n) ⁻¹' W
  have hB := TopologicalSpace.isBasis_countableBasis (X × Y)
  have hopen : ∀ W ∈ B, IsOpen (G W) := fun W hW ↦
    isOpen_iUnion fun n ↦ (hB.isOpen hW).preimage (R ^ n).continuous
  have hdense : ∀ W ∈ B, Dense (G W) := by
    intro W hW
    rw [dense_iff_inter_open]
    rintro O hO ⟨⟨x, y⟩, hxy⟩
    obtain ⟨⟨x', y'⟩, hxy'⟩ := TopologicalSpace.nonempty_of_mem_countableBasis hW
    obtain ⟨U, U', hU, hU', hxU, hyU, hUO⟩ := isOpen_prod_iff.1 hO x y hxy
    obtain ⟨V, V', hV, hV', hxV, hyV, hVW⟩ := isOpen_prod_iff.1 (hB.isOpen hW) x' y' hxy'
    obtain ⟨N, hN⟩ := hT.eventually hU ⟨x, hxU⟩ hV ⟨x', hxV⟩
    obtain ⟨n, hn, _, ⟨s, hs, rfl⟩, hs'⟩ :=
      hS.exists_returnTime_ge hU' ⟨y, hyU⟩ hV' ⟨y', hyV⟩ N
    obtain ⟨_, ⟨t, ht, rfl⟩, ht'⟩ := hN n hn
    refine ⟨(t, s), hUO ⟨ht, hs⟩, mem_iUnion.2 ⟨n, hVW ?_⟩⟩
    rw [hRpow]
    exact ⟨ht', hs'⟩
  obtain ⟨z, hz⟩ := (dense_biInter_of_isOpen hopen
    (TopologicalSpace.countable_countableBasis (X × Y)) hdense).nonempty
  refine ⟨z, hB.dense_iff.2 fun W hW _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (mem_iInter₂.1 hz W hW)
  exact ⟨_, hn, n, rfl⟩

end MixingShiftPerturbations
