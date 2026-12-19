import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.FreeAlgebra.Cardinality

/-!
# Bukh independent distances: choosing algebraically independent reals in open intervals

Each choice avoids the countable set of reals algebraic over the (countable) algebra generated
by the previous choices.
-/

namespace BukhIndependentDistances

open Cardinal

lemma countable_adjoin (s : Set ℝ) (hs : s.Countable) : Countable (Algebra.adjoin ℚ s) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.cardinalMk_adjoin_le ℚ s).trans ?_
  have h1 : #s ≤ ℵ₀ := hs.le_aleph0
  have h2 : #ℚ ≤ ℵ₀ := Cardinal.mk_le_aleph0
  exact max_le (max_le h2 h1) le_rfl

lemma exists_transcendental_mem (A : Subalgebra ℚ ℝ) [Countable A] (lo hi : ℝ) (h : lo < hi) :
    ∃ a ∈ Set.Ioo lo hi, Transcendental A a := by
  have hc : {x : ℝ | IsAlgebraic A x}.Countable := Algebraic.countable A ℝ
  by_contra hne
  push Not at hne
  have hsub : Set.Ioo lo hi ⊆ {x : ℝ | IsAlgebraic A x} := fun a ha => by
    have := hne a ha
    simpa [Transcendental] using this
  have := hc.mono hsub
  rw [Real.Ioo_countable_iff] at this
  linarith

theorem exists_algIndep_fin (n : ℕ) (lo hi : Fin n → ℝ) (h : ∀ i, lo i < hi i) :
    ∃ x : Fin n → ℝ, AlgebraicIndependent ℚ x ∧ ∀ i, x i ∈ Set.Ioo (lo i) (hi i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, algebraicIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x, hx, hxI⟩ := ih (fun i => lo i.succ) (fun i => hi i.succ) (fun i => h i.succ)
    have hcount : Countable (Algebra.adjoin ℚ (Set.range x)) :=
      countable_adjoin _ (Set.countable_range x)
    obtain ⟨a, ha, htr⟩ := exists_transcendental_mem (Algebra.adjoin ℚ (Set.range x))
      (lo 0) (hi 0) (h 0)
    have hopt : AlgebraicIndependent ℚ (fun o : Option (Fin n) => o.elim a x) :=
      (hx.option_iff_transcendental a).2 htr
    refine ⟨Fin.cons a x, ?_, ?_⟩
    · refine (algebraicIndependent_equiv' (finSuccEquiv n) ?_).2 hopt
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using hxI j

theorem exists_algIndep {ι : Type*} [Fintype ι] (lo hi : ι → ℝ) (h : ∀ i, lo i < hi i) :
    ∃ x : ι → ℝ, AlgebraicIndependent ℚ x ∧ ∀ i, x i ∈ Set.Ioo (lo i) (hi i) := by
  set e := Fintype.equivFin ι
  obtain ⟨x, hx, hxI⟩ := exists_algIndep_fin (Fintype.card ι) (lo ∘ e.symm) (hi ∘ e.symm)
    (fun i => h _)
  refine ⟨x ∘ e, (algebraicIndependent_equiv e).2 hx, fun i => ?_⟩
  have := hxI (e i)
  simpa using this

end BukhIndependentDistances
