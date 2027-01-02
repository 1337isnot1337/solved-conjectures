import Conjectures.Erdos104UnitCircles.Coupling
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Data.Finsupp.Weight
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Polynomials over an ultrapower of the complex numbers
-/

open Filter
open scoped IntermediateField.algebraAdjoinAdjoin

namespace Erdos104UnitCircles

lemma mem_acl_iff_adjoin {𝕜 Ω : Type*} [Field 𝕜] [Field Ω] [Algebra 𝕜 Ω] {S : Set Ω} {x : Ω} :
    x ∈ acl 𝕜 S ↔ IsAlgebraic (Algebra.adjoin 𝕜 S) x := by
  rw [mem_acl]
  exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin 𝕜 S) (IntermediateField.adjoin 𝕜 S) Ω).symm

lemma countable_mvPolynomial (σ R : Type*) [CommRing R] [Countable R] [Countable σ] :
    Countable (MvPolynomial σ R) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  exact MvPolynomial.cardinalMk_le_max_lift.trans (by simp)

lemma countable_acl {𝕜 Ω : Type*} [Field 𝕜] [Field Ω] [Algebra 𝕜 Ω] [Countable 𝕜] {S : Set Ω}
    (hS : S.Countable) : (acl 𝕜 S : Set Ω).Countable := by
  have : Countable S := hS
  have : Countable (MvPolynomial S 𝕜) := countable_mvPolynomial S 𝕜
  have h1 : Countable (Algebra.adjoin 𝕜 S) := by
    rw [Algebra.adjoin_eq_range]
    exact (Set.countable_range (MvPolynomial.aeval ((↑) : S → Ω))).to_subtype
  have h2 := Algebraic.countable (Algebra.adjoin 𝕜 S) Ω
  exact h2.mono fun x hx => mem_acl_iff_adjoin.mp hx

/-- Algebraic independence of the coordinates of two free sites. -/
lemma Free4.of_algebraicIndependent {𝕜 K : Type*} [Field 𝕜] [Field K] [Algebra 𝕜 K] {p : Fin 4 → K}
    (h : AlgebraicIndependent 𝕜 p) : Free4 𝕜 (p 0) (p 1) (p 2) (p 3) := by
  have key : ∀ (s : Set (Fin 4)) (i : Fin 4), i ∉ s → ∀ S : Set K, p '' s = S → p i ∉ acl 𝕜 S := by
    rintro s i hi _ rfl h1
    exact h.transcendental_adjoin hi (mem_acl_iff_adjoin.mp h1)
  refine ⟨key ∅ 0 (by simp) _ (by simp), key {0} 1 (by simp) _ (by simp),
    key {0, 1} 2 (by decide) _ (Set.image_pair _ _ _), key {2, 0, 1} 3 (by decide) _ ?_⟩
  rw [Set.image_insert_eq, Set.image_pair]

/-- The ultrapower of the complex numbers. -/
abbrev Hyp : Type := (hyperfilter ℕ : Filter ℕ).Germ ℂ

/-- The class of a sequence. -/
noncomputable def cls : (ℕ → ℂ) →+* Hyp := Germ.coeRingHom _

lemma cls_surjective : Function.Surjective cls := fun x => by
  induction x using Germ.inductionOn with
  | h f => exact ⟨f, rfl⟩

lemma cls_eq_iff {u v : ℕ → ℂ} : cls u = cls v ↔ ∀ᶠ j in hyperfilter ℕ, u j = v j := Germ.coe_eq

lemma cls_eq_zero_iff {u : ℕ → ℂ} : cls u = 0 ↔ ∀ᶠ j in hyperfilter ℕ, u j = 0 := by
  rw [← map_zero cls, cls_eq_iff]; rfl

lemma cls_ne_zero_iff {u : ℕ → ℂ} : cls u ≠ 0 ↔ ∀ᶠ j in hyperfilter ℕ, u j ≠ 0 := by
  rw [ne_eq, cls_eq_zero_iff, ← Ultrafilter.eventually_not]

lemma eventually_hyper_ge (n : ℕ) : ∀ᶠ j in hyperfilter ℕ, n ≤ j :=
  (eventually_ge_atTop n).filter_mono (by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite)

/-- The member with index `j` of a sequence. -/
def nth (j : ℕ) : (ℕ → ℂ) →+* ℂ := Pi.evalRingHom _ j

section polynomials

variable {σ : Type*}

lemma eval_cls (P : MvPolynomial σ (ℕ → ℂ)) (x : σ → ℕ → ℂ) :
    MvPolynomial.eval (fun i => cls (x i)) (MvPolynomial.map cls P)
      = cls fun j => MvPolynomial.eval (fun i => x i j) (MvPolynomial.map (nth j) P) := by
  have h1 : cls (MvPolynomial.eval x P) = MvPolynomial.eval (fun i => cls (x i)) (MvPolynomial.map cls P) := by
    rw [MvPolynomial.eval_map]; exact MvPolynomial.eval₂_comp_left cls (RingHom.id _) x P
  rw [← h1]
  congr 1
  funext j
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.eval₂_comp_left (nth j) (RingHom.id _) x P

/-- The monomials of a class are the monomials of almost all members. -/
lemma eventually_support (P : MvPolynomial σ (ℕ → ℂ)) :
    ∀ᶠ j in hyperfilter ℕ, (MvPolynomial.map (nth j) P).support = (MvPolynomial.map cls P).support := by
  classical
  have h : ∀ m ∈ P.support, ∀ᶠ j in hyperfilter ℕ,
      (m ∈ (MvPolynomial.map (nth j) P).support ↔ m ∈ (MvPolynomial.map cls P).support) := by
    intro m _
    simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    by_cases h0 : cls (P.coeff m) = 0
    · filter_upwards [cls_eq_zero_iff.mp h0] with j hj
      simp only [h0, ne_eq, not_true_eq_false, iff_false, not_not]; exact hj
    · filter_upwards [cls_ne_zero_iff.mp h0] with j hj
      exact iff_of_true hj h0
  filter_upwards [(eventually_all_finset P.support).mpr h] with j hj
  ext m
  by_cases hm : m ∈ P.support
  · exact hj m hm
  · have h0 := MvPolynomial.notMem_support_iff.mp hm
    simp [MvPolynomial.coeff_map, h0]

lemma map_cls_ne_zero {P : MvPolynomial σ (ℕ → ℂ)}
    (h : ∀ᶠ j in hyperfilter ℕ, MvPolynomial.map (nth j) P ≠ 0) : MvPolynomial.map cls P ≠ 0 := by
  obtain ⟨j, h1, h2⟩ := (h.and (eventually_support P)).exists
  rwa [← MvPolynomial.support_nonempty, ← h2, MvPolynomial.support_nonempty]

lemma eventually_map_ne_zero {P : MvPolynomial σ (ℕ → ℂ)} (h : MvPolynomial.map cls P ≠ 0) :
    ∀ᶠ j in hyperfilter ℕ, MvPolynomial.map (nth j) P ≠ 0 := by
  filter_upwards [eventually_support P] with j hj
  rwa [← MvPolynomial.support_nonempty, hj, MvPolynomial.support_nonempty]

lemma eventually_map_eq_zero {P : MvPolynomial σ (ℕ → ℂ)} (h : MvPolynomial.map cls P = 0) :
    ∀ᶠ j in hyperfilter ℕ, MvPolynomial.map (nth j) P = 0 := by
  filter_upwards [eventually_support P] with j hj
  rwa [← MvPolynomial.support_eq_empty, hj, MvPolynomial.support_eq_empty]

/-- A sequence of polynomials of bounded degree is a polynomial over the sequences. -/
lemma exists_family [Finite σ] {e : ℕ} (F : ℕ → MvPolynomial σ ℂ) (hF : ∀ j, (F j).totalDegree ≤ e) :
    ∃ P : MvPolynomial σ (ℕ → ℂ), ∀ j, MvPolynomial.map (nth j) P = F j := by
  classical
  let S := (Finsupp.finite_of_degree_le (σ := σ) e).toFinset
  refine ⟨∑ m ∈ S, MvPolynomial.monomial m fun j => (F j).coeff m, fun j => ?_⟩
  ext m
  rw [map_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.map_monomial, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · by_contra h0
    apply hm
    rw [Set.Finite.mem_toFinset]
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (Ne.symm h0))).trans (hF j)

end polynomials

instance hyp_isAlgClosed : IsAlgClosed Hyp := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨P, rfl⟩ := Polynomial.map_surjective cls cls_surjective p
  have hdeg := hirr.natDegree_pos
  set n := (P.map cls).natDegree with hn
  have h1 : ∀ᶠ j in hyperfilter ℕ, (P.map (nth j)).coeff n ≠ 0 := by
    have h2 : (P.map cls).coeff n ≠ 0 := by rw [hn, Polynomial.coeff_natDegree, hp.leadingCoeff]; exact one_ne_zero
    rw [Polynomial.coeff_map] at h2
    filter_upwards [cls_ne_zero_iff.mp h2] with j hj
    rw [Polynomial.coeff_map]; exact hj
  have h3 : ∀ j, ∃ x : ℂ, (P.map (nth j)).coeff n ≠ 0 → (P.map (nth j)).eval x = 0 := by
    intro j
    by_cases h : (P.map (nth j)).coeff n = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · have h4 := Polynomial.le_natDegree_of_ne_zero h
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (P.map (nth j)) (by
        intro h0
        have : (P.map (nth j)).natDegree = 0 := Polynomial.natDegree_eq_of_degree_eq_some h0
        omega)
      exact ⟨x, fun _ => hx⟩
  choose x hx using h3
  refine ⟨cls x, ?_⟩
  have h5 : cls (P.eval x) = (P.map cls).eval (cls x) := by
    rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ P (RingHom.id _) cls x
  rw [← h5, cls_eq_zero_iff]
  filter_upwards [h1] with j hj
  have h6 : nth j (P.eval x) = (P.map (nth j)).eval (x j) := by
    rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ P (RingHom.id _) (nth j) x
  exact h6.trans (hx j hj)

instance hyp_charZero : CharZero Hyp :=
  charZero_of_injective_ringHom (cls.comp (Pi.constRingHom ℕ ℂ)).injective

/-- Members of large finite sets that avoid countably many classes. -/
lemma exists_avoiding {α : Type*} (A : ℕ → Finset α) (hA : ∀ j, j < (A j).card) {Q : Set (ℕ → α)}
    (hQ : Q.Countable) : ∃ x : ℕ → α, (∀ j, x j ∈ A j) ∧ ∀ q ∈ Q, ∀ᶠ j in hyperfilter ℕ, x j ≠ q j := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · choose x hx using fun j => Finset.card_pos.mp ((Nat.zero_le j).trans_lt (hA j))
    exact ⟨x, hx, by simp⟩
  obtain ⟨q, rfl⟩ := hQ.exists_eq_range hne
  have h : ∀ j, ∃ x ∈ A j, x ∉ (Finset.range j).image fun i => q i j := by
    intro j
    by_contra hcon
    push Not at hcon
    have h1 := (Finset.card_le_card hcon).trans Finset.card_image_le
    rw [Finset.card_range] at h1
    exact absurd h1 (not_le.mpr (hA j))
  choose x hx hxq using h
  refine ⟨x, hx, ?_⟩
  rintro _ ⟨i, rfl⟩
  filter_upwards [eventually_hyper_ge (i + 1)] with j hj h0
  exact hxq j (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hj, h0.symm⟩)

end Erdos104UnitCircles
