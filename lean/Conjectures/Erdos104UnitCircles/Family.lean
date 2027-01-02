import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz

/-!
# Algebraic families of plane curves
-/

open MvPolynomial Finset

namespace Erdos104UnitCircles

/-- The exponents of the monomials of degree at most `D` in two variables. -/
abbrev Exps (D : ℕ) : Type := {m : Fin 2 →₀ ℕ // m.degree ≤ D}

instance exps_finite (D : ℕ) : Finite (Exps D) := Finsupp.finite_of_degree_le D

/-- The coefficients of a polynomial of degree at most `D`. -/
def coeffVec (D : ℕ) (Q : MvPolynomial (Fin 2) ℝ) : Exps D → ℝ := fun m => Q.coeff m.1

/-- The cone over an `s`-dimensional real projective variety in the space of plane curves of degree at
most `D`, cut out by forms of degree at most `K`. The cone has dimension `s + 1`. -/
structure IsFamily (s D K : ℕ) (Z : Set (Exps D → ℝ)) : Prop where
  forms : ∃ I : Set (MvPolynomial (Exps D) ℝ), (∀ f ∈ I, ∃ k ≤ K, f.IsHomogeneous k) ∧
    Z = {c | ∀ f ∈ I, eval c f = 0}
  dim : ringKrullDim (MvPolynomial (Exps D) ℝ ⧸ vanishingIdeal ℝ Z) = (s + 1 : ℕ)

lemma aeval_eq_eval_self {σ R : Type*} [CommRing R] (c : σ → R) (f : MvPolynomial σ R) :
    aeval c f = eval c f := by rw [← coe_aeval_eq_eval]; rfl

/-- An integral extension does not increase the Krull dimension. -/
lemma ringKrullDim_le_of_isIntegral {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (hf : f.IsIntegral) :
    ringKrullDim B ≤ ringKrullDim A := by
  algebraize [f]
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f) fun p q hpq => ?_
  obtain ⟨hle, hnot⟩ := IsConcreteLE.lt_iff_le_and_exists.mp (show p.asIdeal < q.asIdeal from hpq)
  obtain ⟨x, hxq, hxp⟩ := hnot
  exact Ideal.under_lt_under_of_integral_mem_sdiff hle ⟨hxq, hxp⟩ (hf x)

lemma ringKrullDim_le_quotient {A B : Type*} [CommRing A] [CommRing B] {I : Ideal A} (π : A →+* B)
    (hπ : Function.Surjective π) (h : ∀ a ∈ I, π a = 0) : ringKrullDim B ≤ ringKrullDim (A ⧸ I) :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.lift I π h) (Ideal.Quotient.lift_surjective_of_surjective I h hπ)

/-- A domain whose generators satisfy a nontrivial relation among each choice of `n + 1` has at most `n`
independent elements. -/
lemma card_le_of_relations {σ A : Type} [CommRing A] [IsDomain A] [Algebra ℝ A] (x : σ → A)
    (hx : Function.Surjective (aeval x : MvPolynomial σ ℝ → A)) {n s : ℕ}
    (h : ∀ ι : Fin (n + 1) → σ, Function.Injective ι → ∃ g : MvPolynomial (Fin (n + 1)) ℝ, g ≠ 0 ∧
      aeval (x ∘ ι) g = 0) {y : Fin s → A} (hy : AlgebraicIndependent ℝ y) : s ≤ n := by
  have hadj : Algebra.adjoin ℝ (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact (AlgHom.range_eq_top _).mpr hx
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range x)) A := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ Algebra.adjoin ℝ (Set.range x) := by rw [hadj]; trivial
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin ℝ (Set.range x))
  obtain ⟨t, ht, hbasis⟩ := exists_isTranscendenceBasis_subset (R := ℝ) (Set.range x)
  have h1 : (s : Cardinal) ≤ Algebra.trdeg ℝ A := by
    have := hy.cardinalMk_le_trdeg
    simpa using this
  rw [← hbasis.cardinalMk_eq_trdeg] at h1
  by_contra hsn
  push Not at hsn
  have h2 : ((n + 1 : ℕ) : Cardinal) ≤ Cardinal.mk t := le_trans (by exact_mod_cast hsn) h1
  obtain ⟨e⟩ : Nonempty (Fin (n + 1) ↪ t) := by
    rw [← Cardinal.le_def, Cardinal.mk_fin]; exact h2
  choose i hi using fun j => ht (e j).2
  obtain ⟨g, hg0, hg⟩ := h i fun j j' hjj => by
    apply e.injective; apply Subtype.ext; rw [← hi, ← hi, hjj]
  apply hg0
  have h3 : AlgebraicIndependent ℝ fun j => ((e j : t) : A) := hbasis.1.comp e e.injective
  refine (injective_iff_map_eq_zero _).mp h3 g ?_
  have h4 : (fun j => ((e j : t) : A)) = x ∘ i := funext fun j => (hi j).symm
  rw [h4]; exact hg

/-- A finitely generated algebra in which each choice of `n + 1` generators is dependent has dimension at
most `n`. -/
lemma ringKrullDim_le_of_relations {σ : Type} [Finite σ] {I : Ideal (MvPolynomial σ ℝ)} {n : ℕ}
    (h : ∀ ι : Fin (n + 1) → σ, Function.Injective ι → ∃ g : MvPolynomial (Fin (n + 1)) ℝ, g ≠ 0 ∧
      rename ι g ∈ I) : ringKrullDim (MvPolynomial σ ℝ ⧸ I) ≤ n := by
  rcases subsingleton_or_nontrivial (MvPolynomial σ ℝ ⧸ I) with hs | hs
  · rw [ringKrullDim_eq_bot_of_subsingleton]; exact bot_le
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg ℝ (MvPolynomial σ ℝ ⧸ I)
  refine (ringKrullDim_le_of_isIntegral _ hint).trans ?_
  rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  suffices hsn : s ≤ n by exact_mod_cast hsn
  let S : Submonoid (MvPolynomial σ ℝ ⧸ I) := (nonZeroDivisors (MvPolynomial (Fin s) ℝ)).map g
  have hdisj : Disjoint ((⊥ : Ideal (MvPolynomial σ ℝ ⧸ I)) : Set (MvPolynomial σ ℝ ⧸ I)) S := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    have : y = 0 := hg (by rw [map_zero]; exact hx)
    exact nonZeroDivisors.ne_zero hy this
  obtain ⟨p, hp, -, hpS⟩ := Ideal.exists_le_prime_disjoint ⊥ S hdisj
  let A := (MvPolynomial σ ℝ ⧸ I) ⧸ p
  let π : (MvPolynomial σ ℝ ⧸ I) →ₐ[ℝ] A := Ideal.Quotient.mkₐ ℝ p
  let q : MvPolynomial σ ℝ →ₐ[ℝ] A := π.comp (Ideal.Quotient.mkₐ ℝ I)
  have hinj : Function.Injective (π.comp g) := by
    refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
    by_contra h0
    have h1 : g y ∈ p := Ideal.Quotient.eq_zero_iff_mem.mp hy
    exact Set.disjoint_left.mp hpS h1 ⟨y, mem_nonZeroDivisors_of_ne_zero h0, rfl⟩
  let x : σ → A := fun i => q (X i)
  have hind : AlgebraicIndependent ℝ fun i : Fin s => π (g (X i)) := by
    have e : (aeval fun i : Fin s => π (g (X i))) = π.comp g := by
      refine MvPolynomial.algHom_ext fun i => ?_; simp
    rw [AlgebraicIndependent, e]; exact hinj
  have hq : q = aeval x := MvPolynomial.algHom_ext fun i => by simp [x]
  have hsurj : Function.Surjective q :=
    (Ideal.Quotient.mk_surjective (I := p)).comp (Ideal.Quotient.mk_surjective (I := I))
  refine card_le_of_relations x (by rw [← hq]; exact hsurj) (fun ι hι => ?_) hind
  obtain ⟨g', hg0, hgI⟩ := h ι hι
  refine ⟨g', hg0, ?_⟩
  rw [← aeval_rename, ← hq]
  have h5 : Ideal.Quotient.mkₐ ℝ I (rename ι g') = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hgI
  rw [AlgHom.comp_apply, h5, map_zero]

/-- Six polynomials of bounded degree in four variables satisfy a homogeneous relation of bounded
degree. -/
lemma exists_relation {E : ℕ} (hE : 1 ≤ E) (q : Fin 6 → MvPolynomial (Fin 4) ℝ) (hq : ∀ i, (q i).totalDegree ≤ E) :
    ∃ g : MvPolynomial (Fin 6) ℝ, g ≠ 0 ∧ g.IsHomogeneous (5 * ((5 * E + 1) ^ 4 - 1)) ∧ aeval q g = 0 := by
  classical
  set k := (5 * E + 1) ^ 4 - 1 with hk
  have hk1 : k + 1 = (5 * E + 1) ^ 4 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  let I := Fin 5 → Fin (k + 1)
  let B := Fin 4 → Fin (5 * k * E + 1)
  let μ : I → Fin 6 →₀ ℕ := fun a => Finsupp.equivFunOnFinite.symm
    (Fin.cons (5 * k - ∑ i, (a i : ℕ)) fun i => (a i : ℕ))
  have hsum : ∀ a : I, ∑ i, (a i : ℕ) ≤ 5 * k := fun a => by
    calc ∑ i, (a i : ℕ) ≤ ∑ _i : Fin 5, k := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (a i).2
      _ = 5 * k := by simp
  have hμ : ∀ a, (μ a).degree = 5 * k := by
    intro a
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp only [μ, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_zero, Fin.cons_succ]
    have := hsum a; omega
  have hμinj : Function.Injective μ := by
    intro a b hab
    funext i
    have := congrArg (fun f : Fin 6 →₀ ℕ => f i.succ) hab
    simp only [μ, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.cons_succ] at this
    exact Fin.ext this
  let v : I → MvPolynomial (Fin 4) ℝ := fun a => aeval q (monomial (μ a) (1 : ℝ))
  have hv : ∀ a, (v a).totalDegree ≤ 5 * k * E := by
    intro a
    have h1 : v a = ∏ i, q i ^ (μ a) i := by
      simp only [v]
      rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [h1]
    refine (totalDegree_finsetProd _ _).trans ?_
    rw [← hμ a, Finsupp.degree_eq_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hq i))
  let L : (I → ℝ) →ₗ[ℝ] (B → ℝ) :=
    { toFun := fun c b => ∑ a, c a * (v a).coeff (Finsupp.equivFunOnFinite.symm fun i => (b i : ℕ))
      map_add' := fun c c' => by funext b; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by funext b; simp [Finset.mul_sum, mul_assoc] }
  have hcard : Module.finrank ℝ (B → ℝ) < Module.finrank ℝ (I → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp only [I, B, Fintype.card_fun, Fintype.card_fin]
    have h1 : 5 * k * E + 1 < (5 * E + 1) * (k + 1) := by
      have : (5 * E + 1) * (k + 1) = 5 * k * E + 1 + (5 * E + k) := by ring
      omega
    calc (5 * k * E + 1) ^ 4 < ((5 * E + 1) * (k + 1)) ^ 4 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = (k + 1) ^ 5 := by rw [mul_pow, ← hk1]; ring
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hcard)
  have hcoeff : ∀ a, (∑ b, monomial (μ b) (c b) : MvPolynomial (Fin 6) ℝ).coeff (μ a) = c a := by
    intro a
    rw [coeff_sum, Finset.sum_eq_single a]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro b _ hba; rw [coeff_monomial, ite_eq_right (hμinj.ne hba)]
    · intro h; exact absurd (Finset.mem_univ a) h
  refine ⟨∑ a, monomial (μ a) (c a), fun h0 => hc0 ?_, ?_, ?_⟩
  · funext a; rw [← hcoeff a, h0]; simp
  · refine IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_monomial _ (hμ a)
  · have h1 : aeval q (∑ a, monomial (μ a) (c a)) = ∑ a, C (c a) * v a := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [v]
      rw [aeval_monomial, aeval_monomial, map_one, one_mul]; rfl
    rw [h1]
    ext m
    change _ = (0 : ℝ)
    by_cases hm : ∀ i, m i < 5 * k * E + 1
    · have h2 := congrFun (LinearMap.mem_ker.mp hc) fun i => ⟨m i, hm i⟩
      change ∑ a, c a * (v a).coeff (Finsupp.equivFunOnFinite.symm fun i => m i) = 0 at h2
      have h3 : (Finsupp.equivFunOnFinite.symm fun i => m i) = m := by ext i; simp
      rw [h3] at h2
      rw [coeff_sum, ← h2]
      exact Finset.sum_congr rfl fun a _ => coeff_C_mul _ _ _
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [coeff_C_mul, coeff_eq_zero_of_totalDegree_lt, mul_zero]
      refine (hv a).trans_lt (lt_of_lt_of_le hi ?_)
      by_cases h0 : i ∈ m.support
      · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) h0
      · rw [Finsupp.notMem_support_iff.mp h0]; exact Nat.zero_le _

/-- Curves whose coefficients are polynomials of degree at most `E` in four real parameters belong to a
four-dimensional family of bounded complexity. -/
theorem exists_family_of_parameters (E : ℕ) (hE : 2 ≤ E) : ∃ K : ℕ, ∀ q : Exps E → MvPolynomial (Fin 4) ℝ,
    (∀ m, (q m).totalDegree ≤ E) → ∃ Z, IsFamily 4 E K Z ∧ ∀ θ, (fun m => eval θ (q m)) ∈ Z := by
  classical
  let j : Fin 5 → Exps E := ![⟨0, by simp⟩, ⟨Finsupp.single 0 1, by simp; omega⟩,
    ⟨Finsupp.single 1 1, by simp; omega⟩, ⟨Finsupp.single 0 2, by simpa using hE⟩,
    ⟨Finsupp.single 1 2, by simpa using hE⟩]
  have hj : Function.Injective j := by
    intro a b hab
    have h1 := congrArg (fun m : Exps E => (m.1 0, m.1 1)) hab
    fin_cases a <;> fin_cases b <;> simp [j] at h1 ⊢
  refine ⟨5 * ((5 * E + 1) ^ 4 - 1) + 1, fun q hq => ?_⟩
  set K := 5 * ((5 * E + 1) ^ 4 - 1) + 1 with hK
  let W : Set (Exps E → ℝ) := Set.range (fun θ m => eval θ (q m)) ∪ {c | ∀ m, m ∉ Set.range j → c m = 0}
  let I : Set (MvPolynomial (Exps E) ℝ) := {f | f.IsHomogeneous K ∧ ∀ c ∈ W, eval c f = 0}
  let Z : Set (Exps E → ℝ) := {c | ∀ f ∈ I, eval c f = 0}
  have hWZ : W ⊆ Z := fun c hc f hf => hf.2 c hc
  refine ⟨Z, ⟨⟨I, fun f hf => ⟨K, le_rfl, hf.1⟩, rfl⟩, le_antisymm ?_ ?_⟩, fun θ => hWZ (Or.inl ⟨θ, rfl⟩)⟩
  · refine ringKrullDim_le_of_relations fun ι hι => ?_
    obtain ⟨g, hg0, hghom, hg⟩ := exists_relation (by omega) (fun i => q (ι i)) fun i => hq _
    obtain ⟨i, hi⟩ : ∃ i, ι i ∉ Set.range j := by
      by_contra hcon
      push Not at hcon
      choose r hr using hcon
      have : Function.Injective r := fun a b hab => hι (by rw [← hr, ← hr, hab])
      simpa using Fintype.card_le_of_injective r this
    refine ⟨g * X i, mul_ne_zero hg0 (X_ne_zero i), ?_⟩
    rw [mem_vanishingIdeal_iff]
    intro c hc
    rw [aeval_eq_eval_self]
    refine hc _ ⟨(hghom.mul (isHomogeneous_X ℝ i)).rename_isHomogeneous, ?_⟩
    rintro c (⟨θ, rfl⟩ | hc)
    · rw [map_mul, map_mul, eval_rename]
      have h1 : eval θ (aeval (fun i => q (ι i)) g) = 0 := by rw [hg, map_zero]
      have h2 : eval θ (aeval (fun i => q (ι i)) g) = eval ((fun m => eval θ (q m)) ∘ ι) g := by
        have := (MvPolynomial.comp_aeval_apply (fun i => q (ι i)) (aeval θ : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] ℝ) g)
        rw [aeval_eq_eval_self, aeval_eq_eval_self] at this
        exact this
      rw [← h2, h1, zero_mul]
    · rw [map_mul, map_mul, rename_X, eval_X, hc _ hi, mul_zero]
  · let π : MvPolynomial (Exps E) ℝ →ₐ[ℝ] MvPolynomial (Fin 5) ℝ :=
      aeval fun m => if h : m ∈ Set.range j then X h.choose else 0
    have hπj : ∀ i, π (X (j i)) = X i := by
      intro i
      have h : j i ∈ Set.range j := ⟨i, rfl⟩
      simp only [π, aeval_X]
      rw [dite_eq_left h, hj h.choose_spec]
    have hsurj : Function.Surjective π := by
      have : π.comp (rename j) = AlgHom.id ℝ _ := MvPolynomial.algHom_ext fun i => by simp [hπj]
      intro f
      exact ⟨rename j f, congrArg (fun g : MvPolynomial (Fin 5) ℝ →ₐ[ℝ] _ => g f) this⟩
    have hker : ∀ f ∈ vanishingIdeal ℝ Z, π f = 0 := by
      intro f hf
      refine MvPolynomial.funext fun y => ?_
      rw [map_zero]
      have h1 : eval y (π f) = eval (fun m => eval y (if h : m ∈ Set.range j then X h.choose else 0)) f := by
        have := (MvPolynomial.comp_aeval_apply (fun m => if h : m ∈ Set.range j then X h.choose else 0)
          (aeval y : MvPolynomial (Fin 5) ℝ →ₐ[ℝ] ℝ) f)
        rw [aeval_eq_eval_self, aeval_eq_eval_self] at this
        exact this
      rw [h1]
      have hmem : (fun m => eval y (if h : m ∈ Set.range j then X h.choose else 0)) ∈ Z :=
        hWZ (Or.inr fun m hm => (congrArg (eval y) (dite_eq_right hm)).trans (map_zero _))
      have h2 := mem_vanishingIdeal_iff.mp hf _ hmem
      rwa [aeval_eq_eval_self] at h2
    have h3 : ringKrullDim (MvPolynomial (Fin 5) ℝ) ≤ _ :=
      ringKrullDim_le_quotient (π : MvPolynomial (Exps E) ℝ →+* _) hsurj hker
    rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at h3
    exact h3

end Erdos104UnitCircles
