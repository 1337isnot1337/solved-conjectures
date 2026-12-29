import Conjectures.BbkNonnegativeNumerators.Basic
import Conjectures.BbkNonnegativeNumerators.Generic
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The torsion filtration of a one-dimensional quotient ring

Let `J` be the ideal of a generic homogeneous complete intersection of dimension one. Taking
torsion with respect to one variable after another splits the Hilbert series of the quotient by
`J` into series `w / (1 - q ^ x i)`, where `w` is a polynomial with nonnegative coefficients.
-/

namespace BbkNonnegativeNumerators

open MvPolynomial

variable {σ : Type} {x : σ → ℕ}

/-- The elements of `A` that are multiplied into `J` by a power of the variable `i`. -/
def tors (J A : Ideal (MvPolynomial σ ℚ)) (i : σ) : Ideal (MvPolynomial σ ℚ) where
  carrier := {f | f ∈ A ∧ ∃ k : ℕ, X i ^ k * f ∈ J}
  add_mem' := by
    rintro f g ⟨hf, k, hk⟩ ⟨hg, l, hl⟩
    refine ⟨A.add_mem hf hg, k + l, ?_⟩
    have : X i ^ (k + l) * (f + g) = X i ^ l * (X i ^ k * f) + X i ^ k * (X i ^ l * g) := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left _ hk) (J.mul_mem_left _ hl)
  zero_mem' := ⟨A.zero_mem, 0, by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, k, hk⟩
    refine ⟨A.mul_mem_left _ hf, k, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact J.mul_mem_left _ hk

theorem X_pow_homogeneous (i : σ) (k : ℕ) :
    IsWeightedHomogeneous x (X i ^ k : MvPolynomial σ ℚ) (k * x i) := by
  simpa using (isWeightedHomogeneous_X ℚ x i).pow k

theorem hom_tors {J A : Ideal (MvPolynomial σ ℚ)} (hJ : Hom x J) (hA : Hom x A) (i : σ) :
    Hom x (tors J A i) := by
  rintro f ⟨hf, k, hk⟩ d
  refine ⟨hA f hf d, k, ?_⟩
  have := hJ _ hk (k * x i + d)
  rwa [component_mul (X_pow_homogeneous i k), ite_eq_left (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left] at this

/-- A homogeneous proper prime lies in the irrelevant ideal. -/
theorem Hom.le_irr (hx : ∀ i, x i ≠ 0) {p : Ideal (MvPolynomial σ ℚ)} (hp : p.IsPrime)
    (h : Hom x p) : p ≤ irr σ := by
  intro f hf
  rw [mem_irr]
  by_contra h0
  have h1 := h f hf 0
  rw [weightedHomogeneousComponent_zero _ hx] at h1
  refine hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 ?_)
  rw [constantCoeff_eq] at h0
  exact (IsUnit.mk0 _ h0).map C

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- The minimal primes of a homogeneous ideal are homogeneous. -/
theorem Hom.minimalPrimes {I p : Ideal (MvPolynomial σ ℚ)} (hI : Hom x I)
    (hp : p ∈ I.minimalPrimes) : Hom x p := by
  let 𝒜 := weightedHomogeneousSubmodule ℚ x
  have h1 : (p.homogeneousCore 𝒜).toIdeal ≤ p := Ideal.toIdeal_homogeneousCore_le _ _
  have h2 : I ≤ (p.homogeneousCore 𝒜).toIdeal := by
    rw [← ((hom_iff x).1 hI).toIdeal_homogeneousCore_eq_self]
    exact Ideal.homogeneousCore_mono 𝒜 hp.1.2
  have h3 := hp.2 ⟨hp.isPrime.homogeneousCore, h2⟩ h1
  rw [le_antisymm h3 h1, hom_iff]
  exact (p.homogeneousCore 𝒜).isHomogeneous

theorem component_eq_sum (f : MvPolynomial σ ℚ) :
    ∃ s : Finset ℕ, f = ∑ e ∈ s, weightedHomogeneousComponent x e f := by
  refine ⟨(weightedHomogeneousComponent_finsupp (w := x) f).toFinset, ?_⟩
  rw [← finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f)]
  exact (finsum_weightedHomogeneousComponent x f).symm

theorem hom_colon {A C : Ideal (MvPolynomial σ ℚ)} (hA : Hom x A) (hC : Hom x C) :
    Hom x (Submodule.colon C (A : Set (MvPolynomial σ ℚ))) := by
  intro r hr d
  rw [Submodule.mem_colon] at hr ⊢
  intro f hf
  obtain ⟨s, hs⟩ := component_eq_sum (x := x) f
  rw [hs, Finset.smul_sum]
  refine Ideal.sum_mem _ fun e _ => ?_
  have h1 := hC _ (hr _ (hA f hf e)) (e + d)
  rwa [smul_eq_mul, mul_comm, component_mul (weightedHomogeneousComponent_isWeightedHomogeneous e f),
    ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, mul_comm] at h1

section

variable [Fintype σ]

/-- A power of the irrelevant ideal multiplies `A` into `tors J A i + X i * A` if all primes over
`J` have dimension at most one. -/
theorem exists_pow_le_colon (hx : ∀ i, x i ≠ 0) {J A : Ideal (MvPolynomial σ ℚ)} (hJ : Hom x J)
    (hA : Hom x A) (hdim : ∀ p : Ideal (MvPolynomial σ ℚ), p.IsPrime → J ≤ p →
      ¬ (2 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℚ ⧸ p)) (hJA : J ≤ A) (i : σ) :
    ∃ k, irr σ ^ k ≤ Submodule.colon (cone (tors J A i) (X i) A) (A : Set (MvPolynomial σ ℚ)) := by
  set B := tors J A i
  set C := cone B (X i) A
  have hB : Hom x B := hom_tors hJ hA i
  have hC : Hom x C := hom_cone (isWeightedHomogeneous_X ℚ x i) hB hA
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [← Ideal.sInf_minimalPrimes]
  refine le_sInf fun p hp => ?_
  have hpp := hp.isPrime
  have hpi : p ≤ irr σ := (Hom.minimalPrimes (hom_colon hA hC) hp).le_irr hx hpp
  -- a smaller prime over the annihilator of `A / B`
  have hle : Submodule.colon B (A : Set (MvPolynomial σ ℚ)) ≤ p :=
    (Submodule.colon_mono le_sup_left subset_rfl).trans hp.1.2
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hle
  have hqprime := hq.isPrime
  have hXp : X i ∈ p := hp.1.2 (Submodule.mem_colon.2 fun f hf =>
    mem_cone.2 ⟨0, Ideal.zero_mem _, f, hf, by rw [smul_eq_mul, zero_add]⟩)
  have hXq : X i ∉ q := by
    intro h
    obtain ⟨r, hr, hXr⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hq h
    refine hr (Submodule.mem_colon.2 fun f hf => ?_)
    obtain ⟨-, k, hk⟩ := Submodule.mem_colon.1 hXr f hf
    refine ⟨A.mul_mem_left _ hf, k + 1, ?_⟩
    rw [pow_succ, mul_assoc]
    rwa [smul_eq_mul, mul_assoc] at hk
  have hlt : q < p := lt_of_le_of_ne hqp fun h => hXq (h ▸ hXp)
  have hJq : J ≤ q := by
    intro f hf
    refine hq.1.2 (Submodule.mem_colon.2 fun g _ => ⟨hJA (J.mul_mem_right _ hf), 0, ?_⟩)
    rw [pow_zero, one_mul]
    exact J.mul_mem_right _ hf
  by_contra hne
  have hlt2 : p < irr σ := lt_of_le_of_ne hpi fun h => hne h.ge
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℚ ⧸ irr σ) :=
    ringKrullDim_nonneg_of_nontrivial
  refine hdim q hqprime hJq ?_
  calc (2 : WithBot ℕ∞) = 0 + 1 + 1 := by norm_num
    _ ≤ ringKrullDim (MvPolynomial σ ℚ ⧸ irr σ) + 1 + 1 := by gcongr
    _ ≤ ringKrullDim (MvPolynomial σ ℚ ⧸ p) + 1 := by gcongr; exact dim_quotient_succ_le hlt2
    _ ≤ _ := dim_quotient_succ_le hlt

/-- Forms of large degree lie in a given power of the irrelevant ideal. -/
theorem mem_irr_pow [Nonempty σ] {f : MvPolynomial σ ℚ} {k d : ℕ} (hf : IsWeightedHomogeneous x f d)
    (hd : k * ∑ i, x i ≤ d) (hx : ∀ i, x i ≠ 0) : f ∈ irr σ ^ k := by
  have h : irr σ = idealOfVars σ ℚ := by rw [irr, varIdeal, Set.image_univ]
  rw [h, mem_pow_idealOfVars_iff]
  intro m hm
  have h1 := hf (mem_support_iff.1 hm)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h1
  have h2 : d ≤ Finsupp.degree m * ∑ i, x i := by
    rw [← h1, Finsupp.degree_eq_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  by_contra! hlt
  have hpos : 0 < ∑ i, x i :=
    Finset.sum_pos (fun i _ => Nat.pos_of_ne_zero (hx i)) Finset.univ_nonempty
  have := Nat.mul_lt_mul_of_pos_right hlt hpos
  omega

/-- If a power of the irrelevant ideal multiplies `A` into `C`, then `A` and `C` have the same
elements of large degree. -/
theorem exists_degree_bound [Nonempty σ] (hx : ∀ i, x i ≠ 0) {A C : Ideal (MvPolynomial σ ℚ)}
    (hA : Hom x A) {k : ℕ}
    (hk : irr σ ^ k ≤ Submodule.colon C (A : Set (MvPolynomial σ ℚ))) :
    ∃ E, ∀ d, E ≤ d → ∀ f ∈ A, IsWeightedHomogeneous x f d → f ∈ C := by
  classical
  -- components of multiples of a fixed element
  have h1 : ∀ f ∈ A, ∃ E, ∀ r d, E ≤ d → weightedHomogeneousComponent x d (r * f) ∈ C := by
    intro f hf
    obtain ⟨s, hs⟩ := component_eq_sum (x := x) f
    refine ⟨s.sup id + k * ∑ i, x i, fun r d hd => ?_⟩
    rw [mul_comm, hs, Finset.sum_mul, map_sum]
    refine Ideal.sum_mem _ fun e he => ?_
    have he' : e ≤ s.sup id := Finset.le_sup (f := id) he
    rw [component_mul (weightedHomogeneousComponent_isWeightedHomogeneous e f),
      ite_eq_left (by omega), mul_comm]
    exact Submodule.mem_colon.1 (hk (mem_irr_pow
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _) (by omega) hx)) _ (hA f hf e)
  obtain ⟨T, hT⟩ : A.FG := IsNoetherian.noetherian A
  have hTA : ∀ f ∈ T, f ∈ A := fun f hf => hT ▸ Submodule.subset_span hf
  choose! E hE using h1
  refine ⟨T.sup E, fun d hd f hf hfd => ?_⟩
  have h2 : ∀ f ∈ A, ∀ r, weightedHomogeneousComponent x d (r * f) ∈ C := by
    intro f hf
    rw [← hT] at hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact fun r => hE f (hTA f hf) r d ((Finset.le_sup hf).trans hd)
    | zero => simp
    | add f g _ _ hf hg =>
      intro r
      rw [mul_add, map_add]
      exact C.add_mem (hf r) (hg r)
    | smul c f _ hf =>
      intro r
      rw [smul_eq_mul, ← mul_assoc]
      exact hf _
  have h3 := h2 f hf 1
  rwa [one_mul, weightedHomogeneousComponent_eq_self hfd] at h3

/-- The Hilbert series of `A / tors J A i` is `w / (1 - q ^ x i)`. -/
theorem hs_tors (hx : ∀ i, x i ≠ 0) {J A : Ideal (MvPolynomial σ ℚ)} (hJ : Hom x J)
    (hA : Hom x A) (hdim : ∀ p : Ideal (MvPolynomial σ ℚ), p.IsPrime → J ≤ p →
      ¬ (2 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℚ ⧸ p)) (hJA : J ≤ A) (i : σ) :
    ∃ w : Polynomial ℤ, (∀ d, 0 ≤ w.coeff d) ∧
      hs x A - hs x (tors J A i) = (w : PowerSeries ℤ) * geom (x i) := by
  have : Nonempty σ := ⟨i⟩
  set B := tors J A i with hBdef
  have hB : Hom x B := hom_tors hJ hA i
  have hBA : B ≤ A := fun f hf => hf.1
  have hCA : cone B (X i) A ≤ A := sup_le hBA Ideal.mul_le_right
  obtain ⟨k, hk⟩ := exists_pow_le_colon hx hJ hA hdim hJA i
  obtain ⟨E, hE⟩ := exists_degree_bound hx hA hk
  have h1 := hs_cone hx (isWeightedHomogeneous_X ℚ x i) hB hA hBA (by
    rintro f hf ⟨-, k, hk⟩
    exact ⟨hf, k + 1, by rwa [pow_succ, mul_assoc]⟩)
  have hcoeff : ∀ d, PowerSeries.coeff d (hs x A - hs x (cone B (X i) A)) =
      Module.finrank ℚ (gr x A d) - Module.finrank ℚ (gr x (cone B (X i) A) d) := fun d => by
    rw [map_sub, hs, hs, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have hpoly : ((PowerSeries.trunc E (hs x A - hs x (cone B (X i) A)) : Polynomial ℤ) :
      PowerSeries ℤ) = hs x A - hs x (cone B (X i) A) := by
    ext d
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hd
    · rfl
    · rw [hcoeff]
      have : gr x (cone B (X i) A) d = gr x A d :=
        le_antisymm (gr_mono hCA d) fun f hf => ⟨hE d (by omega) f hf.1 hf.2, hf.2⟩
      rw [this, sub_self]
  refine ⟨PowerSeries.trunc E (hs x A - hs x (cone B (X i) A)), fun d => ?_, ?_⟩
  · rw [PowerSeries.coeff_trunc]
    split_ifs
    · rw [hcoeff, sub_nonneg, Nat.cast_le]
      have := finite_gr hx A d
      exact Submodule.finrank_mono (gr_mono hCA d)
    · exact le_rfl
  · rw [hpoly, h1, mul_right_comm, one_sub_mul_geom (hx i), one_mul]

/-- The Hilbert series of the polynomial ring. -/
theorem hs_top (hx : ∀ i, x i ≠ 0) :
    hs x (⊤ : Ideal (MvPolynomial σ ℚ)) - hs x ⊥ = ∏ i, geom (x i) := by
  classical
  have h1 : ∀ S : Finset σ, hs x ⊤ - hs x (varIdeal (S : Set σ)) =
      (∏ i ∈ S, (1 - PowerSeries.X ^ x i)) * (hs x ⊤ - hs x ⊥) ∧ Hom x (varIdeal (S : Set σ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : varIdeal ((∅ : Finset σ) : Set σ) = ⊥ := by simp [varIdeal]
      rw [this]
      exact ⟨by simp, hom_bot⟩
    | insert i S hi ih =>
      have : varIdeal ((insert i S : Finset σ) : Set σ) = cone (varIdeal (S : Set σ)) (X i) ⊤ := by
        rw [cone, Ideal.mul_top, varIdeal, varIdeal, Finset.coe_insert, Set.image_insert_eq,
          Ideal.span_insert, sup_comm]
      rw [this]
      have hX := isWeightedHomogeneous_X ℚ x i
      refine ⟨?_, hom_cone hX ih.2 hom_top⟩
      rw [hs_cone hx hX ih.2 hom_top le_top fun f _ => X_regular (by simpa using hi) f, ih.1,
        Finset.prod_insert hi, mul_assoc]
  have h2 : hs x (⊤ : Ideal (MvPolynomial σ ℚ)) - hs x (irr σ) = 1 := by
    ext d
    rw [map_sub, hs, hs, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with hd
    · subst hd
      have e1 : gr x (irr σ) 0 = ⊥ := by
        rw [eq_bot_iff]
        rintro f ⟨hf, hf0⟩
        have h := weightedHomogeneousComponent_eq_self (hf0 : IsWeightedHomogeneous x f 0)
        rw [weightedHomogeneousComponent_zero _ hx, ← constantCoeff_eq, mem_irr.1 hf, map_zero] at h
        exact (Submodule.mem_bot ℚ).2 h.symm
      have e2 : gr x (⊤ : Ideal (MvPolynomial σ ℚ)) 0 = Submodule.span ℚ {1} := by
        ext f
        rw [Submodule.mem_span_singleton]
        constructor
        · rintro ⟨-, hf0⟩
          have h := weightedHomogeneousComponent_eq_self (hf0 : IsWeightedHomogeneous x f 0)
          rw [weightedHomogeneousComponent_zero _ hx] at h
          exact ⟨_, by rw [← C_mul', mul_one, h]⟩
        · rintro ⟨a, rfl⟩
          exact ⟨trivial, (weightedHomogeneousSubmodule ℚ x 0).smul_mem _
            (isWeightedHomogeneous_one ℚ x)⟩
      rw [e1, e2, finrank_span_singleton one_ne_zero]
      simp
    · have : gr x (irr σ) d = gr x ⊤ d := by
        refine le_antisymm (gr_mono le_top d) fun f hf => ⟨?_, hf.2⟩
        change f ∈ irr σ
        rw [mem_irr, constantCoeff_eq]
        by_contra h0
        exact hd (by simpa using (hf.2 h0).symm)
      rw [this, sub_self]
  have h3 := (h1 Finset.univ).1
  rw [Finset.coe_univ] at h3
  have h4 := h3.symm.trans h2
  have h5 : (∏ i, (1 - PowerSeries.X ^ x i : PowerSeries ℤ)) * ∏ i, geom (x i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => one_sub_mul_geom (hx i)
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h5) (h4.trans h5.symm)

/-- **Lemma 1** for general weights. If `|σ| = n + 1` and for every nonempty set `I` of variables
at least `|I| - 1` of the degrees `M 0, …, M (n - 1)` are weights of monomials in the variables of
`I`, then `∏ (1 - q ^ M j) / ∏ (1 - q ^ x i)` is a sum of terms `w i / (1 - q ^ x i)` with
polynomials `w i` that have nonnegative integer coefficients. -/
theorem split_of_semigroups (hx : ∀ i, x i ≠ 0) {M : ℕ → ℕ} {n : ℕ}
    (hn : Fintype.card σ = n + 1) (hM : ∀ j < n, M j ≠ 0)
    (hall : ∀ I : Finset σ, I.Nonempty → I.card ≤ cnt x M n I + 1) :
    ∃ w : σ → Polynomial ℤ, (∀ i d, 0 ≤ (w i).coeff d) ∧
      (∏ j ∈ Finset.range n, (1 - PowerSeries.X ^ M j)) * ∏ i, geom (x i) =
        ∑ i, (w i : PowerSeries ℤ) * geom (x i) := by
  classical
  obtain ⟨J, hJ⟩ := exists_chain hx hn hM hall
  have hdim : ∀ p : Ideal (MvPolynomial σ ℚ), p.IsPrime → J ≤ p →
      ¬ (2 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℚ ⧸ p) := by
    intro p hp hJp h
    have h1 := hJ.dim p hp hJp 2 h
    have h2 := hall (vars p) (Finset.card_pos.1 (by omega))
    omega
  have key : ∀ S : Finset σ, ∃ A : Ideal (MvPolynomial σ ℚ), Hom x A ∧ J ≤ A ∧
      (∀ f ∈ A, ∀ i ∈ S, ∃ k : ℕ, X i ^ k * f ∈ J) ∧
      ∃ w : σ → Polynomial ℤ, (∀ i d, 0 ≤ (w i).coeff d) ∧
        hs x ⊤ - hs x A = ∑ i ∈ S, (w i : PowerSeries ℤ) * geom (x i) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨⊤, hom_top, le_top, by simp, 0, by simp, by simp⟩
    | insert i S hi ih =>
      obtain ⟨A, hA, hJA, hT, w, hw, hs⟩ := ih
      obtain ⟨v, hv, hvs⟩ := hs_tors hx hJ.hom hA hdim hJA i
      refine ⟨tors J A i, hom_tors hJ.hom hA i,
        fun f hf => ⟨hJA hf, 0, by rwa [pow_zero, one_mul]⟩, ?_, Function.update w i v, ?_, ?_⟩
      · rintro f ⟨hf, hk⟩ j hj
        rcases Finset.mem_insert.1 hj with rfl | hj
        · exact hk
        · exact hT f hf j hj
      · intro j d
        rcases eq_or_ne j i with rfl | h
        · rw [Function.update_self]
          exact hv d
        · rw [Function.update_of_ne h]
          exact hw j d
      · rw [Finset.sum_insert hi, Function.update_self, ← hvs, Finset.sum_congr rfl fun j hj => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)], ← hs]
        ring
  obtain ⟨A, -, hJA, hT, w, hw, hwA⟩ := key Finset.univ
  have hAJ : A = J := by
    refine le_antisymm (fun f hf => ?_) hJA
    obtain ⟨rs, hlen, hrs, hreg⟩ := hJ.depth.exists_regular hJ.le_irr
    rw [Nat.add_sub_cancel_left] at hlen
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hlen
    have hy := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ y []).1 hreg.toIsWeaklyRegular).1
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hy
    have h1 : irr σ ≤ (Submodule.colon J {f}).radical := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, -, rfl⟩
      obtain ⟨k, hk⟩ := hT f hf i (Finset.mem_univ i)
      exact ⟨k, Submodule.mem_colon_singleton.2 hk⟩
    obtain ⟨m, hm⟩ := h1 (hrs y List.mem_cons_self)
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hm
    induction m with
    | zero => rwa [pow_zero, one_mul] at hm
    | succ m ih =>
      refine ih (hy _ ?_)
      rwa [smul_eq_mul, ← mul_assoc, ← pow_succ']
  refine ⟨w, hw, ?_⟩
  rw [← hwA, hAJ, hJ.series, hs_top hx]

end

end BbkNonnegativeNumerators
