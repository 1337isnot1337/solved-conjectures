import Conjectures.ZanelloGorensteinInterval.Drop
import Conjectures.ZanelloGorensteinInterval.Structure

/-!
# From a Gorenstein algebra to a level algebra

The first two entries of the transferred vector force a square-zero space of linear forms whose
annihilator has the Hilbert function of the coefficient ring. The rest of the multiplication pairing
is that of a space of forms of degree `e`, and its contractions have the dimensions prescribed by
the vector `v`.
-/

namespace ZanelloGorensteinInterval

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply hilbertFunction hilbertFunction_add pull
  gradedPiece IsLevelAlgebra IsSystem dualForms mem_ann_dualForms pol_le_of_level ann
  ann_isLevelAlgebra Der der_mono finrank_pol IsLevelHilbert isLevelHilbert_of_isSystem pull_mem)
open ZanelloLevelFirstHalf (quo ker_quo finrank_map_add finrank_quo_add rk rk_comm pol_one_pow
  pol_zero mul_mem_pol)
open GorensteinFourSI (IsGorenstein kerIdeal mem_kerIdeal mem_kerIdeal_of_pol part finite_of_le_pol
  kerIdeal_isHomogeneous)
open GorensteinHilbertMinima (divs Nondeg growthFrom)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K]

section Quotient

variable {σ : Type*}

theorem map_quo_pow (J : Ideal (MvPolynomial σ K)) (l : ℕ) :
    ((Pol σ K 1).map (quo J)) ^ l = (Pol σ K l).map (quo J) := by
  rw [← pol_one_pow l]
  exact (Submodule.map_pow (Pol σ K 1) (Ideal.Quotient.mkₐ K J) l).symm

theorem gradedPiece_pow (J : Ideal (MvPolynomial σ K)) (l : ℕ) :
    gradedPiece J 1 ^ l = gradedPiece J l := map_quo_pow J l

/-- The functional on the Gorenstein algebra of `Φ` that is induced by `Φ`. -/
noncomputable def descend (Φ : Fun σ K) : (MvPolynomial σ K ⧸ kerIdeal Φ) →ₗ[K] K :=
  ((kerIdeal Φ).restrictScalars K).liftQ Φ fun g hg => by
    have := mem_kerIdeal.1 hg 1
    rwa [mul_one] at this

theorem nondeg_descend {Φ : Fun σ K} {d : ℕ} (hΦ : Φ ∈ Form σ K d) :
    Nondeg ((Pol σ K 1).map (quo (kerIdeal Φ))) (descend Φ) d := by
  intro l hl a ha hab
  rw [map_quo_pow] at ha hab
  obtain ⟨f, hf, rfl⟩ := ha
  refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_kerIdeal_of_pol hΦ (Nat.add_sub_cancel' hl) hf
    fun u hu => ?_)
  exact hab _ ⟨u, hu, rfl⟩

theorem finite_quotient [Finite σ] {Φ : Fun σ K} {d : ℕ} (hΦ : Φ ∈ Form σ K d) (h0 : Φ ≠ 0) :
    Module.Finite K (MvPolynomial σ K ⧸ kerIdeal Φ) :=
  (ann_isLevelAlgebra ((span_singleton_le_iff_mem _ _).2 hΦ)
    (by rwa [Ne, span_singleton_eq_bot])).artinian

/-- A Gorenstein ideal is the ideal of a form. -/
theorem exists_form [Finite σ] {I : Ideal (MvPolynomial σ K)} {d : ℕ} (hI : IsGorenstein I d) :
    ∃ Φ ∈ Form σ K d, Φ ≠ 0 ∧ I = kerIdeal Φ := by
  have h1 := hI.level.isSystem
  have h2 : finrank K (dualForms I d) = 1 := by
    rw [← ZanelloLevelInterval.der_zero (dualForms I d), h1.finrank_eq 0 d (zero_add d),
      hI.type_one]
  obtain ⟨Φ, hΦ, h0⟩ := (Submodule.ne_bot_iff _).1 h1.ne_bot
  have h3 : span K {Φ} = dualForms I d := by
    have := ZanelloLevelInterval.finite_of_le_form h1.le_form
    refine eq_of_le_of_finrank_eq ((span_singleton_le_iff_mem _ _).2 hΦ) ?_
    rw [finrank_span_singleton h0, h2]
  refine ⟨Φ, h1.le_form hΦ, h0, le_antisymm (fun g hg => ?_) fun g hg => ?_⟩
  · rw [mem_kerIdeal]
    exact fun u => (Submodule.mem_dualAnnihilator _).1 hΦ.2 _ (I.mul_mem_right u hg)
  · have h4 := kerIdeal_isHomogeneous (h1.le_form hΦ)
    rw [← sum_homogeneousComponent g]
    refine sum_mem fun j _ => ?_
    rcases lt_or_ge d j with hj | hj
    · exact pol_le_of_level hI.level hj _ (homogeneousComponent_isHomogeneous j g)
    · refine mem_ann_dualForms hI.level (d - j) j (by omega) _
        (homogeneousComponent_isHomogeneous j g) ?_
      rw [← h3]
      have := h4 j hg
      rwa [← decomposition.decompose'_apply]

theorem isGorenstein_kerIdeal [Finite σ] {Φ : Fun σ K} {d : ℕ} (hΦ : Φ ∈ Form σ K d) (h0 : Φ ≠ 0) :
    IsGorenstein (kerIdeal Φ) d where
  level := ann_isLevelAlgebra ((span_singleton_le_iff_mem _ _).2 hΦ)
    (by rwa [Ne, span_singleton_eq_bot])
  type_one := by
    rw [hilbertFunction_kerIdeal hΦ (zero_add d), ZanelloLevelInterval.der_zero,
      finrank_span_singleton h0]

/-- **The initial drop lemma.** Let `b_l` be the number of divisors of degree `l` of the first `q`
monomials of degree `d - 1`, and let `C_l` be the sum of `b_0, …, b_l`. Suppose `q > b_2` and that
the first `q - 1` monomials have as many quadratic divisors. A Gorenstein algebra of socle degree
`d` with `h_1 = C_{d-1} + C_1` and `h_2 = C_{d-2} + C_2` has a subspace `W` of its piece of degree
one with `dim W = C_{d-1}` and `W ^ 2 = 0`, such that the quotient by its annihilator has the
Hilbert function `C`. This holds over every field. -/
theorem initial_drop [Finite σ] {I : Ideal (MvPolynomial σ K)} {d q : ℕ} (hI : IsGorenstein I d)
    (hd : 3 ≤ d) (hq : divs 2 (d - 3) q < q) (hq' : divs 2 (d - 3) (q - 1) = divs 2 (d - 3) q)
    (h1 : hilbertFunction I 1 = ∑ a ∈ Finset.range d, divs a (d - 1 - a) q +
      ∑ a ∈ Finset.range 2, divs a (d - 1 - a) q)
    (h2 : hilbertFunction I 2 = ∑ a ∈ Finset.range (d - 1), divs a (d - 1 - a) q +
      ∑ a ∈ Finset.range 3, divs a (d - 1 - a) q) :
    ∃ W ≤ gradedPiece I 1, (∀ w ∈ W, ∀ w' ∈ W, w * w' = 0) ∧
      finrank K W = ∑ a ∈ Finset.range d, divs a (d - 1 - a) q ∧
      ∀ l ≤ d - 1, finrank K ((gradedPiece I l).map (annQuo W)) =
        ∑ a ∈ Finset.range (l + 1), divs a (d - 1 - a) q := by
  obtain ⟨Φ, hΦ, h0, rfl⟩ := exists_form hI
  have := finite_quotient hΦ h0
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 1 + 1 := ⟨d - 2, by omega⟩
  have h3 := map_quo_pow (kerIdeal Φ)
  obtain ⟨W, hW, h4, h5, h6⟩ := initial_drop_pairing (nondeg_descend hΦ) (by omega) hq hq' h1
    (by rw [h3]; exact h2)
  refine ⟨W, hW, h4, h5, fun l hl => ?_⟩
  have := h6 l hl
  rwa [h3] at this

/-- Coordinates on a complement of the square-zero space. -/
theorem exists_squareZero [Finite σ] {Φ : Fun σ K} {d k : ℕ} {C : ℕ → ℕ} (hΦ : Φ ∈ Form σ K d)
    (h0 : Φ ≠ 0) (hd : 3 ≤ d) {W : Submodule K (MvPolynomial σ K ⧸ kerIdeal Φ)}
    (hW : W ≤ gradedPiece (kerIdeal Φ) 1) (hsq : ∀ w ∈ W, ∀ w' ∈ W, w * w' = 0)
    (hdim : finrank K W + k = hilbertFunction (kerIdeal Φ) 1) (hC0 : C 0 = 1) (hC1 : 0 < C 1)
    (hC : ∀ l ≤ d - 1, finrank K ((gradedPiece (kerIdeal Φ) l).map (annQuo W)) = C l) :
    ∃ (θ : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial σ K) (W' : Submodule K (MvPolynomial σ K)),
      SquareZero θ Φ W' ∧ ∀ l ≤ d - 1, hilbertFunction (coeffAnn θ Φ W') l = C l := by
  have := finite_quotient hΦ h0
  let W' : Submodule K (MvPolynomial σ K) := Pol σ K 1 ⊓ W.comap (quo (kerIdeal Φ))
  have hW'1 : W' ≤ Pol σ K 1 := inf_le_left
  have f1 : FiniteDimensional K W' := finite_of_le_pol hW'1
  have hmap : W'.map (quo (kerIdeal Φ)) = W := by
    refine le_antisymm (map_le_iff_le_comap.2 inf_le_right) fun w hw => ?_
    obtain ⟨f, hf, rfl⟩ := hW hw
    exact ⟨f, ⟨hf, hw⟩, rfl⟩
  obtain ⟨U₀, hU₀⟩ := Submodule.exists_isCompl W'
  let U := U₀ ⊓ Pol σ K 1
  have hU1 : U ≤ Pol σ K 1 := inf_le_right
  have f2 : FiniteDimensional K U := finite_of_le_pol hU1
  have hsup : W' ⊔ U = Pol σ K 1 := by
    rw [← sup_inf_assoc_of_le U₀ hW'1, hU₀.sup_eq_top, top_inf_eq]
  have hinf : W' ⊓ U = ⊥ := by
    rw [eq_bot_iff, ← hU₀.inf_eq_bot]
    exact inf_le_inf le_rfl inf_le_left
  have hUk : finrank K U = k := by
    have h1 := finrank_sup_add_finrank_inf_eq W' U
    rw [hsup, hinf, finrank_bot] at h1
    have h2 := finrank_quo_add (kerIdeal Φ) W'
    have h3 := finrank_quo_add (kerIdeal Φ) (Pol σ K 1)
    have h4 : W' ⊓ (kerIdeal Φ).restrictScalars K = Pol σ K 1 ⊓ (kerIdeal Φ).restrictScalars K := by
      ext f
      refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      have : quo (kerIdeal Φ) f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h.2
      change quo (kerIdeal Φ) f ∈ W
      rw [this]
      exact zero_mem _
    rw [hmap, h4] at h2
    change hilbertFunction (kerIdeal Φ) 1 + _ = _ at h3
    omega
  let b := finBasisOfFinrankEq K U hUk
  let θ : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial σ K := aeval fun i => (b i : MvPolynomial σ K)
  have hθ : ∀ i, θ (X i) = b i := fun i => aeval_X _ i
  have hS : SquareZero θ Φ W' := by
    refine ⟨fun i => by rw [hθ]; exact hU1 (b i).2, hW'1, fun w hw w' hw' => ?_, ?_⟩
    · refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
      rw [map_mul]
      exact hsq _ hw.2 _ hw'.2
    · rw [← hsup, sup_comm]
      refine sup_le_sup (fun u hu => ?_) le_rfl
      have h1 := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
      rw [← show _ = u from h1, AddSubmonoidClass.coe_finsetSum]
      refine sum_mem fun i _ => ?_
      rw [Submodule.coe_smul, ← hθ]
      exact smul_mem _ _ ⟨X i, isHomogeneous_X K i, rfl⟩
  have hpos : ∀ m, m + 1 ≤ d - 1 → hilbertFunction (coeffAnn θ Φ W') (m + 1) = C (m + 1) := by
    intro m hm
    obtain ⟨n, hn⟩ : ∃ n, m + n + 2 = d := ⟨d - m - 2, by omega⟩
    have f3 : FiniteDimensional K (Pol σ K n * W' : Submodule K (MvPolynomial σ K)) :=
      finite_of_le_pol (hS.mul_le n)
    rw [← hC _ hm, ← hS.rk_mul_eq hΦ hn, rk_comm, rk_pol_eq_quo hΦ (by omega) (hS.mul_le n)]
    have h1 : (Pol σ K n * W').map (quo (kerIdeal Φ)) =
        (Pol σ K n).map (quo (kerIdeal Φ)) * W := by
      rw [← hmap]
      exact Submodule.map_mul _ _ (Ideal.Quotient.mkₐ K (kerIdeal Φ))
    have h2 := finrank_annQuo (N := d - 1) (l := m + 1) (p := n)
      (by rw [Nat.sub_add_cancel (by omega)]; exact nondeg_descend hΦ) hW (by omega)
    rw [gradedPiece_pow, gradedPiece_pow] at h2
    rw [h1]
    exact h2.symm
  refine ⟨θ, W', hS, fun l hl => ?_⟩
  rcases l with _ | m
  · have h1 := hilbertFunction_add (coeffAnn θ Φ W') 0
    have h2 : Pol (Fin k) K 0 ⊓ (coeffAnn θ Φ W').restrictScalars K = ⊥ := by
      rw [eq_bot_iff]
      rintro f ⟨hf, hfI⟩
      rw [SetLike.mem_coe, pol_zero, Submodule.mem_one] at hf
      obtain ⟨a, rfl⟩ := hf
      by_contra hne
      have ha : a ≠ 0 := by
        rintro rfl
        exact hne (by simp)
      have htop : coeffAnn θ Φ W' = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ hfI ((isUnit_iff_ne_zero.2 ha).map _)
      have h3 := hpos 0 (by omega)
      have h4 := hilbertFunction_add (coeffAnn θ Φ W') 1
      rw [htop, inf_eq_left.2 (fun x _ => (Submodule.mem_top : x ∈ (⊤ : Ideal _)))] at h4
      rw [zero_add, htop] at h3
      omega
    rw [h2, finrank_bot, finrank_pol, Nat.multichoose_zero_right] at h1
    rw [hC0]
    exact h1
  · exact hpos m hl

end Quotient

end ZanelloGorensteinInterval
