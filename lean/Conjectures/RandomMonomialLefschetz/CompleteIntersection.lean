import Conjectures.HollebenSkeletonQuestions.Lefschetz
import Conjectures.RandomMonomialLefschetz.Algebra
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finsupp.Interval

/-!
# Monomial complete intersections have the weak Lefschetz property in characteristic zero

This is the theorem of Stanley and of Watanabe, for the weak Lefschetz property. The algebra with
basis the divisors of `x^b` embeds into the algebra of squarefree monomials in `b_1 + ⋯ + b_n`
variables, for which the injectivity is proved in `HollebenSkeletonQuestions`. Surjectivity follows
by passing to complementary divisors.
-/

namespace RandomMonomialLefschetz

open MvPolynomial HollebenSkeletonQuestions Finset

variable {n : ℕ} {K : Type*} [Field K]

/-- The number of elements of `s` over each index. -/
noncomputable def fibreCard {b : Fin n →₀ ℕ} (s : Finset (Σ i : Fin n, Fin (b i))) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => #{v ∈ s | v.1 = i}

theorem fibreCard_apply {b : Fin n →₀ ℕ} (s : Finset (Σ i : Fin n, Fin (b i))) (i : Fin n) :
    fibreCard s i = #{v ∈ s | v.1 = i} := rfl

theorem degree_fibreCard {b : Fin n →₀ ℕ} (s : Finset (Σ i : Fin n, Fin (b i))) :
    (fibreCard s).degree = #s := by
  rw [Finsupp.degree_eq_sum, card_eq_sum_card_fiberwise fun v _ => mem_coe.mpr (mem_univ v.1)]
  rfl

theorem fibreCard_erase {b : Fin n →₀ ℕ} {s : Finset (Σ i : Fin n, Fin (b i))}
    {v : Σ i : Fin n, Fin (b i)} (hv : v ∈ s) :
    fibreCard (s.erase v) = fibreCard s - Finsupp.single v.1 1 := by
  ext i
  rw [Finsupp.tsub_apply, fibreCard_apply, fibreCard_apply, filter_erase]
  by_cases h : v.1 = i
  · rw [card_erase_of_mem (mem_filter.mpr ⟨hv, h⟩), h, Finsupp.single_eq_same]
  · rw [show ({v ∈ s | v.1 = i}.erase v) = {v ∈ s | v.1 = i} from
        erase_eq_of_notMem fun h' => h (mem_filter.mp h').2,
      Finsupp.single_eq_of_ne (Ne.symm h), Nat.sub_zero]

theorem exists_fibreCard_eq {b u : Fin n →₀ ℕ} (h : u ≤ b) :
    ∃ s : Finset (Σ i : Fin n, Fin (b i)), fibreCard s = u := by
  refine ⟨univ.filter fun v => (v.2 : ℕ) < u v.1, ?_⟩
  ext i
  rw [fibreCard_apply]
  have : ({v ∈ univ.filter fun v : Σ i : Fin n, Fin (b i) => (v.2 : ℕ) < u v.1 | v.1 = i}) =
      (univ.filter fun k : Fin (b i) => (k : ℕ) < u i).map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
    ext ⟨j, k⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨k, h1, rfl⟩
    · rintro ⟨k', h1, h2⟩
      cases h2
      exact ⟨h1, rfl⟩
  rw [this, card_map, Fin.card_filter_val_lt, min_eq_right (h i)]

/-- The sum of the variables. -/
noncomputable def varSum (n : ℕ) (K : Type*) [Field K] : MvPolynomial (Fin n) K := ∑ i, X i

theorem varSum_isHomogeneous : (varSum n K).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X K i

theorem coeff_varSum_mul (f : MvPolynomial (Fin n) K) (u : Fin n →₀ ℕ) :
    (varSum n K * f).coeff u = ∑ i, if u i ≠ 0 then f.coeff (u - Finsupp.single i 1) else 0 := by
  rw [varSum, sum_mul, coeff_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_X_mul']
  simp only [Finsupp.mem_support_iff]

variable [CharZero K]

/-- Multiplication by the sum of the variables is injective in the lower half of the degrees. -/
theorem varSum_injective {I : Ideal (MvPolynomial (Fin n) K)} {b : Fin n →₀ ℕ}
    (hI : HasExponents I {u | ¬ u ≤ b}) {d : ℕ} (hd : 2 * d + 1 ≤ b.degree)
    {f : MvPolynomial (Fin n) K} (hf : f.IsHomogeneous d) (h : varSum n K * f ∈ I) : f ∈ I := by
  rw [hI] at h ⊢
  let F : Finset (Σ i : Fin n, Fin (b i)) → K := fun s =>
    (∏ i, ((fibreCard s i).factorial : K)) * f.coeff (fibreCard s)
  have hF : InDegree F d := fun s hs => by
    rw [← degree_fibreCard]
    by_contra h'
    exact hs (by simp only [F]; rw [hf.coeff_eq_zero h', mul_zero])
  have hE : #(univ : Finset (Σ i : Fin n, Fin (b i))) = b.degree := by
    rw [card_univ, Fintype.card_sigma, Finsupp.degree_eq_sum]
    simp
  have hinj := boolean_injective (K := K) (univ : Finset (Σ i : Fin n, Fin (b i)))
    (fun a ha _ => Nat.cast_ne_zero.mpr ha.ne') d 1 F hF (by omega) (fun s _ => ?_)
  · intro u hu hub
    obtain ⟨s, rfl⟩ := exists_fibreCard_eq hub
    refine (mul_ne_zero ?_ (mem_support_iff.mp hu)) (hinj s (subset_univ s))
    exact prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  · rw [pow_one, raise_apply]
    set u := fibreCard s with hu
    have h1 : ∀ v ∈ s, F (s.erase v) = (fun i : Fin n => (∏ j, (((u - Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : K)) *
        f.coeff (u - Finsupp.single i 1)) v.1 := fun v hv => by
      simp only [F]; rw [fibreCard_erase hv]
    rw [sum_congr rfl h1, ← sum_fiberwise_of_maps_to (g := fun v => v.1)
      (t := univ) fun v _ => mem_univ v.1]
    have hub : u ≤ b := fun i => by
      rw [hu, fibreCard_apply]
      calc #{v ∈ s | v.1 = i} ≤ #((univ : Finset (Fin (b i))).map
            ⟨Sigma.mk i, sigma_mk_injective⟩) := card_le_card fun ⟨j, k⟩ hv => by
              obtain rfl : j = i := (mem_filter.mp hv).2
              simp
        _ = b i := by simp
    have h2 : (varSum n K * f).coeff u = 0 := by
      by_contra hne
      exact h u (mem_support_iff.mpr hne) hub
    rw [coeff_varSum_mul] at h2
    rw [← mul_zero (∏ j, ((u j).factorial : K)), ← h2, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl (g := fun _ => (∏ j, (((u - Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : K)) *
      f.coeff (u - Finsupp.single i 1)) fun v hv => by rw [(mem_filter.mp hv).2], sum_const,
      nsmul_eq_mul, ← fibreCard_apply, ← hu]
    split_ifs with h0
    · rw [← mul_assoc]
      congr 1
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase univ (fun j => ((u j).factorial : K))
        (mem_univ i), ← mul_assoc]
      congr 1
      · rw [Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.mul_factorial_pred h0, Nat.cast_mul]
      · refine prod_congr rfl fun j hj => ?_
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hj), Nat.sub_zero]
    · push Not at h0
      rw [h0]; simp

/-- Multiplication by the sum of the variables is surjective in the upper half of the degrees. -/
theorem varSum_surjective {I : Ideal (MvPolynomial (Fin n) K)} {b : Fin n →₀ ℕ}
    (hI : HasExponents I {u | ¬ u ≤ b}) {d : ℕ} (hd : b.degree ≤ 2 * d + 1)
    {g : MvPolynomial (Fin n) K} (hg : g.IsHomogeneous (d + 1)) :
    ∃ f : MvPolynomial (Fin n) K, f.IsHomogeneous d ∧ varSum n K * f - g ∈ I := by
  classical
  let R : Submodule K (MvPolynomial (Fin n) K) := I.restrictScalars K ⊔
    (homogeneousSubmodule (Fin n) K d).map (LinearMap.mulLeft K (varSum n K))
  by_cases hgR : g ∈ R
  · obtain ⟨y, hy, _, ⟨f, hf, rfl⟩, h⟩ := Submodule.mem_sup.mp hgR
    refine ⟨f, hf, ?_⟩
    have : varSum n K * f - g = -y := by rw [← h]; simp
    rw [this]
    exact I.neg_mem hy
  exfalso
  obtain ⟨φ, hφg, hφR⟩ := Submodule.exists_le_ker_of_notMem hgR
  have hφI : ∀ u, ¬ u ≤ b → φ (monomial u 1) = 0 := fun u hu =>
    hφR (Submodule.mem_sup_left ((hI.monomial_mem u).mpr hu))
  have hφl : ∀ p : Fin n →₀ ℕ, p.degree = d →
      ∑ i, φ (monomial (p + Finsupp.single i 1) 1) = 0 := fun p hp => by
    have h1 : varSum n K * monomial p 1 ∈ R :=
      Submodule.mem_sup_right ⟨monomial p 1, isHomogeneous_monomial _ hp, rfl⟩
    have h2 : φ (varSum n K * monomial p 1) = 0 := hφR h1
    rw [varSum, sum_mul, map_sum] at h2
    rw [← h2]
    refine sum_congr rfl fun i _ => ?_
    rw [X, monomial_mul_monomial, one_mul, add_comm]
  -- it is enough that `φ` vanishes on the divisors of `x^b` of degree `d + 1`
  suffices h : ∀ q : Fin n →₀ ℕ, q.degree = d + 1 → q ≤ b → φ (monomial q 1) = 0 by
    apply hφg
    rw [g.as_sum, map_sum]
    refine sum_eq_zero fun u hu => ?_
    have hu1 : u.degree = d + 1 := by
      by_contra h'
      exact mem_support_iff.mp hu (hg.coeff_eq_zero h')
    have h1 : (monomial u (g.coeff u) : MvPolynomial (Fin n) K) = g.coeff u • monomial u 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h1, map_smul]
    by_cases hub : u ≤ b
    · rw [h u hu1 hub, smul_zero]
    · rw [hφI u hub, smul_zero]
  intro q hq hqb
  have hle := Finsupp.degree_mono hqb
  set e := b.degree - (d + 1) with he
  let f : MvPolynomial (Fin n) K := ∑ v ∈ (Finset.Icc 0 b).filter fun v => v.degree = e,
    monomial v (φ (monomial (b - v) 1))
  have hfc : ∀ v, f.coeff v = if v ≤ b ∧ v.degree = e then φ (monomial (b - v) 1) else 0 :=
    fun v => by
      simp only [f, coeff_sum, coeff_monomial]
      rw [sum_ite_eq']
      simp
  have hfh : f.IsHomogeneous e := IsHomogeneous.sum _ _ _ fun v hv =>
    isHomogeneous_monomial _ (mem_filter.mp hv).2
  have hsub : ∀ v ≤ b, (b - v).degree + v.degree = b.degree := fun v hv => by
    rw [← map_add, tsub_add_cancel_of_le hv]
  have hfI : f ∈ I := by
    refine varSum_injective hI (d := e) (by omega) hfh ((hI _).mpr fun u hu hub => ?_)
    refine mem_support_iff.mp hu ?_
    rw [coeff_varSum_mul]
    have hud : u.degree = e + 1 := by
      by_contra h'
      exact mem_support_iff.mp hu
        ((show (varSum n K * f).IsHomogeneous (e + 1) by
          simpa [add_comm] using varSum_isHomogeneous.mul hfh).coeff_eq_zero h')
    have hs := hsub u hub
    refine (sum_congr rfl fun i _ => ?_).trans (hφl (b - u) (by omega))
    split_ifs with h0
    · have h1 : Finsupp.single i 1 ≤ u := Finsupp.single_le_iff.mpr (by omega)
      have h2 : u - Finsupp.single i 1 ≤ b := tsub_le_self.trans hub
      have h3 : (u - Finsupp.single i 1).degree = e := by
        have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le h1)
        rw [map_add, Finsupp.degree_single, hud] at h1
        omega
      rw [hfc, ite_eq_left ⟨h2, h3⟩]
      rw [show b - (u - Finsupp.single i 1) = b - u + Finsupp.single i 1 from ?_]
      ext j
      have h4 := hub j
      have h5 := h1 j
      simp only [Finsupp.tsub_apply, Finsupp.add_apply]
      omega
    · push Not at h0
      refine (hφI _ fun h => ?_).symm
      have h1 := h i
      have h2 := hub i
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same] at h1
      omega
  by_contra hne
  have h1 := hsub q hqb
  refine (hI f).mp hfI (b - q) (mem_support_iff.mpr ?_) tsub_le_self
  rw [hfc, ite_eq_left ⟨tsub_le_self, by omega⟩, tsub_tsub_cancel_of_le hqb]
  exact hne

/-- The theorem of Stanley and of Watanabe for the weak Lefschetz property: in characteristic zero
the algebra whose basis consists of the divisors of one monomial has the weak Lefschetz
property. -/
theorem hasWLP_of_box {I : Ideal (MvPolynomial (Fin n) K)} {b : Fin n →₀ ℕ}
    (hI : HasExponents I {u | ¬ u ≤ b}) : HasWLP I := by
  refine ⟨varSum n K, varSum_isHomogeneous, fun d => ?_⟩
  rcases le_total (2 * d + 1) b.degree with hd | hd
  · exact .inl ((injective_iff _ d).mpr fun f hf h => varSum_injective hI hd hf h)
  · exact .inr ((surjective_iff _ d).mpr fun g hg => varSum_surjective hI hd hg)

end RandomMonomialLefschetz
