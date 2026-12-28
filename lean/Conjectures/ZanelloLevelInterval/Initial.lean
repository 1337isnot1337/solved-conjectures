import Conjectures.ZanelloLevelInterval.BaseChange
import Mathlib.Data.Finsupp.Lex

/-!
# Initial monomials

The initial monomial of a polynomial is the lexicographically smallest monomial in its support. The
dimension of a space of polynomials is the number of its initial monomials. This gives the bound of
Macaulay's theorem for forms annihilated by two independent quadrics.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K] {σ : Type*} [LinearOrder σ]

/-- `m` is the lexicographically smallest monomial of `f`. -/
def IsInit (f : MvPolynomial σ K) (m : σ →₀ ℕ) : Prop :=
  f.coeff m ≠ 0 ∧ ∀ m', f.coeff m' ≠ 0 → toLex m ≤ toLex m'

theorem exists_isInit {f : MvPolynomial σ K} (hf : f ≠ 0) : ∃ m, IsInit f m := by
  have hs : f.support.Nonempty := support_nonempty.2 hf
  obtain ⟨m, hm, hmin⟩ := f.support.exists_min_image (fun m => toLex m) hs
  exact ⟨m, mem_support_iff.1 hm, fun m' hm' => hmin m' (mem_support_iff.2 hm')⟩

theorem IsInit.unique {f : MvPolynomial σ K} {m n : σ →₀ ℕ} (hm : IsInit f m) (hn : IsInit f n) :
    m = n := toLex.injective (le_antisymm (hm.2 n hn.1) (hn.2 m hm.1))

theorem IsInit.ne_zero {f : MvPolynomial σ K} {m : σ →₀ ℕ} (hm : IsInit f m) : f ≠ 0 := by
  rintro rfl
  exact hm.1 rfl

theorem IsInit.degree_eq {f : MvPolynomial σ K} {m : σ →₀ ℕ} (hm : IsInit f m) {j : ℕ}
    (hf : f ∈ Pol σ K j) : m.degree = j := by
  by_contra h
  exact hm.1 (IsHomogeneous.coeff_eq_zero hf h)

theorem IsInit.mul {f g : MvPolynomial σ K} {m n : σ →₀ ℕ} (hm : IsInit f m) (hn : IsInit g n) :
    IsInit (f * g) (m + n) := by
  classical
  constructor
  · rw [coeff_mul, Finset.sum_eq_single (m, n)]
    · exact mul_ne_zero hm.1 hn.1
    · rintro ⟨a, b⟩ hab hne
      by_contra h
      have ha := hm.2 a (left_ne_zero_of_mul h)
      have hb := hn.2 b (right_ne_zero_of_mul h)
      have hsum : toLex a + toLex b = toLex m + toLex n :=
        congrArg toLex (Finset.mem_antidiagonal.1 hab)
      have ha' : toLex m = toLex a := by
        by_contra hlt
        exact absurd hsum (ne_of_gt (add_lt_add_of_lt_of_le (lt_of_le_of_ne ha hlt) hb))
      have hb' : toLex n = toLex b := by
        rw [← ha'] at hsum
        exact (add_left_cancel hsum).symm
      exact hne (Prod.ext (toLex.injective ha').symm (toLex.injective hb').symm)
    · intro h
      simp [Finset.mem_antidiagonal] at h
  · intro c hc
    rw [coeff_mul] at hc
    obtain ⟨⟨a, b⟩, hab, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have h1 : toLex m ≤ toLex a := hm.2 a (left_ne_zero_of_mul h)
    have h2 : toLex n ≤ toLex b := hn.2 b (right_ne_zero_of_mul h)
    have h3 : toLex c = toLex a + toLex b := congrArg toLex (Finset.mem_antidiagonal.1 hab).symm
    rw [h3, toLex_add]
    exact add_le_add h1 h2

/-- A space is no larger than a set containing all its initial monomials. -/
theorem finrank_le_of_isInit {U : Submodule K (MvPolynomial σ K)} (T : Finset (σ →₀ ℕ))
    (hT : ∀ f ∈ U, ∀ m, IsInit f m → m ∈ T) : finrank K U ≤ T.card := by
  let φ : U →ₗ[K] (T → K) := (LinearMap.pi fun m : T => lcoeff K m.1) ∘ₗ U.subtype
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra h0
    obtain ⟨m, hm⟩ := exists_isInit (fun h => h0 (Subtype.ext h) : f.1 ≠ 0)
    exact hm.1 (congrFun hf ⟨m, hT f.1 f.2 m hm⟩)
  have := LinearMap.finrank_le_finrank_of_injective hφ
  rwa [finrank_fintype_fun_eq_card, Fintype.card_coe] at this

/-- Polynomials with distinct initial monomials are independent. -/
theorem card_le_finrank_of_isInit {U : Submodule K (MvPolynomial σ K)} [FiniteDimensional K U]
    (T : Finset (σ →₀ ℕ)) (hT : ∀ m ∈ T, ∃ f ∈ U, IsInit f m) : T.card ≤ finrank K U := by
  classical
  choose f hf hm using fun m : T => hT m.1 m.2
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! h
    obtain ⟨i, hi⟩ := h
    have hs : (Finset.univ.filter fun i => c i ≠ 0).Nonempty :=
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun m : T => toLex m.1) hs
    have hcj := (Finset.mem_filter.1 hj).2
    have h1 := congrArg (fun p => p.coeff j.1) hc
    rw [coeff_sum, Finset.sum_eq_single j] at h1
    · rw [coeff_smul, smul_eq_mul]  at h1
      exact (mul_ne_zero hcj (hm j).1) h1
    · intro l _ hlj
      rw [coeff_smul, smul_eq_mul]
      by_contra hne
      have h2 := (hm l).2 j.1 (right_ne_zero_of_mul hne)
      have h3 := hmin l (Finset.mem_filter.2 ⟨Finset.mem_univ l, left_ne_zero_of_mul hne⟩)
      exact hlj (Subtype.ext (toLex.injective (le_antisymm h2 h3)))
    · exact fun h => absurd (Finset.mem_univ j) h
  have h1 : LinearIndependent K fun m => (⟨f m, hf m⟩ : U) :=
    LinearIndependent.of_comp U.subtype hli
  have := h1.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

/-- The monomials of degree `j`. -/
def monos (σ : Type*) [Fintype σ] [DecidableEq σ] (j : ℕ) : Finset (σ →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ j

theorem mem_monos [Fintype σ] {j : ℕ} {m : σ →₀ ℕ} : m ∈ monos σ j ↔ m.degree = j := by
  simp [monos, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

theorem card_monos [Fintype σ] (j : ℕ) :
    (monos σ j).card = Nat.multichoose (Fintype.card σ) j := by
  rw [monos, Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]

/-- The monomials divisible by a fixed variable. -/
theorem card_filter_monos [Fintype σ] (j : ℕ) (x : σ) :
    ((monos σ (j + 1)).filter fun m => m x ≠ 0).card = Nat.multichoose (Fintype.card σ) j := by
  rw [← card_monos]
  symm
  refine Finset.card_bij (fun m _ => m + Finsupp.single x 1) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter, mem_monos, map_add, mem_monos.1 hm, Finsupp.degree_single]
    exact ⟨rfl, by simp⟩
  · exact fun _ _ _ _ h => add_right_cancel h
  · intro m hm
    rw [Finset.mem_filter, mem_monos] at hm
    have hle : Finsupp.single x 1 ≤ m := by
      simpa [Nat.one_le_iff_ne_zero] using hm.2
    refine ⟨m - Finsupp.single x 1, ?_, tsub_add_cancel_of_le hle⟩
    have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, hm.1] at h1
    exact mem_monos.2 (by omega)

/-- Two independent quadrics have combinations with different initial monomials. -/
theorem exists_pair_isInit {Q : Submodule K (MvPolynomial σ K)} [FiniteDimensional K Q]
    (hQ : 2 ≤ finrank K Q) : ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, ∃ m₁ m₂,
      IsInit q₁ m₁ ∧ IsInit q₂ m₂ ∧ m₁ ≠ m₂ := by
  classical
  by_contra! h
  have hall : ∀ f ∈ Q, ∀ m, IsInit f m → ∀ g ∈ Q, ∀ n, IsInit g n → n = m :=
    fun f hf m hm g hg n hn => h g hg f hf n m hn hm
  by_cases h0 : ∃ f ∈ Q, f ≠ 0
  · obtain ⟨f, hf, hne⟩ := h0
    obtain ⟨m, hm⟩ := exists_isInit hne
    have := finrank_le_of_isInit (U := Q) {m} fun g hg n hn =>
      Finset.mem_singleton.2 (hall f hf m hm g hg n hn)
    rw [Finset.card_singleton] at this
    omega
  · push Not at h0
    have := finrank_le_of_isInit (U := Q) ∅ fun g hg n hn => absurd (h0 g hg) hn.ne_zero
    rw [Finset.card_empty] at this
    omega

/-- The case of Macaulay's theorem for two independent quadrics: their multiples of degree `d + 2`
span at least `N_d(k + 1) + N_d(k)` dimensions in `k + 1` variables. -/
theorem macaulay_two_quadrics {k d : ℕ} {J : Submodule K (MvPolynomial (Fin (k + 1)) K)}
    (hJ : J ≤ Pol (Fin (k + 1)) K (d + 2))
    {Q : Submodule K (MvPolynomial (Fin (k + 1)) K)} (hQ2 : Q ≤ Pol (Fin (k + 1)) K 2)
    (hQ : 2 ≤ finrank K Q)
    (hQJ : ∀ q ∈ Q, ∀ g ∈ Pol (Fin (k + 1)) K d, q * g ∈ J) :
    Nat.multichoose (k + 1) d + Nat.multichoose k d ≤ finrank K J := by
  classical
  have hfQ : FiniteDimensional K Q := Submodule.finiteDimensional_of_le hQ2
  have hfJ : FiniteDimensional K J := Submodule.finiteDimensional_of_le hJ
  obtain ⟨q₁, hq₁, q₂, hq₂, m₁, m₂, hm₁, hm₂, hne⟩ := exists_pair_isInit hQ
  obtain ⟨x, hx⟩ : ∃ x, m₂ x < m₁ x := by
    by_contra! h
    refine hne ?_
    have hd : m₁.degree = m₂.degree := by
      rw [hm₁.degree_eq (hQ2 hq₁), hm₂.degree_eq (hQ2 hq₂)]
    rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at hd
    exact Finsupp.ext fun i =>
      (Finset.sum_eq_sum_iff_of_le fun i _ => h i).1 hd i (Finset.mem_univ i)
  let f₁ : Pol (Fin (k + 1)) K d →ₗ[K] MvPolynomial (Fin (k + 1)) K :=
    LinearMap.mulLeft K q₁ ∘ₗ Submodule.subtype _
  have hf₁ : LinearMap.range f₁ ≤ J := by
    rintro _ ⟨g, rfl⟩; exact hQJ q₁ hq₁ g.1 g.2
  let f₂ : Pol (Fin (k + 1)) K d →ₗ[K] MvPolynomial (Fin (k + 1)) K :=
    LinearMap.mulLeft K q₂ ∘ₗ Submodule.subtype _
  have hf₂ : LinearMap.range f₂ ≤ J := by
    rintro _ ⟨g, rfl⟩; exact hQJ q₂ hq₂ g.1 g.2
  have hr₁ : finrank K (LinearMap.range f₁) = Nat.multichoose (k + 1) d := by
    rw [LinearMap.finrank_range_of_inj, finrank_pol, Fintype.card_fin]
    exact fun a b h => Subtype.ext (mul_left_cancel₀ hm₁.ne_zero h)
  have hinj₂ : Function.Injective f₂ :=
    fun a b h => Subtype.ext (mul_left_cancel₀ hm₂.ne_zero h)
  have hr₂ : finrank K (LinearMap.range f₂) = Nat.multichoose (k + 1) d := by
    rw [LinearMap.finrank_range_of_inj hinj₂, finrank_pol, Fintype.card_fin]
  have hfr₁ : FiniteDimensional K (LinearMap.range f₁) := inferInstance
  have hfr₂ : FiniteDimensional K (LinearMap.range f₂) := inferInstance
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f₁) (LinearMap.range f₂)
  have hle := Submodule.finrank_mono (sup_le hf₁ hf₂)
  let U := (LinearMap.range f₁).comap (LinearMap.mulLeft K q₂) ⊓ Pol (Fin (k + 1)) K d
  have hU : finrank K ↥(LinearMap.range f₁ ⊓ LinearMap.range f₂) ≤ finrank K U := by
    have hfU : FiniteDimensional K U := Submodule.finiteDimensional_of_le inf_le_right
    have : LinearMap.range f₁ ⊓ LinearMap.range f₂ ≤ U.map (LinearMap.mulLeft K q₂) := by
      rintro _ ⟨h1, g, rfl⟩
      exact ⟨g.1, ⟨h1, g.2⟩, rfl⟩
    exact (Submodule.finrank_mono this).trans (Submodule.finrank_map_le _ _)
  have hinit : ∀ b ∈ U, ∀ m, IsInit b m → m.degree = d ∧ m x ≠ 0 := by
    rintro b ⟨⟨a, ha⟩, hb⟩ m hm
    refine ⟨hm.degree_eq hb, ?_⟩
    have ha' : q₁ * a.1 = q₂ * b := ha
    have ha0 : a.1 ≠ 0 := by
      intro h
      rw [h, mul_zero] at ha'
      exact mul_ne_zero hm₂.ne_zero hm.ne_zero ha'.symm
    obtain ⟨n, hn⟩ := exists_isInit ha0
    have h1 := (ha' ▸ hm₁.mul hn).unique (hm₂.mul hm)
    have h2 := DFunLike.congr_fun h1 x
    simp only [Finsupp.add_apply] at h2
    omega
  rcases d with _ | d
  · have : finrank K U ≤ 0 := finrank_le_of_isInit (U := U) ∅ fun b hb m hm => by
      obtain ⟨h1, h2⟩ := hinit b hb m hm
      have : m = 0 := (Finsupp.degree_eq_zero_iff m).1 h1
      simp [this] at h2
    simp only [Nat.multichoose_zero_right] at *
    omega
  · have : finrank K U ≤ Nat.multichoose (k + 1) d := by
      have h1 := finrank_le_of_isInit (U := U)
        ((monos (Fin (k + 1)) (d + 1)).filter fun m => m x ≠ 0) fun b hb m hm => by
          obtain ⟨h1, h2⟩ := hinit b hb m hm
          exact Finset.mem_filter.2 ⟨mem_monos.2 h1, h2⟩
      rwa [card_filter_monos, Fintype.card_fin] at h1
    have h2 := Nat.multichoose_succ_succ k d
    omega

/-- Forms of degree `d + 2` in `k + 1` variables annihilated by two independent quadrics. -/
theorem finrank_le_of_two_quadrics {k d : ℕ} {C : Submodule K (Fun (Fin (k + 1)) K)}
    (hC : C ≤ Form (Fin (k + 1)) K (d + 2))
    (h : finrank K (Der d C) + 2 ≤ Nat.multichoose (k + 1) 2) :
    finrank K C + Nat.multichoose (k + 1) d + Nat.multichoose k d ≤
      Nat.multichoose (k + 1) (d + 2) := by
  have h1 := finrank_der_add_ann hC (rfl : d + 2 = d + 2)
  have h2 := finrank_add_perp hC
  rw [finrank_pol, Fintype.card_fin] at h1 h2
  have h3 := macaulay_two_quadrics (J := perp (d + 2) C)
    (Q := Pol (Fin (k + 1)) K 2 ⊓ (ann C).restrictScalars K) inf_le_left inf_le_left
    (by omega) (fun q hq g hg => ⟨by
      have := IsHomogeneous.mul hq.1 hg
      rwa [add_comm 2 d] at this, ?_⟩)
  · omega
  · rw [SetLike.mem_coe, Submodule.mem_dualCoannihilator]
    exact fun F hF => LinearMap.congr_fun (hq.2 F hF) g

end ZanelloLevelInterval
