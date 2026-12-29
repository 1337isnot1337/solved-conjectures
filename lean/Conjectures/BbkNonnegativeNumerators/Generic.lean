import Conjectures.BbkNonnegativeNumerators.DepthChain
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.GroupTheory.CosetCover

/-!
# Generic homogeneous complete intersections

Let the variables have positive weights `x i`, `i ∈ σ`, with `|σ| = n + 1`, and let `M 0, …,
M (n - 1)` be degrees such that for every nonempty set `I` of variables at least `|I| - 1` of the
`M j` are weights of monomials in the variables of `I`. Then generic forms of these degrees are a
regular sequence, and their quotient ring has dimension and depth one.
-/

namespace BbkNonnegativeNumerators

open MvPolynomial RingTheory.Sequence

variable {σ : Type} [Fintype σ]

open Classical in
/-- The variables that do not lie in a prime. -/
noncomputable def vars (p : Ideal (MvPolynomial σ ℚ)) : Finset σ :=
  Finset.univ.filter fun i => X i ∉ p

theorem mem_vars {p : Ideal (MvPolynomial σ ℚ)} {i : σ} : i ∈ vars p ↔ X i ∉ p := by
  classical
  simp [vars]

theorem vars_congr {p q : Ideal (MvPolynomial σ ℚ)} (h : ∀ i, X i ∈ p ↔ X i ∈ q) :
    vars p = vars q := by
  ext i
  rw [mem_vars, mem_vars, h]

/-- `M` is the weight of a monomial in the variables of `I`. -/
def InSg (x : σ → ℕ) (I : Finset σ) (M : ℕ) : Prop :=
  ∃ m : σ →₀ ℕ, (∀ i, m i ≠ 0 → i ∈ I) ∧ Finsupp.weight x m = M

/-- The quotient by a prime has dimension at most the number of variables outside it. -/
theorem dim_le_card_vars (p : Ideal (MvPolynomial σ ℚ)) :
    ringKrullDim (MvPolynomial σ ℚ ⧸ p) ≤ ((vars p).card : ℕ) := by
  let f : MvPolynomial (vars p) ℚ →ₐ[ℚ] (MvPolynomial σ ℚ ⧸ p) :=
    aeval fun i => Ideal.Quotient.mk p (X i.1)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction y using MvPolynomial.induction_on with
    | C a => exact ⟨C a, by rw [algHom_C]; rfl⟩
    | add g h hg hh =>
      obtain ⟨g', hg⟩ := hg
      obtain ⟨h', hh⟩ := hh
      exact ⟨g' + h', by rw [map_add, map_add, hg, hh]⟩
    | mul_X g i hg =>
      obtain ⟨g', hg⟩ := hg
      by_cases hi : X i ∈ p
      · exact ⟨0, by rw [map_zero, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 hi, mul_zero]⟩
      · exact ⟨g' * X ⟨i, mem_vars.2 hi⟩, by rw [map_mul, map_mul, hg, aeval_X]⟩
  refine (ringKrullDim_le_of_surjective f.toRingHom hf).trans (le_of_eq ?_)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
  simp

/-- Some form of degree `M` avoids finitely many primes, if each of them omits a monomial of
weight `M`. -/
theorem exists_generic (x : σ → ℕ) (M : ℕ) (S : Set (Ideal (MvPolynomial σ ℚ))) (hS : S.Finite)
    (hp : ∀ p ∈ S, p.IsPrime ∧ InSg x (vars p) M) :
    ∃ z, IsWeightedHomogeneous x z M ∧ ∀ p ∈ S, z ∉ p := by
  classical
  let W := weightedHomogeneousSubmodule ℚ x M
  let s : Finset (Subspace ℚ W) :=
    hS.toFinset.image fun p => (p.restrictScalars ℚ).comap W.subtype
  have htop : ⊤ ∉ s := by
    intro h
    obtain ⟨p, hpS, h⟩ := Finset.mem_image.1 h
    obtain ⟨hprime, m, hm, hw⟩ := hp p (hS.mem_toFinset.1 hpS)
    have h1 : monomial m (1 : ℚ) ∈ p := by
      have : (⟨monomial m 1, isWeightedHomogeneous_monomial x m 1 hw⟩ : W) ∈
          (p.restrictScalars ℚ).comap W.subtype := by
        rw [h]
        exact Submodule.mem_top
      exact this
    rw [monomial_eq, map_one, one_mul, Finsupp.prod] at h1
    obtain ⟨i, hi, h2⟩ := hprime.prod_mem_iff.1 h1
    exact mem_vars.1 (hm i (Finsupp.mem_support_iff.1 hi)) (hprime.mem_of_pow_mem _ h2)
  have h := Subspace.biUnion_ne_univ_of_top_notMem htop
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  refine ⟨z, z.2, fun p hpS hzp => hz ?_⟩
  exact Set.mem_biUnion (Finset.mem_image_of_mem _ (hS.mem_toFinset.2 hpS)) hzp

/-- A homogeneous zero divisor modulo a homogeneous ideal lies in an associated prime below the
irrelevant ideal. -/
theorem exists_associatedPrime {x : σ → ℕ} (hx : ∀ i, x i ≠ 0) {J : Ideal (MvPolynomial σ ℚ)} (hJ : Hom x J)
    {z : MvPolynomial σ ℚ} {M : ℕ} (hz : IsWeightedHomogeneous x z M) {f : MvPolynomial σ ℚ}
    (hf : f ∉ J) (hzf : z * f ∈ J) :
    ∃ q ∈ associatedPrimes (MvPolynomial σ ℚ) (MvPolynomial σ ℚ ⧸ J), q ≤ irr σ ∧ J ≤ q ∧
      z ∈ q := by
  obtain ⟨d, hd⟩ : ∃ d, weightedHomogeneousComponent x d f ∉ J := by
    by_contra! h
    refine hf ?_
    rw [← finsum_weightedHomogeneousComponent x f]
    exact finsum_induction (· ∈ J) (Ideal.zero_mem _) (fun _ _ => Ideal.add_mem _) h
  set g := weightedHomogeneousComponent x d f with hg
  have hgh : IsWeightedHomogeneous x g d := weightedHomogeneousComponent_isWeightedHomogeneous _ _
  have hzg : z * g ∈ J := by
    have := hJ _ hzf (M + d)
    rwa [component_mul hz, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this
  have hann : ∀ r : MvPolynomial σ ℚ, r • (Submodule.Quotient.mk g : MvPolynomial σ ℚ ⧸ J) = 0 ↔
      r * g ∈ J := by
    intro r
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  obtain ⟨q, hq, hqm, hall⟩ := exists_associatedPrime_of_annihilator_le (m := irr σ)
    (Submodule.Quotient.mk g : MvPolynomial σ ℚ ⧸ J) fun r hr => by
      rw [hann] at hr
      rw [mem_irr]
      by_contra h0
      have h1 := hJ _ hr d
      rw [mul_comm, component_mul hgh, ite_eq_left le_rfl, Nat.sub_self] at h1
      rw [weightedHomogeneousComponent_zero _ hx] at h1
      have h2 := Ideal.mul_mem_left J (C (r.coeff 0)⁻¹) h1
      rw [mul_left_comm, ← C_mul, inv_mul_cancel₀ (by rwa [constantCoeff_eq] at h0), C_1, mul_one] at h2
      exact hd h2
  exact ⟨q, hq, hqm, fun r hr => hall r ((hann r).2 (Ideal.mul_mem_right _ _ hr)),
    hall z ((hann z).2 hzg)⟩

/-- The number of degrees among the first `r` that are weights of monomials in `I`. -/
noncomputable def cnt (x : σ → ℕ) (M : ℕ → ℕ) (r : ℕ) (I : Finset σ) : ℕ :=
  open Classical in ((Finset.range r).filter fun j => InSg x I (M j)).card

omit [Fintype σ] in
theorem cnt_succ_of_inSg {x : σ → ℕ} {M : ℕ → ℕ} {r : ℕ} {I : Finset σ} (h : InSg x I (M r)) :
    cnt x M (r + 1) I = cnt x M r I + 1 := by
  classical
  rw [cnt, cnt, Finset.range_add_one, Finset.filter_insert, ite_eq_left h,
    Finset.card_insert_of_notMem (by simp)]

omit [Fintype σ] in
theorem cnt_succ_of_not_inSg {x : σ → ℕ} {M : ℕ → ℕ} {r : ℕ} {I : Finset σ}
    (h : ¬ InSg x I (M r)) : cnt x M (r + 1) I = cnt x M r I := by
  classical
  rw [cnt, cnt, Finset.range_add_one, Finset.filter_insert, ite_eq_right h]

omit [Fintype σ] in
theorem cnt_le_add {x : σ → ℕ} {M : ℕ → ℕ} {r n : ℕ} (h : r ≤ n) (I : Finset σ) :
    cnt x M n I ≤ cnt x M r I + (n - r) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    by_cases h : InSg x I (M n)
    · rw [cnt_succ_of_inSg h]
      omega
    · rw [cnt_succ_of_not_inSg h]
      omega

/-- The properties of the ideal generated by `r` generic forms. -/
structure Chain (x : σ → ℕ) (M : ℕ → ℕ) (n r : ℕ) (J : Ideal (MvPolynomial σ ℚ)) : Prop where
  hom : Hom x J
  le_irr : J ≤ irr σ
  depth : DepthGE J (n + 1 - r)
  series : hs x ⊤ - hs x J =
    (∏ j ∈ Finset.range r, (1 - PowerSeries.X ^ M j)) * (hs x ⊤ - hs x ⊥)
  dim : ∀ p : Ideal (MvPolynomial σ ℚ), p.IsPrime → J ≤ p → ∀ t : ℕ,
    (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℚ ⧸ p) → t + cnt x M r (vars p) ≤ (vars p).card

theorem chain_zero (x : σ → ℕ) (M : ℕ → ℕ) {n : ℕ} (hn : Fintype.card σ = n + 1) :
    Chain x M n 0 ⊥ where
  hom := hom_bot
  le_irr := bot_le
  depth := by
    have := depthGE_bot (σ := σ)
    rwa [Nat.card_eq_fintype_card, hn] at this
  series := by simp
  dim p _ _ t ht := by
    have h := ht.trans (dim_le_card_vars p)
    have h2 : t ≤ (vars p).card := by exact_mod_cast h
    simpa [cnt] using h2

/-- One more generic form. -/
theorem Chain.step {x : σ → ℕ} (hx : ∀ i, x i ≠ 0) {M : ℕ → ℕ} {n r : ℕ}
    {J : Ideal (MvPolynomial σ ℚ)} (h : Chain x M n r J) (hr : r < n) (hM : M r ≠ 0)
    (hall : ∀ I : Finset σ, I.Nonempty → I.card ≤ cnt x M n I + 1) :
    ∃ J', Chain x M n (r + 1) J' := by
  classical
  -- the finitely many primes that have to be avoided
  let S : Set (Ideal (MvPolynomial σ ℚ)) :=
    {q | (∃ I : Finset σ, q ∈ (J ⊔ varIdeal ((I : Set σ)ᶜ)).minimalPrimes) ∧
      InSg x (vars q) (M r)}
  have hSfin : S.Finite := by
    refine Set.Finite.subset (Set.finite_iUnion fun I : Finset σ =>
      (J ⊔ varIdeal ((I : Set σ)ᶜ)).finite_minimalPrimes_of_isNoetherianRing) ?_
    rintro q ⟨⟨I, hI⟩, -⟩
    exact Set.mem_iUnion.2 ⟨I, hI⟩
  obtain ⟨z, hz, hzS⟩ := exists_generic x (M r) S hSfin fun q hq => by
    obtain ⟨I, hI⟩ := hq.1
    exact ⟨hI.isPrime, hq.2⟩
  have hzirr : z ∈ irr σ := by
    rw [mem_irr, constantCoeff_eq]
    by_contra h0
    exact hM ((by simpa using hz h0 : (0 : ℕ) = M r).symm)
  -- the dimension bound for primes containing `z`
  have hdim : ∀ p : Ideal (MvPolynomial σ ℚ), p.IsPrime → J ≤ p → z ∈ p → ∀ t : ℕ,
      (t : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℚ ⧸ p) →
        t + cnt x M (r + 1) (vars p) ≤ (vars p).card := by
    intro p hp hJp hzp t ht
    by_cases hin : InSg x (vars p) (M r)
    · have hle : J ⊔ varIdeal ((vars p : Set σ)ᶜ) ≤ p := by
        refine sup_le hJp (Ideal.span_le.2 ?_)
        rintro _ ⟨i, hi, rfl⟩
        by_contra h
        exact hi (mem_vars.2 h)
      obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hle
      have hvars : vars q = vars p := by
        refine vars_congr fun i => ⟨fun h => hqp h, fun h => ?_⟩
        refine hq.1.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨i, ?_, rfl⟩))
        exact fun h' => mem_vars.1 h' h
      have hzq : z ∉ q := hzS q ⟨⟨_, hq⟩, by rwa [hvars]⟩
      have hlt : q < p := lt_of_le_of_ne hqp fun h => hzq (h ▸ hzp)
      have hqprime := hq.isPrime
      have h1 : ((t + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℚ ⧸ q) := by
        refine le_trans ?_ (dim_quotient_succ_le hlt)
        push_cast
        gcongr
      have h2 := h.dim q hqprime (le_sup_left.trans hq.1.2) _ h1
      rw [hvars] at h2
      rw [cnt_succ_of_inSg hin]
      omega
    · rw [cnt_succ_of_not_inSg hin]
      exact h.dim p hp hJp t ht
  -- `z` is regular
  have hreg : ∀ f, z * f ∈ J → f ∈ J := by
    intro f hzf
    by_contra hf
    obtain ⟨q, hq, hqm, hJq, hzq⟩ := exists_associatedPrime hx h.hom hz hf hzf
    obtain ⟨rs, hlen, hrs, hregs⟩ := h.depth.exists_regular h.le_irr
    have h1 := length_le_dim_of_isWeaklyRegular rs _ hregs.toIsWeaklyRegular hrs q hq hqm
    have h2 := hdim q hq.isPrime hJq hzq _ h1
    rw [hlen] at h2
    have h3 := hall (vars q) (Finset.card_pos.1 (by omega))
    have h4 := cnt_le_add (x := x) (M := M) (show r + 1 ≤ n from hr) (vars q)
    omega
  refine ⟨cone J z ⊤, hom_cone hz h.hom hom_top, ?_, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨b, hb, g, -, rfl⟩ := mem_cone.1 hf
    exact Ideal.add_mem _ (h.le_irr hb) (Ideal.mul_mem_right _ _ hzirr)
  · refine DepthGE.cone ?_ hreg
    have : n + 1 - (r + 1) + 1 = n + 1 - r := by omega
    rw [this]
    exact h.depth
  · rw [hs_cone hx hz h.hom hom_top le_top fun f _ => hreg f, h.series, Finset.prod_range_succ]
    ring
  · intro p hp hJp
    refine hdim p hp (le_sup_left.trans hJp) (hJp (mem_cone.2 ⟨0, Ideal.zero_mem _, 1, trivial, ?_⟩))
    ring

/-- Generic forms of the given degrees form a regular sequence whose quotient ring has depth and
dimension one. -/
theorem exists_chain {x : σ → ℕ} (hx : ∀ i, x i ≠ 0) {M : ℕ → ℕ} {n : ℕ}
    (hn : Fintype.card σ = n + 1) (hM : ∀ j < n, M j ≠ 0)
    (hall : ∀ I : Finset σ, I.Nonempty → I.card ≤ cnt x M n I + 1) :
    ∃ J, Chain x M n n J := by
  have : ∀ r ≤ n, ∃ J, Chain x M n r J := by
    intro r
    induction r with
    | zero => exact fun _ => ⟨⊥, chain_zero x M hn⟩
    | succ r ih =>
      intro hr
      obtain ⟨J, hJ⟩ := ih (by omega)
      exact hJ.step hx hr (hM r hr) hall
  exact this n le_rfl

end BbkNonnegativeNumerators
