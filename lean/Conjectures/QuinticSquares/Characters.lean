import Conjectures.QuinticSquares.Narrow
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Two quadratic characters

If the fractional ideals covered by the representation of `goodGroup` formed a proper subgroup
there would be a quadratic character `χ` of narrow ideal classes with value one on every odd
prime ideal modulo which `-1` is a square.  The `L`-series of `χ` and of its product with the
quadratic character modulo four of the norm are both bounded near `s = 1`, which contradicts
`not_both_bounded`.
-/

namespace QuinticSquares

open Set NumberField NumberField.InfinitePlace Module Matrix nonZeroDivisors

set_option linter.unusedSectionVars false

open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

/-- An ideal prime to two has odd norm. -/
theorem odd_absNorm {A : Ideal (𝓞 K)} (hA : A ≠ ⊥) {β : 𝓞 K} (h : 1 - 2 * β ∈ A) :
    Odd (Ideal.absNorm A) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have hc : Ideal.absNorm A = Nat.card (𝓞 K ⧸ A) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hfin : Finite (𝓞 K ⧸ A) := Ring.HasFiniteQuotients.finiteQuotient hA
  rw [hc] at h2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 2 h2
  have h3 : (2 : 𝓞 K ⧸ A) * x = 0 := by
    have := addOrderOf_nsmul_eq_zero x
    rw [hx, nsmul_eq_mul] at this
    exact_mod_cast this
  have h4 : (1 : 𝓞 K ⧸ A) = 2 * Ideal.Quotient.mk A β := by
    have h5 := Ideal.Quotient.eq_zero_iff_mem.2 h
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h5
    exact_mod_cast h5
  have h5 : x = 0 := by
    calc x = 1 * x := (one_mul x).symm
      _ = Ideal.Quotient.mk A β * (2 * x) := by rw [h4]; ring
      _ = 0 := by rw [h3, mul_zero]
  rw [h5, addOrderOf_zero] at hx
  exact absurd hx (by norm_num)

/-- For an odd prime ideal the norm modulo four detects whether `-1` is a square. -/
theorem absNorm_mod_four {p : (Ideal (𝓞 K))⁰} (hp : Prime (p : Ideal (𝓞 K)))
    (h2 : (2 : 𝓞 K) ∉ (p : Ideal (𝓞 K))) :
    (IsGood p → Ideal.absNorm (p : Ideal (𝓞 K)) % 4 = 1) ∧
      (¬ IsGood p → Ideal.absNorm (p : Ideal (𝓞 K)) % 4 = 3) := by
  have hmax : (p : Ideal (𝓞 K)).IsMaximal :=
    (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  obtain ⟨y, i, hi, hy⟩ := hmax.exists_inv h2
  have hodd : Odd (Ideal.absNorm (p : Ideal (𝓞 K))) := odd_absNorm (β := y) hp.ne_zero (by
    rw [← hy]; convert hi using 1; ring)
  let _ : Field (𝓞 K ⧸ (p : Ideal (𝓞 K))) := Ideal.Quotient.field _
  have hfin : Finite (𝓞 K ⧸ (p : Ideal (𝓞 K))) :=
    Ring.HasFiniteQuotients.finiteQuotient hp.ne_zero
  let _ : Fintype (𝓞 K ⧸ (p : Ideal (𝓞 K))) := Fintype.ofFinite _
  have hc : Ideal.absNorm (p : Ideal (𝓞 K)) = Fintype.card (𝓞 K ⧸ (p : Ideal (𝓞 K))) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have h3 := FiniteField.isSquare_neg_one_iff (F := 𝓞 K ⧸ (p : Ideal (𝓞 K)))
  rw [← hc] at h3
  have h4 : IsGood p ↔ IsSquare (-1 : 𝓞 K ⧸ (p : Ideal (𝓞 K))) := by
    constructor
    · rintro ⟨-, -, x, hx⟩
      have h5 := Ideal.Quotient.eq_zero_iff_mem.2 hx
      rw [map_add, map_pow, map_one] at h5
      exact ⟨Ideal.Quotient.mk _ x, by linear_combination -h5⟩
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      refine ⟨hp, h2, x, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
      rw [map_add, map_pow, map_one]
      linear_combination -hz
  have h5 := Nat.odd_iff.1 hodd
  exact ⟨fun h ↦ by have := h3.1 (h4.1 h); omega,
    fun h ↦ by have := mt (fun h6 ↦ h4.2 (h3.2 h6)) h; omega⟩

section Sign

variable {ι : Type*} [Fintype ι]

theorem sgn_sq (J : Finset ι) (z : ι → ℝ) : sgn J z * sgn J z = 1 := by
  rw [sgn, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦ by split_ifs <;> norm_num

theorem sgn_mul_univ (J : Finset ι) (z : ι → ℝ) : sgn J z * sgn Finset.univ z = sgn Jᶜ z := by
  have h1 : sgn J z * sgn Jᶜ z = sgn Finset.univ z := Finset.prod_mul_prod_compl _ _
  rw [← h1, ← mul_assoc, sgn_sq, one_mul]

theorem sgn_mul_abs (z : ι → ℝ) : sgn Finset.univ z * ∏ i, |z i| = ∏ i, z i := by
  rw [sgn, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [abs_of_pos h, one_mul]
  · rw [abs_of_nonpos (not_lt.1 h)]; ring

end Sign

variable [IsTotallyReal K]

/-- A sign character on principal ideals that is trivial on totally positive elements is a
product of signs of real conjugates. -/
theorem exists_sgn (χ : Kˣ →* ℤˣ) (h : ∀ t : Kˣ, (∀ w, 0 < sig w (t : K)) → χ t = 1) :
    ∃ J : Finset (InfinitePlace K), ∀ x : Kˣ, (((χ x : ℤˣ) : ℤ) : ℝ) = sgn J (sv (x : K)) := by
  have h1 : ∀ i : InfinitePlace K, ∃ e : Kˣ, sig i (e : K) < 0 ∧
      ∀ j, j ≠ i → 0 < sig j (e : K) := by
    intro i
    obtain ⟨e, he⟩ := exists_signs (K := K) (fun j ↦ if j = i then -1 else 1)
      (fun j ↦ by split_ifs <;> norm_num)
    have hne : e ≠ 0 := by
      rintro rfl
      have := he i
      simp at this
    refine ⟨Units.mk0 e hne, ?_, fun j hj ↦ ?_⟩
    · have := he i; rw [ite_eq_left rfl] at this; rw [Units.val_mk0]; linarith
    · have := he j; rw [ite_eq_right hj] at this; rw [Units.val_mk0]; linarith
  choose e he he' using h1
  refine ⟨Finset.univ.filter fun i ↦ χ (e i) = -1, fun x ↦ ?_⟩
  let N : Finset (InfinitePlace K) := Finset.univ.filter fun i ↦ sig i (x : K) < 0
  have h2 : ∀ w, 0 < sig w ((x * ∏ i ∈ N, e i : Kˣ) : K) := by
    intro w
    rw [Units.val_mul, Units.coe_prod, map_mul, map_prod]
    by_cases hw : w ∈ N
    · rw [← Finset.mul_prod_erase N _ hw, ← mul_assoc]
      refine mul_pos (mul_pos_of_neg_of_neg (Finset.mem_filter.1 hw).2 (he w))
        (Finset.prod_pos fun i hi ↦ he' i w (Finset.ne_of_mem_erase hi).symm)
    · have h3 : 0 < sig w (x : K) := by
        refine lt_of_le_of_ne (not_lt.1 fun h4 ↦ hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, h4⟩))
          (sig_ne_zero w x.ne_zero).symm
      exact mul_pos h3 (Finset.prod_pos fun i hi ↦ he' i w fun h4 ↦ hw (h4 ▸ hi))
  have h3 := h _ h2
  rw [map_mul, map_prod, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h3
  rw [h3, sgn, Finset.prod_filter, Finset.prod_filter]
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hx := sig_ne_zero i x.ne_zero
  change _ = if χ (e i) = -1 then if 0 < sig i (x : K) then (1 : ℝ) else -1 else 1
  rcases lt_or_gt_of_ne hx with h4 | h4
  · rw [ite_eq_left h4, ite_eq_right (not_lt.2 h4.le)]
    rcases Int.units_eq_one_or (χ (e i)) with h5 | h5 <;> rw [h5] <;> simp
  · rw [ite_eq_right (not_lt.2 h4.le), ite_eq_left h4]; simp

theorem norm_int_neg (hodd : Odd (finrank ℚ K)) (x : 𝓞 K) :
    Algebra.norm ℤ (-x) = -Algebra.norm ℤ x := by
  have h1 : Algebra.norm ℤ (algebraMap ℤ (𝓞 K) (-1)) = -1 := by
    rw [Algebra.norm_algebraMap, RingOfIntegers.rank, hodd.neg_one_pow]
  rw [show -x = algebraMap ℤ (𝓞 K) (-1) * x by simp, map_mul, h1, neg_one_mul]

/-- The norm of an integer as a product of signs and its absolute value. -/
theorem norm_eq_sgn (x : 𝓞 K) : ((Algebra.norm ℤ x : ℤ) : ℝ) =
    sgn Finset.univ (sv (x : K)) * Ideal.absNorm (Ideal.span {x}) := by
  have h1 := norm_eq (x : K)
  rw [← Algebra.coe_norm_int] at h1
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℝ) = ∏ w, sv (x : K) w := by exact_mod_cast h1
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, h2, Finset.abs_prod,
    sgn_mul_abs]

/-- **Generation of the fractional ideals.**  Every fractional ideal is the product of a principal
ideal with totally positive generator, an integral ideal with good prime factors and a square. -/
theorem goodGroup_eq_top (hodd : Odd (finrank ℚ K)) : goodGroup K = ⊤ := by
  by_contra hH
  obtain ⟨χ, hχ, g, hg⟩ := exists_character (goodGroup K)
    (fun g ↦ ⟨1, fun w ↦ by simp, 1, goodIdeal_one, g, by simp⟩) hH
  let cv : ℤˣ →* ℝ := (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)
  have hcv : ∀ u : ℤˣ, cv u = 1 ∨ cv u = -1 := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact Or.inl (map_one cv)
    · exact Or.inr (by simp [cv])
  have hcvsq : ∀ u : ℤˣ, cv u * cv u = 1 := fun u ↦ by
    rcases hcv u with h | h <;> rw [h] <;> norm_num
  have hcvabs : ∀ u : ℤˣ, |cv u| ≤ 1 := fun u ↦ by
    rcases hcv u with h | h <;> rw [h] <;> norm_num
  obtain ⟨J, hJ⟩ := exists_sgn (χ.comp (toPrincipalIdeal (𝓞 K) K)) fun t ht ↦
    hχ _ ⟨t, ht, 1, goodIdeal_one, 1, by simp⟩
  let ψ₁ : (Ideal (𝓞 K))⁰ →* ℝ := (cv.comp χ).comp (FractionalIdeal.mk0 K)
  have hψ : ∀ I, ψ₁ I = cv (χ (FractionalIdeal.mk0 K I)) := fun _ ↦ rfl
  let nm : (Ideal (𝓞 K))⁰ →* ℝ := (Int.castRingHom ℝ).toMonoidHom.comp
    ((ZMod.χ₄.toMonoidHom.comp (Nat.castRingHom (ZMod 4)).toMonoidHom).comp
      (Ideal.absNorm.toMonoidHom.comp (Submonoid.subtype _)))
  have hnm : ∀ I, nm I = ((ZMod.χ₄ (Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod 4) : ℤ) : ℝ) :=
    fun _ ↦ rfl
  let ψ₂ : (Ideal (𝓞 K))⁰ →* ℝ := ψ₁ * nm
  have h4 : ∀ z : ZMod 4, |((ZMod.χ₄ z : ℤ) : ℝ)| ≤ 1 := by
    have : ∀ z : ZMod 4, |ZMod.χ₄ z| ≤ 1 := by decide
    intro z; exact_mod_cast this z
  have hψ₁ : ∀ I, |ψ₁ I| ≤ 1 := fun I ↦ hcvabs _
  have hmulone : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ 1 := fun a b ha hb ↦ by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  obtain ⟨R⟩ := exists_reps K
  -- the value of the character on ideals in terms of generators
  have hprin : ∀ (I J' : (Ideal (𝓞 K))⁰) (x : 𝓞 K), x ≠ 0 →
      Ideal.span {x} = (I : Ideal (𝓞 K)) * J' → ψ₁ I = ψ₁ J' * sgn J (sv (x : K)) := by
    intro I J' x hx h
    have hx' : (x : K) ≠ 0 := by simpa using hx
    have h1 : toPrincipalIdeal (𝓞 K) K (Units.mk0 (x : K) hx') =
        FractionalIdeal.mk0 K I * FractionalIdeal.mk0 K J' := by
      rw [toPrincipalIdeal_eq_iff, ← map_mul, FractionalIdeal.coe_mk0]
      change _ = (((I : Ideal (𝓞 K)) * J' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      rw [← h, FractionalIdeal.coeIdeal_span_singleton]; rfl
    have h2 : cv (χ (toPrincipalIdeal (𝓞 K) K (Units.mk0 (x : K) hx'))) =
        sgn J (sv (x : K)) := hJ (Units.mk0 (x : K) hx')
    rw [h1, map_mul, map_mul] at h2
    rw [← h2, hψ, hψ, mul_left_comm, hcvsq, mul_one]
  have H₁ : IsHecke R ψ₁ J fun C _ ↦ ψ₁ (R.b C) :=
    ⟨hψ₁, fun _ _ ↦ hψ₁ _, fun _ _ _ _ _ ↦ rfl, fun I x hx h ↦ hprin I _ x hx h⟩
  have hv₁ : J.Nonempty ∨ ∑ C, ∑ _r : InfinitePlace K → Fin 4, ψ₁ (R.b C) = 0 := by
    rcases J.eq_empty_or_nonempty with hJ0 | hJ0
    · right
      have hcl : ∀ I I' : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = ClassGroup.mk0 I' →
          ψ₁ I = ψ₁ I' := by
        intro I I' h
        obtain ⟨B, hB⟩ := ClassGroup.mk0_surjective (ClassGroup.mk0 I)⁻¹
        have h1 : ∀ I₀ : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I₀ = ClassGroup.mk0 I →
            ψ₁ I₀ = ψ₁ B := by
          intro I₀ h0
          have h2 : ClassGroup.mk0 (I₀ * B) = 1 := by rw [map_mul, hB, h0, mul_inv_cancel]
          obtain ⟨x, hx⟩ := ((ClassGroup.mk0_eq_one_iff (I₀ * B).2).1 h2).principal
          have hx0 : x ≠ 0 := by
            rintro rfl
            apply nonZeroDivisors.ne_zero (I₀ * B).2
            rw [hx]; simp
          rw [hprin I₀ B x hx0 hx.symm, hJ0]; simp [sgn]
        rw [h1 I rfl, h1 I' h.symm]
      obtain ⟨D, hD⟩ : ∃ D : (Ideal (𝓞 K))⁰, ψ₁ D = -1 := by
        by_contra hcon
        push Not at hcon
        have h1 : ∀ I, χ (FractionalIdeal.mk0 K I) = 1 := by
          intro I
          rcases Int.units_eq_one_or (χ (FractionalIdeal.mk0 K I)) with h | h
          · exact h
          · exact absurd (by rw [hψ, h]; simp [cv]) (hcon I)
        obtain ⟨a, I, ha, hI⟩ := FractionalIdeal.exists_eq_spanSingleton_mul
          (g : FractionalIdeal (𝓞 K)⁰ K)
        have hI0 : I ≠ 0 := by
          rintro rfl
          exact g.ne_zero (by rw [hI]; exact mul_zero _)
        have ha' : (a : K) ≠ 0 := fun h ↦ ha (RingOfIntegers.ext h)
        have h2 : g = (toPrincipalIdeal (𝓞 K) K (Units.mk0 (a : K) ha'))⁻¹ *
            FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩ := by
          rw [← map_inv]
          refine Units.ext ?_
          rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, hI]
          rfl
        have h3 := hJ (Units.mk0 (a : K) ha')
        rw [hJ0] at h3
        have h5 : χ (toPrincipalIdeal (𝓞 K) K (Units.mk0 (a : K) ha')) = 1 := by
          refine Units.ext (Int.cast_injective (α := ℝ) ?_)
          have : ((χ (toPrincipalIdeal (𝓞 K) K (Units.mk0 (a : K) ha')) : ℤ) : ℝ) = 1 := by
            simpa [sgn] using h3
          rw [this]; simp
        rw [h2, map_mul, map_inv, h5, h1] at hg
        exact absurd hg (by decide)
      have h1 : ∀ C, ψ₁ (R.b (C * (ClassGroup.mk0 D)⁻¹)) = -ψ₁ (R.b C) := by
        intro C
        rw [hcl (R.b (C * (ClassGroup.mk0 D)⁻¹)) (R.b C * D) (by
          rw [map_mul, R.class_eq, R.class_eq, mul_inv, inv_inv]), map_mul, hD, mul_neg_one]
      have h2 : ∑ C, ψ₁ (R.b C) = 0 := by
        have h3 := Equiv.sum_comp (Equiv.mulRight (ClassGroup.mk0 D)⁻¹) fun C ↦ ψ₁ (R.b C)
        simp only [Equiv.coe_mulRight, h1, Finset.sum_neg_distrib] at h3
        linarith
      simp_rw [Finset.sum_const, ← Finset.smul_sum]
      rw [h2, smul_zero]
    · exact Or.inl hJ0
  choose d hd hdp using fun C ↦ exists_norm_quot (nonZeroDivisors.ne_zero (R.b C).2)
  have hNb : ∀ C, (Ideal.absNorm (R.b C : Ideal (𝓞 K)) : ℤ) ≠ 0 := fun C ↦ by
    exact_mod_cast Ideal.absNorm_ne_zero_of_nonZeroDivisors (R.b C)
  let ρ : ClassGroup (𝓞 K) → 𝓞 K → ℝ := fun C x ↦
    ψ₁ (R.b C) * ((ZMod.χ₄ (d C x : ZMod 4) : ℤ) : ℝ)
  have H₂ : IsHecke R ψ₂ Jᶜ ρ := by
    refine ⟨fun I ↦ hmulone _ _ (hψ₁ I) (h4 _), fun C x ↦ hmulone _ _ (hψ₁ _) (h4 _),
      fun C x hx y hy ↦ ?_, fun I x hx h ↦ ?_⟩
    · simp only [ρ]; rw [hdp C x hx y hy]
    · set C := ClassGroup.mk0 I
      have hxb : x ∈ (R.b C : Ideal (𝓞 K)) := by
        rw [← Ideal.span_singleton_le_iff_mem, h]
        exact Ideal.dvd_iff_le.1 (dvd_mul_left _ _)
      have h1 := norm_eq_sgn x
      rw [← hd C x hxb, h, map_mul] at h1
      have hb0 : ((Ideal.absNorm (R.b C : Ideal (𝓞 K)) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast hNb C
      have h2 : (d C x : ℝ) = sgn Finset.univ (sv (x : K)) * Ideal.absNorm (I : Ideal (𝓞 K)) := by
        apply mul_right_cancel₀ hb0
        push_cast at h1
        rw [h1]; ring
      have h3 : nm I = sgn Finset.univ (sv (x : K)) * ((ZMod.χ₄ (d C x : ZMod 4) : ℤ) : ℝ) := by
        rw [hnm]
        have h5 := sgn_sq Finset.univ (sv (x : K))
        rcases mul_self_eq_one_iff.1 h5 with h6 | h6
        · rw [h6, one_mul] at h2
          have h7 : d C x = (Ideal.absNorm (I : Ideal (𝓞 K)) : ℤ) := by exact_mod_cast h2
          rw [h6, h7, one_mul, Int.cast_natCast]
        · rw [h6, neg_one_mul] at h2
          have h7 : d C x = -(Ideal.absNorm (I : Ideal (𝓞 K)) : ℤ) := by exact_mod_cast h2
          have h8 : ∀ z : ZMod 4, ZMod.χ₄ (-z) = -ZMod.χ₄ z := by decide
          rw [h6, h7, Int.cast_neg, Int.cast_natCast, h8]; push_cast; ring
      change ψ₁ I * nm I = ψ₁ (R.b C) * _ * _
      rw [hprin I _ x hx h, h3, ← sgn_mul_univ]; ring
  have hv₂ : (Jᶜ).Nonempty ∨ ∑ C, ∑ r : InfinitePlace K → Fin 4,
      ρ C (R.comb C fun i ↦ ((r i : ℕ) : ℤ)) = 0 := by
    right
    refine Finset.sum_eq_zero fun C _ ↦ ?_
    have hneg : ∀ x ∈ (R.b C : Ideal (𝓞 K)), ρ C (-x) = -ρ C x := by
      intro x hx
      have h1 : d C (-x) = -d C x := by
        apply mul_right_cancel₀ (hNb C)
        rw [hd C _ (neg_mem hx), neg_mul, hd C x hx, norm_int_neg hodd]
      have h8 : ∀ z : ZMod 4, ZMod.χ₄ (-z) = -ZMod.χ₄ z := by decide
      simp only [ρ]
      rw [h1, Int.cast_neg, h8]; push_cast; ring
    let f : (InfinitePlace K → Fin 4) → ℝ := fun r ↦ ρ C (R.comb C fun i ↦ ((r i : ℕ) : ℤ))
    have h1 : ∀ r, f (-r) = -f r := by
      intro r
      let l : InfinitePlace K → ℤ := fun i ↦ if r i = 0 then 0 else 1
      have h9 : ∀ z : Fin 4, (((-z : Fin 4) : ℕ) : ℤ) =
          -((z : ℕ) : ℤ) + 4 * if z = 0 then 0 else 1 := by decide
      have h2 : (fun i ↦ (((-r) i : ℕ) : ℤ)) = (-fun i ↦ ((r i : ℕ) : ℤ)) + 4 • l := by
        ext i
        simp only [Pi.neg_apply, Pi.add_apply, nsmul_eq_mul, l]
        exact_mod_cast h9 (r i)
      have h3 : R.comb C (-fun i ↦ ((r i : ℕ) : ℤ)) = -R.comb C fun i ↦ ((r i : ℕ) : ℤ) := by
        simp [Reps.comb]
      simp only [f]
      rw [h2, R.comb_add, H₂.period C _ (R.comb_mem C _) _ (R.comb_mem C _), h3,
        hneg _ (R.comb_mem C _)]
    have h2 := Equiv.sum_comp (Equiv.neg (InfinitePlace K → Fin 4)) f
    simp only [Equiv.neg_apply, h1, Finset.sum_neg_distrib] at h2
    change ∑ r, f r = 0
    linarith
  obtain ⟨B₁, hB₁⟩ := H₁.bounded hv₁
  obtain ⟨B₂, hB₂⟩ := H₂.bounded hv₂
  refine not_both_bounded ψ₁ ψ₂ hψ₁ (fun I ↦ H₂.abs_le I) (fun p hp ↦ ?_) (fun p hp h2 hb ↦ ?_)
    hB₁ hB₂
  · have h1 : ψ₁ p = 1 := by
      rw [hψ, hχ _ ⟨1, fun w ↦ by simp, p, goodIdeal_prime hp, 1, by simp⟩, map_one]
    refine ⟨h1, ?_⟩
    change ψ₁ p * nm p = 1
    rw [h1, hnm, ZMod.χ₄_nat_one_mod_four ((absNorm_mod_four hp.prime hp.odd).1 hp)]; simp
  · change ψ₁ p * nm p = -ψ₁ p
    rw [hnm, ZMod.χ₄_nat_three_mod_four ((absNorm_mod_four hp h2).2 hb)]; simp

end QuinticSquares
