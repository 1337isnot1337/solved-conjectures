import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Real.Irrational

open Polynomial

namespace Erdos263Dyadic

/-! ## Generic lemmas: a Liouville-type lower bound via resultants -/

/-- Coefficients of a product of monic linear factors with bounded roots. -/
lemma coeff_prod_X_sub_C_le (s : Multiset ℂ) (P : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ b ∈ s, ‖b‖ ≤ P) (k : ℕ) :
    ‖((s.map fun b => X - C b).prod).coeff k‖ ≤ (1 + P) ^ Multiset.card s := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero, coeff_one]
    split_ifs <;> simp
  | cons b s ih =>
    have hb : ‖b‖ ≤ P := hP b (Multiset.mem_cons_self b s)
    have ih' := fun k => ih (fun c hc => hP c (Multiset.mem_cons_of_mem hc)) k
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (X - C b)]
    set Q := (s.map fun b => X - C b).prod
    rcases k with _ | k
    · rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, mul_neg, norm_neg, norm_mul]
      calc ‖Q.coeff 0‖ * ‖b‖ ≤ (1 + P) ^ Multiset.card s * P := by
            apply mul_le_mul (ih' 0) hb (norm_nonneg _) (by positivity)
        _ ≤ (1 + P) ^ Multiset.card s * (1 + P) := by gcongr; linarith
    · rw [coeff_mul_X_sub_C]
      calc ‖Q.coeff k - Q.coeff (k + 1) * b‖ ≤ ‖Q.coeff k‖ + ‖Q.coeff (k + 1)‖ * ‖b‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul]
        _ ≤ (1 + P) ^ Multiset.card s + (1 + P) ^ Multiset.card s * P := by
            gcongr
            · exact ih' k
            · exact ih' (k + 1)
        _ = (1 + P) ^ Multiset.card s * (1 + P) := by ring

/-- Basic Liouville estimate: a nonzero root of a nonzero integer polynomial with
coefficients bounded by `H` cannot be too small. -/
lemma liouville_basic (S : ℤ[X]) (hS : S ≠ 0) (H : ℝ)
    (hH : ∀ k, |(S.coeff k : ℝ)| ≤ H) (x : ℂ) (hx : aeval x S = 0) (hx0 : x ≠ 0) :
    1 ≤ ‖x‖ ∨ 1 ≤ H * ((S.natDegree : ℝ) + 1) * ‖x‖ := by
  rcases le_or_gt 1 ‖x‖ with h1 | h1
  · exact Or.inl h1
  right
  obtain ⟨Q, hQ, hndvd⟩ := S.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hS 0
  simp only [map_zero, sub_zero] at hQ hndvd
  set m := S.rootMultiplicity 0
  have hQ0 : Q.coeff 0 ≠ 0 := by
    intro h; exact hndvd (X_dvd_iff.mpr h)
  have hQne : Q ≠ 0 := by rintro rfl; simp at hQ0
  have hcoeff : ∀ i, Q.coeff i = S.coeff (i + m) := by
    intro i; rw [hQ, coeff_X_pow_mul]
  have hdeg : Q.natDegree ≤ S.natDegree := by
    rw [hQ, natDegree_mul (pow_ne_zero _ X_ne_zero) hQne]; omega
  have hQx : aeval x Q = 0 := by
    rw [hQ, map_mul, map_pow, aeval_X] at hx
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hx0)
  rw [aeval_eq_sum_range, Finset.sum_range_succ'] at hQx
  simp only [pow_zero, zsmul_eq_mul, mul_one] at hQx
  have hkey : (Q.coeff 0 : ℂ) = -∑ i ∈ Finset.range Q.natDegree, (Q.coeff (i + 1) : ℂ) * x ^ (i + 1) := by
    linear_combination hQx
  have h1' : (1 : ℝ) ≤ ‖(Q.coeff 0 : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have : (1 : ℤ) ≤ |Q.coeff 0| := Int.one_le_abs hQ0
    exact_mod_cast this
  have hH0 : 0 ≤ H := le_trans (abs_nonneg _) (hH 0)
  calc (1 : ℝ) ≤ ‖(Q.coeff 0 : ℂ)‖ := h1'
    _ = ‖∑ i ∈ Finset.range Q.natDegree, (Q.coeff (i + 1) : ℂ) * x ^ (i + 1)‖ := by
        rw [hkey, norm_neg]
    _ ≤ ∑ i ∈ Finset.range Q.natDegree, ‖(Q.coeff (i + 1) : ℂ) * x ^ (i + 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range Q.natDegree, H * ‖x‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, norm_pow, Complex.norm_intCast, hcoeff]
        apply mul_le_mul (hH _) _ (by positivity) hH0
        calc ‖x‖ ^ (i + 1) = ‖x‖ * ‖x‖ ^ i := by ring
          _ ≤ ‖x‖ * 1 := by
              gcongr
              exact pow_le_one₀ (norm_nonneg _) h1.le
          _ = ‖x‖ := mul_one _
    _ = Q.natDegree * (H * ‖x‖) := by simp
    _ ≤ (S.natDegree + 1) * (H * ‖x‖) := by
        gcongr
        exact_mod_cast hdeg.trans (Nat.le_succ _)
    _ = H * ((S.natDegree : ℝ) + 1) * ‖x‖ := by ring


/-- Liouville estimate for the value of an integer polynomial `Ψ` at an algebraic
number `α`, a root of an integer polynomial `G`, via the resultant
`Res_t(G(t), X - Ψ(t))`. Only a bound on the roots of `G` and on `Ψ` over the disc
containing them is required. -/
lemma liouville_res (G Ψ : ℤ[X]) (hG : G ≠ 0) (e : ℕ) (he : Ψ.natDegree ≤ e)
    (ρ P L : ℝ) (hP0 : 0 ≤ P)
    (hroots : ∀ a : ℂ, aeval a G = 0 → ‖a‖ ≤ ρ)
    (hΨ : ∀ a : ℂ, ‖a‖ ≤ ρ → ‖aeval a Ψ‖ ≤ P)
    (hL : |(G.leadingCoeff : ℝ)| ≤ L) (α : ℂ) (hα : aeval α G = 0) :
    aeval α Ψ = 0 ∨
      1 ≤ ((G.natDegree : ℝ) + 1) * L ^ e * (1 + P) ^ G.natDegree * ‖aeval α Ψ‖ := by
  classical
  set GC : ℂ[X] := G.map (Int.castRingHom ℂ) with hGC
  set ΨC : ℂ[X] := Ψ.map (Int.castRingHom ℂ) with hΨC
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hGCdeg : GC.natDegree = G.natDegree := natDegree_map_eq_of_injective hinj _
  have hGCne : GC ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hG
  have hGClc : GC.leadingCoeff = (G.leadingCoeff : ℂ) := leadingCoeff_map_of_injective hinj _
  have hspl : GC.Splits := IsAlgClosed.splits _
  set R : ℤ[X] := resultant (G.map (C : ℤ →+* ℤ[X])) ((C X : ℤ[X][X]) - Ψ.map C)
    G.natDegree e with hR
  -- evaluation formula
  have heval : ∀ x : ℂ, aeval x R =
      (G.leadingCoeff : ℂ) ^ e * (GC.roots.map fun a => x - ΨC.eval a).prod := by
    intro x
    let φ : ℤ[X] →+* ℂ := (aeval x : ℤ[X] →ₐ[ℤ] ℂ).toRingHom
    have h1 : φ R = resultant ((G.map (C : ℤ →+* ℤ[X])).map φ)
        (((C X : ℤ[X][X]) - Ψ.map C).map φ) G.natDegree e := by
      rw [hR, resultant_map_map]
    have hφC : φ.comp (C : ℤ →+* ℤ[X]) = Int.castRingHom ℂ := RingHom.ext_int _ _
    have h2 : (G.map (C : ℤ →+* ℤ[X])).map φ = GC := by
      rw [Polynomial.map_map, hφC]
    have h3 : (((C X : ℤ[X][X]) - Ψ.map C).map φ) = C x - ΨC := by
      rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map, hφC]
      congr 1
      simp [φ]
    have hdeg3 : (C x - ΨC).natDegree ≤ e := by
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_map_le).trans he
    have h4 := resultant_eq_prod_eval GC (C x - ΨC) e hdeg3 hspl
    rw [hGCdeg] at h4
    have : aeval x R = φ R := rfl
    rw [this, h1, h2, h3, h4, hGClc]
    congr 2
    apply Multiset.map_congr rfl
    intro a _
    simp
  -- polynomial identity
  have hpoly : R.map (Int.castRingHom ℂ) =
      C ((G.leadingCoeff : ℂ) ^ e) * ((GC.roots.map fun a => ΨC.eval a).map
        fun b => X - C b).prod := by
    apply Polynomial.funext
    intro x
    rw [eval_map]
    change aeval x R = _
    rw [heval, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro a _
    simp
  have hlc0 : (G.leadingCoeff : ℂ) ≠ 0 := by
    exact_mod_cast (leadingCoeff_ne_zero.mpr hG)
  have hmonic : ((GC.roots.map fun a => ΨC.eval a).map fun b => X - C b).prod.Monic := by
    apply monic_multiset_prod_of_monic
    intro b _
    exact monic_X_sub_C b
  have hRne : R ≠ 0 := by
    intro h0
    have : R.map (Int.castRingHom ℂ) = 0 := by rw [h0, Polynomial.map_zero]
    rw [hpoly] at this
    rcases mul_eq_zero.mp this with h | h
    · exact pow_ne_zero e hlc0 (C_eq_zero.mp h)
    · exact hmonic.ne_zero h
  have hcard : Multiset.card ((GC.roots.map fun a => ΨC.eval a)) = G.natDegree := by
    rw [Multiset.card_map, ← hspl.natDegree_eq_card_roots, hGCdeg]
  have hRdeg : R.natDegree = G.natDegree := by
    have := congrArg natDegree hpoly
    rw [natDegree_map_eq_of_injective hinj, natDegree_C_mul (pow_ne_zero e hlc0),
      natDegree_multiset_prod_of_monic _ (fun b _ => by
        obtain ⟨c, -, rfl⟩ := Multiset.mem_map.mp ‹_›; exact monic_X_sub_C c)] at this
    rw [this, Multiset.map_map]
    simp only [Function.comp_def, natDegree_X_sub_C, Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, mul_one, Multiset.card_map]
    rw [← hspl.natDegree_eq_card_roots, hGCdeg]
  -- bounds on the values Ψ(a)
  have hvals : ∀ b ∈ (GC.roots.map fun a => ΨC.eval a), ‖b‖ ≤ P := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    have haG : aeval a G = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (mem_roots hGCne).mp ha
    have := hΨ a (hroots a haG)
    rwa [aeval_def, eval₂_eq_eval_map] at this
  have hL1 : 1 ≤ L := by
    refine le_trans ?_ hL
    have : (1 : ℤ) ≤ |G.leadingCoeff| := Int.one_le_abs (leadingCoeff_ne_zero.mpr hG)
    exact_mod_cast this
  have hcoeffR : ∀ k, |(R.coeff k : ℝ)| ≤ L ^ e * (1 + P) ^ G.natDegree := by
    intro k
    have h := congrArg (fun p => p.coeff k) hpoly
    simp only [coeff_map, coeff_C_mul] at h
    have : |(R.coeff k : ℝ)| = ‖((R.coeff k : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
    rw [this]
    simp only [eq_intCast] at h
    rw [h, norm_mul, norm_pow]
    have hb := coeff_prod_X_sub_C_le _ P hP0 hvals k
    rw [hcard] at hb
    have hlcn : ‖(G.leadingCoeff : ℂ)‖ ≤ L := by rwa [Complex.norm_intCast]
    gcongr
  -- the value is a root of `R`
  have hroot : aeval (aeval α Ψ) R = 0 := by
    rw [heval]
    apply mul_eq_zero_of_right
    apply Multiset.prod_eq_zero
    apply Multiset.mem_map.mpr
    refine ⟨α, ?_, ?_⟩
    · rw [mem_roots hGCne, IsRoot, ← eval₂_eq_eval_map]; exact hα
    · rw [aeval_def, eval₂_eq_eval_map]; exact sub_self _
  by_cases h0 : aeval α Ψ = 0
  · exact Or.inl h0
  right
  rcases liouville_basic R hRne _ hcoeffR _ hroot h0 with h | h
  · have hH : 1 ≤ ((G.natDegree : ℝ) + 1) * L ^ e * (1 + P) ^ G.natDegree := by
      have h1 : (1 : ℝ) ≤ (G.natDegree : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) G.natDegree]
      have h2 : (1 : ℝ) ≤ L ^ e := one_le_pow₀ hL1
      have h3 : (1 : ℝ) ≤ (1 + P) ^ G.natDegree := one_le_pow₀ (by linarith)
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    calc (1 : ℝ) ≤ ((G.natDegree : ℝ) + 1) * L ^ e * (1 + P) ^ G.natDegree := hH
      _ = ((G.natDegree : ℝ) + 1) * L ^ e * (1 + P) ^ G.natDegree * 1 := by ring
      _ ≤ _ := by gcongr
  · rw [hRdeg] at h
    linarith


/-! ## Rigidity of the exact squaring/halving system -/

/-- A complex solution of the exact system `y_{k+1} = y_k^2/ρ_k`,
`y_{φ k} = (y_k + 1)/2` agrees with a positive bounded real solution. -/
lemma conj_rigid (y : ℕ → ℂ) (z : ℕ → ℝ) (ρ : ℕ → ℝ) (φ : ℕ → ℕ)
    (hy1 : ∀ k, y (k + 1) = y k ^ 2 / ρ k) (hz1 : ∀ k, z (k + 1) = z k ^ 2 / ρ k)
    (hy2 : ∀ k, y (φ k) = (y k + 1) / 2) (hz2 : ∀ k, z (φ k) = (z k + 1) / 2)
    (hφ : ∀ k, k ≤ φ k)
    (hzpos : ∀ k, 0 < z k) (hzle : ∀ k, z k ≤ 2) (hρ : ∀ k, ρ k ≠ 0) : y 0 = z 0 := by
  set ζ : ℕ → ℂ := fun k => y k / z k with hζ
  have hz0 : ∀ k, (z k : ℂ) ≠ 0 := fun k => by exact_mod_cast (hzpos k).ne'
  have hζsucc : ∀ k, ζ (k + 1) = ζ k ^ 2 := by
    intro k
    simp only [hζ, hy1, hz1]
    have := hρ k
    have h1 : (ρ k : ℂ) ≠ 0 := by exact_mod_cast this
    push_cast
    field_simp
  have hζpow : ∀ k, ζ k = ζ 0 ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [hζsucc, ih, ← pow_mul, pow_succ]
  have hyk : ∀ k, y k = ζ k * z k := fun k => by
    simp only [hζ]; field_simp [hz0 k]
  have heq : ∀ k, ζ (φ k) * ((z k : ℂ) + 1) = ζ k * z k + 1 := by
    intro k
    have h := hy2 k
    rw [hyk, hyk, hz2] at h
    push_cast at h
    linear_combination 2 * h
  set r := ‖ζ 0‖ with hr
  have hnorm : ∀ k, ‖ζ k‖ = r ^ (2 ^ k) := fun k => by rw [hζpow, norm_pow]
  have hnormeq : ∀ k, ‖ζ (φ k)‖ * (z k + 1) = ‖ζ k * z k + 1‖ := by
    intro k
    rw [← heq, norm_mul]
    congr 1
    have : ((z k : ℂ) + 1) = ((z k + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith [hzpos k])]
  rcases lt_trichotomy r 1 with hlt | hEq | hgt
  · exfalso
    have hr0 : 0 ≤ r := norm_nonneg _
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 5 by norm_num) hlt
    have hk2 : ‖ζ k‖ < 1 / 5 := by
      rw [hnorm]
      exact lt_of_le_of_lt (pow_le_pow_of_le_one hr0 hlt.le (Nat.lt_two_pow_self).le) hk
    have hk3 : ‖ζ (φ k)‖ < 1 / 5 := by
      rw [hnorm]
      refine lt_of_le_of_lt (pow_le_pow_of_le_one hr0 hlt.le ?_) hk
      exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (hφ k))
    have h1 := hnormeq k
    have h2 : ‖ζ k * z k + 1‖ ≥ 1 - ‖ζ k‖ * z k := by
      have := norm_sub_norm_le (1 : ℂ) (-(ζ k * z k))
      simp only [norm_one, norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hzpos k).le] at this
      rw [add_comm] at this
      linarith
    have h3 : ‖ζ k‖ * z k ≤ 2 / 5 := by
      nlinarith [hzle k, hzpos k, norm_nonneg (ζ k)]
    have h4 : ‖ζ (φ k)‖ * (z k + 1) < 3 / 5 := by
      nlinarith [hzle k, hzpos k, norm_nonneg (ζ (φ k))]
    linarith
  · -- unit modulus: equality in the triangle inequality
    have h1 := hnormeq 0
    rw [hnorm, hEq, one_pow, one_mul] at h1
    have hn : ‖ζ 0‖ = 1 := hEq
    set a := (ζ 0).re
    set b := (ζ 0).im
    have hab : a ^ 2 + b ^ 2 = 1 := by
      have := Complex.sq_norm (ζ 0)
      rw [hn, Complex.normSq_apply] at this
      nlinarith
    have hsq : ‖ζ 0 * z 0 + 1‖ ^ 2 = (a * z 0 + 1) ^ 2 + (b * z 0) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [a, b]
      ring
    rw [← h1] at hsq
    have ha : a = 1 := by
      have hz := hzpos 0
      have : 2 * z 0 * (1 - a) = 0 := by nlinarith
      have : 1 - a = 0 := by
        rcases mul_eq_zero.mp this with h | h
        · exfalso; linarith
        · exact h
      linarith
    have hb : b = 0 := by nlinarith
    have hζ1 : ζ 0 = 1 := Complex.ext (by simpa using ha) (by simpa using hb)
    rw [hyk, hζ1, one_mul]
  · exfalso
    have h1 := hnormeq 0
    rw [hnorm] at h1
    have hz := hzpos 0
    have h2 : ‖ζ 0 * z 0 + 1‖ ≤ r * z 0 + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.le, norm_one, ← hr]
    have h3 : r ≤ r ^ (2 ^ φ 0) := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (2 ^ φ 0) := pow_le_pow_right₀ hgt.le (Nat.one_le_two_pow)
    nlinarith

/-- A real algebraic number all of whose complex conjugates coincide with it is rational. -/
lemma rat_of_conj (x : ℝ) (hx : IsIntegral ℚ x)
    (h : ∀ β : ℂ, aeval β (minpoly ℚ x) = 0 → β = (x : ℂ)) :
    x ∈ (algebraMap ℚ ℝ).range := by
  classical
  rw [← minpoly.natDegree_eq_one_iff]
  set μ := minpoly ℚ x
  set μC := μ.map (algebraMap ℚ ℂ)
  have hspl : μC.Splits := IsAlgClosed.splits _
  have hsep : μC.Separable := (minpoly.irreducible hx).separable.map
  have hnd := nodup_roots hsep
  have hall : ∀ β ∈ μC.roots, β = (x : ℂ) := by
    intro β hβ
    apply h
    have hne : μC ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hx)
    rw [mem_roots hne, IsRoot, eval_map, ← aeval_def] at hβ
    exact hβ
  have hcard : Multiset.card μC.roots ≤ 1 := by
    rw [← Multiset.toFinset_card_of_nodup hnd]
    calc μC.roots.toFinset.card ≤ ({(x : ℂ)} : Finset ℂ).card := by
          apply Finset.card_le_card
          intro β hβ
          rw [Multiset.mem_toFinset] at hβ
          simp [hall β hβ]
      _ = 1 := Finset.card_singleton _
  have hdeg : μ.natDegree = Multiset.card μC.roots := by
    rw [← hspl.natDegree_eq_card_roots, natDegree_map]
  have hpos : 0 < μ.natDegree := minpoly.natDegree_pos hx
  omega


/-! ## The sequence `b_n = ⌊2^(2^n) (1 + c/√(n+1))⌋` -/

/-- `E n = 2^(2^n)`. -/
noncomputable def E (n : ℕ) : ℝ := 2 ^ (2 ^ n)

/-- The real profile `v_n = 1 + c/√(n+1)`. -/
noncomputable def v (c : ℝ) (n : ℕ) : ℝ := 1 + c / Real.sqrt ((n : ℝ) + 1)

/-- The sequence `b_n = ⌊2^(2^n) (1 + c/√(n+1))⌋` of the headline theorem. -/
noncomputable def b (c : ℝ) (n : ℕ) : ℤ :=
  ⌊(2 : ℝ) ^ (2 ^ n) * (1 + c / Real.sqrt ((n : ℝ) + 1))⌋

/-- Normalized denominators `w_n = b_n / E_n`. -/
noncomputable def w (c : ℝ) (n : ℕ) : ℝ := b c n / E n

lemma b_eq (c : ℝ) (n : ℕ) : b c n = ⌊E n * v c n⌋ := rfl

lemma E_succ (n : ℕ) : E (n + 1) = E n ^ 2 := by
  simp only [E, pow_succ, pow_mul]

lemma E_cast (n : ℕ) : E n = ((2 ^ 2 ^ n : ℤ) : ℝ) := by simp [E]

lemma two_le_E (n : ℕ) : 2 ≤ E n := by
  unfold E
  calc (2 : ℝ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow

lemma E_pos (n : ℕ) : 0 < E n := by linarith [two_le_E n]

lemma pow_le_E (n : ℕ) : (2 : ℝ) ^ n ≤ E n :=
  pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self).le

lemma nat_succ_le_E (n : ℕ) : (n : ℝ) + 1 ≤ E n := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h' : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  linarith [pow_le_E n]

lemma E_mul_pow_le (m k : ℕ) : E m * 2 ^ k ≤ E (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, E_succ, pow_succ]
    have h2 := two_le_E (m + k)
    nlinarith [E_pos m]

lemma two_mul_E_le (n : ℕ) : 2 * E n ≤ E (n + 1) := by
  have := E_mul_pow_le n 1
  linarith

lemma v_gt_one {c : ℝ} (hc : 0 < c) (n : ℕ) : 1 < v c n := by
  unfold v
  have : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have : 0 < c / Real.sqrt ((n : ℝ) + 1) := div_pos hc this
  linarith

lemma v_le {c : ℝ} (hc : 0 < c) (n : ℕ) : v c n ≤ 1 + c := by
  unfold v
  have : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.one_le_sqrt]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have := div_le_self hc.le this
  linarith

lemma v_four (c : ℝ) (n : ℕ) : v c (4 * n + 3) = (v c n + 1) / 2 := by
  unfold v
  have h : ((4 * n + 3 : ℕ) : ℝ) + 1 = 4 * ((n : ℝ) + 1) := by push_cast; ring
  rw [h, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  field_simp
  ring

lemma v_sq (c : ℝ) (n : ℕ) : ((n : ℝ) + 1) * (v c n - 1) ^ 2 = c ^ 2 := by
  unfold v
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hpos
  have hsq := Real.sq_sqrt hpos.le
  rw [add_sub_cancel_left, div_pow, hsq]
  field_simp

lemma E_le_b {c : ℝ} (hc : 0 < c) (n : ℕ) : E n ≤ b c n := by
  rw [b_eq]
  have h1 : E n ≤ E n * v c n := by
    have := v_gt_one hc n
    nlinarith [E_pos n]
  rw [E_cast] at h1 ⊢
  have : (2 ^ 2 ^ n : ℤ) ≤ ⌊((2 ^ 2 ^ n : ℤ) : ℝ) * v c n⌋ := Int.le_floor.mpr h1
  exact_mod_cast this

lemma b_le (c : ℝ) (n : ℕ) : (b c n : ℝ) ≤ E n * v c n := by
  rw [b_eq]; exact Int.floor_le _

lemma b_gt (c : ℝ) (n : ℕ) : E n * v c n - 1 < b c n := by
  rw [b_eq]; exact Int.sub_one_lt_floor _

lemma b_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : (0 : ℝ) < b c n :=
  lt_of_lt_of_le (E_pos n) (E_le_b hc n)

lemma one_le_w {c : ℝ} (hc : 0 < c) (n : ℕ) : 1 ≤ w c n := by
  unfold w
  rw [le_div_iff₀ (E_pos n)]
  linarith [E_le_b hc n]

lemma w_le_v (c : ℝ) (n : ℕ) : w c n ≤ v c n := by
  unfold w
  rw [div_le_iff₀ (E_pos n)]
  linarith [b_le c n]

lemma v_sub_w_lt (c : ℝ) (n : ℕ) : v c n - w c n < 1 / E n := by
  unfold w
  have hE := E_pos n
  have := b_gt c n
  rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hE]
  linarith

lemma b_eq_w (c : ℝ) (n : ℕ) : (b c n : ℝ) = w c n * E n := by
  unfold w; field_simp [(E_pos n).ne']


/-! ## Tails of the reciprocal series -/

lemma inv_b_le_geom {c : ℝ} (hc : 0 < c) (m k : ℕ) :
    1 / (b c (m + k) : ℝ) ≤ 1 / E m * (1 / 2) ^ k := by
  have h1 : 1 / (b c (m + k) : ℝ) ≤ 1 / E (m + k) :=
    one_div_le_one_div_of_le (E_pos _) (E_le_b hc _)
  have h2 : 1 / E (m + k) ≤ 1 / (E m * 2 ^ k) :=
    one_div_le_one_div_of_le (by have := E_pos m; positivity) (E_mul_pow_le m k)
  calc 1 / (b c (m + k) : ℝ) ≤ 1 / (E m * 2 ^ k) := h1.trans h2
    _ = 1 / E m * (1 / 2) ^ k := by rw [one_div_pow, one_div_mul_one_div]

lemma summable_inv_b {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Summable (fun k => 1 / (b c (m + k) : ℝ)) :=
  Summable.of_nonneg_of_le (fun _ => (one_div_pos.mpr (b_pos hc _)).le)
    (inv_b_le_geom hc m) (summable_geometric_two.mul_left (1 / E m))

/-- The tail `T_n = ∑_{k ≥ n} 1/b_k`. -/
noncomputable def T (c : ℝ) (n : ℕ) : ℝ := ∑' k, 1 / (b c (n + k) : ℝ)

lemma T_succ {c : ℝ} (hc : 0 < c) (n : ℕ) : T c n = 1 / (b c n : ℝ) + T c (n + 1) := by
  unfold T
  rw [(summable_inv_b hc n).tsum_eq_zero_add, add_zero]
  congr 1
  apply tsum_congr
  intro k
  rw [show n + (k + 1) = n + 1 + k by ring]

lemma T_nonneg {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 ≤ T c n :=
  tsum_nonneg fun _ => (one_div_pos.mpr (b_pos hc _)).le

lemma T_le {c : ℝ} (hc : 0 < c) (m : ℕ) : T c m ≤ 2 / E m := by
  unfold T
  calc ∑' k, 1 / (b c (m + k) : ℝ) ≤ ∑' k : ℕ, 1 / E m * (1 / 2) ^ k :=
        Summable.tsum_le_tsum (inv_b_le_geom hc m) (summable_inv_b hc m)
          (summable_geometric_two.mul_left _)
    _ = 2 / E m := by rw [tsum_mul_left, tsum_geometric_two]; ring

lemma inv_b_le_T {c : ℝ} (hc : 0 < c) (n : ℕ) : 1 / (b c n : ℝ) ≤ T c n := by
  rw [T_succ hc n]; linarith [T_nonneg hc (n + 1)]

lemma T_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < T c n :=
  lt_of_lt_of_le (one_div_pos.mpr (b_pos hc n)) (inv_b_le_T hc n)

lemma tsum_eq_T (c : ℝ) : ∑' n, 1 / (b c n : ℝ) = T c 0 := by
  unfold T; simp

/-! ## Integer coordinates under the rationality assumption -/

/-- The integer pair `(C_n, D_n)` with `C_n = D_n T_n`, `D_n = q ∏_{i<n} b_i`, built from a
putative rational value `r0` of the series. -/
noncomputable def CD (c : ℝ) (r0 : ℚ) : ℕ → ℤ × ℤ
  | 0 => (r0.num, r0.den)
  | n + 1 => (b c n * (CD c r0 n).1 - (CD c r0 n).2, b c n * (CD c r0 n).2)

/-- `C_n`. -/
noncomputable def Ci (c : ℝ) (r0 : ℚ) (n : ℕ) : ℤ := (CD c r0 n).1

/-- `D_n`. -/
noncomputable def Di (c : ℝ) (r0 : ℚ) (n : ℕ) : ℤ := (CD c r0 n).2

lemma Ci_succ (c : ℝ) (r0 : ℚ) (n : ℕ) :
    Ci c r0 (n + 1) = b c n * Ci c r0 n - Di c r0 n := rfl

lemma Di_succ (c : ℝ) (r0 : ℚ) (n : ℕ) : Di c r0 (n + 1) = b c n * Di c r0 n := rfl

lemma Di_pos {c : ℝ} (hc : 0 < c) (r0 : ℚ) (n : ℕ) : (0 : ℝ) < Di c r0 n := by
  induction n with
  | zero => simp [Di, CD, r0.den_pos]
  | succ n ih => rw [Di_succ]; push_cast; exact mul_pos (b_pos hc n) ih

lemma Ci_eq {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    (Ci c r0 n : ℝ) = Di c r0 n * T c n := by
  induction n with
  | zero =>
    simp only [Ci, Di, CD]
    rw [← hr0, Rat.cast_def]
    have : (r0.den : ℝ) ≠ 0 := by exact_mod_cast r0.den_ne_zero
    field_simp
    simp
  | succ n ih =>
    rw [Ci_succ, Di_succ]
    push_cast
    rw [ih]
    have hT := T_succ hc n
    have hb := (b_pos hc n).ne'
    rw [hT]
    field_simp
    ring

lemma Ci_pos {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    (0 : ℝ) < Ci c r0 n := by
  rw [Ci_eq hc hr0]; exact mul_pos (Di_pos hc r0 n) (T_pos hc n)

lemma one_le_Ci {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    (1 : ℝ) ≤ Ci c r0 n := by
  have h := Ci_pos hc hr0 n
  have h' : (0 : ℤ) < Ci c r0 n := by exact_mod_cast h
  exact_mod_cast h'

lemma Di_le {c : ℝ} (hc : 0 < c) (r0 : ℚ) (n : ℕ) :
    (Di c r0 n : ℝ) ≤ r0.den * (1 + c) ^ n * E n / 2 := by
  induction n with
  | zero => simp [Di, CD, E]
  | succ n ih =>
    rw [Di_succ]; push_cast
    have h1 : (b c n : ℝ) ≤ (1 + c) * E n := by
      have := b_le c n; have := v_le hc n; nlinarith [E_pos n]
    have h2 := Di_pos hc r0 n
    rw [E_succ]
    calc (b c n : ℝ) * Di c r0 n ≤ ((1 + c) * E n) * (r0.den * (1 + c) ^ n * E n / 2) := by
          apply mul_le_mul h1 ih h2.le (by have := E_pos n; positivity)
      _ = r0.den * (1 + c) ^ (n + 1) * E n ^ 2 / 2 := by ring

lemma Ci_le {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    (Ci c r0 n : ℝ) ≤ r0.den * (1 + c) ^ n := by
  rw [Ci_eq hc hr0]
  have h1 := Di_le hc r0 n
  have h2 := T_le hc n
  have hE := E_pos n
  calc (Di c r0 n : ℝ) * T c n ≤ (r0.den * (1 + c) ^ n * E n / 2) * (2 / E n) :=
        mul_le_mul h1 h2 (T_nonneg hc n) (by positivity)
    _ = r0.den * (1 + c) ^ n := by field_simp

/-- The tail ratios `r_n = C_{n+1}/C_n`. -/
noncomputable def r (c : ℝ) (r0 : ℚ) (n : ℕ) : ℝ := (Ci c r0 (n + 1) : ℝ) / Ci c r0 n

lemma r_pos {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    0 < r c r0 n := div_pos (Ci_pos hc hr0 _) (Ci_pos hc hr0 _)

lemma r_eq_T {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    r c r0 n = b c n * T c (n + 1) / T c n := by
  unfold r
  rw [Ci_eq hc hr0, Ci_eq hc hr0, Di_succ]
  push_cast
  have := (Di_pos hc r0 n).ne'
  have := (T_pos hc n).ne'
  field_simp

lemma r_eq_sub {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    r c r0 n = b c n - 1 / T c n := by
  have hT := T_succ hc n
  have hb := (b_pos hc n).ne'
  have hT0 := (T_pos hc n).ne'
  have h1 : (b c n : ℝ) * T c (n + 1) = b c n * T c n - 1 := by
    rw [hT]; field_simp; ring
  rw [r_eq_T hc hr0, h1]
  field_simp

lemma b_rec {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    (b c (n + 1) : ℝ) = b c n ^ 2 / r c r0 n - b c n + r c r0 (n + 1) := by
  have h1 := r_eq_sub hc hr0 (n + 1)
  have h2 := r_eq_sub hc hr0 n
  have h3 := r_eq_T hc hr0 n
  have hT0 := (T_pos hc n).ne'
  have hT1 := (T_pos hc (n + 1)).ne'
  have hr := (r_pos hc hr0 n).ne'
  have hb := (b_pos hc n).ne'
  -- 1/T(n+1) = b_n / (r_n T_n) and 1/T_n = b_n - r_n
  have e1 : r c r0 n * T c n = b c n * T c (n + 1) := by rw [h3]; field_simp
  have e2 : 1 / T c n = b c n - r c r0 n := by linarith
  have key : 1 / T c (n + 1) = b c n * (b c n - r c r0 n) / r c r0 n := by
    rw [← e2]
    field_simp
    linear_combination e1
  have e3 : (b c n : ℝ) * (b c n - r c r0 n) / r c r0 n = b c n ^ 2 / r c r0 n - b c n := by
    field_simp
  linarith [key]

lemma w_rec {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    w c (n + 1) = w c n ^ 2 / r c r0 n - w c n / E n + r c r0 (n + 1) / E (n + 1) := by
  have h := b_rec hc hr0 n
  unfold w
  rw [h, E_succ]
  have := (E_pos n).ne'
  have := (r_pos hc hr0 n).ne'
  field_simp


/-! ## Eventual bounds -/

lemma E_mono {m n : ℕ} (h : m ≤ n) : E m ≤ E n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have := E_mul_pow_le m k
  have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith [E_pos m]

/-- Smallness conditions holding at all large indices. -/
def Small (c : ℝ) (n : ℕ) : Prop := c / Real.sqrt ((n : ℝ) + 1) ≤ 1 / 1000 ∧ 1000000 ≤ E n

lemma small_eventually (c : ℝ) : ∃ N, ∀ n ≥ N, Small c n := by
  obtain ⟨N0, hN0⟩ := exists_nat_ge ((1000 * c) ^ 2)
  refine ⟨N0 + 999999, fun n hn => ⟨?_, ?_⟩⟩
  · have hn' : (1000 * c) ^ 2 ≤ (n : ℝ) + 1 := by
      have : ((N0 + 999999 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this
      linarith
    have hs : 1000 * c ≤ Real.sqrt ((n : ℝ) + 1) := Real.le_sqrt_of_sq_le hn'
    have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hpos]
    linarith
  · have h1 := nat_succ_le_E n
    have : ((N0 + 999999 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith [Nat.cast_nonneg (α := ℝ) N0]

lemma w_le_of_small {c : ℝ} {n : ℕ} (h : Small c n) : w c n ≤ 1001 / 1000 := by
  have := w_le_v c n
  unfold v at this
  linarith [h.1]

lemma v_le_of_small {c : ℝ} {n : ℕ} (h : Small c n) : v c n ≤ 1001 / 1000 := by
  unfold v; linarith [h.1]

lemma inv_E_le_of_small {c : ℝ} {n : ℕ} (h : Small c n) : 1 / E n ≤ 1 / 1000 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith [h.2])

lemma r_bounds {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h0 : Small c n) (h1 : Small c (n + 1)) :
    99 / 100 ≤ r c r0 n ∧ r c r0 n ≤ 101 / 100 := by
  set e := E n with he
  have he0 : 0 < e := E_pos n
  have he1 : E (n + 1) = e ^ 2 := E_succ n
  have he2 : E (n + 2) = e ^ 4 := by rw [E_succ, he1]; ring
  have hebig : 1000 ≤ e := by linarith [h0.2]
  -- bounds on b_n, b_{n+1}
  have hb0l : e ≤ b c n := E_le_b hc n
  have hb0u : (b c n : ℝ) ≤ 1001 / 1000 * e := by
    have := b_le c n; have := v_le_of_small h0; nlinarith
  have hb1l : e ^ 2 ≤ b c (n + 1) := he1 ▸ E_le_b hc (n + 1)
  have hb1u : (b c (n + 1) : ℝ) ≤ 1001 / 1000 * e ^ 2 := by
    have := b_le c (n + 1); have := v_le_of_small h1; rw [he1] at *; nlinarith
  -- bounds on T_{n+1}
  set t1 := T c (n + 1) with ht1
  have ht1l : 1 / (b c (n + 1) : ℝ) ≤ t1 := inv_b_le_T hc (n + 1)
  have ht1u : t1 ≤ 2 / e ^ 2 := by have := T_le hc (n + 1); rwa [he1] at this
  have ht1u' : t1 ≤ 1 / e ^ 2 + 2 / e ^ 4 := by
    have h := T_succ hc (n + 1)
    have h2 := T_le hc (n + 2)
    rw [he2] at h2
    have h3 : 1 / (b c (n + 1) : ℝ) ≤ 1 / e ^ 2 := one_div_le_one_div_of_le (by positivity) hb1l
    rw [ht1, h]
    linarith
  have hbpos : (0 : ℝ) < b c n := b_pos hc n
  have hr : r c r0 n = (b c n : ℝ) ^ 2 * t1 / (1 + b c n * t1) := by
    rw [r_eq_T hc hr0, T_succ hc n, ← ht1]
    field_simp
  have hX0 : 0 ≤ (b c n : ℝ) * t1 := mul_nonneg hbpos.le (T_nonneg hc _)
  have hX1 : (b c n : ℝ) * t1 ≤ 3 / 1000 := by
    calc (b c n : ℝ) * t1 ≤ (1001 / 1000 * e) * (2 / e ^ 2) :=
          mul_le_mul hb0u ht1u (T_nonneg hc _) (by positivity)
      _ = 2002 / 1000 / e := by field_simp; ring
      _ ≤ 2002 / 1000 / 1000 := by gcongr
      _ ≤ 3 / 1000 := by norm_num
  have hY0 : 1000 / 1001 ≤ (b c n : ℝ) ^ 2 * t1 := by
    have : 1 / (1001 / 1000 * e ^ 2) ≤ t1 :=
      le_trans (one_div_le_one_div_of_le (b_pos hc _) hb1u) ht1l
    calc (1000 / 1001 : ℝ) = e ^ 2 * (1 / (1001 / 1000 * e ^ 2)) := by field_simp
      _ ≤ (b c n : ℝ) ^ 2 * t1 :=
          mul_le_mul (by nlinarith) this (by positivity) (by positivity)
  have hY1 : (b c n : ℝ) ^ 2 * t1 ≤ 1005 / 1000 := by
    calc (b c n : ℝ) ^ 2 * t1 ≤ (1001 / 1000 * e) ^ 2 * (1 / e ^ 2 + 2 / e ^ 4) := by
          apply mul_le_mul _ ht1u' (T_nonneg hc _) (by positivity)
          nlinarith
      _ = (1001 / 1000) ^ 2 * (1 + 2 / e ^ 2) := by field_simp
      _ ≤ (1001 / 1000) ^ 2 * (1 + 2 / 1000 ^ 2) := by
          gcongr
      _ ≤ 1005 / 1000 := by norm_num
  rw [hr]
  constructor
  · rw [le_div_iff₀ (by linarith)]
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- All indices from `n` on satisfy the smallness conditions. -/
def AllSmall (c : ℝ) (n : ℕ) : Prop := ∀ m, n ≤ m → Small c m

lemma AllSmall.mono {c : ℝ} {n m : ℕ} (h : AllSmall c n) (hm : n ≤ m) : AllSmall c m :=
  fun k hk => h k (hm.trans hk)

lemma r_bounds' {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) {m : ℕ} (hm : n ≤ m) :
    99 / 100 ≤ r c r0 m ∧ r c r0 m ≤ 101 / 100 :=
  r_bounds hc hr0 (h m hm) (h (m + 1) (by omega))

/-- The one-step error `e_n = w_{n+1} - w_n^2 / r_n`. -/
lemma e_bound {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) : |w c (n + 1) - w c n ^ 2 / r c r0 n| ≤ 3 / E n := by
  rw [w_rec hc hr0 n]
  have hw := w_le_of_small (h n le_rfl)
  have hw1 := one_le_w hc n
  have hr := r_bounds' hc hr0 h (show n ≤ n + 1 by omega)
  have hE := E_pos n
  have hE1 : E n ≤ E (n + 1) := E_mono (by omega)
  have h1 : w c n / E n ≤ 1001 / 1000 / E n := by gcongr
  have h2 : r c r0 (n + 1) / E (n + 1) ≤ 101 / 100 / E n := by
    calc r c r0 (n + 1) / E (n + 1) ≤ 101 / 100 / E (n + 1) :=
          div_le_div_of_nonneg_right hr.2 (E_pos _).le
      _ ≤ 101 / 100 / E n := by gcongr
  have h3 : 0 ≤ w c n / E n := by positivity
  have h4 : 0 ≤ r c r0 (n + 1) / E (n + 1) := by
    have := E_pos (n + 1); have := hr.1; positivity
  have h5 : 1001 / 1000 / E n + 101 / 100 / E n ≤ 3 / E n := by
    rw [← add_div]; gcongr; norm_num
  rw [abs_le]
  constructor <;> nlinarith


lemma w_bounds' {c : ℝ} (hc : 0 < c) {n : ℕ} (h : AllSmall c n) {m : ℕ} (hm : n ≤ m) :
    1 ≤ w c m ∧ w c m ≤ 1001 / 1000 :=
  ⟨one_le_w hc m, w_le_of_small (h m hm)⟩

lemma e_bound' {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) {m : ℕ} (hm : n ≤ m) :
    |w c (m + 1) - w c m ^ 2 / r c r0 m| ≤ 3 / E n :=
  (e_bound hc hr0 (h.mono hm)).trans (by
    gcongr
    · exact E_pos n
    · exact E_mono hm)

/-! ## The doubling polynomial -/

/-- `B_n = r_{4n+3}^8 r_{4n+4}^4 r_{4n+5}^2 r_{4n+6}`, so that `w_{4n+7} ≈ w_{4n+3}^16 / B_n`. -/
noncomputable def Bq (c : ℝ) (r0 : ℚ) (n : ℕ) : ℝ :=
  r c r0 (4 * n + 3) ^ 8 * r c r0 (4 * n + 4) ^ 4 * r c r0 (4 * n + 5) ^ 2 * r c r0 (4 * n + 6)

/-- The quantity `A(t^2/r_n) - A(t)^16/B_n` with `A(t) = (t+1)/2`: since
`w_{4n+3} ≈ A(w_n)` and `w_{4n+7} ≈ A(w_{n+1})`, it is extremely small at `t = w_n`.
The coefficient `c` has been eliminated. -/
noncomputable def f (c : ℝ) (r0 : ℚ) (n : ℕ) (t : ℝ) : ℝ :=
  (t ^ 2 / r c r0 n + 1) / 2 - ((t + 1) / 2) ^ 16 / Bq c r0 n

lemma prod_pow_bounds {x1 x2 x3 x4 a b : ℝ} (ha : 0 ≤ a)
    (h1 : a ≤ x1 ∧ x1 ≤ b) (h2 : a ≤ x2 ∧ x2 ≤ b) (h3 : a ≤ x3 ∧ x3 ≤ b)
    (h4 : a ≤ x4 ∧ x4 ≤ b) :
    a ^ 15 ≤ x1 ^ 8 * x2 ^ 4 * x3 ^ 2 * x4 ∧ x1 ^ 8 * x2 ^ 4 * x3 ^ 2 * x4 ≤ b ^ 15 := by
  have hx1 : 0 ≤ x1 := ha.trans h1.1
  have hx2 : 0 ≤ x2 := ha.trans h2.1
  have hx3 : 0 ≤ x3 := ha.trans h3.1
  have hx4 : 0 ≤ x4 := ha.trans h4.1
  constructor
  · calc a ^ 15 = a ^ 8 * a ^ 4 * a ^ 2 * a := by ring
      _ ≤ x1 ^ 8 * x2 ^ 4 * x3 ^ 2 * x4 := by gcongr <;> simp_all
  · calc x1 ^ 8 * x2 ^ 4 * x3 ^ 2 * x4 ≤ b ^ 8 * b ^ 4 * b ^ 2 * b := by gcongr <;> simp_all
      _ = b ^ 15 := by ring

lemma Bq_bounds {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) : 85 / 100 ≤ Bq c r0 n ∧ Bq c r0 n ≤ 117 / 100 := by
  have hb := prod_pow_bounds (a := 99 / 100) (b := 101 / 100) (by norm_num)
    (r_bounds' hc hr0 h (show n ≤ 4 * n + 3 by omega))
    (r_bounds' hc hr0 h (show n ≤ 4 * n + 4 by omega))
    (r_bounds' hc hr0 h (show n ≤ 4 * n + 5 by omega))
    (r_bounds' hc hr0 h (show n ≤ 4 * n + 6 by omega))
  unfold Bq
  constructor
  · exact le_trans (by norm_num) hb.1
  · exact le_trans hb.2 (by norm_num)

lemma chain_step {a a' y ρ e δ : ℝ} (ha : |a| ≤ 102 / 100) (hδ : |a - y| ≤ δ)
    (hδ1 : δ ≤ 1 / 2) (hρ : 99 / 100 ≤ ρ) (ha' : a' = a ^ 2 / ρ + e) :
    |a' - y ^ 2 / ρ| ≤ 3 * δ + |e| := by
  have hρ0 : 0 < ρ := by linarith
  have hy : |y| ≤ 102 / 100 + 1 / 2 := by
    have : |y| ≤ |a| + |a - y| := by
      calc |y| = |a - (a - y)| := by ring_nf
        _ ≤ |a| + |a - y| := abs_sub _ _
    linarith
  have hid : a' - y ^ 2 / ρ = (a - y) * (a + y) / ρ + e := by
    rw [ha']; field_simp; ring
  rw [hid]
  have h1 : |(a - y) * (a + y) / ρ| ≤ 3 * δ := by
    rw [abs_div, abs_mul, abs_of_pos hρ0, div_le_iff₀ hρ0]
    have h2 : |a + y| ≤ 102 / 100 + (102 / 100 + 1 / 2) := (abs_add_le _ _).trans (by linarith)
    have h3 : 0 ≤ δ := le_trans (abs_nonneg _) hδ
    calc |a - y| * |a + y| ≤ δ * (102 / 100 + (102 / 100 + 1 / 2)) :=
          mul_le_mul hδ h2 (abs_nonneg _) h3
      _ ≤ 3 * δ * ρ := by nlinarith
  calc |(a - y) * (a + y) / ρ + e| ≤ |(a - y) * (a + y) / ρ| + |e| := abs_add_le _ _
    _ ≤ 3 * δ + |e| := by linarith

/-- The doubling polynomial is extremely small at the normalized denominator. -/
lemma f_w_bound {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) : |f c r0 n (w c n)| ≤ 1000 / E n := by
  set η := 3 / E n with hη
  have hE := E_pos n
  have hEbig : 1000 ≤ E n := by linarith [(h n le_rfl).2]
  have hη0 : 0 ≤ η := by positivity
  have hηs : η ≤ 3 / 1000 := by rw [hη]; gcongr
  set j := 4 * n + 3 with hj
  -- the four-step chain from `j` to `j + 4 = 4 (n+1) + 3`
  set a0 := w c j
  set a1 := w c (j + 1)
  set a2 := w c (j + 2)
  set a3 := w c (j + 3)
  set a4 := w c (j + 4)
  set y1 := a0 ^ 2 / r c r0 j
  set y2 := y1 ^ 2 / r c r0 (j + 1)
  set y3 := y2 ^ 2 / r c r0 (j + 2)
  set y4 := y3 ^ 2 / r c r0 (j + 3)
  have hwa : ∀ k, |w c (j + k)| ≤ 102 / 100 := by
    intro k
    have := w_bounds' hc h (show n ≤ j + k by omega)
    rw [abs_le]; constructor <;> linarith
  have hrj : ∀ k, 99 / 100 ≤ r c r0 (j + k) := fun k =>
    (r_bounds' hc hr0 h (show n ≤ j + k by omega)).1
  have hek : ∀ k, |w c (j + k + 1) - w c (j + k) ^ 2 / r c r0 (j + k)| ≤ η := fun k =>
    e_bound' hc hr0 h (show n ≤ j + k by omega)
  have hd1 : |a1 - y1| ≤ η := by simpa using hek 0
  have hd2 : |a2 - y2| ≤ 3 * η + η := by
    have := chain_step (a := a1) (a' := a2) (y := y1) (ρ := r c r0 (j + 1))
      (e := a2 - a1 ^ 2 / r c r0 (j + 1)) (δ := η) (by simpa using hwa 1) hd1
      (by linarith) (hrj 1) (by ring)
    have h2 := hek 1
    simp only [show j + 1 + 1 = j + 2 by ring] at h2
    linarith
  have hd3 : |a3 - y3| ≤ 3 * (3 * η + η) + η := by
    have := chain_step (a := a2) (a' := a3) (y := y2) (ρ := r c r0 (j + 2))
      (e := a3 - a2 ^ 2 / r c r0 (j + 2)) (δ := 3 * η + η) (hwa 2) hd2
      (by linarith) (hrj 2) (by ring)
    have h2 := hek 2
    simp only [show j + 2 + 1 = j + 3 by ring] at h2
    linarith
  have hd4 : |a4 - y4| ≤ 3 * (3 * (3 * η + η) + η) + η := by
    have := chain_step (a := a3) (a' := a4) (y := y3) (ρ := r c r0 (j + 3))
      (e := a4 - a3 ^ 2 / r c r0 (j + 3)) (δ := 3 * (3 * η + η) + η) (hwa 3) hd3
      (by linarith) (hrj 3) (by ring)
    have h2 := hek 3
    simp only [show j + 3 + 1 = j + 4 by ring] at h2
    linarith
  have hB := Bq_bounds hc hr0 h
  have hy4 : y4 = a0 ^ 16 / Bq c r0 n := by
    have h3 := (r_pos hc hr0 j).ne'
    have h4 := (r_pos hc hr0 (j + 1)).ne'
    have h5 := (r_pos hc hr0 (j + 2)).ne'
    have h6 := (r_pos hc hr0 (j + 3)).ne'
    simp only [y4, y3, y2, y1, Bq, hj] at *
    simp only [show 4 * n + 3 + 1 = 4 * n + 4 by ring, show 4 * n + 3 + 2 = 4 * n + 5 by ring,
      show 4 * n + 3 + 3 = 4 * n + 6 by ring] at *
    field_simp
  -- the profile relations
  have hv7 : v c (j + 4) = (v c (n + 1) + 1) / 2 := by
    rw [show j + 4 = 4 * (n + 1) + 3 by omega, v_four]
  have hv3 : v c j = (v c n + 1) / 2 := by rw [hj, v_four]
  have hθm : ∀ m, n ≤ m → 0 ≤ v c m - w c m ∧ v c m - w c m ≤ 1 / E n := by
    intro m hm
    refine ⟨by linarith [w_le_v c m], ?_⟩
    have h1 := v_sub_w_lt c m
    have h2 : 1 / E m ≤ 1 / E n := one_div_le_one_div_of_le hE (E_mono hm)
    linarith
  have hθn := hθm n le_rfl
  have hθ1 := hθm (n + 1) (by omega)
  have hθ3 := hθm j (by omega)
  have hθ7 := hθm (j + 4) (by omega)
  set δ' := (w c n + 1) / 2 - a0 with hδ'
  have hδ'b : |δ'| ≤ 3 / 2 * (1 / E n) := by
    have : δ' = (v c j - a0) - (v c n - w c n) / 2 := by rw [hδ', hv3]; ring
    rw [this, abs_le]
    constructor <;> linarith [hθn.1, hθn.2, hθ3.1, hθ3.2]
  have hpow : |a0 ^ 16 - (a0 + δ') ^ 16| ≤ |δ'| * 16 * (102 / 100) ^ 15 := by
    have h1 := abs_pow_sub_pow_le a0 (a0 + δ') 16
    have ha0 : |a0| ≤ 102 / 100 := by simpa using hwa 0
    have ha0' : |a0 + δ'| ≤ 102 / 100 := by
      rw [show a0 + δ' = (w c n + 1) / 2 by rw [hδ']; ring]
      have := w_bounds' hc h (le_refl n)
      rw [abs_le]; constructor <;> linarith
    have h2 : max |a0| |a0 + δ'| ^ (16 - 1) ≤ (102 / 100) ^ 15 := by
      apply pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le ha0 ha0')
    rw [show a0 - (a0 + δ') = -δ' by ring, abs_neg] at h1
    calc |a0 ^ 16 - (a0 + δ') ^ 16| ≤ |δ'| * 16 * max |a0| |a0 + δ'| ^ (16 - 1) := by
          exact_mod_cast h1
      _ ≤ |δ'| * 16 * (102 / 100) ^ 15 := by gcongr
  have hBpos : 0 < Bq c r0 n := by linarith
  have hpowB : |(a0 ^ 16 - (a0 + δ') ^ 16) / Bq c r0 n| ≤ 40 * (1 / E n) := by
    rw [abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos]
    have : (102 / 100 : ℝ) ^ 15 ≤ 135 / 100 := by norm_num
    have h1 : 0 ≤ 1 / E n := by positivity
    calc |a0 ^ 16 - (a0 + δ') ^ 16| ≤ |δ'| * 16 * (102 / 100) ^ 15 := hpow
      _ ≤ (3 / 2 * (1 / E n)) * 16 * (135 / 100) := by
          gcongr
      _ ≤ 40 * (1 / E n) * Bq c r0 n := by nlinarith
  -- the error `e_n`
  set e := w c (n + 1) - w c n ^ 2 / r c r0 n with he
  have heb : |e| ≤ η := e_bound' hc hr0 h le_rfl
  have hkey : f c r0 n (w c n) = (a0 ^ 16 - (a0 + δ') ^ 16) / Bq c r0 n + (a4 - y4)
      + (v c (j + 4) - a4) - (v c (n + 1) - w c (n + 1)) / 2 - e / 2 := by
    rw [hy4, hv7]
    simp only [f, he]
    rw [show a0 + δ' = (w c n + 1) / 2 by rw [hδ']; ring]
    have := (r_pos hc hr0 n).ne'
    field_simp
    ring
  rw [hkey]
  have hfin : (1000 : ℝ) / E n = 1000 * (1 / E n) := by ring
  have hηE : η = 3 * (1 / E n) := by rw [hη]; ring
  rw [hfin]
  rw [hηE] at hd4 heb
  have h0 : 0 ≤ 1 / E n := by positivity
  rw [abs_le] at hd4 heb hpowB ⊢
  constructor <;> nlinarith [hθ1.1, hθ1.2, hθ7.1, hθ7.2]


/-! ## The root of the doubling polynomial near `w_n` -/

lemma geom_bounds {u v m M : ℝ} (hm : 0 ≤ m) (hu : m ≤ u ∧ u ≤ M) (hv : m ≤ v ∧ v ≤ M) :
    16 * m ^ 15 ≤ ∑ i ∈ Finset.range 16, u ^ i * v ^ (16 - 1 - i) ∧
      ∑ i ∈ Finset.range 16, u ^ i * v ^ (16 - 1 - i) ≤ 16 * M ^ 15 := by
  have hu0 : 0 ≤ u := hm.trans hu.1
  have hv0 : 0 ≤ v := hm.trans hv.1
  constructor
  · have : ∀ i ∈ Finset.range 16, m ^ 15 ≤ u ^ i * v ^ (16 - 1 - i) := by
      intro i hi
      rw [Finset.mem_range] at hi
      calc m ^ 15 = m ^ i * m ^ (16 - 1 - i) := by rw [← pow_add]; congr 1; omega
        _ ≤ u ^ i * v ^ (16 - 1 - i) :=
            mul_le_mul (pow_le_pow_left₀ hm hu.1 _) (pow_le_pow_left₀ hm hv.1 _)
              (by positivity) (by positivity)
    have h := Finset.card_nsmul_le_sum _ _ _ this
    simpa using h
  · have : ∀ i ∈ Finset.range 16, u ^ i * v ^ (16 - 1 - i) ≤ M ^ 15 := by
      intro i hi
      rw [Finset.mem_range] at hi
      calc u ^ i * v ^ (16 - 1 - i) ≤ M ^ i * M ^ (16 - 1 - i) :=
            mul_le_mul (pow_le_pow_left₀ hu0 hu.2 _) (pow_le_pow_left₀ hv0 hv.2 _)
              (by positivity) (pow_nonneg (hu0.trans hu.2) _)
        _ = M ^ 15 := by rw [← pow_add]; congr 1; omega
    have h := Finset.sum_le_card_nsmul _ _ _ this
    simpa using h

lemma f_sub (c : ℝ) (r0 : ℚ) (n : ℕ) (x y : ℝ) (hr : r c r0 n ≠ 0) (hB : Bq c r0 n ≠ 0) :
    f c r0 n x - f c r0 n y = (x - y) * ((x + y) / (2 * r c r0 n) -
      (∑ i ∈ Finset.range 16, ((x + 1) / 2) ^ i * ((y + 1) / 2) ^ (16 - 1 - i)) /
        (2 * Bq c r0 n)) := by
  have hg := geom_sum₂_mul ((x + 1) / 2) ((y + 1) / 2) 16
  unfold f
  have : (x ^ 2 / r c r0 n + 1) / 2 - ((x + 1) / 2) ^ 16 / Bq c r0 n -
      ((y ^ 2 / r c r0 n + 1) / 2 - ((y + 1) / 2) ^ 16 / Bq c r0 n) =
      (x ^ 2 - y ^ 2) / (2 * r c r0 n) - (((x + 1) / 2) ^ 16 - ((y + 1) / 2) ^ 16) / Bq c r0 n := by
    field_simp; ring
  rw [this, ← hg]
  field_simp
  ring

/-- `f_n` is strictly decreasing, with slope at most `-2`, on `[0.94, 1.06]`. -/
lemma f_anti {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) {x y : ℝ} (hx : 94 / 100 ≤ x ∧ x ≤ 106 / 100)
    (hy : 94 / 100 ≤ y ∧ y ≤ 106 / 100) (hxy : y ≤ x) :
    2 * (x - y) ≤ f c r0 n y - f c r0 n x := by
  have hr := r_bounds' hc hr0 h le_rfl
  have hB := Bq_bounds hc hr0 h
  have hr0' : r c r0 n ≠ 0 := by linarith
  have hB0 : Bq c r0 n ≠ 0 := by linarith
  have hS := geom_bounds (u := (x + 1) / 2) (v := (y + 1) / 2) (m := 97 / 100) (M := 103 / 100)
    (by norm_num) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [show f c r0 n y - f c r0 n x = -(f c r0 n x - f c r0 n y) by ring, f_sub c r0 n x y hr0' hB0]
  set S := ∑ i ∈ Finset.range 16, ((x + 1) / 2) ^ i * ((y + 1) / 2) ^ (16 - 1 - i)
  have h1 : (x + y) / (2 * r c r0 n) ≤ 212 / 198 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h97 : (16 : ℝ) * (97 / 100) ^ 15 ≥ 10 := by norm_num
  have h2 : 10 / (2 * (117 / 100)) ≤ S / (2 * Bq c r0 n) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have h3 : (x + y) / (2 * r c r0 n) - S / (2 * Bq c r0 n) ≤ -2 := by
    have : (10 : ℝ) / (2 * (117 / 100)) ≥ 4 := by norm_num
    have : (212 : ℝ) / 198 ≤ 2 := by norm_num
    linarith
  nlinarith

/-- A Lipschitz bound for `f_n` on `[0, 1.06]`. -/
lemma f_lip {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 106 / 100)
    (hy : 0 ≤ y ∧ y ≤ 106 / 100) :
    |f c r0 n x - f c r0 n y| ≤ 20 * |x - y| := by
  have hr := r_bounds' hc hr0 h le_rfl
  have hB := Bq_bounds hc hr0 h
  have hr0' : r c r0 n ≠ 0 := by linarith
  have hB0 : Bq c r0 n ≠ 0 := by linarith
  have hS := geom_bounds (u := (x + 1) / 2) (v := (y + 1) / 2) (m := 0) (M := 103 / 100)
    (le_refl _) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  rw [f_sub c r0 n x y hr0' hB0, abs_mul, mul_comm]
  gcongr
  set S := ∑ i ∈ Finset.range 16, ((x + 1) / 2) ^ i * ((y + 1) / 2) ^ (16 - 1 - i)
  have h1 : 0 ≤ (x + y) / (2 * r c r0 n) := by
    apply div_nonneg (by linarith) (by linarith)
  have h1' : (x + y) / (2 * r c r0 n) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h103 : (16 : ℝ) * (103 / 100) ^ 15 ≤ 25 := by norm_num
  have h2 : 0 ≤ S / (2 * Bq c r0 n) := by
    apply div_nonneg (by linarith [hS.1]) (by linarith)
  have h2' : S / (2 * Bq c r0 n) ≤ 15 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  rw [abs_le]; constructor <;> linarith

lemma f_continuous (c : ℝ) (r0 : ℚ) (n : ℕ) : Continuous (f c r0 n) := by
  unfold f; fun_prop

/-- Existence of a real root of `f_n` extremely close to `w_n`. -/
lemma root_exists {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) : ∃ z, |z - w c n| ≤ 500 / E n ∧ f c r0 n z = 0 := by
  have hfw := f_w_bound hc hr0 h
  have hE : 1000000 ≤ E n := (h n le_rfl).2
  have hE0 := E_pos n
  have hsmall : 1000 / E n ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ hE0 (by norm_num)]; linarith
  have hw := w_bounds' hc h (le_refl n)
  set x0 := w c n
  have hab : x0 - 1 / 20 ≤ x0 + 1 / 20 := by linarith
  have hfa : f c r0 n (x0 + 1 / 20) ≤ f c r0 n x0 - 1 / 10 := by
    have := f_anti hc hr0 h (x := x0 + 1 / 20) (y := x0) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  have hfb : f c r0 n x0 + 1 / 10 ≤ f c r0 n (x0 - 1 / 20) := by
    have := f_anti hc hr0 h (x := x0) (y := x0 - 1 / 20) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  rw [abs_le] at hfw
  have h0 : (0 : ℝ) ∈ Set.Icc (f c r0 n (x0 + 1 / 20)) (f c r0 n (x0 - 1 / 20)) :=
    ⟨by linarith, by linarith⟩
  obtain ⟨z, hzI, hz⟩ := intermediate_value_Icc' hab (f_continuous c r0 n).continuousOn h0
  refine ⟨z, ?_, hz⟩
  have h5 : 500 / E n = (1000 / E n) / 2 := by ring
  have h6 : 0 ≤ 1000 / E n := by positivity
  rcases le_total x0 z with hle | hle
  · have := f_anti hc hr0 h (x := z) (y := x0) ⟨by linarith [hzI.1], by linarith [hzI.2]⟩
      ⟨by linarith, by linarith⟩ hle
    rw [hz] at this
    rw [abs_le]
    constructor <;> linarith
  · have := f_anti hc hr0 h (x := x0) (y := z) ⟨by linarith, by linarith⟩
      ⟨by linarith [hzI.1], by linarith [hzI.2]⟩ hle
    rw [hz] at this
    rw [abs_le]
    constructor <;> linarith

lemma root_unique {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) {z z' : ℝ} (hz : 94 / 100 ≤ z ∧ z ≤ 106 / 100)
    (hz' : 94 / 100 ≤ z' ∧ z' ≤ 106 / 100) (hfz : f c r0 n z = 0) (hfz' : f c r0 n z' = 0) :
    z = z' := by
  rcases le_total z z' with hle | hle
  · have := f_anti hc hr0 h hz' hz hle; rw [hfz, hfz'] at this; linarith
  · have := f_anti hc hr0 h hz hz' hle; rw [hfz, hfz'] at this; linarith


/-! ## Integer polynomials -/

/-- Numerator of `B_n`: `C_{4n+4}^4 C_{4n+5}^2 C_{4n+6} C_{4n+7}`. -/
noncomputable def Bn (c : ℝ) (r0 : ℚ) (n : ℕ) : ℤ :=
  Ci c r0 (4 * n + 4) ^ 4 * Ci c r0 (4 * n + 5) ^ 2 * Ci c r0 (4 * n + 6) * Ci c r0 (4 * n + 7)

/-- Denominator of `B_n`: `C_{4n+3}^8`. -/
noncomputable def Bd (c : ℝ) (r0 : ℚ) (n : ℕ) : ℤ := Ci c r0 (4 * n + 3) ^ 8

/-- The integer polynomial `2^16 C_{n+1} Bn_n f_n`. -/
noncomputable def G (c : ℝ) (r0 : ℚ) (n : ℕ) : ℤ[X] :=
  C (2 ^ 15 * Bn c r0 n) * (C (Ci c r0 n) * X ^ 2 + C (Ci c r0 (n + 1))) -
    C (Ci c r0 (n + 1) * Bd c r0 n) * (X + 1) ^ 16

/-- The integer polynomial `C_{n+1}^16 G_{n+1}(C_n t^2 / C_{n+1})`. -/
noncomputable def Ψ (c : ℝ) (r0 : ℚ) (n : ℕ) : ℤ[X] :=
  C (2 ^ 15 * Bn c r0 (n + 1)) * (C (Ci c r0 n ^ 2 * Ci c r0 (n + 1) ^ 15) * X ^ 4 +
      C (Ci c r0 (n + 2) * Ci c r0 (n + 1) ^ 16)) -
    C (Ci c r0 (n + 2) * Bd c r0 (n + 1)) * (C (Ci c r0 n) * X ^ 2 + C (Ci c r0 (n + 1))) ^ 16

/-- The integer polynomial `C_{n+1}^2 ((n+1)(t-1)^2 - (n+2)(t^2/r_n - 1)^2)`. -/
noncomputable def Ξ (c : ℝ) (r0 : ℚ) (n : ℕ) : ℤ[X] :=
  C (((n : ℤ) + 1) * Ci c r0 (n + 1) ^ 2) * (X - 1) ^ 2 -
    C ((n : ℤ) + 2) * (C (Ci c r0 n) * X ^ 2 - C (Ci c r0 (n + 1))) ^ 2

lemma Bn_pos {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    (0 : ℝ) < Bn c r0 n := by
  unfold Bn; push_cast
  have := Ci_pos hc hr0 (4 * n + 4)
  have := Ci_pos hc hr0 (4 * n + 5)
  have := Ci_pos hc hr0 (4 * n + 6)
  have := Ci_pos hc hr0 (4 * n + 7)
  positivity

lemma Bd_pos {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    (0 : ℝ) < Bd c r0 n := by
  unfold Bd; push_cast
  have := Ci_pos hc hr0 (4 * n + 3)
  positivity

lemma Bq_eq {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    Bq c r0 n = (Bn c r0 n : ℝ) / Bd c r0 n := by
  unfold Bq r Bn Bd
  push_cast
  simp only [show 4 * n + 3 + 1 = 4 * n + 4 by ring, show 4 * n + 4 + 1 = 4 * n + 5 by ring,
    show 4 * n + 5 + 1 = 4 * n + 6 by ring, show 4 * n + 6 + 1 = 4 * n + 7 by ring]
  have h3 := (Ci_pos hc hr0 (4 * n + 3)).ne'
  have h4 := (Ci_pos hc hr0 (4 * n + 4)).ne'
  have h5 := (Ci_pos hc hr0 (4 * n + 5)).ne'
  have h6 := (Ci_pos hc hr0 (4 * n + 6)).ne'
  field_simp

lemma aeval_G {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) (t : ℝ) :
    aeval t (G c r0 n) = 2 ^ 16 * Ci c r0 (n + 1) * Bn c r0 n * f c r0 n t := by
  simp only [G, f, Bq_eq hc hr0, r, map_sub, map_mul, map_add, map_pow, aeval_X,
    eq_intCast, map_one, map_intCast, map_ofNat]
  have h0 := (Ci_pos hc hr0 n).ne'
  have h1 := (Ci_pos hc hr0 (n + 1)).ne'
  have h2 := (Bn_pos hc hr0 n).ne'
  have h3 := (Bd_pos hc hr0 n).ne'
  field_simp

lemma aeval_G_complex (c : ℝ) (r0 : ℚ) (n : ℕ) (a : ℂ) :
    aeval a (G c r0 n) = 2 ^ 15 * (Bn c r0 n : ℂ) * ((Ci c r0 n : ℂ) * a ^ 2 + Ci c r0 (n + 1)) -
      (Ci c r0 (n + 1) : ℂ) * (Bd c r0 n : ℂ) * (a + 1) ^ 16 := by
  simp only [G, map_sub, map_mul, map_add, map_pow, aeval_X,
    eq_intCast, map_one, map_intCast, map_ofNat]

lemma G_natDegree_lc {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    (G c r0 n).natDegree = 16 ∧ (G c r0 n).leadingCoeff = -(Ci c r0 (n + 1) * Bd c r0 n) := by
  have hδ : Ci c r0 (n + 1) * Bd c r0 n ≠ 0 := by
    have h := mul_pos (Ci_pos hc hr0 (n + 1)) (Bd_pos hc hr0 n)
    have : (0 : ℤ) < Ci c r0 (n + 1) * Bd c r0 n := by exact_mod_cast h
    exact this.ne'
  have hX1 : (X + 1 : ℤ[X]) = X + C 1 := by simp
  have hq : (C (Ci c r0 (n + 1) * Bd c r0 n) * (X + 1 : ℤ[X]) ^ 16).natDegree = 16 := by
    rw [natDegree_C_mul hδ, natDegree_pow, hX1, natDegree_X_add_C]
  have hqlc : (C (Ci c r0 (n + 1) * Bd c r0 n) * (X + 1 : ℤ[X]) ^ 16).leadingCoeff =
      Ci c r0 (n + 1) * Bd c r0 n := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, hX1,
      leadingCoeff_X_add_C, one_pow, mul_one]
  have hp : (C (2 ^ 15 * Bn c r0 n) * (C (Ci c r0 n) * X ^ 2 + C (Ci c r0 (n + 1)))).natDegree
      ≤ 2 := by
    compute_degree
  have hlt : (C (2 ^ 15 * Bn c r0 n) * (C (Ci c r0 n) * X ^ 2 + C (Ci c r0 (n + 1)))).natDegree <
      (C (Ci c r0 (n + 1) * Bd c r0 n) * (X + 1 : ℤ[X]) ^ 16).natDegree := by
    rw [hq]; omega
  constructor
  · unfold G
    rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hq]
  · unfold G
    rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree hlt), hqlc]

lemma G_ne_zero {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    G c r0 n ≠ 0 := by
  intro h
  have := (G_natDegree_lc hc hr0 n).1
  rw [h, natDegree_zero] at this
  omega


lemma norm_intCast_of_nonneg {x : ℤ} (hx : (0 : ℝ) ≤ x) : ‖(x : ℂ)‖ = (x : ℝ) := by
  rw [Complex.norm_intCast, abs_of_nonneg hx]

/-- All complex roots of `G_n` lie in the disc of radius `9`. -/
lemma G_roots_le {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) (a : ℂ) (ha : aeval a (G c r0 n) = 0) : ‖a‖ ≤ 9 := by
  rw [aeval_G_complex] at ha
  by_contra hs
  rw [not_le] at hs
  set s := ‖a‖ with hsdef
  have hC0 := Ci_pos hc hr0 n
  have hC1 := Ci_pos hc hr0 (n + 1)
  have hBn := Bn_pos hc hr0 n
  have hBd := Bd_pos hc hr0 n
  have e : (Ci c r0 (n + 1) : ℂ) * (Bd c r0 n : ℂ) * (a + 1) ^ 16 =
      2 ^ 15 * (Bn c r0 n : ℂ) * ((Ci c r0 n : ℂ) * a ^ 2 + Ci c r0 (n + 1)) := by
    linear_combination -ha
  have hL : ‖(Ci c r0 (n + 1) : ℂ) * (Bd c r0 n : ℂ) * (a + 1) ^ 16‖ =
      (Ci c r0 (n + 1) : ℝ) * Bd c r0 n * ‖a + 1‖ ^ 16 := by
    rw [norm_mul, norm_mul, norm_pow, norm_intCast_of_nonneg hC1.le,
      norm_intCast_of_nonneg hBd.le]
  have hR : ‖2 ^ 15 * (Bn c r0 n : ℂ) * ((Ci c r0 n : ℂ) * a ^ 2 + Ci c r0 (n + 1))‖ ≤
      2 ^ 15 * (Bn c r0 n : ℝ) * ((Ci c r0 n : ℝ) * s ^ 2 + Ci c r0 (n + 1)) := by
    rw [norm_mul, norm_mul, norm_intCast_of_nonneg hBn.le]
    have : ‖(2 : ℂ) ^ 15‖ = 2 ^ 15 := by simp
    rw [this]
    gcongr
    calc ‖(Ci c r0 n : ℂ) * a ^ 2 + Ci c r0 (n + 1)‖ ≤
        ‖(Ci c r0 n : ℂ) * a ^ 2‖ + ‖(Ci c r0 (n + 1) : ℂ)‖ := norm_add_le _ _
      _ = (Ci c r0 n : ℝ) * s ^ 2 + Ci c r0 (n + 1) := by
          rw [norm_mul, norm_pow, norm_intCast_of_nonneg hC0.le,
            norm_intCast_of_nonneg hC1.le]
  have hu : s - 1 ≤ ‖a + 1‖ := by
    have : ‖a‖ ≤ ‖a + 1‖ + ‖(1 : ℂ)‖ := by
      calc ‖a‖ = ‖(a + 1) - 1‖ := by ring_nf
        _ ≤ ‖a + 1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    rw [norm_one] at this
    linarith
  set u := s - 1 with hudef
  have hu8 : 8 ≤ u := by linarith
  have hineq : (Ci c r0 (n + 1) : ℝ) * Bd c r0 n * u ^ 16 ≤
      2 ^ 15 * (Bn c r0 n : ℝ) * ((Ci c r0 n : ℝ) * s ^ 2 + Ci c r0 (n + 1)) := by
    rw [← e] at hR
    rw [hL] at hR
    calc (Ci c r0 (n + 1) : ℝ) * Bd c r0 n * u ^ 16 ≤
        (Ci c r0 (n + 1) : ℝ) * Bd c r0 n * ‖a + 1‖ ^ 16 := by
          gcongr
      _ ≤ _ := hR
  -- ratio bounds
  have hBq := Bq_bounds hc hr0 h
  rw [Bq_eq hc hr0] at hBq
  have hBnle : (Bn c r0 n : ℝ) ≤ 117 / 100 * Bd c r0 n := by
    have := hBq.2; rw [div_le_iff₀ hBd] at this; linarith
  have hrn := r_bounds' hc hr0 h (le_refl n)
  unfold r at hrn
  have hC0le : (Ci c r0 n : ℝ) ≤ 100 / 99 * Ci c r0 (n + 1) := by
    have := hrn.1; rw [le_div_iff₀ hC0] at this; linarith
  have hs1 : 1 ≤ s ^ 2 := by nlinarith
  have hstep : 2 ^ 15 * (Bn c r0 n : ℝ) * ((Ci c r0 n : ℝ) * s ^ 2 + Ci c r0 (n + 1)) ≤
      2 ^ 15 * (117 / 100 * Bd c r0 n) * ((100 / 99 * Ci c r0 (n + 1)) * s ^ 2 +
        Ci c r0 (n + 1) * s ^ 2) := by
    gcongr
    nlinarith
  have hK : 0 < (Ci c r0 (n + 1) : ℝ) * Bd c r0 n := mul_pos hC1 hBd
  have h1 : u ^ 16 ≤ 2 ^ 15 * (117 / 100) * (100 / 99 + 1) * s ^ 2 := by
    have := hineq.trans hstep
    have h2 : 2 ^ 15 * (117 / 100 * (Bd c r0 n : ℝ)) * ((100 / 99 * Ci c r0 (n + 1)) * s ^ 2 +
        Ci c r0 (n + 1) * s ^ 2) =
        ((Ci c r0 (n + 1) : ℝ) * Bd c r0 n) * (2 ^ 15 * (117 / 100) * (100 / 99 + 1) * s ^ 2) := by
      ring
    rw [h2] at this
    exact le_of_mul_le_mul_left this hK
  have h3 : s ^ 2 ≤ 81 / 64 * u ^ 2 := by nlinarith
  have h4 : (8 : ℝ) ^ 14 * u ^ 2 ≤ u ^ 16 := by
    have : (8 : ℝ) ^ 14 ≤ u ^ 14 := pow_le_pow_left₀ (by norm_num) hu8 14
    calc (8 : ℝ) ^ 14 * u ^ 2 ≤ u ^ 14 * u ^ 2 := by gcongr
      _ = u ^ 16 := by ring
  have hu2 : 0 < u ^ 2 := by positivity
  nlinarith

/-- A uniform bound for the coordinates used at stage `n`. -/
noncomputable def Λ (c : ℝ) (r0 : ℚ) (n : ℕ) : ℝ := r0.den * (1 + c) ^ (4 * n + 11)

lemma one_le_Λ {c : ℝ} (hc : 0 < c) (r0 : ℚ) (n : ℕ) : 1 ≤ Λ c r0 n := by
  unfold Λ
  have h1 : (1 : ℝ) ≤ r0.den := by exact_mod_cast r0.den_pos
  have h2 : (1 : ℝ) ≤ (1 + c) ^ (4 * n + 11) := one_le_pow₀ (by linarith)
  nlinarith

lemma Ci_le_Λ {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n j : ℕ}
    (hj : j ≤ 4 * n + 11) : (Ci c r0 j : ℝ) ≤ Λ c r0 n := by
  refine (Ci_le hc hr0 j).trans ?_
  unfold Λ
  gcongr
  linarith

lemma aeval_Ψ {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) (t : ℝ) :
    aeval t (Ψ c r0 n) = (Ci c r0 (n + 1) : ℝ) ^ 16 * (2 ^ 16 * Ci c r0 (n + 2) * Bn c r0 (n + 1))
      * f c r0 (n + 1) (t ^ 2 / r c r0 n) := by
  have hG := aeval_G hc hr0 (n + 1) (t ^ 2 / r c r0 n)
  rw [show n + 1 + 1 = n + 2 by ring] at hG
  rw [show (Ci c r0 (n + 1) : ℝ) ^ 16 * (2 ^ 16 * Ci c r0 (n + 2) * Bn c r0 (n + 1)) *
      f c r0 (n + 1) (t ^ 2 / r c r0 n) = (Ci c r0 (n + 1) : ℝ) ^ 16 *
      (2 ^ 16 * Ci c r0 (n + 2) * Bn c r0 (n + 1) * f c r0 (n + 1) (t ^ 2 / r c r0 n)) by ring,
    ← hG]
  simp only [Ψ, G, r, map_sub, map_mul, map_add, map_pow, aeval_X,
    eq_intCast, map_one, map_intCast, map_ofNat]
  rw [show n + 1 + 1 = n + 2 by ring]
  have h0 := (Ci_pos hc hr0 n).ne'
  have h1 := (Ci_pos hc hr0 (n + 1)).ne'
  field_simp

lemma Ψ_natDegree (c : ℝ) (r0 : ℚ) (n : ℕ) : (Ψ c r0 n).natDegree ≤ 32 := by
  unfold Ψ
  compute_degree

lemma aeval_Ψ_complex (c : ℝ) (r0 : ℚ) (n : ℕ) (a : ℂ) :
    aeval a (Ψ c r0 n) = 2 ^ 15 * (Bn c r0 (n + 1) : ℂ) *
        ((Ci c r0 n : ℂ) ^ 2 * (Ci c r0 (n + 1) : ℂ) ^ 15 * a ^ 4 +
          (Ci c r0 (n + 2) : ℂ) * (Ci c r0 (n + 1) : ℂ) ^ 16) -
      (Ci c r0 (n + 2) : ℂ) * (Bd c r0 (n + 1) : ℂ) *
        ((Ci c r0 n : ℂ) * a ^ 2 + Ci c r0 (n + 1)) ^ 16 := by
  simp only [Ψ, map_sub, map_mul, map_add, map_pow, aeval_X,
    eq_intCast, map_intCast, map_ofNat]

lemma norm_Ci_le {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n j : ℕ}
    (hj : j ≤ 4 * n + 11) : ‖(Ci c r0 j : ℂ)‖ ≤ Λ c r0 n := by
  rw [norm_intCast_of_nonneg (Ci_pos hc hr0 j).le]; exact Ci_le_Λ hc hr0 hj

/-- The constant in the bound for `Ψ_n` on the disc of radius `9`. -/
def KΨ : ℝ := 2 ^ 15 * (9 ^ 4 + 1) + 82 ^ 16

lemma Ψ_bound {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) (a : ℂ)
    (ha : ‖a‖ ≤ 9) : ‖aeval a (Ψ c r0 n)‖ ≤ KΨ * Λ c r0 n ^ 25 := by
  rw [aeval_Ψ_complex]
  set L := Λ c r0 n
  have hL1 := one_le_Λ hc r0 n
  have hn : ∀ j, j ≤ 4 * n + 11 → ‖(Ci c r0 j : ℂ)‖ ≤ L := fun j hj => norm_Ci_le hc hr0 hj
  have hBn : ‖(Bn c r0 (n + 1) : ℂ)‖ ≤ L ^ 8 := by
    unfold Bn; push_cast
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 := hn (4 * (n + 1) + 4) (by omega)
    have h2 := hn (4 * (n + 1) + 5) (by omega)
    have h3 := hn (4 * (n + 1) + 6) (by omega)
    have h4 := hn (4 * (n + 1) + 7) (by omega)
    calc _ ≤ L ^ 4 * L ^ 2 * L * L := by gcongr
      _ = L ^ 8 := by ring
  have hBd : ‖(Bd c r0 (n + 1) : ℂ)‖ ≤ L ^ 8 := by
    unfold Bd; push_cast
    rw [norm_pow]
    have h1 := hn (4 * (n + 1) + 3) (by omega)
    gcongr
  have h0 := hn n (by omega)
  have h1 := hn (n + 1) (by omega)
  have h2 := hn (n + 2) (by omega)
  have ha4 : ‖a‖ ^ 4 ≤ 9 ^ 4 := by gcongr
  have ha2 : ‖a‖ ^ 2 ≤ 9 ^ 2 := by gcongr
  calc _ ≤ ‖2 ^ 15 * (Bn c r0 (n + 1) : ℂ) *
        ((Ci c r0 n : ℂ) ^ 2 * (Ci c r0 (n + 1) : ℂ) ^ 15 * a ^ 4 +
          (Ci c r0 (n + 2) : ℂ) * (Ci c r0 (n + 1) : ℂ) ^ 16)‖ +
      ‖(Ci c r0 (n + 2) : ℂ) * (Bd c r0 (n + 1) : ℂ) *
        ((Ci c r0 n : ℂ) * a ^ 2 + Ci c r0 (n + 1)) ^ 16‖ := norm_sub_le _ _
    _ ≤ 2 ^ 15 * L ^ 8 * (L ^ 2 * L ^ 15 * 9 ^ 4 + L * L ^ 16) +
        L * L ^ 8 * (L * 9 ^ 2 + L) ^ 16 := by
      gcongr
      · rw [norm_mul, norm_mul]
        have : ‖(2 : ℂ) ^ 15‖ = 2 ^ 15 := by simp
        rw [this]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
        gcongr
      · rw [norm_mul, norm_mul, norm_pow]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow]
        gcongr
    _ = KΨ * L ^ 25 := by unfold KΨ; ring

lemma aeval_Ξ {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) (t : ℝ) :
    aeval t (Ξ c r0 n) = (Ci c r0 (n + 1) : ℝ) ^ 2 * (((n : ℝ) + 1) * (t - 1) ^ 2 -
      ((n : ℝ) + 2) * (t ^ 2 / r c r0 n - 1) ^ 2) := by
  simp only [Ξ, r, map_sub, map_mul, map_add, map_pow, aeval_X,
    eq_intCast, map_one, map_intCast, map_ofNat, map_natCast]
  have h0 := (Ci_pos hc hr0 n).ne'
  have h1 := (Ci_pos hc hr0 (n + 1)).ne'
  field_simp

lemma Ξ_natDegree (c : ℝ) (r0 : ℚ) (n : ℕ) : (Ξ c r0 n).natDegree ≤ 4 := by
  unfold Ξ
  compute_degree

/-- The constant in the bound for `Ξ_n` on the disc of radius `9`. -/
def KΞ : ℝ := 100 + 82 ^ 2

lemma Ξ_bound {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) (a : ℂ)
    (ha : ‖a‖ ≤ 9) : ‖aeval a (Ξ c r0 n)‖ ≤ ((n : ℝ) + 2) * KΞ * Λ c r0 n ^ 2 := by
  have hform : aeval a (Ξ c r0 n) = (((n : ℝ) + 1 : ℝ) : ℂ) * (Ci c r0 (n + 1) : ℂ) ^ 2 *
      (a - 1) ^ 2 - (((n : ℝ) + 2 : ℝ) : ℂ) * ((Ci c r0 n : ℂ) * a ^ 2 - Ci c r0 (n + 1)) ^ 2 := by
    simp only [Ξ, map_sub, map_mul, map_add, map_pow, aeval_X,
      eq_intCast, map_one, map_intCast, map_ofNat, map_natCast]
    push_cast
    ring
  rw [hform]
  set L := Λ c r0 n
  have hL1 := one_le_Λ hc r0 n
  have h0 := norm_Ci_le hc hr0 (n := n) (j := n) (by omega)
  have h1 := norm_Ci_le hc hr0 (n := n) (j := n + 1) (by omega)
  have hn1 : ‖(((n : ℝ) + 1 : ℝ) : ℂ)‖ = (n : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn2 : ‖(((n : ℝ) + 2 : ℝ) : ℂ)‖ = (n : ℝ) + 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have ha1 : ‖a - 1‖ ≤ 10 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
  have ha2 : ‖a‖ ^ 2 ≤ 9 ^ 2 := by gcongr
  calc _ ≤ ‖(((n : ℝ) + 1 : ℝ) : ℂ) * (Ci c r0 (n + 1) : ℂ) ^ 2 * (a - 1) ^ 2‖ +
        ‖(((n : ℝ) + 2 : ℝ) : ℂ) * ((Ci c r0 n : ℂ) * a ^ 2 - Ci c r0 (n + 1)) ^ 2‖ :=
          norm_sub_le _ _
    _ ≤ ((n : ℝ) + 1) * L ^ 2 * 10 ^ 2 + ((n : ℝ) + 2) * (L * 9 ^ 2 + L) ^ 2 := by
      gcongr
      · rw [norm_mul, norm_mul, norm_pow, norm_pow, hn1]
        gcongr
      · rw [norm_mul, norm_pow, hn2]
        gcongr
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_pow]
        gcongr
    _ ≤ ((n : ℝ) + 2) * KΞ * L ^ 2 := by
      unfold KΞ
      have : (0 : ℝ) ≤ L ^ 2 := by positivity
      nlinarith


/-! ## Doubly exponential growth beats every exponential -/

lemma sq_le_two_pow {n : ℕ} (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

lemma growth (A β : ℝ) : ∃ N, ∀ n ≥ N, A * β ^ n < E n := by
  set A' := max |A| 1
  set β' := max |β| 1
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt β' (by norm_num : (1 : ℝ) < 2)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A' (by norm_num : (1 : ℝ) < 2)
  refine ⟨max 4 (k + m + 1), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_of_max_le_left hn
  have hnk : k + m + 1 ≤ n := le_of_max_le_right hn
  have hnat : k + m * n ≤ 2 ^ n := by
    have := sq_le_two_pow hn4
    nlinarith
  have hβ' : 0 ≤ |β| := abs_nonneg _
  have h1 : A * β ^ n ≤ A' * β' ^ n := by
    calc A * β ^ n ≤ |A * β ^ n| := le_abs_self _
      _ = |A| * |β| ^ n := by rw [abs_mul, abs_pow]
      _ ≤ A' * β' ^ n := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_left _ _
  have hβ'pos : 0 < β' ^ n := pow_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) n
  have h2 : A' * β' ^ n < 2 ^ k * (2 ^ m) ^ n := by
    calc A' * β' ^ n < 2 ^ k * β' ^ n := by gcongr
      _ ≤ 2 ^ k * (2 ^ m) ^ n := by
          gcongr
  have h3 : (2 : ℝ) ^ k * (2 ^ m) ^ n ≤ E n := by
    rw [← pow_mul, ← pow_add]
    unfold E
    exact pow_le_pow_right₀ (by norm_num) hnat
  linarith

lemma aeval_ofReal (p : ℤ[X]) (t : ℝ) : aeval (t : ℂ) p = ((aeval t p : ℝ) : ℂ) := by
  have := aeval_algebraMap_apply ℂ t p
  simpa using this

/-! ## Exactness of the approximate relations -/

lemma window {c : ℝ} (hc : 0 < c) {n : ℕ} (h : AllSmall c n) {z : ℝ}
    (hz : |z - w c n| ≤ 500 / E n) : 94 / 100 ≤ z ∧ z ≤ 106 / 100 ∧ |z - w c n| ≤ 1 / 2000 := by
  have hE : 1000000 ≤ E n := (h n le_rfl).2
  have hw := w_bounds' hc h (le_refl n)
  have h1 : 500 / E n ≤ 1 / 2000 := by
    rw [div_le_div_iff₀ (E_pos n) (by norm_num)]; linarith
  rw [abs_le] at hz
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le]; constructor <;> linarith

lemma Bn_le_Λ {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    (Bn c r0 (n + 1) : ℝ) ≤ Λ c r0 n ^ 8 := by
  unfold Bn; push_cast
  have h1 := Ci_le_Λ hc hr0 (n := n) (j := 4 * (n + 1) + 4) (by omega)
  have h2 := Ci_le_Λ hc hr0 (n := n) (j := 4 * (n + 1) + 5) (by omega)
  have h3 := Ci_le_Λ hc hr0 (n := n) (j := 4 * (n + 1) + 6) (by omega)
  have h4 := Ci_le_Λ hc hr0 (n := n) (j := 4 * (n + 1) + 7) (by omega)
  have := Ci_pos hc hr0 (4 * (n + 1) + 4)
  have := Ci_pos hc hr0 (4 * (n + 1) + 5)
  have := Ci_pos hc hr0 (4 * (n + 1) + 6)
  have := Ci_pos hc hr0 (4 * (n + 1) + 7)
  have := one_le_Λ hc r0 n
  calc _ ≤ Λ c r0 n ^ 4 * Λ c r0 n ^ 2 * Λ c r0 n * Λ c r0 n := by gcongr
    _ = Λ c r0 n ^ 8 := by ring

lemma lc_G_le {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) (n : ℕ) :
    |((G c r0 n).leadingCoeff : ℝ)| ≤ Λ c r0 n ^ 9 := by
  rw [(G_natDegree_lc hc hr0 n).2]
  push_cast
  rw [abs_neg, abs_of_pos (mul_pos (Ci_pos hc hr0 _) (Bd_pos hc hr0 _))]
  unfold Bd; push_cast
  have h1 := Ci_le_Λ hc hr0 (n := n) (j := n + 1) (by omega)
  have h2 := Ci_le_Λ hc hr0 (n := n) (j := 4 * n + 3) (by omega)
  have := Ci_pos hc hr0 (n + 1)
  have := Ci_pos hc hr0 (4 * n + 3)
  have := one_le_Λ hc r0 n
  calc _ ≤ Λ c r0 n * Λ c r0 n ^ 8 := by gcongr
    _ = Λ c r0 n ^ 9 := by ring

/-- First exact relation: `z_{n+1} = z_n^2 / r_n`. -/
lemma step_Ψ {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) {z0 z1 : ℝ} (hz0 : |z0 - w c n| ≤ 500 / E n) (hf0 : f c r0 n z0 = 0)
    (hz1 : |z1 - w c (n + 1)| ≤ 500 / E (n + 1)) (hf1 : f c r0 (n + 1) z1 = 0)
    (hthr : 17 * (Λ c r0 n ^ 9) ^ 32 * (1 + KΨ * Λ c r0 n ^ 25) ^ 16 *
      (2 ^ 16 * Λ c r0 n ^ 25 * (30000 / E n)) < 1) :
    z1 = z0 ^ 2 / r c r0 n := by
  have hw0 := window hc h hz0
  have h1 : AllSmall c (n + 1) := h.mono (by omega)
  have hw1 := window hc h1 hz1
  have hr := r_bounds' hc hr0 h (le_refl n)
  have hE := E_pos n
  have hEbig : 1000000 ≤ E n := (h n le_rfl).2
  have hwn := w_bounds' hc h (le_refl n)
  have hwn1 := w_bounds' hc h (show n ≤ n + 1 by omega)
  -- the point `z0^2/r_n` is close to `w_{n+1}`
  have he := e_bound' hc hr0 h (le_refl n)
  have hclose : |z0 ^ 2 / r c r0 n - w c (n + 1)| ≤ 1100 / E n := by
    have hid : z0 ^ 2 / r c r0 n - w c (n + 1) = (z0 - w c n) * (z0 + w c n) / r c r0 n -
        (w c (n + 1) - w c n ^ 2 / r c r0 n) := by
      have := (r_pos hc hr0 n).ne'
      field_simp; ring
    rw [hid]
    have hrpos : 0 < r c r0 n := by linarith
    have h2 : |(z0 - w c n) * (z0 + w c n) / r c r0 n| ≤ 1070 / E n := by
      rw [abs_div, abs_mul, abs_of_pos hrpos, div_le_iff₀ hrpos]
      have h3 : |z0 + w c n| ≤ 21 / 10 := by
        rw [abs_le]; constructor <;> linarith [hw0.1, hw0.2.1]
      have h4 : 0 ≤ 500 / E n := by positivity
      calc |z0 - w c n| * |z0 + w c n| ≤ 500 / E n * (21 / 10) :=
            mul_le_mul hz0 h3 (abs_nonneg _) h4
        _ ≤ 1070 / E n * r c r0 n := by
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hE]
            nlinarith
    calc _ ≤ |(z0 - w c n) * (z0 + w c n) / r c r0 n| + |w c (n + 1) - w c n ^ 2 / r c r0 n| :=
          abs_sub _ _
      _ ≤ 1070 / E n + 3 / E n := add_le_add h2 he
      _ ≤ 1100 / E n := by rw [← add_div]; gcongr; norm_num
  have h1100 : 1100 / E n ≤ 1 / 900 := by
    rw [div_le_div_iff₀ hE (by norm_num)]; linarith
  have hzw : 94 / 100 ≤ z0 ^ 2 / r c r0 n ∧ z0 ^ 2 / r c r0 n ≤ 106 / 100 := by
    rw [abs_le] at hclose
    constructor <;> linarith [hwn1.1, hwn1.2]
  -- the value of `f_{n+1}` there is tiny
  have hfval : |f c r0 (n + 1) (z0 ^ 2 / r c r0 n)| ≤ 30000 / E n := by
    have hlip := f_lip hc hr0 h1 (x := z0 ^ 2 / r c r0 n) (y := w c (n + 1))
      ⟨by linarith [hzw.1], hzw.2⟩ ⟨by linarith [hwn1.1], by linarith [hwn1.2]⟩
    have hfw := f_w_bound hc hr0 h1
    have hE1 : E n ≤ E (n + 1) := E_mono (by omega)
    have h5 : 1000 / E (n + 1) ≤ 1000 / E n := by gcongr
    calc |f c r0 (n + 1) (z0 ^ 2 / r c r0 n)| ≤
        |f c r0 (n + 1) (z0 ^ 2 / r c r0 n) - f c r0 (n + 1) (w c (n + 1))| +
          |f c r0 (n + 1) (w c (n + 1))| := by
          have := abs_sub_abs_le_abs_sub (f c r0 (n + 1) (z0 ^ 2 / r c r0 n))
            (f c r0 (n + 1) (w c (n + 1)))
          linarith
      _ ≤ 20 * (1100 / E n) + 1000 / E n := by
          gcongr
          · exact hlip.trans (by gcongr)
          · exact hfw.trans h5
      _ ≤ 30000 / E n := by
          rw [show 20 * (1100 / E n) + 1000 / E n = 23000 / E n by ring]; gcongr; norm_num
  -- Liouville
  have hG0 : aeval z0 (G c r0 n) = 0 := by rw [aeval_G hc hr0, hf0, mul_zero]
  have hα : aeval (z0 : ℂ) (G c r0 n) = 0 := by rw [aeval_ofReal, hG0, Complex.ofReal_zero]
  have hL1 := one_le_Λ hc r0 n
  have hKΨ : 0 ≤ KΨ := by unfold KΨ; norm_num
  have hP0 : 0 ≤ KΨ * Λ c r0 n ^ 25 := by positivity
  have hlio := liouville_res (G c r0 n) (Ψ c r0 n) (G_ne_zero hc hr0 n) 32 (Ψ_natDegree c r0 n)
    9 (KΨ * Λ c r0 n ^ 25) (Λ c r0 n ^ 9) hP0 (G_roots_le hc hr0 h) (Ψ_bound hc hr0 n)
    (lc_G_le hc hr0 n) (z0 : ℂ) hα
  rw [(G_natDegree_lc hc hr0 n).1, aeval_ofReal, Complex.norm_real, Real.norm_eq_abs] at hlio
  have hΨval : |aeval z0 (Ψ c r0 n)| ≤ 2 ^ 16 * Λ c r0 n ^ 25 * (30000 / E n) := by
    rw [aeval_Ψ hc hr0, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow]
    have hC1 := Ci_pos hc hr0 (n + 1)
    have hC2 := Ci_pos hc hr0 (n + 2)
    have hBn := Bn_pos hc hr0 (n + 1)
    rw [abs_of_pos hC1, abs_of_pos hC2, abs_of_pos hBn, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 16)]
    have e1 := Ci_le_Λ hc hr0 (n := n) (j := n + 1) (by omega)
    have e2 := Ci_le_Λ hc hr0 (n := n) (j := n + 2) (by omega)
    have e3 := Bn_le_Λ hc hr0 n
    calc (Ci c r0 (n + 1) : ℝ) ^ 16 * (2 ^ 16 * Ci c r0 (n + 2) * Bn c r0 (n + 1)) *
        |f c r0 (n + 1) (z0 ^ 2 / r c r0 n)| ≤
        Λ c r0 n ^ 16 * (2 ^ 16 * Λ c r0 n * Λ c r0 n ^ 8) * (30000 / E n) := by
          gcongr
      _ = 2 ^ 16 * Λ c r0 n ^ 25 * (30000 / E n) := by ring
  have hzero : aeval z0 (Ψ c r0 n) = 0 := by
    rcases hlio with h0 | h0
    · exact_mod_cast h0
    · exfalso
      push_cast at h0
      have hA : 0 ≤ ((16 : ℝ) + 1) * (Λ c r0 n ^ 9) ^ 32 * (1 + KΨ * Λ c r0 n ^ 25) ^ 16 := by
        positivity
      have := mul_le_mul_of_nonneg_left hΨval hA
      have h17 : ((16 : ℝ) + 1) = 17 := by norm_num
      rw [h17] at this h0
      nlinarith
  have hfz : f c r0 (n + 1) (z0 ^ 2 / r c r0 n) = 0 := by
    rw [aeval_Ψ hc hr0] at hzero
    have hC1 := Ci_pos hc hr0 (n + 1)
    have hC2 := Ci_pos hc hr0 (n + 2)
    have hBn := Bn_pos hc hr0 (n + 1)
    have hne : (Ci c r0 (n + 1) : ℝ) ^ 16 * (2 ^ 16 * Ci c r0 (n + 2) * Bn c r0 (n + 1)) ≠ 0 := by
      positivity
    exact (mul_eq_zero.mp hzero).resolve_left hne
  exact root_unique hc hr0 h1 ⟨hw1.1, hw1.2.1⟩ hzw hf1 hfz


lemma combo_bound (n a d0 d1 : ℝ) (hn : 0 ≤ n) (h0 : |d0| ≤ a) (h1 : |d1| ≤ a) :
    |(n + 1) * d0 - (n + 2) * d1| ≤ (n + 2) * 202 / 101 * a := by
  have ha : 0 ≤ a := le_trans (abs_nonneg _) h0
  calc |(n + 1) * d0 - (n + 2) * d1| ≤ |(n + 1) * d0| + |(n + 2) * d1| := abs_sub _ _
    _ = (n + 1) * |d0| + (n + 2) * |d1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ n + 1),
          abs_of_nonneg (by linarith : (0:ℝ) ≤ n + 2)]
    _ ≤ (n + 2) * a + (n + 2) * a := by
        gcongr
        · linarith
    _ = (n + 2) * 202 / 101 * a := by ring

lemma dist_v {c : ℝ} {m : ℕ} {z : ℝ} (hz : |z - w c m| ≤ 500 / E m) :
    |z - v c m| ≤ 501 / E m := by
  have h1 := v_sub_w_lt c m
  have h2 := w_le_v c m
  have hE := E_pos m
  have e1 : 500 / E m + 1 / E m = 501 / E m := by ring
  have e2 : (0 : ℝ) ≤ 1 / E m := by positivity
  rw [abs_le] at hz ⊢
  constructor <;> linarith

lemma sq_diff_bound {z v K : ℝ} (hK : 0 < K) (hz1 : 94 / 100 ≤ z) (hz2 : z ≤ 106 / 100)
    (hv1 : 1 ≤ v) (hv2 : v ≤ 1001 / 1000) (hd : |z - v| ≤ 501 / K) :
    |(z - 1) ^ 2 - (v - 1) ^ 2| ≤ 101 / K := by
  rw [show (z - 1) ^ 2 - (v - 1) ^ 2 = (z - v) * (z + v - 2) by ring, abs_mul]
  have h : |z + v - 2| ≤ 1 / 5 := by
    rw [abs_le]; constructor <;> linarith
  calc |z - v| * |z + v - 2| ≤ 501 / K * (1 / 5) :=
        mul_le_mul hd h (abs_nonneg _) (by positivity)
    _ ≤ 101 / K := by rw [div_mul_eq_mul_div]; gcongr; norm_num

lemma X_bound {c : ℝ} (hc : 0 < c) {n : ℕ} (h : AllSmall c n) {z0 z1 : ℝ}
    (hz0 : |z0 - w c n| ≤ 500 / E n) (hz1 : |z1 - w c (n + 1)| ≤ 500 / E (n + 1)) :
    |((n : ℝ) + 1) * (z0 - 1) ^ 2 - ((n : ℝ) + 2) * (z1 - 1) ^ 2| ≤
      ((n : ℝ) + 2) * 202 / E n := by
  have hw0 := window hc h hz0
  have h1 : AllSmall c (n + 1) := h.mono (by omega)
  have hw1 := window hc h1 hz1
  have hE := E_pos n
  have hE1 : E n ≤ E (n + 1) := E_mono (by omega)
  have hd0 := dist_v hz0
  have hd1' := dist_v hz1
  have hd1 : |z1 - v c (n + 1)| ≤ 501 / E n :=
    le_trans hd1' (div_le_div_of_nonneg_left (by norm_num) hE hE1)
  have hq0 := sq_diff_bound hE hw0.1 hw0.2.1 (v_gt_one hc n).le (v_le_of_small (h n le_rfl)) hd0
  have hq1 := sq_diff_bound hE hw1.1 hw1.2.1 (v_gt_one hc (n + 1)).le
    (v_le_of_small (h (n + 1) (by omega))) hd1
  have hsq0 := v_sq c n
  have hsq1 := v_sq c (n + 1)
  push_cast at hsq1
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at hsq1
  have hid : ((n : ℝ) + 1) * (z0 - 1) ^ 2 - ((n : ℝ) + 2) * (z1 - 1) ^ 2 =
      ((n : ℝ) + 1) * ((z0 - 1) ^ 2 - (v c n - 1) ^ 2) -
        ((n : ℝ) + 2) * ((z1 - 1) ^ 2 - (v c (n + 1) - 1) ^ 2) := by
    linear_combination hsq0 - hsq1
  rw [hid]
  have := combo_bound (n : ℝ) (101 / E n) _ _ (Nat.cast_nonneg n) hq0 hq1
  calc _ ≤ _ := this
    _ = ((n : ℝ) + 2) * 202 / E n := by field_simp

/-- Second exact relation: `(n+1)(z_n - 1)^2 = (n+2)(z_{n+1} - 1)^2`. -/
lemma step_Ξ {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) {n : ℕ}
    (h : AllSmall c n) {z0 z1 : ℝ} (hz0 : |z0 - w c n| ≤ 500 / E n) (hf0 : f c r0 n z0 = 0)
    (hz1 : |z1 - w c (n + 1)| ≤ 500 / E (n + 1)) (hrel : z1 = z0 ^ 2 / r c r0 n)
    (hthr : 17 * (Λ c r0 n ^ 9) ^ 4 * (1 + ((n : ℝ) + 2) * KΞ * Λ c r0 n ^ 2) ^ 16 *
      (((n : ℝ) + 2) * 202 * Λ c r0 n ^ 2 / E n) < 1) :
    ((n : ℝ) + 1) * (z0 - 1) ^ 2 = ((n : ℝ) + 2) * (z1 - 1) ^ 2 := by
  have hXb := X_bound hc h hz0 hz1
  set X := ((n : ℝ) + 1) * (z0 - 1) ^ 2 - ((n : ℝ) + 2) * (z1 - 1) ^ 2 with hX
  have hG0 : aeval z0 (G c r0 n) = 0 := by rw [aeval_G hc hr0, hf0, mul_zero]
  have hα : aeval (z0 : ℂ) (G c r0 n) = 0 := by rw [aeval_ofReal, hG0, Complex.ofReal_zero]
  have hL1 := one_le_Λ hc r0 n
  have hKΞ : 0 ≤ KΞ := by unfold KΞ; norm_num
  have hP0 : 0 ≤ ((n : ℝ) + 2) * KΞ * Λ c r0 n ^ 2 := by positivity
  have hlio := liouville_res (G c r0 n) (Ξ c r0 n) (G_ne_zero hc hr0 n) 4 (Ξ_natDegree c r0 n)
    9 (((n : ℝ) + 2) * KΞ * Λ c r0 n ^ 2) (Λ c r0 n ^ 9) hP0 (G_roots_le hc hr0 h)
    (Ξ_bound hc hr0 n) (lc_G_le hc hr0 n) (z0 : ℂ) hα
  rw [(G_natDegree_lc hc hr0 n).1, aeval_ofReal, Complex.norm_real, Real.norm_eq_abs] at hlio
  have hval : aeval z0 (Ξ c r0 n) = (Ci c r0 (n + 1) : ℝ) ^ 2 * X := by
    rw [aeval_Ξ hc hr0, hX, hrel]
  have hC1 := Ci_pos hc hr0 (n + 1)
  have hΞval : |aeval z0 (Ξ c r0 n)| ≤ ((n : ℝ) + 2) * 202 * Λ c r0 n ^ 2 / E n := by
    rw [hval, abs_mul, abs_pow, abs_of_pos hC1]
    have e1 := Ci_le_Λ hc hr0 (n := n) (j := n + 1) (by omega)
    calc (Ci c r0 (n + 1) : ℝ) ^ 2 * |X| ≤ Λ c r0 n ^ 2 * (((n : ℝ) + 2) * 202 / E n) := by
          gcongr
      _ = ((n : ℝ) + 2) * 202 * Λ c r0 n ^ 2 / E n := by ring
  have hzero : aeval z0 (Ξ c r0 n) = 0 := by
    rcases hlio with h0 | h0
    · exact_mod_cast h0
    · exfalso
      push_cast at h0
      have hA : 0 ≤ ((16 : ℝ) + 1) * (Λ c r0 n ^ 9) ^ 4 *
          (1 + ((n : ℝ) + 2) * KΞ * Λ c r0 n ^ 2) ^ 16 := by positivity
      have := mul_le_mul_of_nonneg_left hΞval hA
      have h17 : ((16 : ℝ) + 1) = 17 := by norm_num
      rw [h17] at this h0
      linarith
  rw [hval] at hzero
  have hX0 : X = 0 := (mul_eq_zero.mp hzero).resolve_left (by positivity)
  linarith

/-! ## Thresholds for the Liouville steps -/

def KΨ' : ℝ := 17 * (1 + KΨ) ^ 16 * 2 ^ 16 * 30000

def KΞ' : ℝ := 17 * (1 + KΞ) ^ 16 * 202

lemma thrΨ {L E : ℝ} (hL : 1 ≤ L) (hE : 0 < E) (h : KΨ' * L ^ 713 < E) :
    17 * (L ^ 9) ^ 32 * (1 + KΨ * L ^ 25) ^ 16 * (2 ^ 16 * L ^ 25 * (30000 / E)) < 1 := by
  have hK : 0 ≤ KΨ := by unfold KΨ; norm_num
  have hL25 : 1 ≤ L ^ 25 := one_le_pow₀ hL
  have h1 : 1 + KΨ * L ^ 25 ≤ (1 + KΨ) * L ^ 25 := by nlinarith
  have hL0 : 0 ≤ L := by linarith
  have e : 17 * (L ^ 9) ^ 32 * (1 + KΨ * L ^ 25) ^ 16 * (2 ^ 16 * L ^ 25 * (30000 / E)) =
      17 * (L ^ 9) ^ 32 * (1 + KΨ * L ^ 25) ^ 16 * (2 ^ 16 * L ^ 25 * 30000) / E := by ring
  rw [e, div_lt_one hE]
  calc 17 * (L ^ 9) ^ 32 * (1 + KΨ * L ^ 25) ^ 16 * (2 ^ 16 * L ^ 25 * 30000)
      ≤ 17 * (L ^ 9) ^ 32 * ((1 + KΨ) * L ^ 25) ^ 16 * (2 ^ 16 * L ^ 25 * 30000) := by
        gcongr
    _ = KΨ' * L ^ 713 := by unfold KΨ'; ring
    _ < E := h

lemma thrΞ {L E m : ℝ} (hL : 1 ≤ L) (hm : 1 ≤ m) (hE : 0 < E) (h : KΞ' * m ^ 17 * L ^ 70 < E) :
    17 * (L ^ 9) ^ 4 * (1 + m * KΞ * L ^ 2) ^ 16 * (m * 202 * L ^ 2 / E) < 1 := by
  have hK : 0 ≤ KΞ := by unfold KΞ; norm_num
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hmL : 1 ≤ m * L ^ 2 := by nlinarith
  have h1 : 1 + m * KΞ * L ^ 2 ≤ m * (1 + KΞ) * L ^ 2 := by nlinarith
  have hL0 : 0 ≤ L := by linarith
  have hm0 : 0 ≤ m := by linarith
  have e : 17 * (L ^ 9) ^ 4 * (1 + m * KΞ * L ^ 2) ^ 16 * (m * 202 * L ^ 2 / E) =
      17 * (L ^ 9) ^ 4 * (1 + m * KΞ * L ^ 2) ^ 16 * (m * 202 * L ^ 2) / E := by ring
  rw [e, div_lt_one hE]
  calc 17 * (L ^ 9) ^ 4 * (1 + m * KΞ * L ^ 2) ^ 16 * (m * 202 * L ^ 2)
      ≤ 17 * (L ^ 9) ^ 4 * (m * (1 + KΞ) * L ^ 2) ^ 16 * (m * 202 * L ^ 2) := by
        gcongr
    _ = KΞ' * m ^ 17 * L ^ 70 := by unfold KΞ'; ring
    _ < E := h

lemma Λ_pow (c : ℝ) (r0 : ℚ) (n M : ℕ) :
    Λ c r0 n ^ M = ((r0.den : ℝ) ^ M * (1 + c) ^ (11 * M)) * ((1 + c) ^ (4 * M)) ^ n := by
  unfold Λ
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
  congr 2
  ring

lemma thrΨ_eventually (c : ℝ) (r0 : ℚ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → KΨ' * Λ c r0 n ^ 713 < E n := by
  obtain ⟨N, hN⟩ := growth (KΨ' * ((r0.den : ℝ) ^ 713 * (1 + c) ^ (11 * 713)))
    ((1 + c) ^ (4 * 713))
  refine ⟨N, fun n hn => ?_⟩
  rw [Λ_pow, ← mul_assoc]
  exact hN n hn

lemma succ_succ_le (n : ℕ) : ((n : ℝ) + 2) ≤ 2 * 2 ^ n := by
  have : n + 2 ≤ 2 * 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  exact_mod_cast this

lemma thrΞ_eventually {c : ℝ} (hc : 0 < c) (r0 : ℚ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → KΞ' * ((n : ℝ) + 2) ^ 17 * Λ c r0 n ^ 70 < E n := by
  obtain ⟨N, hN⟩ := growth (KΞ' * 2 ^ 17 * ((r0.den : ℝ) ^ 70 * (1 + c) ^ (11 * 70)))
    (2 ^ 17 * (1 + c) ^ (4 * 70))
  refine ⟨N, fun n hn => lt_of_le_of_lt ?_ (hN n hn)⟩
  have hK : 0 ≤ KΞ' := by unfold KΞ' KΞ; norm_num
  have h1 := succ_succ_le n
  have h2 : ((n : ℝ) + 2) ^ 17 ≤ (2 * 2 ^ n) ^ 17 := pow_le_pow_left₀ (by positivity) h1 17
  rw [Λ_pow]
  calc KΞ' * ((n : ℝ) + 2) ^ 17 *
        (((r0.den : ℝ) ^ 70 * (1 + c) ^ (11 * 70)) * ((1 + c) ^ (4 * 70)) ^ n)
      ≤ KΞ' * (2 * 2 ^ n) ^ 17 *
        (((r0.den : ℝ) ^ 70 * (1 + c) ^ (11 * 70)) * ((1 + c) ^ (4 * 70)) ^ n) := by
        gcongr
    _ = KΞ' * 2 ^ 17 * ((r0.den : ℝ) ^ 70 * (1 + c) ^ (11 * 70)) *
        (2 ^ 17 * (1 + c) ^ (4 * 70)) ^ n := by
        generalize ((r0.den : ℝ) ^ 70 * (1 + c) ^ (11 * 70)) = a
        generalize (1 + c) ^ (4 * 70) = b
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        ring

lemma gt_one_eventually {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 501 / E n < c / Real.sqrt ((n : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := growth (501 / c * 2) 2
  refine ⟨N, fun n hn => ?_⟩
  have hE := E_pos n
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs1 : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hs2 : (n : ℝ) + 1 ≤ 2 * 2 ^ n := by linarith [succ_succ_le n]
  have := hN n hn
  rw [div_lt_div_iff₀ hE hs]
  have h3 : 501 * Real.sqrt ((n : ℝ) + 1) ≤ 501 * (2 * 2 ^ n) := by linarith
  have h4 : 501 / c * 2 * 2 ^ n * c = 501 * (2 * 2 ^ n) := by field_simp
  nlinarith

/-! ## The exact relations hold eventually -/

lemma exact_eventually {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) :
    ∃ N : ℕ, ∃ z : ℕ → ℝ, ∀ n : ℕ, N ≤ n →
      AllSmall c n ∧ |z n - w c n| ≤ 500 / E n ∧ f c r0 n (z n) = 0 ∧
      z (n + 1) = z n ^ 2 / r c r0 n ∧
      ((n : ℝ) + 1) * (z n - 1) ^ 2 = ((n : ℝ) + 2) * (z (n + 1) - 1) ^ 2 ∧ 1 < z n := by
  obtain ⟨N0, hN0⟩ := small_eventually c
  have hAS : ∀ n, N0 ≤ n → AllSmall c n := fun n hn m hm => hN0 m (hn.trans hm)
  have hex : ∀ n, ∃ z : ℝ, N0 ≤ n → |z - w c n| ≤ 500 / E n ∧ f c r0 n z = 0 := by
    intro n
    by_cases h : N0 ≤ n
    · obtain ⟨z, hz⟩ := root_exists hc hr0 (r0 := r0) (hAS n h)
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z hz using hex
  obtain ⟨N1, hN1⟩ := thrΨ_eventually c r0
  obtain ⟨N2, hN2⟩ := thrΞ_eventually hc r0
  obtain ⟨N3, hN3⟩ := gt_one_eventually hc
  refine ⟨max (max N0 N1) (max N2 N3), z, fun n hn => ?_⟩
  have h0 : N0 ≤ n := by omega
  have hA := hAS n h0
  obtain ⟨hz0, hf0⟩ := hz n h0
  obtain ⟨hz1, hf1⟩ := hz (n + 1) (by omega)
  have hL := one_le_Λ hc r0 n
  have hrel := step_Ψ hc hr0 hA hz0 hf0 hz1 hf1 (thrΨ hL (E_pos n) (hN1 n (by omega)))
  have hm : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hsq := step_Ξ hc hr0 hA hz0 hf0 hz1 hrel (thrΞ hL hm (E_pos n) (hN2 n (by omega)))
  refine ⟨hA, hz0, hf0, hrel, hsq, ?_⟩
  have hd := dist_v hz0
  have h3 := hN3 n (by omega)
  unfold v at hd
  rw [abs_le] at hd
  linarith [hd.1]

/-! ## Endgame -/

lemma invariant_of_step (g : ℕ → ℝ) (N : ℕ) (h : ∀ n, N ≤ n → g n = g (n + 1)) :
    ∀ n, N ≤ n → g n = g N := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [← h k hk, ih]

/-- Polynomials `p_0 = X`, `p_{k+1} = ρ_k⁻¹ p_k²` over `ℚ`. -/
noncomputable def ppoly (ρq : ℕ → ℚ) : ℕ → ℚ[X]
  | 0 => X
  | k + 1 => C (ρq k)⁻¹ * ppoly ρq k ^ 2

lemma no_rational_sum {c : ℝ} (hc : 0 < c) {r0 : ℚ} (hr0 : (r0 : ℝ) = T c 0) : False := by
  obtain ⟨N, z, hz⟩ := exact_eventually hc hr0
  -- the constant `(n+1)(z_n-1)^2`
  set g : ℕ → ℝ := fun n => ((n : ℝ) + 1) * (z n - 1) ^ 2 with hg
  have hstep : ∀ n, N ≤ n → g n = g (n + 1) := by
    intro n hn
    simp only [hg]
    rw [(hz n hn).2.2.2.2.1]
    push_cast; ring
  have hinv := invariant_of_step g N hstep
  have hhalf : ∀ n, N ≤ n → z (4 * n + 3) = (z n + 1) / 2 := by
    intro n hn
    have e1 := hinv n hn
    have e2 := hinv (4 * n + 3) (by omega)
    simp only [hg] at e1 e2
    have hp1 : 0 < z n - 1 := by linarith [(hz n hn).2.2.2.2.2]
    have hp2 : 0 < z (4 * n + 3) - 1 := by linarith [(hz (4 * n + 3) (by omega)).2.2.2.2.2]
    push_cast at e2
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e3 : (z n - 1) ^ 2 = (2 * (z (4 * n + 3) - 1)) ^ 2 := by
      have : ((n : ℝ) + 1) * ((z n - 1) ^ 2 - (2 * (z (4 * n + 3) - 1)) ^ 2) = 0 := by
        linear_combination e1 - e2
      have := (mul_eq_zero.mp this).resolve_left hn1.ne'
      linarith
    have := (pow_left_inj₀ hp1.le (by linarith) (by norm_num : (2 : ℕ) ≠ 0)).mp e3
    linarith
  -- shifted sequences
  set Z : ℕ → ℝ := fun k => z (N + k) with hZ
  set ρ : ℕ → ℝ := fun k => r c r0 (N + k) with hρ
  set φ : ℕ → ℕ := fun k => 4 * k + 3 * N + 3 with hφ
  have hZ1 : ∀ k, Z (k + 1) = Z k ^ 2 / ρ k := fun k => (hz (N + k) (by omega)).2.2.2.1
  have hZ2 : ∀ k, Z (φ k) = (Z k + 1) / 2 := by
    intro k
    simp only [hZ, hφ]
    rw [show N + (4 * k + 3 * N + 3) = 4 * (N + k) + 3 by ring]
    exact hhalf (N + k) (by omega)
  have hφle : ∀ k, k ≤ φ k := fun k => by simp only [hφ]; omega
  have hwin : ∀ k, 94 / 100 ≤ Z k ∧ Z k ≤ 106 / 100 := fun k =>
    ⟨(window hc (hz (N + k) (by omega)).1 (hz (N + k) (by omega)).2.1).1,
     (window hc (hz (N + k) (by omega)).1 (hz (N + k) (by omega)).2.1).2.1⟩
  have hZpos : ∀ k, 0 < Z k := fun k => by linarith [(hwin k).1]
  have hZle : ∀ k, Z k ≤ 2 := fun k => by linarith [(hwin k).2]
  have hρ0 : ∀ k, ρ k ≠ 0 := fun k => (r_pos hc hr0 _).ne'
  -- rational ratios and polynomials
  set ρq : ℕ → ℚ := fun k => (Ci c r0 (N + k + 1) : ℚ) / Ci c r0 (N + k) with hρq
  have hρq : ∀ k, ((ρq k : ℚ) : ℝ) = ρ k := fun k => by
    simp only [hρq, hρ, r]; push_cast; rfl
  set p : ℕ → ℚ[X] := ppoly ρq with hpdef
  have hp0 : p 0 = X := by rw [hpdef, ppoly]
  have hpS : ∀ k, p (k + 1) = C (ρq k)⁻¹ * p k ^ 2 := fun k => by rw [hpdef, ppoly]
  clear_value p
  have haZ : ∀ k, aeval (Z 0) (p k) = Z k := by
    intro k
    induction k with
    | zero => rw [hp0, aeval_X]
    | succ k ih =>
      rw [hpS, map_mul, map_pow, ih, aeval_C, hZ1, eq_ratCast, Rat.cast_inv, hρq]
      ring
  -- integrality of `Z 0`
  have hG : aeval (Z 0) (G c r0 N) = 0 := by
    have := (hz N le_rfl).2.2.1
    simp only [hZ, Nat.add_zero]
    rw [aeval_G hc hr0, this, mul_zero]
  have halg : IsAlgebraic ℚ (Z 0) :=
    ⟨(G c r0 N).map (algebraMap ℤ ℚ),
      (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).mpr (G_ne_zero hc hr0 N),
      by rw [aeval_map_algebraMap]; exact hG⟩
  have hint : IsIntegral ℚ (Z 0) := isAlgebraic_iff_isIntegral.mp halg
  -- every conjugate equals `Z 0`
  have hconj : ∀ β : ℂ, aeval β (minpoly ℚ (Z 0)) = 0 → β = ((Z 0 : ℝ) : ℂ) := by
    intro β hβ
    set y : ℕ → ℂ := fun k => aeval β (p k) with hy
    have hy1 : ∀ k, y (k + 1) = y k ^ 2 / (ρ k : ℂ) := by
      intro k
      simp only [hy]
      rw [hpS, map_mul, map_pow, aeval_C, eq_ratCast, ← hρq]
      push_cast
      ring
    have hy2 : ∀ k, y (φ k) = (y k + 1) / 2 := by
      intro k
      have hq : aeval (Z 0) (p (φ k) - C (1 / 2 : ℚ) * (p k + 1)) = 0 := by
        rw [map_sub, map_mul, map_add, haZ, haZ, aeval_C, map_one, eq_ratCast, hZ2]
        push_cast; ring
      obtain ⟨d, hd⟩ := minpoly.dvd ℚ (Z 0) hq
      have : aeval β (p (φ k) - C (1 / 2 : ℚ) * (p k + 1)) = 0 := by
        rw [hd, map_mul, hβ, zero_mul]
      rw [map_sub, map_mul, map_add, aeval_C, map_one, eq_ratCast] at this
      simp only [hy]
      push_cast at this
      linear_combination this
    have := conj_rigid y Z ρ φ hy1 hZ1 hy2 hZ2 hφle hZpos hZle hρ0
    simpa [hy, hp0] using this
  obtain ⟨q0, hq0⟩ := rat_of_conj (Z 0) hint hconj
  rw [eq_ratCast] at hq0
  -- `Z 1` is rational too
  obtain ⟨q1, hq1'⟩ : ∃ q1 : ℚ, ((q1 : ℚ) : ℝ) = Z 1 := by
    refine ⟨q0 ^ 2 / ρq 0, ?_⟩
    rw [hZ1 0, ← hρq 0, ← hq0]
    push_cast
    rfl
  have hrelR : ((N : ℝ) + 1) * (Z 0 - 1) ^ 2 = ((N : ℝ) + 2) * (Z 1 - 1) ^ 2 :=
    (hz N le_rfl).2.2.2.2.1
  rw [← hq0, ← hq1'] at hrelR
  have hrelQ : ((N : ℚ) + 1) * (q0 - 1) ^ 2 = ((N : ℚ) + 2) * (q1 - 1) ^ 2 := by
    exact_mod_cast hrelR
  have hq0ne : q0 - 1 ≠ 0 := by
    have h1 : 1 < Z 0 := (hz N le_rfl).2.2.2.2.2
    rw [← hq0] at h1
    have : (1 : ℚ) < q0 := by exact_mod_cast h1
    linarith
  have hsqQ : IsSquare (((N + 1) * (N + 2) : ℕ) : ℚ) := by
    generalize hd : q0 - 1 = d at hrelQ hq0ne
    generalize he : q1 - 1 = e at hrelQ
    refine ⟨((N : ℚ) + 2) * e / d, ?_⟩
    have ht : ((N : ℚ) + 2) * e / d * (((N : ℚ) + 2) * e / d) =
        ((N : ℚ) + 2) * (((N : ℚ) + 2) * e ^ 2) / d ^ 2 := by ring
    rw [ht, ← hrelQ, eq_div_iff (pow_ne_zero 2 hq0ne)]
    push_cast
    ring
  obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp hsqQ
  rcases le_or_gt m (N + 1) with h | h
  · have : m * m ≤ (N + 1) * (N + 1) := Nat.mul_le_mul h h
    nlinarith
  · have h' : N + 2 ≤ m := h
    have : (N + 2) * (N + 2) ≤ m * m := Nat.mul_le_mul h' h'
    nlinarith

/-- **Erdős Problem 263, dyadic case.** For every real `c > 0`, with
`b n = ⌊2 ^ (2 ^ n) * (1 + c / √(n + 1))⌋`, the series `∑ 1 / b n` is irrational. -/
theorem irrational_sum_floor (c : ℝ) (hc : 0 < c) :
    Irrational (∑' n : ℕ,
      (1 : ℝ) / (⌊(2 : ℝ) ^ (2 ^ n) * (1 + c / Real.sqrt ((n : ℝ) + 1))⌋ : ℝ)) := by
  rintro ⟨q, hq⟩
  have h : (q : ℝ) = T c 0 := by
    rw [hq, ← tsum_eq_T]
    rfl
  exact no_rational_sum hc h

end Erdos263Dyadic
