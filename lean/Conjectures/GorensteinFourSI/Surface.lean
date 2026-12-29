import Conjectures.GorensteinFourSI.Fixed

/-!
# The kernels on a fixed surface

A form `P` over the ground field restricts to the binary form of the long row. The quotient by `P`
has only the short rows of the profile left, and this bounds its first kernel.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form hilbertFunction)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add mul_mem_pol)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {Φ : Fun (Fin 4) K} {e i q b r d : ℕ} {R : Multiset ℕ}
  {P : MvPolynomial (Fin 4) K}

/-- A form in a principal homogeneous ideal is a multiple by a form. -/
theorem exists_form_mul {σ F : Type*} [Field F] {p f : MvPolynomial σ F} {n d : ℕ}
    (hp : p ∈ Pol σ F d) (hf : f ∈ Pol σ F n) (h : f ∈ Ideal.span {p}) :
    f = 0 ∨ d ≤ n ∧ ∃ c ∈ Pol σ F (n - d), f = c * p := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  obtain ⟨m, hmn, hc, hp'⟩ := homogeneous_of_mul hf h0
  have h1 : d = n - m := hp.inj_right hp' (right_ne_zero_of_mul h0)
  refine ⟨by omega, c, ?_, rfl⟩
  rwa [show n - d = m by omega]

/-- `X 3` is a nonzerodivisor modulo a form over the ground field. -/
theorem X_three_regular (h0 : P ≠ 0) (f : Sf K) (h : X 3 * f ∈ Ideal.span {phi K P}) :
    f ∈ Ideal.span {phi K P} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  have h1 : (X 3 : Sf K) ∣ c * phi K P := ⟨f, hc⟩
  have h2 : ¬ (X 3 : Sf K) ∣ phi K P := by
    rintro ⟨a, ha⟩
    refine h0 (lineMap_injective ?_)
    rw [map_zero, lineMap_apply, ha, lineRestr_eq_zero]
    exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  obtain ⟨c', rfl⟩ := ((X_prime (i := (3 : Fin 4)) (R := Fr K)).dvd_or_dvd h1).resolve_right h2
  rw [mul_assoc] at hc
  exact Ideal.mem_span_singleton'.2 ⟨c', mul_left_cancel₀ (X_ne_zero 3) hc⟩

/-- The multiples of `P` add no equations on the general line. -/
theorem lineForms_sup_form (hΦ : Φ ∈ Form (Fin 4) K e) (hP : P ∈ Pol (Fin 4) K d)
    (hU : ∀ y ∈ Pol (Fin 2) (Fr K) (i - d), y * lineMap K P ∈ lineForms (gen Φ) i) :
    lineForms (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) i = lineForms (gen Φ) i := by
  have hP' := span_isHomogeneous (phi_mem_pol hP)
  rw [lineForms_sup ((kerIdeal_isHomogeneous (lift_mem hΦ)).sup hP')]
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha, c, hc, rfl⟩ :=
      exists_add_of_mem_sup (kerIdeal_isHomogeneous (lift_mem hΦ)) hP' hf.1 hf.2
    change lineRestr K (a + c) ∈ _
    rw [map_add]
    refine add_mem ⟨a, ha, rfl⟩ ?_
    rcases exists_form_mul (phi_mem_pol hP) hc.1 hc.2 with rfl | ⟨-, u, hu, rfl⟩
    · rw [map_zero]
      exact zero_mem _
    · rw [map_mul]
      exact hU _ (restr_mem hu)
  · exact map_mono fun f hf => ⟨hf.1, Ideal.mem_sup_left hf.2⟩

theorem mem_line_form {f : Sf K} :
    f ∈ Ideal.span {phi K P} ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2} ↔
      lineRestr K f ∈ Ideal.span {lineMap K P} := by
  rw [sup_assoc]
  constructor
  · intro h
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_add, lineRestr_eq_zero.2 hc, add_zero, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · intro h
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 h
    have h1 : lineRestr K (f - incl 0 1 u * phi K P) = 0 := by
      rw [map_sub, map_mul, restr_incl (by decide), ← hu, lineMap_apply, sub_self]
    have h2 := lineRestr_eq_zero.1 h1
    rw [← sub_add_cancel f (incl 0 1 u * phi K P)]
    exact add_mem (Ideal.mem_sup_right h2)
      (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))

section Data

variable [CharZero K] (hΦ : Φ ∈ Form (Fin 4) K e) (hL : LongRow Φ e i q b r R)
  (hP : P ∈ Pol (Fin 4) K (i + 1 - q)) (h0 : P ≠ 0)
  (hU : ∀ y ∈ Pol (Fin 2) (Fr K) (q - 1), y * lineMap K P ∈ lineForms (gen Φ) i)

include hΦ hL hP h0 hU

/-- The solutions on the general line modulo `P` are bounded by the short rows. -/
theorem LongRow.finrank_sol_surface {v : ℕ} (hv : v ≤ i) :
    finrank (Fr K) ((sol (part (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) i) (X 2) i v).map
      (quo (Ideal.span {phi K P} ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}))) ≤
      (R.map fun x => x - v).sum := by
  have hd := hL.le_degree
  have hb := hL.two_mul_lt
  set J := gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}
  set g := lineMap K P with hg
  have hg0 : g ≠ 0 := fun h => h0 (lineMap_injective (h.trans (map_zero _).symm))
  have h2 : ∀ l : Fin 4, ∀ f ∈ part J i, move 2 l f ∈ part J i := fun l =>
    move_mem_part (move_mem_sup (move_mem_sup (fun f hf => move_mem_gen 2 l hf)
      (move_mem_span (move_phi 2 l P))) (move_mem_span (by rw [move_X, ite_eq_right (by decide)])))
  have : FiniteDimensional (Fr K) (sol (part J i) (X 2) i v) := finite_of_le_pol (sol_le _ _ _ _)
  have h3 := sol_map_le_colon (h2 0) (h2 1) hv
  change _ ≤ colon (lineForms J i) i v at h3
  rw [lineForms_sup_form hΦ hP (by rwa [show i - (i + 1 - q) = q - 1 by omega])] at h3
  rw [finrank_quo_of_ker (f := (quo (Ideal.span {g})).comp (lineRestr K).toLinearMap) fun f => by
    rw [mem_line_form]; exact Ideal.Quotient.eq_zero_iff_mem, Submodule.map_comp]
  set C := colon (lineForms (gen Φ) i) i v
  have hC := finite_colon (lineForms (gen Φ) i) i v
  have h4 := finrank_quo_add (Ideal.span {g}) C
  have h5 : finrank (Fr K) C = q - v + (R.map fun x => x - v).sum := by
    rw [← hL.profile, colonDim, ite_eq_left hv]
  have h6 : q - v ≤ finrank (Fr K) ↥(C ⊓ (Ideal.span {g}).restrictScalars (Fr K)) := by
    rcases Nat.lt_or_ge v q with hvq | hvq
    · have hinj : Function.Injective (LinearMap.mulRight (Fr K) g) := mul_left_injective₀ hg0
      have h7 := (equivMapOfInjective _ hinj (Pol (Fin 2) (Fr K) (q - 1 - v))).finrank_eq
      rw [ZanelloLevelInterval.finrank_pol, Fintype.card_fin, mc_two_eq] at h7
      have : FiniteDimensional (Fr K) ↥(C ⊓ (Ideal.span {g}).restrictScalars (Fr K)) :=
        finiteDimensional_of_le inf_le_left
      refine le_trans (by omega) (finrank_mono (?_ : (Pol (Fin 2) (Fr K) (q - 1 - v)).map
        (LinearMap.mulRight (Fr K) g) ≤ _))
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨⟨?_, fun z hz => ?_⟩, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)⟩
      · have := mul_mem_pol hu (lineMap_mem hP)
        rwa [show q - 1 - v + (i + 1 - q) = i - v by omega] at this
      · change z * (u * g) ∈ _
        rw [← mul_assoc]
        refine hU _ ?_
        have := mul_mem_pol hz hu
        rwa [show v + (q - 1 - v) = q - 1 by omega] at this
    · omega
  have h8 := finrank_mono (Submodule.map_mono (f := quo (Ideal.span {g})) h3)
  omega

/-- The equations of the section on the surface are bounded by the short rows. -/
theorem LongRow.finrank_equations_surface :
    finrank (Fr K) ((part (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) i).map
      (quo (Ideal.span {phi K P} ⊔ Ideal.span {X 3}))) ≤ tri R.sum := by
  have h3 := finrank_sol_le ((span_isHomogeneous (phi_mem_pol hP)).sup
    (span_isHomogeneous (isHomogeneous_X (Fr K) 3))) (isHomogeneous_X (Fr K) 2)
    (V := part (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) i)
    (inf_le_inf_left _ (sup_le_sup_right (le_sup_right : _ ≤ gen Φ ⊔ _) _)) (Nat.zero_le i)
  have h4 : sol (part (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) i) (X 2) i 0 =
      part (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) i := by
    ext f
    rw [mem_sol, pow_zero, one_mul, Nat.sub_zero]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [h4] at h3
  refine h3.trans ((Finset.sum_le_sum fun v hv => hL.finrank_sol_surface hΦ hP h0 hU
    (by have := Finset.mem_Ico.1 hv; omega)).trans ?_)
  rw [finset_sum_multiset_sum]
  refine (multiset_sum_mono R (g := tri) fun x _ => ?_).trans (sum_tri_le R)
  exact sum_Ico_sub_le x 0 (i + 1)

/-- The ranks of the powers of `X 2` on the first kernel of the surface. -/
theorem LongRow.sum_rank_surface (hie : i ≤ e) (N : ℕ) :
    ∑ u ∈ Finset.range N, finrank (Fr K) (((killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) (i - 1)).map
        (LinearMap.mulLeft (Fr K) (X 2 ^ u))).map (quo (gen Φ ⊔ Ideal.span {phi K P}))) ≤
      tet R.sum := by
  have hd := hL.le_degree
  have hb := hL.two_mul_lt
  refine (sum_rank_le hΦ (by omega) hie hP (by omega) (X_three_regular h0) N).trans ?_
  calc _ ≤ ∑ u ∈ Finset.Ico 1 (i + 1), (R.map fun x => tri (x - u)).sum := by
        refine Finset.sum_le_sum fun u hu => ?_
        refine (Finset.sum_le_sum fun v hv => hL.finrank_sol_surface hΦ hP h0 hU
          (by have := Finset.mem_Ico.1 hv; omega)).trans ?_
        rw [finset_sum_multiset_sum]
        exact multiset_sum_mono R fun x _ => sum_Ico_sub_le x u (i + 1)
    _ ≤ (R.map tet).sum := by
        rw [finset_sum_multiset_sum]
        refine multiset_sum_mono R fun x _ => ?_
        have := sum_Ico_tri_le x 1 (i + 1)
        rwa [Nat.add_sub_cancel] at this
    _ ≤ _ := sum_tet_le R

end Data

end GorensteinFourSI
