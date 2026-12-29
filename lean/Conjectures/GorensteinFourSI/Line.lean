import Conjectures.GorensteinFourSI.TwoSection
import Conjectures.GorensteinFourSI.Contraction
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharZero.Infinite

/-!
# Relations on a general line

The variables `X 2` and `X 3` of the generic coordinates cut out a general line. The equations of
degree `i` restrict to a space of binary forms. This module compares the kernels of the general
linear form `X 3` on the algebra with that space.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply hilbertFunction hilbertFunction_add
  finrank_pol)
open ZanelloLevelFirstHalf (quo ker_quo finrank_quo_add finrank_map_add mul_mem_pol)

attribute [local instance] MvPolynomial.gradedAlgebra

section General

variable {F : Type*} [Field F] {σ : Type*}

/-- The forms of degree `n` that `H` multiplies into `J`. -/
noncomputable def killed (J : Ideal (MvPolynomial σ F)) (H : MvPolynomial σ F) (n : ℕ) :
    Submodule F (MvPolynomial σ F) :=
  Pol σ F n ⊓ (J.restrictScalars F).comap (LinearMap.mulLeft F H)

theorem mem_killed {J : Ideal (MvPolynomial σ F)} {H f : MvPolynomial σ F} {n : ℕ} :
    f ∈ killed J H n ↔ f ∈ Pol σ F n ∧ H * f ∈ J := Iff.rfl

theorem killed_le (J : Ideal (MvPolynomial σ F)) (H : MvPolynomial σ F) (n : ℕ) :
    killed J H n ≤ Pol σ F n := inf_le_left

theorem span_isHomogeneous {f : MvPolynomial σ F} {n : ℕ} (hf : f ∈ Pol σ F n) :
    (Ideal.span {f}).IsHomogeneous (homogeneousSubmodule σ F) := by
  refine Ideal.homogeneous_span _ _ ?_
  rintro g rfl
  exact ⟨n, hf⟩

theorem component_eq_self {f : MvPolynomial σ F} {n : ℕ} (hf : f ∈ Pol σ F n) :
    homogeneousComponent n f = f := by
  rw [homogeneousComponent_of_mem hf, ite_eq_left rfl]

/-- Homogeneous summands of a form in a sum of homogeneous ideals. -/
theorem exists_add_of_mem_sup {J J' : Ideal (MvPolynomial σ F)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ F))
    (hJ' : J'.IsHomogeneous (homogeneousSubmodule σ F)) {n : ℕ} {f : MvPolynomial σ F}
    (hf : f ∈ Pol σ F n) (h : f ∈ J ⊔ J') : ∃ a ∈ part J n, ∃ b ∈ part J' n, a + b = f := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
  refine ⟨homogeneousComponent n a, ⟨homogeneousComponent_isHomogeneous n a,
    homogeneousComponent_mem_of_mem hJ ha n⟩, homogeneousComponent n b,
    ⟨homogeneousComponent_isHomogeneous n b, homogeneousComponent_mem_of_mem hJ' hb n⟩, ?_⟩
  rw [← map_add, hab, component_eq_self hf]

variable [Finite σ]

theorem hilbertFunction_mono {J J' : Ideal (MvPolynomial σ F)} (h : J ≤ J') (n : ℕ) :
    hilbertFunction J' n ≤ hilbertFunction J n := by
  have h1 := hilbertFunction_add J n
  have h2 := hilbertFunction_add J' n
  have : FiniteDimensional F ↥(Pol σ F n ⊓ J'.restrictScalars F) := finite_of_le_pol inf_le_left
  have h3 := finrank_mono (show Pol σ F n ⊓ J.restrictScalars F ≤ Pol σ F n ⊓ J'.restrictScalars F
    from inf_le_inf_left _ h)
  omega

/-- The Hilbert function of a hyperplane section by a nonzerodivisor. -/
theorem hilbertFunction_sup_of_regular {J : Ideal (MvPolynomial σ F)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ F)) {H : MvPolynomial σ F} (hH : H ∈ Pol σ F 1)
    (hreg : ∀ f, H * f ∈ J → f ∈ J) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), hilbertFunction (J ⊔ Ideal.span {H}) m = hilbertFunction J n := by
  have h0 : hilbertFunction (J ⊔ Ideal.span {H}) 0 = hilbertFunction J 0 := by
    have h1 := hilbertFunction_add J 0
    have h2 := hilbertFunction_add (J ⊔ Ideal.span {H}) 0
    have h3 : Pol σ F 0 ⊓ (J ⊔ Ideal.span {H}).restrictScalars F =
        Pol σ F 0 ⊓ J.restrictScalars F := by
      ext f
      refine ⟨fun h => ?_, fun h => ⟨h.1, Ideal.mem_sup_left h.2⟩⟩
      obtain ⟨a, ha, ⟨-, rfl⟩ | ⟨s, -, h4, -⟩⟩ := exists_homogeneous_add hJ hH h.1 h.2
      · exact ha
      · omega
    rw [h3] at h2
    omega
  induction n with
  | zero => rw [Finset.sum_range_one, h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := hilbertFunction_sup_span hJ hH n (W := killed J H n) fun f => mem_killed
    have h2 : (killed J H n).map (quo J) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨f, hf, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hreg f hf.2)
    rw [h2, finrank_bot] at h1
    omega

/-- The rank of a power of `H` into the quotient by `J`, in terms of the solutions of
`H ^ u f ∈ J` modulo an ideal `b` contained in `J`. -/
theorem finrank_pow_add_sol {b J : Ideal (MvPolynomial σ F)} (hbJ : b ≤ J) {H : MvPolynomial σ F}
    (hH : H ∈ Pol σ F 1) {n u : ℕ} (hu : u ≤ n) :
    finrank F (((Pol σ F (n - u)).map (LinearMap.mulLeft F (H ^ u))).map (quo J)) +
      finrank F ((sol (part J n) H n u).map (quo b)) = hilbertFunction b (n - u) := by
  rw [← map_comp]
  have h1 := finrank_map_add (Pol σ F (n - u)) (quo J ∘ₗ LinearMap.mulLeft F (H ^ u))
  have h2 : Pol σ F (n - u) ⊓ LinearMap.ker (quo J ∘ₗ LinearMap.mulLeft F (H ^ u)) =
      sol (part J n) H n u := by
    ext f
    refine and_congr_right fun hf => ?_
    have h3 : (quo J ∘ₗ LinearMap.mulLeft F (H ^ u)) f = 0 ↔ H ^ u * f ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem
    refine h3.trans ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have h4 := mul_mem_pol (IsHomogeneous.pow (show H.IsHomogeneous 1 from hH) u) hf
    rwa [one_mul, Nat.add_sub_cancel' hu] at h4
  have : FiniteDimensional F (sol (part J n) H n u) := finite_of_le_pol (sol_le _ _ _ _)
  have h3 := finrank_quo_add b (sol (part J n) H n u)
  have h4 := hilbertFunction_add b (n - u)
  have h5 : sol (part J n) H n u ⊓ b.restrictScalars F = Pol σ F (n - u) ⊓ b.restrictScalars F := by
    ext f
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    rw [← h2]
    refine ⟨h.1, ?_⟩
    exact Ideal.Quotient.eq_zero_iff_mem.2 (J.mul_mem_left _ (hbJ h.2))
  rw [h2] at h1
  rw [h5] at h3
  omega

omit [Finite σ] in
/-- A quotient modulo the kernel of a linear map has the dimension of the image. -/
theorem finrank_quo_of_ker {V : Type*} [AddCommGroup V] [Module F V]
    {f : MvPolynomial σ F →ₗ[F] V} {J : Ideal (MvPolynomial σ F)} (h : ∀ x, f x = 0 ↔ x ∈ J)
    (E : Submodule F (MvPolynomial σ F)) [FiniteDimensional F E] :
    finrank F (E.map (quo J)) = finrank F (E.map f) := by
  have h1 := finrank_quo_add J E
  have h2 := finrank_map_add E f
  have h3 : E ⊓ LinearMap.ker f = E ⊓ J.restrictScalars F := by
    ext x
    exact and_congr_right fun _ => h x
  rw [h3] at h2
  omega

end General

variable {K : Type*} [Field K]

/-- The restriction to the general line `X 2 = X 3 = 0`. -/
noncomputable abbrev lineRestr (K : Type*) [Field K] : Sf K →ₐ[Fr K] MvPolynomial (Fin 2) (Fr K) :=
  restr 0 1

theorem all_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem lineRestr_eq_zero {f : Sf K} :
    lineRestr K f = 0 ↔ f ∈ Ideal.span {(X 3 : Sf K)} ⊔ Ideal.span {X 2} := by
  rw [restr_eq_zero all_cases (by decide) (by decide) (by decide) (by decide), Ideal.span_insert,
    sup_comm]

/-- The restrictions to the general line of the forms of degree `i` in an ideal. -/
noncomputable def lineForms (J : Ideal (Sf K)) (i : ℕ) : Submodule (Fr K)
    (MvPolynomial (Fin 2) (Fr K)) := (part J i).map (lineRestr K).toLinearMap

theorem lineForms_le (J : Ideal (Sf K)) (i : ℕ) : lineForms J i ≤ Pol (Fin 2) (Fr K) i := by
  rintro _ ⟨f, hf, rfl⟩
  exact restr_mem hf.1

theorem line_isHomogeneous : (Ideal.span {(X 3 : Sf K)} ⊔ Ideal.span {X 2}).IsHomogeneous
    (homogeneousSubmodule (Fin 4) (Fr K)) :=
  (span_isHomogeneous (isHomogeneous_X _ 3)).sup (span_isHomogeneous (isHomogeneous_X _ 2))

/-- The dimension of the two-fold section and of the restricted equations. -/
theorem hilbertFunction_line {J : Ideal (Sf K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin 4) (Fr K))) (i : ℕ) :
    hilbertFunction (J ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}) i +
      finrank (Fr K) (lineForms J i) = i + 1 := by
  have h1 := hilbertFunction_add (J ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}) i
  have h2 := finrank_map_add (Pol (Fin 4) (Fr K) i) (lineRestr K).toLinearMap
  have : FiniteDimensional (Fr K) (part (J ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}) i) :=
    finite_of_le_pol inf_le_left
  have h3 := finrank_map_add (part (J ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}) i)
    (lineRestr K).toLinearMap
  have h4 : (Pol (Fin 4) (Fr K) i).map (lineRestr K).toLinearMap = Pol (Fin 2) (Fr K) i := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      exact restr_mem hf
    · intro u hu
      exact ⟨incl 0 1 u, incl_mem hu, restr_incl (by decide) u⟩
  have h5 : (part (J ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}) i).map (lineRestr K).toLinearMap =
      lineForms J i := by
    apply le_antisymm
    · rintro _ ⟨f, hf, rfl⟩
      have h6 : f ∈ J ⊔ (Ideal.span {X 3} ⊔ Ideal.span {X 2}) := by rw [← sup_assoc]; exact hf.2
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_sup hJ line_isHomogeneous hf.1 h6
      refine ⟨a, ha, ?_⟩
      change lineRestr K a = lineRestr K (a + b)
      rw [map_add, lineRestr_eq_zero.2 hb.2, add_zero]
    · exact map_mono fun f hf => ⟨hf.1, Ideal.mem_sup_left (Ideal.mem_sup_left hf.2)⟩
  have h6 : part (J ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}) i ⊓
      LinearMap.ker (lineRestr K).toLinearMap =
      Pol (Fin 4) (Fr K) i ⊓ LinearMap.ker (lineRestr K).toLinearMap := by
    ext f
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    have h7 := lineRestr_eq_zero.1 h.2
    exact (sup_le_sup_right le_sup_right _ : _ ≤ J ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}) h7
  rw [h4, finrank_pol, Fintype.card_fin, mc_two_eq] at h2
  rw [h5, h6] at h3
  change _ + finrank _ (part (J ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}) i) = _ at h1
  omega

theorem lineForms_mul {J : Ideal (Sf K)} {i : ℕ} {f : MvPolynomial (Fin 2) (Fr K)}
    (hf : f ∈ lineForms J i) (g : MvPolynomial (Fin 2) (Fr K)) {m : ℕ}
    (hg : g ∈ Pol (Fin 2) (Fr K) m) : g * f ∈ lineForms J (m + i) := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine ⟨incl 0 1 g * a, ⟨mul_mem_pol (incl_mem hg) ha.1, J.mul_mem_left _ ha.2⟩, ?_⟩
  change lineRestr K (incl 0 1 g * a) = g * lineRestr K a
  rw [map_mul, restr_incl (by decide)]

/-- The solutions of `X 2 ^ u f ∈ V`, for a space `V` that does not depend on `X 2`, restrict to
binary forms all of whose multiples lie in the restriction of `V`. -/
theorem sol_map_le_colon [CharZero K] {V : Submodule (Fr K) (Sf K)}
    (h0 : ∀ f ∈ V, move 2 0 f ∈ V) (h1 : ∀ f ∈ V, move 2 1 f ∈ V) {i u : ℕ} (hu : u ≤ i) :
    (sol V (X 2) i u).map (lineRestr K).toLinearMap ≤
      colon (V.map (lineRestr K).toLinearMap) i u := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  have hmove : ∀ j : Fin 4, X j ∈ Ideal.span {(X 3 : Sf K)} ⊔ Ideal.span {X 2} ∨
      ∃ D : Derivation ℤ (Sf K) (Sf K), PreservesDegree D ∧ D (X 2) = X j ∧ ∀ f ∈ V, D f ∈ V := by
    intro j
    rcases all_cases j with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨move 2 0, move_preserves 2 0, by rw [move_X, ite_eq_left rfl], h0⟩
    · exact Or.inr ⟨move 2 1, move_preserves 2 1, by rw [move_X, ite_eq_left rfl], h1⟩
    · exact Or.inl (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    · exact Or.inl (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
  have h2 := sol_le_colon (isHomogeneous_X (Fr K) 2) (V := V)
    (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hmove hu
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨h3, h4⟩ := h2 hf
  refine ⟨restr_mem h3, fun g hg => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h4 _ (incl_mem (α := 0) (β := 1) hg))
  refine ⟨a, ha, ?_⟩
  change lineRestr K a = g * lineRestr K f
  have h5 := congrArg (lineRestr K) hab
  rw [map_add, lineRestr_eq_zero.2 hb, add_zero, map_mul, restr_incl (by decide)] at h5
  exact h5

/-- An ideal generated by fixed equations and by variables that do not move is stable. -/
theorem move_mem_sup {J J' : Ideal (Sf K)} {j l : Fin 4} (h : ∀ f ∈ J, move j l f ∈ J)
    (h' : ∀ f ∈ J', move j l f ∈ J') : ∀ f ∈ J ⊔ J', move j l f ∈ J ⊔ J' := by
  intro f hf
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  rw [map_add]
  exact add_mem (Ideal.mem_sup_left (h a ha)) (Ideal.mem_sup_right (h' b hb))

theorem move_mem_span {g : Sf K} {j l : Fin 4} (h : move j l g = 0) :
    ∀ f ∈ Ideal.span {g}, move j l f ∈ Ideal.span {g} := by
  intro f hf
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  rw [Derivation.leibniz, h, smul_zero, zero_add, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)

theorem move_mem_part {J : Ideal (Sf K)} {j l : Fin 4} (h : ∀ f ∈ J, move j l f ∈ J) {n : ℕ} :
    ∀ f ∈ part J n, move j l f ∈ part J n :=
  fun f hf => ⟨move_preserves j l n f hf.1, h f hf.2⟩

theorem move_mem_killed {J : Ideal (Sf K)} {H : Sf K} {j l : Fin 4} (h : ∀ f ∈ J, move j l f ∈ J)
    (hH : move j l H = 0) {n : ℕ} : ∀ f ∈ killed J H n, move j l f ∈ killed J H n := by
  intro f hf
  refine ⟨move_preserves j l n f hf.1, ?_⟩
  have h1 := h _ hf.2
  change move j l (H * f) ∈ J at h1
  rwa [Derivation.leibniz, hH, smul_zero, add_zero, smul_eq_mul] at h1

theorem X_regular (i : Fin 4) (f : Sf K) (h : X i * f ∈ (⊥ : Ideal (Sf K))) :
    f ∈ (⊥ : Ideal (Sf K)) := by
  rw [Ideal.mem_bot] at h ⊢
  exact (mul_eq_zero.1 h).resolve_left (X_ne_zero i)

section Main

variable [CharZero K] {Φ : Fun (Fin 4) K} {e : ℕ}

/-- **The bound for the first kernel.** For a fixed form `P`, possibly zero, the ranks of the powers
of `X 2` on the elements of degree `i - 1` of `A / (P)` killed by `X 3` are bounded by the
solutions on the general line. -/
theorem sum_rank_le (hΦ : Φ ∈ Form (Fin 4) K e) {i d : ℕ} (hi : 1 ≤ i) (hie : i ≤ e)
    {P : MvPolynomial (Fin 4) K} (hP : P ∈ Pol (Fin 4) K d) (hd : d ≤ i)
    (hreg : ∀ f, X 3 * f ∈ Ideal.span {phi K P} → f ∈ Ideal.span {phi K P}) (N : ℕ) :
    ∑ u ∈ Finset.range N, finrank (Fr K) (((killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) (i - 1)).map
        (LinearMap.mulLeft (Fr K) (X 2 ^ u))).map (quo (gen Φ ⊔ Ideal.span {phi K P}))) ≤
      ∑ u ∈ Finset.Ico 1 (i + 1), ∑ v ∈ Finset.Ico u (i + 1), finrank (Fr K)
        ((sol (part (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) i) (X 2) i v).map
          (quo (Ideal.span {phi K P} ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}))) := by
  have : CharZero (Fr K) := charZero_of_injective_algebraMap (algebraMap K (Fr K)).injective
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hPd := phi_mem_pol hP
  have h1 := pencil_le (D := move 3 2) (move_preserves 3 2) (isHomogeneous_X (Fr K) 3)
    (isHomogeneous_X (Fr K) 2) (by rw [move_X, ite_eq_left rfl])
    (by rw [move_X, ite_eq_right (by decide)]) (move_phi 3 2 P) (lift_mem hΦ)
    (Nat.add_sub_cancel' hie) hPd hd (fun f hf => move_mem_gen 3 2 hf)
    (W := killed (gen Φ ⊔ Ideal.span {phi K P}) (X 3) n) (fun f => mem_killed) N
  have h2 : hilbertFunction (gen Φ ⊔ Ideal.span {phi K P}) n ≤
      hilbertFunction (Ideal.span {phi K P}) n := hilbertFunction_mono le_sup_right n
  rw [← hilbertFunction_sup_of_regular (span_isHomogeneous hPd) (isHomogeneous_X (Fr K) 3) hreg n]
    at h2
  rw [← Finset.sum_range_reflect] at h2
  have h3 : ∀ u ∈ Finset.range (n + 1),
      finrank (Fr K) (((Pol (Fin 4) (Fr K) (n - u)).map
        (LinearMap.mulLeft (Fr K) (X 2 ^ (u + 1)))).map
          (quo (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}))) +
      finrank (Fr K) ((sol (part (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) (n + 1)) (X 2)
        (n + 1) (u + 1)).map (quo (Ideal.span {phi K P} ⊔ Ideal.span {X 3}))) =
      hilbertFunction (Ideal.span {phi K P} ⊔ Ideal.span {X 3}) (n + 1 - 1 - u) := by
    intro u hu
    have := finrank_pow_add_sol (b := Ideal.span {phi K P} ⊔ Ideal.span {X 3})
      (J := gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) (sup_le_sup_right le_sup_right _)
      (isHomogeneous_X (Fr K) 2) (n := n + 1) (u := u + 1)
      (by have := Finset.mem_range.1 hu; omega)
    rw [show n + 1 - (u + 1) = n - u by omega] at this
    rw [show n + 1 - 1 - u = n - u by omega]
    exact this
  rw [← Finset.sum_congr rfl h3, Finset.sum_add_distrib] at h2
  have h4 : ∑ u ∈ Finset.range (n + 1), finrank (Fr K) ((sol (part (gen Φ ⊔ Ideal.span {phi K P} ⊔
      Ideal.span {X 3}) (n + 1)) (X 2) (n + 1) (u + 1)).map
        (quo (Ideal.span {phi K P} ⊔ Ideal.span {X 3}))) ≤
      ∑ u ∈ Finset.Ico 1 (n + 1 + 1), ∑ v ∈ Finset.Ico u (n + 1 + 1), finrank (Fr K)
        ((sol (part (gen Φ ⊔ Ideal.span {phi K P} ⊔ Ideal.span {X 3}) (n + 1)) (X 2) (n + 1) v).map
          (quo (Ideal.span {phi K P} ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}))) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [add_comm 1 u]
    exact finrank_sol_le ((span_isHomogeneous hPd).sup (span_isHomogeneous (isHomogeneous_X _ 3)))
      (isHomogeneous_X (Fr K) 2)
      (inf_le_inf_left _ (sup_le_sup_right (le_sup_right : _ ≤ gen Φ ⊔ _) _))
      (by have := Finset.mem_range.1 hu; omega)
  rw [Nat.add_sub_cancel]
  dsimp only [gen] at *
  omega

omit [CharZero K] in
/-- The elements killed by `X 3` are dual to the hyperplane section. -/
theorem finrank_killed (hΦ : Φ ∈ Form (Fin 4) K e) {n m : ℕ} (h : m + n = e) :
    finrank (Fr K) ((killed (gen Φ) (X 3) n).map (quo (gen Φ))) =
      hilbertFunction (gen Φ ⊔ Ideal.span {X 3}) m := by
  have h1 := finrank_perp (lift_mem hΦ) h (le_sup_left : gen Φ ≤ gen Φ ⊔ Ideal.span {X 3})
  have h2 : killed (gen Φ) (X 3) n = perp (lift Φ) (gen Φ ⊔ Ideal.span {X 3}) m n := ?_
  · rw [h2]
    exact h1
  refine le_antisymm ?_ ?_
  · intro f hf
    refine mem_perp_of_mul hf.1 fun p hp => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [add_mul, mul_assoc]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hf.2)
  · intro f hf
    refine ⟨perp_le hf, ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact mem_kerIdeal_of_lt (lift_mem hΦ) (a := 1 + n) (by omega)
        (mul_mem_pol (isHomogeneous_X _ 3) (perp_le hf))
    · exact mul_mem_of_perp (lift_mem hΦ) h (isHomogeneous_X (Fr K) 3)
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) hm hf

/-- The Hilbert function of a hyperplane section does not increase in the upper half. -/
theorem section_antitone (hK : TwoSection K) (hΦ : Φ ∈ Form (Fin 4) K e) (h0 : Φ ≠ 0) {j : ℕ}
    (hj : e < 2 * (j + 1)) : hilbertFunction (gen Φ ⊔ Ideal.span {X 3}) (j + 1) ≤
      hilbertFunction (gen Φ ⊔ Ideal.span {X 3}) j := by
  have hom := (kerIdeal_isHomogeneous (lift_mem hΦ)).sup
    (span_isHomogeneous (isHomogeneous_X (Fr K) 3))
  have h1 := hilbertFunction_sup_span hom (isHomogeneous_X (Fr K) 2) j
    (W := killed (gen Φ ⊔ Ideal.span {X 3}) (X 2) j) fun f => mem_killed
  have h2 := hilbertFunction_add (gen Φ ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}) (j + 1)
  have h3 : Pol (Fin 4) (Fr K) (j + 1) ⊓
      (gen Φ ⊔ Ideal.span {X 3} ⊔ Ideal.span {X 2}).restrictScalars (Fr K) =
      Pol (Fin 4) (Fr K) (j + 1) := by
    have : Infinite K := inferInstance
    refine inf_eq_left.2 fun f hf => ?_
    have := pol_le_two hK hΦ h0 (show (3 : Fin 4) ≠ 2 by decide) hj f hf
    rwa [Ideal.span_insert, ← sup_assoc] at this
  rw [h3] at h2
  dsimp only [gen] at *
  omega

omit [CharZero K] in
/-- The first difference of the Hilbert function in terms of a hyperplane section. -/
theorem hilbert_step (hΦ : Φ ∈ Form (Fin 4) K e) {n : ℕ} (hn : n ≤ e) :
    hilbertFunction (gen Φ ⊔ Ideal.span {X 3}) (n + 1) + hilbertFunction (gen Φ) n =
      hilbertFunction (gen Φ) (n + 1) + hilbertFunction (gen Φ ⊔ Ideal.span {X 3}) (e - n) := by
  rw [hilbertFunction_sup_span (kerIdeal_isHomogeneous (lift_mem hΦ)) (isHomogeneous_X (Fr K) 3) n
    (W := killed (gen Φ) (X 3) n) fun f => mem_killed, finrank_killed hΦ (Nat.sub_add_cancel hn)]

omit [CharZero K] in
/-- The Hilbert function of a hyperplane section grows by at most the two-fold section. -/
theorem section_growth (hΦ : Φ ∈ Form (Fin 4) K e) (i : ℕ) :
    hilbertFunction (gen Φ ⊔ Ideal.span {X 3}) (i + 1) + finrank (Fr K) (lineForms (gen Φ) (i + 1)) ≤
      hilbertFunction (gen Φ ⊔ Ideal.span {X 3}) i + (i + 2) := by
  have hom := (kerIdeal_isHomogeneous (lift_mem hΦ)).sup
    (span_isHomogeneous (isHomogeneous_X (Fr K) 3))
  have h1 := hilbertFunction_sup_span hom (isHomogeneous_X (Fr K) 2) i
    (W := killed (gen Φ ⊔ Ideal.span {X 3}) (X 2) i) fun f => mem_killed
  have h2 := hilbertFunction_line (kerIdeal_isHomogeneous (lift_mem hΦ)) (i + 1)
  dsimp only [gen] at *
  omega

omit [CharZero K] in
theorem lineForms_sup {J : Ideal (Sf K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin 4) (Fr K))) (i : ℕ) :
    lineForms (J ⊔ Ideal.span {X 3}) i = lineForms J i := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      exists_add_of_mem_sup hJ (span_isHomogeneous (isHomogeneous_X _ 3)) hf.1 hf.2
    refine ⟨a, ha, ?_⟩
    change lineRestr K a = lineRestr K (a + b)
    rw [map_add, lineRestr_eq_zero.2 (Ideal.mem_sup_left hb.2), add_zero]
  · exact map_mono fun f hf => ⟨hf.1, Ideal.mem_sup_left hf.2⟩

theorem finrank_sol_line (hΦ : Φ ∈ Form (Fin 4) K e) {i v : ℕ} (hv : v ≤ i) :
    finrank (Fr K) ((sol (part (gen Φ ⊔ Ideal.span {X 3}) i) (X 2) i v).map
      (quo (Ideal.span {X 3} ⊔ Ideal.span {X 2}))) ≤ colonDim (lineForms (gen Φ) i) i v := by
  have h2 : ∀ l : Fin 4, ∀ f ∈ part (gen Φ ⊔ Ideal.span {X 3}) i,
      move 2 l f ∈ part (gen Φ ⊔ Ideal.span {X 3}) i := fun l =>
    move_mem_part (move_mem_sup (fun f hf => move_mem_gen 2 l hf)
      (move_mem_span (by rw [move_X, ite_eq_right (by decide)])))
  have : FiniteDimensional (Fr K) (sol (part (gen Φ ⊔ Ideal.span {X 3}) i) (X 2) i v) :=
    finite_of_le_pol (sol_le _ _ _ _)
  have h3 := sol_map_le_colon (h2 0) (h2 1) hv
  change _ ≤ colon (lineForms (gen Φ ⊔ Ideal.span {X 3}) i) i v at h3
  rw [lineForms_sup (kerIdeal_isHomogeneous (lift_mem hΦ))] at h3
  rw [finrank_quo_of_ker (f := (lineRestr K).toLinearMap) fun _ => lineRestr_eq_zero, colonDim, ite_eq_left hv]
  have := finite_colon (lineForms (gen Φ) i) i v
  exact finrank_mono h3

omit [CharZero K] in
theorem hilbertFunction_X3 (i : ℕ) : hilbertFunction (Ideal.span {(X 3 : Sf K)}) i = tri (i + 1) := by
  have h5 : ∀ n, ∑ m ∈ Finset.range (n + 1), hilbertFunction (Ideal.span {(X 3 : Sf K)}) m =
      Nat.multichoose 4 n := by
    intro n
    have h6 := hilbertFunction_sup_of_regular (Ideal.IsHomogeneous.bot _)
      (isHomogeneous_X (Fr K) 3) (X_regular 3) n
    have h7 := hilbertFunction_add (⊥ : Ideal (Sf K)) n
    rw [bot_sup_eq] at h6
    have h8 : Pol (Fin 4) (Fr K) n ⊓ (⊥ : Ideal (Sf K)).restrictScalars (Fr K) = ⊥ := by
      rw [restrictScalars_bot, inf_bot_eq]
    rw [h8, finrank_bot, finrank_pol, Fintype.card_fin] at h7
    omega
  rw [← mc_three_eq]
  cases i with
  | zero => simpa using h5 0
  | succ i =>
    have h6 := h5 i
    have h7 := h5 (i + 1)
    rw [Finset.sum_range_succ, h6] at h7
    have h8 : Nat.multichoose 4 (i + 1) = Nat.multichoose 3 (i + 1) + Nat.multichoose 4 i :=
      Nat.multichoose_succ_succ 3 i
    omega

/-- The dimension of the equations of the hyperplane section is bounded by the profile. -/
theorem section_relations_le (hΦ : Φ ∈ Form (Fin 4) K e) (i : ℕ) :
    tri (i + 1) ≤ hilbertFunction (gen Φ ⊔ Ideal.span {X 3}) i +
      ∑ v ∈ Finset.range (i + 1), colonDim (lineForms (gen Φ) i) i v := by
  have h1 := finrank_pow_add_sol (b := Ideal.span {(X 3 : Sf K)}) (J := gen Φ ⊔ Ideal.span {X 3})
    le_sup_right (isHomogeneous_X (Fr K) 2) (Nat.zero_le i)
  have h2 : LinearMap.mulLeft (Fr K) ((X 2 : Sf K) ^ 0) = LinearMap.id := by ext; simp
  rw [h2, Submodule.map_id, Nat.sub_zero, finrank_quo_pol] at h1
  have h3 := finrank_sol_le (span_isHomogeneous (isHomogeneous_X (Fr K) 3))
    (isHomogeneous_X (Fr K) 2) (V := part (gen Φ ⊔ Ideal.span {X 3}) i)
    (inf_le_inf_left _ (le_sup_right : _ ≤ gen Φ ⊔ _)) (Nat.zero_le i)
  rw [← hilbertFunction_X3 (K := K), ← h1, Finset.range_eq_Ico]
  refine Nat.add_le_add_left (h3.trans (Finset.sum_le_sum fun v hv => ?_)) _
  exact finrank_sol_line hΦ (by have := Finset.mem_Ico.1 hv; omega)

/-- **The pencil inequality.** The ranks of the powers of `X 2` on the elements of degree `i - 1`
killed by `X 3` are bounded by the profile of the restricted equations. -/
theorem sum_rank_le_profile (hΦ : Φ ∈ Form (Fin 4) K e) {i : ℕ} (hi : 1 ≤ i) (hie : i ≤ e)
    {S : Multiset ℕ} (hS : ∀ v, colonDim (lineForms (gen Φ) i) i v = (S.map fun q => q - v).sum)
    (N : ℕ) :
    ∑ u ∈ Finset.range N, finrank (Fr K) (((killed (gen Φ) (X 3) (i - 1)).map
        (LinearMap.mulLeft (Fr K) (X 2 ^ u))).map (quo (gen Φ))) ≤ (S.map tet).sum := by
  have h1 := sum_rank_le hΦ hi hie (zero_mem (Pol (Fin 4) K 0)) (Nat.zero_le i)
    (by rw [map_zero, Ideal.span_singleton_zero]; exact X_regular 3) N
  rw [map_zero, Ideal.span_singleton_zero, sup_bot_eq, bot_sup_eq] at h1
  refine h1.trans ?_
  calc _ ≤ ∑ u ∈ Finset.Ico 1 (i + 1), (S.map fun q => tri (q - u)).sum := by
        refine Finset.sum_le_sum fun u hu => ?_
        refine (Finset.sum_le_sum (g := fun v => (S.map fun q => q - v).sum) fun v hv => ?_).trans ?_
        · rw [← hS]
          exact finrank_sol_line hΦ (by have := Finset.mem_Ico.1 hv; omega)
        · rw [finset_sum_multiset_sum]
          exact multiset_sum_mono S fun q _ => sum_Ico_sub_le q u (i + 1)
    _ ≤ _ := by
        rw [finset_sum_multiset_sum]
        refine multiset_sum_mono S fun q _ => ?_
        have := sum_Ico_tri_le q 1 (i + 1)
        rwa [Nat.add_sub_cancel] at this

end Main

end GorensteinFourSI
