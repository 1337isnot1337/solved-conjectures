import Conjectures.GorensteinFourSI.Surface

/-!
# The comparison of two quotients

For a homogeneous ideal `J` and a form `p` this module compares the hyperplane sections of the
quotients by `J`, by `J + (p)` and by the colon ideal `J : p`.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form hilbertFunction hilbertFunction_add)
open ZanelloLevelFirstHalf (quo finrank_quo_add finrank_map_add mul_mem_pol)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type*} [Field F] {σ : Type*}

/-- Images of a space under two maps with nested kernels. -/
theorem finrank_map_le_of_ker {V V₁ V₂ : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V₁]
    [Module F V₁] [AddCommGroup V₂] [Module F V₂] {Γ : Submodule F V} [FiniteDimensional F Γ]
    {f₁ : V →ₗ[F] V₁} {f₂ : V →ₗ[F] V₂} (h : ∀ x ∈ Γ, f₂ x = 0 → f₁ x = 0) :
    finrank F (Γ.map f₁) ≤ finrank F (Γ.map f₂) := by
  have h1 := finrank_map_add Γ f₁
  have h2 := finrank_map_add Γ f₂
  have : FiniteDimensional F ↥(Γ ⊓ LinearMap.ker f₁) := finiteDimensional_of_le inf_le_left
  have h3 := finrank_mono (show Γ ⊓ LinearMap.ker f₂ ≤ Γ ⊓ LinearMap.ker f₁ from
    fun x hx => ⟨hx.1, h x hx.1 hx.2⟩)
  omega

/-- Two spaces of polynomials in a linear relation, modulo two ideals. -/
theorem finrank_quo_le_of_relation {A B : Submodule F (MvPolynomial σ F)} [FiniteDimensional F A]
    [FiniteDimensional F B] {J J₁ J₂ : Ideal (MvPolynomial σ F)} {x y s t : MvPolynomial σ F}
    (hex : ∀ u ∈ A, ∃ w ∈ B, x * u - y * w ∈ J)
    (h : ∀ u ∈ A, ∀ w ∈ B, x * u - y * w ∈ J → t * w ∈ J₂ → s * u ∈ J₁) :
    finrank F ((A.map (LinearMap.mulLeft F s)).map (quo J₁)) ≤
      finrank F ((B.map (LinearMap.mulLeft F t)).map (quo J₂)) := by
  let Γ : Submodule F (MvPolynomial σ F × MvPolynomial σ F) := A.prod B ⊓
    (J.restrictScalars F).comap ((LinearMap.mulLeft F x).comp (LinearMap.fst F _ _) -
      (LinearMap.mulLeft F y).comp (LinearMap.snd F _ _))
  have hfin : FiniteDimensional F (A.prod B) := by
    have h1 : FiniteDimensional F (LinearMap.range (A.subtype.prodMap B.subtype)) := inferInstance
    rwa [LinearMap.range_prodMap, range_subtype, range_subtype] at h1
  have : FiniteDimensional F Γ := finiteDimensional_of_le inf_le_left
  let f₁ := ((quo J₁).comp (LinearMap.mulLeft F s)).comp (LinearMap.fst F (MvPolynomial σ F)
    (MvPolynomial σ F))
  let f₂ := ((quo J₂).comp (LinearMap.mulLeft F t)).comp (LinearMap.snd F (MvPolynomial σ F)
    (MvPolynomial σ F))
  have h1 : (A.map (LinearMap.mulLeft F s)).map (quo J₁) ≤ Γ.map f₁ := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨w, hw, h2⟩ := hex u hu
    exact ⟨(u, w), ⟨⟨hu, hw⟩, h2⟩, rfl⟩
  have h2 : Γ.map f₂ ≤ (B.map (LinearMap.mulLeft F t)).map (quo J₂) := by
    rintro _ ⟨⟨u, w⟩, ⟨⟨-, hw⟩, -⟩, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  refine (finrank_mono h1).trans ((finrank_map_le_of_ker (f₂ := f₂) ?_).trans (finrank_mono h2))
  rintro ⟨u, w⟩ ⟨⟨hu, hw⟩, h3⟩ h4
  exact Ideal.Quotient.eq_zero_iff_mem.2 (h u hu w hw h3 (Ideal.Quotient.eq_zero_iff_mem.1 h4))

theorem map_mulLeft_one (A : Submodule F (MvPolynomial σ F)) : A.map (LinearMap.mulLeft F 1) = A := by
  rw [LinearMap.mulLeft_one, Submodule.map_id]

variable [Finite σ] {J CI : Ideal (MvPolynomial σ F)} {p L T : MvPolynomial σ F} {d i j a l : ℕ}

/-- The section of the quotient by `J` in terms of the sections of the other two quotients. -/
theorem section_le (hp : p ∈ Pol σ F d) (hj : d + j = i) (hCI : ∀ f, f ∈ CI ↔ p * f ∈ J) :
    hilbertFunction (CI ⊔ Ideal.span {L}) j + hilbertFunction (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i ≤
      hilbertFunction (J ⊔ Ideal.span {L}) i +
        finrank F ((killed (J ⊔ Ideal.span {L}) p j).map (quo (CI ⊔ Ideal.span {L}))) := by
  set B := J ⊔ Ideal.span {L}
  set A := CI ⊔ Ideal.span {L}
  have hBfd : FiniteDimensional F (part B i) := finite_of_le_pol inf_le_left
  have hKfd : FiniteDimensional F (killed B p j) := finite_of_le_pol (killed_le _ _ _)
  have hPfd : FiniteDimensional F (Pol σ F j) := finite_of_le_pol le_rfl
  have hAB : ∀ f ∈ A, p * f ∈ B := by
    intro f hf
    obtain ⟨c, hc, v, hv, rfl⟩ := Submodule.mem_sup.1 hf
    rw [mul_add]
    exact add_mem (Ideal.mem_sup_left ((hCI c).1 hc)) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hv))
  have h1 := hilbertFunction_add A j
  have h2 := hilbertFunction_add B i
  have h3 := hilbertFunction_add (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i
  have h4 := finrank_quo_add A (killed B p j)
  have h5 : killed B p j ⊓ A.restrictScalars F = Pol σ F j ⊓ A.restrictScalars F := by
    ext f
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hAB f h.2⟩, h.2⟩⟩
  rw [h5] at h4
  set E := (Pol σ F j).map (LinearMap.mulLeft F p)
  have h6 := finrank_map_add (Pol σ F j) (LinearMap.mulLeft F p)
  have h7 := finrank_map_add (killed B p j) (LinearMap.mulLeft F p)
  have h8 : killed B p j ⊓ LinearMap.ker (LinearMap.mulLeft F p) =
      Pol σ F j ⊓ LinearMap.ker (LinearMap.mulLeft F p) := by
    ext f
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    have h9 : p * f = 0 := h.2
    change p * f ∈ B
    rw [h9]
    exact B.zero_mem
  rw [h8] at h7
  have h9 : E ⊓ part B i ≤ (killed B p j).map (LinearMap.mulLeft F p) := by
    rintro _ ⟨⟨u, hu, rfl⟩, h10⟩
    exact ⟨u, ⟨hu, h10.2⟩, rfl⟩
  have h10 := finrank_mono h9
  have h11 := Submodule.finrank_sup_add_finrank_inf_eq E (part B i)
  have h12 : E ⊔ part B i ≤ part (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i := by
    refine sup_le ?_ (inf_le_inf_left _ (sup_le_sup_right (le_sup_left : J ≤ J ⊔ _) _))
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hj ▸ mul_mem_pol hp hu, ?_⟩
    exact Ideal.mem_sup_left (Ideal.mem_sup_right
      (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  have : FiniteDimensional F (part (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i) :=
    finite_of_le_pol inf_le_left
  have h13 := finrank_mono h12
  change finrank F E + _ = _ at h6
  change _ + finrank F (part B i) = _ at h2
  change _ + finrank F (part (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i) = _ at h3
  omega

/-- The equations of the section of the quotient by `J + (p)`. -/
theorem section_surface_le (hp : p ∈ Pol σ F d) (hL : L ∈ Pol σ F 1) (hj : d + j = i) :
    hilbertFunction (Ideal.span {L}) i ≤ hilbertFunction (Ideal.span {L}) j +
      finrank F ((part (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i).map
        (quo (Ideal.span {p} ⊔ Ideal.span {L}))) +
      hilbertFunction (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i := by
  have hfd : ∀ I : Ideal (MvPolynomial σ F), FiniteDimensional F (part I i) := fun I =>
    finite_of_le_pol inf_le_left
  have hPfd : FiniteDimensional F (Pol σ F j) := finite_of_le_pol le_rfl
  have h1 := hilbertFunction_add (Ideal.span {L}) i
  have h2 := hilbertFunction_add (Ideal.span {L}) j
  have h3 := hilbertFunction_add (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i
  have h4 := finrank_quo_add (Ideal.span {p} ⊔ Ideal.span {L})
    (part (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i)
  have h5 : part (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i ⊓
      (Ideal.span {p} ⊔ Ideal.span {L}).restrictScalars F = part (Ideal.span {p} ⊔ Ideal.span {L}) i := by
    ext f
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (sup_le_sup_right
      (le_sup_right : _ ≤ J ⊔ _) _ : Ideal.span {p} ⊔ Ideal.span {L} ≤ _) h.2⟩, h.2⟩⟩
  rw [h5] at h4
  -- the multiples of `p` modulo the hyperplane
  set E := (Pol σ F j).map (LinearMap.mulLeft F p)
  have h6 : part (Ideal.span {p} ⊔ Ideal.span {L}) i ≤ E ⊔ part (Ideal.span {L}) i := by
    intro f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_sup (span_isHomogeneous hp)
      (span_isHomogeneous hL) hf.1 hf.2
    refine add_mem (mem_sup_left ?_) (mem_sup_right hb)
    rcases exists_form_mul hp ha.1 ha.2 with rfl | ⟨-, c, hc, rfl⟩
    · exact zero_mem _
    · rw [show i - d = j by omega] at hc
      exact ⟨c, hc, mul_comm _ _⟩
  have h7 := finrank_mono h6
  have h8 := Submodule.finrank_sup_add_finrank_inf_eq E (part (Ideal.span {L}) i)
  have h9 := finrank_map_add (Pol σ F j) (LinearMap.mulLeft F p)
  have h10 := finrank_map_add (Pol σ F j ⊓ (Ideal.span {L}).restrictScalars F) (LinearMap.mulLeft F p)
  have h11 : (Pol σ F j ⊓ (Ideal.span {L}).restrictScalars F).map (LinearMap.mulLeft F p) ≤
      E ⊓ part (Ideal.span {L}) i := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, hu.1, rfl⟩, hj ▸ mul_mem_pol hp hu.1, Ideal.mul_mem_left _ _ hu.2⟩
  have h12 := finrank_mono h11
  have h13 := finrank_mono (show Pol σ F j ⊓ (Ideal.span {L}).restrictScalars F ⊓
    LinearMap.ker (LinearMap.mulLeft F p) ≤ Pol σ F j ⊓ LinearMap.ker (LinearMap.mulLeft F p) from
      fun f hf => ⟨hf.1.1, hf.2⟩)
  change finrank F E + _ = _ at h9
  change _ + finrank F (part (Ideal.span {L}) i) = _ at h1
  change _ + finrank F (part (J ⊔ Ideal.span {p} ⊔ Ideal.span {L}) i) = _ at h3
  omega

/-- **The kernel of multiplication by `p` between the sections.** -/
theorem kernel_add_rank_le (hJ : J.IsHomogeneous (homogeneousSubmodule σ F)) (hp : p ∈ Pol σ F d)
    (hL : L ∈ Pol σ F 1) (hj : d + j = i) (hCI : ∀ f, f ∈ CI ↔ p * f ∈ J) :
    finrank F ((killed (J ⊔ Ideal.span {L}) p j).map (quo (CI ⊔ Ideal.span {L}))) +
      finrank F (((Pol σ F j).map (LinearMap.mulLeft F T)).map (quo (CI ⊔ Ideal.span {L}))) ≤
      finrank F (((killed (J ⊔ Ideal.span {p}) L (i - 1)).map (LinearMap.mulLeft F T)).map
        (quo (J ⊔ Ideal.span {p}))) + hilbertFunction (CI ⊔ Ideal.span {L}) j := by
  have hKfd : FiniteDimensional F (killed (J ⊔ Ideal.span {L}) p j) :=
    finite_of_le_pol (killed_le _ _ _)
  have hDfd : FiniteDimensional F (killed (J ⊔ Ideal.span {p}) L (i - 1)) :=
    finite_of_le_pol (killed_le _ _ _)
  have hPfd : FiniteDimensional F (Pol σ F j) := finite_of_le_pol le_rfl
  have h1 := finrank_kernel_add_rank (J := CI ⊔ Ideal.span {L}) (killed (J ⊔ Ideal.span {L}) p j) T
    fun f _ hf => Ideal.mul_mem_left _ _ hf
  have h2 := finrank_kernel_add_rank (J := CI ⊔ Ideal.span {L}) (Pol σ F j) T
    fun f _ hf => Ideal.mul_mem_left _ _ hf
  have hfd2 : FiniteDimensional F ↥(Pol σ F j ⊓ ((CI ⊔ Ideal.span {L}).restrictScalars F).comap
      (LinearMap.mulLeft F T)) := finiteDimensional_of_le inf_le_left
  have h3 := finrank_mono (Submodule.map_mono (f := quo (CI ⊔ Ideal.span {L}))
    (inf_le_inf_right (((CI ⊔ Ideal.span {L}).restrictScalars F).comap (LinearMap.mulLeft F T))
      (killed_le (J ⊔ Ideal.span {L}) p j)))
  have h4 : finrank F (((killed (J ⊔ Ideal.span {L}) p j).map (LinearMap.mulLeft F T)).map
      (quo (CI ⊔ Ideal.span {L}))) ≤ finrank F (((killed (J ⊔ Ideal.span {p}) L (i - 1)).map
        (LinearMap.mulLeft F T)).map (quo (J ⊔ Ideal.span {p}))) := by
    refine finrank_quo_le_of_relation (J := J) (x := p) (y := L) (fun u hu => ?_)
      fun u _ w _ h5 h6 => ?_
    · obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_mem_sup hJ (span_isHomogeneous hL)
        (hj ▸ mul_mem_pol hp hu.1) hu.2
      have h7 : ∃ w ∈ Pol σ F (i - 1), b = L * w := by
        rcases exists_form_mul hL hb.1 hb.2 with rfl | ⟨-, c, hc, rfl⟩
        · exact ⟨0, zero_mem _, (mul_zero _).symm⟩
        · exact ⟨c, hc, mul_comm _ _⟩
      obtain ⟨w, hw, rfl⟩ := h7
      change a + L * w = p * u at hab
      have h8 : p * u - L * w ∈ J := by
        rw [← hab, add_sub_cancel_right]
        exact ha.2
      refine ⟨w, ⟨hw, ?_⟩, h8⟩
      change L * w ∈ J ⊔ Ideal.span {p}
      rw [show L * w = p * u - (p * u - L * w) by ring]
      exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_left h8)
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h6
      obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      have h7 : T * u - L * v ∈ CI := by
        rw [hCI, show p * (T * u - L * v) = T * (p * u - L * w) + L * (T * w - v * p) by ring, ← hab,
          add_sub_cancel_right]
        exact add_mem (J.mul_mem_left _ h5) (J.mul_mem_left _ ha)
      rw [← sub_add_cancel (T * u) (L * v)]
      exact add_mem (Ideal.mem_sup_left h7)
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
  change _ = hilbertFunction _ _ at h2
  refine le_trans (Nat.add_le_add_right (h1.ge.trans (Nat.add_le_add h3 h4)) _) ?_
  rw [← h2]
  exact le_of_eq (by abel)

/-- The forms `v` with `p v` in a space of forms modulo `J`. -/
noncomputable def divided (J : Ideal (MvPolynomial σ F)) (p : MvPolynomial σ F)
    (A : Submodule F (MvPolynomial σ F)) (l : ℕ) : Submodule F (MvPolynomial σ F) :=
  Pol σ F l ⊓ (A ⊔ J.restrictScalars F).comap (LinearMap.mulLeft F p)

/-- **Division by `p`.** A space of forms has the dimension of its image modulo `J + (p)` and of its
quotients by `p`. -/
theorem finrank_le_divided (hJ : J.IsHomogeneous (homogeneousSubmodule σ F)) (hp : p ∈ Pol σ F d)
    (hCI : ∀ f, f ∈ CI ↔ p * f ∈ J) {A : Submodule F (MvPolynomial σ F)} {n : ℕ}
    (hA : A ≤ Pol σ F n) (hl : l + d = n) :
    finrank F (A.map (quo J)) ≤ finrank F (A.map (quo (J ⊔ Ideal.span {p}))) +
      finrank F ((divided J p A l).map (quo CI)) := by
  have hAfd : FiniteDimensional F A := finite_of_le_pol hA
  have hDfd : FiniteDimensional F (divided J p A l) := finite_of_le_pol inf_le_left
  set A' := A ⊓ (J ⊔ Ideal.span {p}).restrictScalars F
  have hA'fd : FiniteDimensional F A' := finiteDimensional_of_le inf_le_left
  have h1 := finrank_quo_add J A
  have h2 := finrank_quo_add (J ⊔ Ideal.span {p}) A
  have h3 := finrank_quo_add J A'
  have h4 : A' ⊓ J.restrictScalars F = A ⊓ J.restrictScalars F := by
    ext f
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Ideal.mem_sup_left h.2⟩, h.2⟩⟩
  rw [h4] at h3
  have h5 := finrank_quo_le_of_relation (A := A') (B := divided J p A l) (J := J) (J₁ := J)
    (J₂ := CI) (x := 1) (y := p) (s := 1) (t := 1) (fun u hu => by
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_sup hJ (span_isHomogeneous hp)
        (hA hu.1) hu.2
      have h7 : ∃ w ∈ Pol σ F l, b = p * w := by
        rcases exists_form_mul hp hb.1 hb.2 with rfl | ⟨-, c, hc, rfl⟩
        · exact ⟨0, zero_mem _, (mul_zero _).symm⟩
        · rw [show n - d = l by omega] at hc
          exact ⟨c, hc, mul_comm _ _⟩
      obtain ⟨w, hw, rfl⟩ := h7
      refine ⟨w, ⟨hw, ?_⟩, by rw [one_mul, add_sub_cancel_right]; exact ha.2⟩
      change p * w ∈ A ⊔ J.restrictScalars F
      rw [show p * w = (a + p * w) - a by ring]
      exact sub_mem (mem_sup_left hu.1) (mem_sup_right ha.2))
    fun u _ w _ h6 h7 => by
      rw [one_mul] at h6 h7 ⊢
      rw [← sub_add_cancel u (p * w)]
      exact add_mem h6 ((hCI w).1 h7)
  rw [map_mulLeft_one, map_mulLeft_one] at h5
  change _ + finrank F A' = _ at h2
  omega

omit [Finite σ] in
theorem divided_killed (hCI : ∀ f, f ∈ CI ↔ p * f ∈ J) {A : Submodule F (MvPolynomial σ F)}
    (hA : ∀ f ∈ A, L * f ∈ J) {v : MvPolynomial σ F} (hv : v ∈ divided J p A l) : L * v ∈ CI := by
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hv.2
  change a + b = p * v at hab
  rw [hCI, mul_left_comm, ← hab, mul_add]
  exact add_mem (hA a ha) (J.mul_mem_left _ hb)

/-- **Duality of the ranks.** On a space of elements killed by `L`, the rank of a multiplication is
at most its rank on the complementary degree of the section. -/
theorem rank_le_dual {Ψ : Fun σ F} {f n : ℕ} (hΨ : Ψ ∈ Form σ F f) (hT : T ∈ Pol σ F a)
    (h : n + a + j = f) {Y : Submodule F (MvPolynomial σ F)} (hY : Y ≤ Pol σ F n)
    (hYL : ∀ y ∈ Y, L * y ∈ kerIdeal Ψ) :
    finrank F ((Y.map (LinearMap.mulLeft F T)).map (quo (kerIdeal Ψ))) ≤
      finrank F (((Pol σ F j).map (LinearMap.mulLeft F T)).map
        (quo (kerIdeal Ψ ⊔ Ideal.span {L}))) := by
  have hYfd : FiniteDimensional F Y := finite_of_le_pol hY
  have hPfd : FiniteDimensional F (Pol σ F j) := finite_of_le_pol le_rfl
  obtain ⟨v, u, hv, hu, hdet⟩ := exists_minor_of_rank hΨ h (A := (Y : Set (MvPolynomial σ F)))
    (span_eq Y) (Y := T) (fun y hy => by
      have := mul_mem_pol hT (hY hy); rwa [add_comm] at this) (span_eq (Pol σ F j))
  let w : Fin _ → ((Pol σ F j).map (LinearMap.mulLeft F T)).map
      (quo (kerIdeal Ψ ⊔ Ideal.span {L})) := fun k =>
    ⟨quo (kerIdeal Ψ ⊔ Ideal.span {L}) (T * u k), ⟨_, ⟨u k, hu k, rfl⟩, rfl⟩⟩
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∑ k, c k • (T * u k) ∈ kerIdeal Ψ ⊔ Ideal.span {L} := by
      have h2 := congrArg Subtype.val hc
      rw [Submodule.coe_sum] at h2
      refine Ideal.Quotient.eq_zero_iff_mem.1 (Eq.trans ?_ h2)
      change quo (kerIdeal Ψ ⊔ Ideal.span {L}) _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h1
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [← Matrix.det_transpose] at hdet
    have h3 := Matrix.linearIndependent_row_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hdet))
    refine congrFun (funext (Fintype.linearIndependent_iff.1 h3 c ?_) : c = 0)
    ext m
    rw [Finset.sum_apply, Pi.zero_apply]
    have h4 : Ψ ((∑ k, c k • (T * u k)) * v m) = 0 := by
      rw [← hxy, add_mul, map_add, mem_kerIdeal.1 hx, zero_add,
        show z * L * v m = L * v m * z by ring]
      exact mem_kerIdeal.1 (hYL _ (hv m)) z
    rw [Finset.sum_mul, map_sum] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_assoc, map_smul, show T * u k * v m = T * v m * u k by ring]
    rfl
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

end GorensteinFourSI
