import Conjectures.GorensteinFourSI.Pencil

/-!
# Solutions of `H ^ u f ∈ V` for a moving linear form `H`

Let `V` be a space of forms of degree `n` that does not depend on the general linear form `H`. The
dimension of the solutions of `H ^ u f ∈ V` is bounded by the dimensions of their restrictions to
`H = 0`, and the restrictions for `u + 1` are carried by all linear forms to those for `u`.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol hilbertFunction)
open ZanelloLevelFirstHalf (quo ker_quo finrank_quo_add finrank_map_add mul_mem_pol pol_mul_pol)

variable {F : Type*} [Field F] {σ : Type*}

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The forms `f` of degree `n - u` with `H ^ u * f ∈ V`. -/
noncomputable def sol (V : Submodule F (MvPolynomial σ F)) (H : MvPolynomial σ F) (n u : ℕ) :
    Submodule F (MvPolynomial σ F) :=
  Pol σ F (n - u) ⊓ V.comap (LinearMap.mulLeft F (H ^ u))

theorem mem_sol {V : Submodule F (MvPolynomial σ F)} {H : MvPolynomial σ F} {n u : ℕ}
    {f : MvPolynomial σ F} : f ∈ sol V H n u ↔ f ∈ Pol σ F (n - u) ∧ H ^ u * f ∈ V := Iff.rfl

theorem sol_le (V : Submodule F (MvPolynomial σ F)) (H : MvPolynomial σ F) (n u : ℕ) :
    sol V H n u ≤ Pol σ F (n - u) := inf_le_left

/-- The forms `f` of degree `n - u` all of whose multiples of degree `n` lie in `U`. -/
def colon (U : Submodule F (MvPolynomial σ F)) (n u : ℕ) : Submodule F (MvPolynomial σ F) where
  carrier := {f | f ∈ Pol σ F (n - u) ∧ ∀ g ∈ Pol σ F u, g * f ∈ U}
  zero_mem' := ⟨zero_mem _, fun g _ => by rw [mul_zero]; exact zero_mem _⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun g hg => by
    rw [mul_add]; exact add_mem (ha.2 g hg) (hb.2 g hg)⟩
  smul_mem' c f hf := ⟨smul_mem _ _ hf.1, fun g hg => by
    rw [mul_smul_comm]; exact smul_mem _ _ (hf.2 g hg)⟩

theorem colon_le (U : Submodule F (MvPolynomial σ F)) (n u : ℕ) :
    colon U n u ≤ Pol σ F (n - u) := fun _ h => h.1

/-- Writing a form in `b + (H)`, for a homogeneous ideal `b`, with homogeneous summands. -/
theorem exists_homogeneous_add {b : Ideal (MvPolynomial σ F)}
    (hb : b.IsHomogeneous (homogeneousSubmodule σ F)) {H : MvPolynomial σ F} (hH : H ∈ Pol σ F 1)
    {m : ℕ} {f : MvPolynomial σ F} (hf : f ∈ Pol σ F m) (hfb : f ∈ b ⊔ Ideal.span {H}) :
    ∃ a ∈ part b m, (m = 0 ∧ f = a) ∨ ∃ s ∈ Pol σ F (m - 1), 1 ≤ m ∧ f = a + H * s := by
  classical
  obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hfb
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hc
  have h1 := homogeneousComponent_of_mem (m := m) hf
  rw [ite_eq_left rfl, ← hac, map_add] at h1
  have h2 : ∀ j, homogeneousComponent m (homogeneousComponent j s * H) =
      if m = j + 1 then homogeneousComponent j s * H else 0 := fun j => by
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous j s).mul hH)]
  have h3 : homogeneousComponent m (s * H) = ∑ j ∈ Finset.range (s.totalDegree + 1),
      if m = j + 1 then homogeneousComponent j s * H else 0 := by
    conv_lhs => rw [← sum_homogeneousComponent s, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun j _ => h2 j
  refine ⟨homogeneousComponent m a, ⟨homogeneousComponent_isHomogeneous m a,
    homogeneousComponent_mem_of_mem hb ha m⟩, ?_⟩
  rcases m with _ | m
  · left
    refine ⟨rfl, ?_⟩
    rw [← hac, ← h1, h3, Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), add_zero]
  · right
    refine ⟨homogeneousComponent m s, homogeneousComponent_isHomogeneous m s, by omega, ?_⟩
    have h4 : homogeneousComponent (m + 1) (s * H) = homogeneousComponent m s * H := by
      rw [h3]
      simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with h
      · rfl
      · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]
    rw [← hac, ← h1, h4, mul_comm H]

variable [Finite σ]

theorem finrank_quo_le_add {b : Ideal (MvPolynomial σ F)}
    (hb : b.IsHomogeneous (homogeneousSubmodule σ F)) {H : MvPolynomial σ F} (hH : H ∈ Pol σ F 1)
    {n : ℕ} {V : Submodule F (MvPolynomial σ F)} (hbV : part b n ≤ V) {u : ℕ} (hu : u ≤ n) :
    finrank F ((sol V H n u).map (quo b)) ≤
      finrank F ((sol V H n u).map (quo (b ⊔ Ideal.span {H}))) +
        if u < n then finrank F ((sol V H n (u + 1)).map (quo b)) else 0 := by
  have : FiniteDimensional F (sol V H n u) := finite_of_le_pol (sol_le V H n u)
  have h1 := finrank_quo_add b (sol V H n u)
  have h2 := finrank_quo_add (b ⊔ Ideal.span {H}) (sol V H n u)
  set X := sol V H n u ⊓ (b ⊔ Ideal.span {H}).restrictScalars F
  have : FiniteDimensional F X := finiteDimensional_of_le inf_le_left
  have h3 := finrank_quo_add b X
  have h4 : X ⊓ b.restrictScalars F = sol V H n u ⊓ b.restrictScalars F := by
    ext f
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Ideal.mem_sup_left h.2⟩, h.2⟩⟩
  rw [h4] at h3
  have h5 : finrank F (X.map (quo b)) ≤
      if u < n then finrank F ((sol V H n (u + 1)).map (quo b)) else 0 := by
    split_ifs with hun
    · have : FiniteDimensional F (sol V H n (u + 1)) := finite_of_le_pol (sol_le V H n _)
      have h6 : X.map (quo b) ≤ ((sol V H n (u + 1)).map (quo b)).map
          (LinearMap.mulLeft F (Ideal.Quotient.mk b H)) := by
        rintro _ ⟨f, ⟨hf, hfb⟩, rfl⟩
        obtain ⟨a, ha, ⟨h0, -⟩ | ⟨s, hs, -, rfl⟩⟩ := exists_homogeneous_add hb hH hf.1 hfb
        · omega
        refine ⟨quo b s, mem_map_of_mem ⟨by rwa [Nat.sub_sub] at hs, ?_⟩, ?_⟩
        · change H ^ (u + 1) * s ∈ V
          have h7 : H ^ u * (a + H * s) ∈ V := hf.2
          have h8 : H ^ u * a ∈ V := by
            refine hbV ⟨?_, b.mul_mem_left _ ha.2⟩
            have h9 := IsHomogeneous.pow (show H.IsHomogeneous 1 from hH) u
            rw [one_mul] at h9
            have := mul_mem_pol h9 ha.1
            rwa [Nat.add_sub_cancel' hu] at this
          convert sub_mem h7 h8 using 1
          ring
        · change Ideal.Quotient.mk b H * Ideal.Quotient.mk b s = Ideal.Quotient.mk b (a + H * s)
          rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 ha.2, zero_add]
      exact (finrank_mono h6).trans (finrank_map_le _ _)
    · have h6 : X.map (quo b) = ⊥ := by
        rw [eq_bot_iff]
        rintro _ ⟨f, ⟨hf, hfb⟩, rfl⟩
        obtain ⟨a, ha, ⟨-, rfl⟩ | ⟨s, hs, h0, rfl⟩⟩ := exists_homogeneous_add hb hH hf.1 hfb
        · exact Ideal.Quotient.eq_zero_iff_mem.2 ha.2
        · omega
      rw [h6, finrank_bot]
  omega

/-- The solutions of `H ^ u f ∈ V` modulo `b` are bounded by their restrictions to `H = 0`. -/
theorem finrank_sol_le {b : Ideal (MvPolynomial σ F)}
    (hb : b.IsHomogeneous (homogeneousSubmodule σ F)) {H : MvPolynomial σ F} (hH : H ∈ Pol σ F 1)
    {n : ℕ} {V : Submodule F (MvPolynomial σ F)} (hbV : part b n ≤ V) {u : ℕ} (hu : u ≤ n) :
    finrank F ((sol V H n u).map (quo b)) ≤ ∑ v ∈ Finset.Ico u (n + 1),
      finrank F ((sol V H n v).map (quo (b ⊔ Ideal.span {H}))) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hu
  induction k generalizing u with
  | zero =>
    have h1 := finrank_quo_le_add hb hH hbV hu
    rw [ite_eq_right (by omega)] at h1
    rw [Finset.sum_Ico_succ_top hu, Finset.Ico_eq_empty (by omega), Finset.sum_empty, zero_add]
    obtain rfl : n = u := by omega
    exact h1
  | succ k ih =>
    have h1 := finrank_quo_le_add hb hH hbV hu
    rw [ite_eq_left (by omega)] at h1
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have := ih (u := u + 1) (by omega) (by omega)
    omega

omit [Finite σ] in
/-- Differentiation of `H ^ (u + 1) f ∈ V` in a direction in which `H` moves. -/
theorem exists_mem_sol [CharZero F] {D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F)}
    (hD : PreservesDegree D) {H Y : MvPolynomial σ F} (hH : H ∈ Pol σ F 1) (hY : Y ∈ Pol σ F 1)
    (hDH : D H = Y) {V : Submodule F (MvPolynomial σ F)} (hV : ∀ f ∈ V, D f ∈ V) {n u : ℕ}
    (hu : u + 1 ≤ n) {f : MvPolynomial σ F} (hf : f ∈ sol V H n (u + 1)) :
    ∃ g ∈ sol V H n u, Y * f - g ∈ Ideal.span {H} := by
  have h0 : ((u + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 u.succ_ne_zero
  refine ⟨Y * f + ((u + 1 : ℕ) : F)⁻¹ • (H * D f), ⟨?_, ?_⟩, ?_⟩
  · have h1 := mul_mem_pol hY hf.1
    have h2 := mul_mem_pol hH (hD _ _ hf.1)
    rw [show 1 + (n - (u + 1)) = n - u by omega] at h1 h2
    exact add_mem h1 (smul_mem _ _ h2)
  · have h1 := hV _ (show H ^ (u + 1) * f ∈ V from hf.2)
    have h2 := smul_mem V ((u + 1 : ℕ) : F)⁻¹ h1
    change H ^ u * _ ∈ V
    convert h2 using 1
    rw [Derivation.leibniz, Derivation.leibniz_pow, hDH, mul_add, mul_smul_comm, smul_add,
      add_comm]
    congr 1
    · simp only [smul_eq_mul]
      congr 1
      ring
    · simp only [smul_eq_mul, Nat.add_sub_cancel, nsmul_eq_mul]
      rw [show f * (((u + 1 : ℕ) : MvPolynomial σ F) * (H ^ u * Y)) =
        ((u + 1 : ℕ) : F) • (H ^ u * (Y * f)) by rw [smul_eq_C_mul, map_natCast]; ring,
        smul_smul, inv_mul_cancel₀ h0, one_smul]
  · rw [show Y * f - (Y * f + ((u + 1 : ℕ) : F)⁻¹ • (H * D f)) =
      H * (-(((u + 1 : ℕ) : F)⁻¹ • D f)) by rw [smul_eq_C_mul, smul_eq_C_mul]; ring]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self H)

omit [Finite σ] in
/-- If every variable moves `H` or restricts to zero, the solutions of `H ^ u f ∈ V` restrict into
the forms all of whose multiples of degree `n` lie in the restriction of `V`. -/
theorem sol_le_colon [CharZero F] {H : MvPolynomial σ F} (hH : H ∈ Pol σ F 1)
    {V : Submodule F (MvPolynomial σ F)} {K : Ideal (MvPolynomial σ F)} (hHK : H ∈ K)
    (hmove : ∀ i : σ, X i ∈ K ∨ ∃ D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F),
      PreservesDegree D ∧ D H = X i ∧ ∀ f ∈ V, D f ∈ V) {n u : ℕ} (hu : u ≤ n) :
    sol V H n u ≤ colon (V ⊔ K.restrictScalars F) n u := by
  have step : ∀ u, u + 1 ≤ n → ∀ y ∈ Pol σ F 1, ∀ f ∈ sol V H n (u + 1),
      y * f ∈ sol V H n u ⊔ K.restrictScalars F := by
    intro u hu y hy f hf
    have h1 : Pol σ F 1 ≤ (sol V H n u ⊔ K.restrictScalars F).comap (LinearMap.mulRight F f) := by
      rw [Pol, homogeneousSubmodule_one_eq_span_X, span_le]
      rintro _ ⟨i, rfl⟩
      change X i * f ∈ sol V H n u ⊔ K.restrictScalars F
      rcases hmove i with h | ⟨D, hD, hDH, hV⟩
      · exact mem_sup_right (K.mul_mem_right f h)
      · obtain ⟨g, hg, hgf⟩ := exists_mem_sol hD hH (isHomogeneous_X F i) hDH hV hu hf
        rw [← add_sub_cancel g (X i * f)]
        exact add_mem (mem_sup_left hg)
          (mem_sup_right (((Ideal.span_singleton_le_iff_mem _).2 hHK) hgf))
    exact h1 hy
  have key : ∀ u, u ≤ n → ∀ g ∈ Pol σ F u, ∀ f ∈ sol V H n u, g * f ∈ V ⊔ K.restrictScalars F := by
    intro u
    induction u with
    | zero =>
      intro _ g hg f hf
      rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
        totalDegree_eq_zero_iff_eq_C] at hg
      rw [hg, ← smul_eq_C_mul]
      refine smul_mem _ _ (mem_sup_left ?_)
      have := hf.2
      simpa using this
    | succ u ih =>
      intro hu g hg f hf
      have hg' : g ∈ Pol σ F u * Pol σ F 1 := by rw [pol_mul_pol]; exact hg
      refine Submodule.mul_induction_on hg' (fun a ha y hy => ?_) fun a b ha hb => by
        rw [add_mul]; exact add_mem ha hb
      obtain ⟨s, hs, k, hk, hsk⟩ := Submodule.mem_sup.1 (step u hu y hy f hf)
      rw [mul_assoc, ← hsk, mul_add]
      exact add_mem (ih (by omega) a ha s hs) (mem_sup_right (K.mul_mem_left a hk))
  exact fun f hf => ⟨hf.1, fun g hg => key u hu g hg f hf⟩

end GorensteinFourSI
