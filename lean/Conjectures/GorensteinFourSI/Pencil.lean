import Conjectures.GorensteinFourSI.Duality
import Mathlib.RingTheory.Derivation.Basic

/-!
# Moving a linear form in a pencil

A derivation `D` of the polynomial ring replaces the parameter of a moving linear form. If
`D L = M` and `D M = 0`, the iterated derivatives of an element killed by `L` behave like the Taylor
coefficients of a kernel element along the pencil `L + z M`. Two such families of coefficients are
orthogonal. This gives an upper bound for the ranks of the powers of `M` on the kernel of `L`.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply hilbertFunction)
open ZanelloLevelFirstHalf (quo ker_quo finrank_quo_add finrank_map_add rk orth mem_orth rk_add_orth
  rk_comm mul_mem_pol)

variable {F : Type*} [Field F] {σ : Type*}

/-- For a linear map `N` and a space `T`, the images under `N ^ u` of the parts of `T` killed by
`N ^ (u + 1)` have together at most the dimension of `T`. -/
theorem sum_finrank_ker_le {V : Type*} [AddCommGroup V] [Module F V] (N : V →ₗ[F] V)
    (T : Submodule F V) [FiniteDimensional F T] (n : ℕ) :
    ∑ u ∈ Finset.range n, finrank F ((T ⊓ LinearMap.ker (N ^ (u + 1))).map (N ^ u)) ≤
      finrank F T := by
  have key : ∑ u ∈ Finset.range n, finrank F ((T ⊓ LinearMap.ker (N ^ (u + 1))).map (N ^ u)) ≤
      finrank F ↥(T ⊓ LinearMap.ker (N ^ n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have : FiniteDimensional F ↥(T ⊓ LinearMap.ker (N ^ (n + 1))) :=
        finiteDimensional_of_le inf_le_left
      have h1 := finrank_map_add (T ⊓ LinearMap.ker (N ^ (n + 1))) (N ^ n)
      have h2 : T ⊓ LinearMap.ker (N ^ (n + 1)) ⊓ LinearMap.ker (N ^ n) =
          T ⊓ LinearMap.ker (N ^ n) := by
        rw [inf_assoc]
        refine congrArg _ (inf_eq_right.2 ?_)
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        rw [pow_succ', Module.End.mul_apply, hx, map_zero]
      rw [h2] at h1
      omega
  exact key.trans (finrank_mono inf_le_left)

/-- A derivation of the polynomial ring that preserves the degree of forms. It need not be linear
over the field. -/
def PreservesDegree (D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F)) : Prop :=
  ∀ n, ∀ f ∈ Pol σ F n, D f ∈ Pol σ F n

theorem PreservesDegree.exists_C {D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F)}
    (hD : PreservesDegree D) (c : F) : ∃ c', D (C c) = C c' := by
  have h := hD 0 _ (isHomogeneous_C σ c)
  rw [mem_homogeneousSubmodule, ← totalDegree_zero_iff_isHomogeneous,
    totalDegree_eq_zero_iff_eq_C] at h
  exact ⟨_, h⟩

theorem PreservesDegree.smul {D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F)}
    (hD : PreservesDegree D) (c : F) : ∃ c' : F, ∀ f, D (c • f) = c • D f + c' • f := by
  obtain ⟨c', hc'⟩ := hD.exists_C c
  refine ⟨c', fun f => ?_⟩
  rw [smul_eq_C_mul, Derivation.leibniz, hc', smul_eq_C_mul, smul_eq_C_mul, smul_eq_mul,
    smul_eq_mul, mul_comm f]

/-- The span of all iterated derivatives of the elements of `W`. -/
noncomputable def orbit (D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F))
    (W : Submodule F (MvPolynomial σ F)) : Submodule F (MvPolynomial σ F) :=
  span F {f | ∃ n, ∃ w ∈ W, f = D^[n] w}

theorem le_orbit (D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F))
    (W : Submodule F (MvPolynomial σ F)) : W ≤ orbit D W :=
  fun w hw => subset_span ⟨0, w, hw, rfl⟩

theorem iterate_mem {D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F)}
    {T : Submodule F (MvPolynomial σ F)} (hT : ∀ f ∈ T, D f ∈ T) (n : ℕ) {f : MvPolynomial σ F}
    (hf : f ∈ T) : D^[n] f ∈ T := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact hT _ ih

theorem orbit_le {D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F)}
    {W T : Submodule F (MvPolynomial σ F)} (hT : ∀ f ∈ T, D f ∈ T) (h : W ≤ T) : orbit D W ≤ T := by
  rw [orbit, span_le]
  rintro _ ⟨n, w, hw, rfl⟩
  exact iterate_mem hT n (h hw)

section Coefficients

variable {D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F)} {L M : MvPolynomial σ F}
  {J : Ideal (MvPolynomial σ F)}

/-- The recursion for the coefficients of a kernel element along a pencil. -/
theorem coeff_step (hL : D L = M) (hM : D M = 0) (hJ : ∀ f ∈ J, D f ∈ J) {w : MvPolynomial σ F}
    (hw : L * w ∈ J) (n : ℕ) : L * D^[n + 1] w + (n + 1 : ℕ) * (M * D^[n] w) ∈ J := by
  induction n with
  | zero =>
    have := hJ _ hw
    rw [Derivation.leibniz, hL, smul_eq_mul, smul_eq_mul] at this
    simpa [mul_comm w M] using this
  | succ n ih =>
    have := hJ _ ih
    rw [map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, hL, hM,
      Derivation.map_natCast] at this
    simp only [smul_eq_mul, mul_zero, add_zero, ← Function.iterate_succ_apply' D] at this
    convert this using 1
    push_cast
    ring

theorem pow_coeff (hL : D L = M) (hM : D M = 0) (hJ : ∀ f ∈ J, D f ∈ J) {w : MvPolynomial σ F}
    (hw : L * w ∈ J) (u : ℕ) :
    L ^ u * D^[u] w - ((-1) ^ u * (u.factorial : ℕ)) * (M ^ u * w) ∈ J := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h1 := J.mul_mem_left (L ^ u) (coeff_step hL hM hJ hw u)
    have h2 := J.mul_mem_left (-((u + 1 : ℕ) * M)) ih
    convert J.add_mem h1 h2 using 1
    rw [Nat.factorial_succ]
    push_cast
    ring

/-- The coefficients of a kernel element of `W` contribute the ranks of the powers of `M`. -/
theorem sum_pow_le [CharZero F] (hL : D L = M) (hM : D M = 0) (hJ : ∀ f ∈ J, D f ∈ J)
    {W T : Submodule F (MvPolynomial σ F)} [FiniteDimensional F T] (hT : ∀ f ∈ T, D f ∈ T)
    (hWT : W ≤ T) (hW : ∀ w ∈ W, L * w ∈ J) (n : ℕ) :
    ∑ u ∈ Finset.range n, finrank F ((W.map (LinearMap.mulLeft F (M ^ u))).map (quo J)) ≤
      finrank F (T.map (quo J)) := by
  let N : (MvPolynomial σ F ⧸ J) →ₗ[F] (MvPolynomial σ F ⧸ J) :=
    LinearMap.mulLeft F (Ideal.Quotient.mk J L)
  have hN : ∀ u f, (N ^ u) (quo J f) = quo J (L ^ u * f) := by
    intro u f
    rw [show N ^ u = LinearMap.mulLeft F (Ideal.Quotient.mk J L ^ u) from LinearMap.pow_mulLeft ..]
    change _ * Ideal.Quotient.mk J f = Ideal.Quotient.mk J _
    rw [map_mul, map_pow]
  refine le_trans (Finset.sum_le_sum fun u _ => ?_) (sum_finrank_ker_le N (T.map (quo J)) n)
  have : FiniteDimensional F ↥(T.map (quo J) ⊓ LinearMap.ker (N ^ (u + 1))) :=
    finiteDimensional_of_le inf_le_left
  refine finrank_mono ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  have h1 := pow_coeff hL hM hJ (hW w hw) u
  have h2 : ((-1) ^ u * (u.factorial : F)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (Nat.cast_ne_zero.2 u.factorial_ne_zero)
  have h3 : (((-1) ^ u * (u.factorial : ℕ)) : MvPolynomial σ F) * (M ^ u * w) =
      ((-1) ^ u * (u.factorial : F)) • (M ^ u * w) := by
    rw [smul_eq_C_mul]
    simp
  rw [h3] at h1
  refine ⟨((-1) ^ u * (u.factorial : F))⁻¹ • quo J (D^[u] w), ⟨smul_mem _ _
    (mem_map_of_mem (iterate_mem hT u (hWT hw))), ?_⟩, ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, hN]
    refine smul_eq_zero_of_right _ (Ideal.Quotient.eq_zero_iff_mem.2 ?_)
    have h4 := J.mul_mem_left L h1
    have h5 := (J.restrictScalars F).smul_mem ((-1) ^ u * (u.factorial : F))
      (J.mul_mem_left (M ^ u) (hW w hw))
    convert J.add_mem h4 h5 using 1
    rw [smul_eq_C_mul, smul_eq_C_mul]
    ring
  · rw [map_smul, hN]
    have h4 : quo J (L ^ u * D^[u] w) = ((-1) ^ u * (u.factorial : F)) • quo J (M ^ u * w) := by
      rw [← map_smul, ← sub_eq_zero, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h1
    rw [h4, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rfl

/-- The coefficients along a pencil of two kernel elements are orthogonal. -/
theorem coeff_mul_coeff [CharZero F] {I : Ideal (MvPolynomial σ F)} (hL : D L = M) (hM : D M = 0)
    (hJ : ∀ f ∈ J, D f ∈ J) (hI : ∀ f ∈ I, D f ∈ I) {w v : MvPolynomial σ F} (hw : L * w ∈ J)
    (hv : L * v ∈ I) (hJv : ∀ f ∈ J, f * v ∈ I) (a b : ℕ) : L * (D^[a] w * D^[b] v) ∈ I := by
  have h1 : ∀ b, ∀ f ∈ J, f * D^[b] v ∈ I := by
    intro b
    induction b with
    | zero => exact hJv
    | succ b ih =>
      intro f hf
      have h2 := hI _ (ih f hf)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← Function.iterate_succ_apply' D] at h2
      have h3 := ih _ (hJ f hf)
      rw [mul_comm] at h3
      exact (I.add_mem_iff_left h3).1 h2
  have key : ∀ b a, M * (D^[a] w * D^[b] v) ∈ I := by
    have h2 : ∀ b a, L * (D^[a + 1] w * D^[b] v) ∈ I → M * (D^[a] w * D^[b] v) ∈ I := by
      intro b a h
      have h3 := h1 b _ (coeff_step hL hM hJ hw a)
      have h4 := I.sub_mem h3 h
      have h5 : ((a + 1 : ℕ) : F) • (M * (D^[a] w * D^[b] v)) ∈ I := by
        convert h4 using 1
        rw [smul_eq_C_mul, map_natCast]
        ring
      have h6 := (I.restrictScalars F).smul_mem ((a + 1 : ℕ) : F)⁻¹ h5
      rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 a.succ_ne_zero), one_smul] at h6
    intro b
    induction b with
    | zero =>
      intro a
      refine h2 0 a ?_
      convert I.mul_mem_left (D^[a + 1] w) hv using 1
      simp only [Function.iterate_zero, id]
      ring
    | succ b ih =>
      intro a
      refine h2 (b + 1) a ?_
      have h3 := I.mul_mem_left (D^[a + 1] w) (coeff_step hL hM hI hv b)
      have h4 := I.mul_mem_left ((b + 1 : ℕ) : MvPolynomial σ F) (ih (a + 1))
      convert I.sub_mem h3 h4 using 1
      ring
  cases b with
  | zero =>
    convert I.mul_mem_left (D^[a] w) hv using 1
    simp only [Function.iterate_zero, id]
    ring
  | succ b =>
    have h3 := I.mul_mem_left (D^[a] w) (coeff_step hL hM hI hv b)
    have h4 := I.mul_mem_left ((b + 1 : ℕ) : MvPolynomial σ F) (key b a)
    convert I.sub_mem h3 h4 using 1
    ring

end Coefficients

/-- **The pencil inequality.** Let `I = kerIdeal Φ` be a Gorenstein ideal of socle degree
`n + 1 + j`, let `J = I + (P)`, and let `W` consist of the forms of degree `n` that `L` multiplies
into `J`. The ranks of the powers of `M` on `W` modulo `J` and the ranks of the positive powers of
`M` into the piece of degree `n + 1` of `S / (J + (L))` have together at most the dimension of the
piece of degree `n` of `S / J`. -/
theorem pencil_le [Finite σ] [CharZero F]
    {D : Derivation ℤ (MvPolynomial σ F) (MvPolynomial σ F)} (hD : PreservesDegree D)
    {L M P : MvPolynomial σ F} (hL1 : L ∈ Pol σ F 1) (hM1 : M ∈ Pol σ F 1) (hL : D L = M)
    (hM : D M = 0) (hP : D P = 0) {Φ : Fun σ F} {e n j d : ℕ} (hΦ : Φ ∈ Form σ F e)
    (h : n + 1 + j = e) (hPd : P ∈ Pol σ F d) (hd : d ≤ n + 1)
    (hI : ∀ f ∈ kerIdeal Φ, D f ∈ kerIdeal Φ) {W : Submodule F (MvPolynomial σ F)}
    (hW : ∀ f, f ∈ W ↔ f ∈ Pol σ F n ∧ L * f ∈ kerIdeal Φ ⊔ Ideal.span {P}) (N : ℕ) :
    ∑ u ∈ Finset.range N, finrank F ((W.map (LinearMap.mulLeft F (M ^ u))).map
        (quo (kerIdeal Φ ⊔ Ideal.span {P}))) +
      ∑ u ∈ Finset.range (n + 1), finrank F (((Pol σ F (n - u)).map
        (LinearMap.mulLeft F (M ^ (u + 1)))).map
          (quo (kerIdeal Φ ⊔ Ideal.span {P} ⊔ Ideal.span {L}))) ≤
      hilbertFunction (kerIdeal Φ ⊔ Ideal.span {P}) n := by
  set I := kerIdeal Φ
  set J := I ⊔ Ideal.span {P}
  set K := J ⊔ Ideal.span {L}
  have hIJ : I ≤ J := le_sup_left
  have hIK : I ≤ K := hIJ.trans le_sup_left
  have hJ : ∀ f ∈ J, D f ∈ J := by
    intro f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, Derivation.leibniz, hP, smul_zero, zero_add, smul_eq_mul, mul_comm P]
    exact J.add_mem (hIJ (hI a ha)) (J.mul_mem_left _ (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self P)))
  let W' := perp Φ K (n + 1) j
  have hWn : W ≤ Pol σ F n := fun f hf => ((hW f).1 hf).1
  have hW'j : W' ≤ Pol σ F j := perp_le
  let E := orbit D W
  let E' := orbit D W'
  have hE : E ≤ Pol σ F n := orbit_le (hD n) hWn
  have hE' : E' ≤ Pol σ F j := orbit_le (hD j) hW'j
  have : FiniteDimensional F E := finite_of_le_pol hE
  have : FiniteDimensional F E' := finite_of_le_pol hE'
  have : FiniteDimensional F W' := finite_of_le_pol hW'j
  have hstab : ∀ (U : Submodule F (MvPolynomial σ F)), ∀ f ∈ orbit D U, D f ∈ orbit D U := by
    intro U f hf
    refine span_induction (p := fun f _ => D f ∈ orbit D U) ?_ (by rw [map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb) (fun c a ha' ha => ?_) hf
    · rintro _ ⟨m, w, hw, rfl⟩
      exact subset_span ⟨m + 1, w, hw, (Function.iterate_succ_apply' D m w).symm⟩
    · obtain ⟨c', hc'⟩ := hD.smul c
      rw [hc']
      exact add_mem (smul_mem _ _ ha) (smul_mem _ _ ha')
  have hW'P : ∀ v ∈ W', L * v ∈ I ∧ ∀ f ∈ J, f * v ∈ I := by
    intro v hv
    refine ⟨mul_mem_of_perp hΦ h hL1 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self L))
      (by omega) hv, fun f hf => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [add_mul, mul_assoc]
    exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ (mul_mem_of_perp hΦ h hPd
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))) hd hv))
  have h1 := sum_pow_le hL hM hJ (hstab W) (le_orbit D W) (fun w hw => ((hW w).1 hw).2) N
  have h2 := sum_pow_le hL hM hI (hstab W') (le_orbit D W') (fun w hw => (hW'P w hw).1) (n + 2)
  change _ ≤ finrank F (E.map _) at h1
  change _ ≤ finrank F (E'.map _) at h2
  rw [Finset.sum_range_succ'] at h2
  have h3 : ∀ u ∈ Finset.range (n + 1),
      finrank F ((W'.map (LinearMap.mulLeft F (M ^ (u + 1)))).map (quo I)) =
      finrank F (((Pol σ F (n - u)).map (LinearMap.mulLeft F (M ^ (u + 1)))).map (quo K)) := by
    intro u hu
    have hu' := Finset.mem_range.1 hu
    have h4 : M ^ (u + 1) ∈ Pol σ F (u + 1) := by
      have := IsHomogeneous.pow (show M.IsHomogeneous 1 from hM1) (u + 1)
      rwa [one_mul] at this
    exact finrank_mul_perp hΦ h (by omega) hIK h4
  rw [Finset.sum_congr rfl h3] at h2
  have h5 : LinearMap.mulLeft F (M ^ 0) = LinearMap.id := by ext; simp
  rw [h5, Submodule.map_id] at h2
  -- orthogonality of the two orbits
  have h6 : ∀ f ∈ E, ∀ g ∈ E', L * (f * g) ∈ I := by
    intro f hf g hg
    refine span_induction (p := fun f _ => L * (f * g) ∈ I) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [add_mul, mul_add]; exact I.add_mem ha hb)
      (fun c a _ ha => ?_) hf
    · rintro _ ⟨a, w, hw, rfl⟩
      refine span_induction (p := fun g _ => L * (D^[a] w * g) ∈ I) ?_ (by simp)
        (fun a b _ _ ha hb => by rw [mul_add, mul_add]; exact I.add_mem ha hb)
        (fun c a _ ha => ?_) hg
      · rintro _ ⟨b, v, hv, rfl⟩
        exact coeff_mul_coeff hL hM hJ hI ((hW w).1 hw).2 (hW'P v hv).1 (hW'P v hv).2 a b
      · rw [mul_smul_comm, mul_smul_comm]
        exact (I.restrictScalars F).smul_mem c ha
    · rw [smul_mul_assoc, mul_smul_comm]
      exact (I.restrictScalars F).smul_mem c ha
  have hE'J : ∀ v ∈ E', ∀ f ∈ J, f * v ∈ I := by
    intro v hv f hf
    have h8 : ∀ b, ∀ v, (∀ f ∈ J, f * v ∈ I) → ∀ f ∈ J, f * D^[b] v ∈ I := by
      intro b v hJv
      induction b with
      | zero => exact hJv
      | succ b ih =>
        intro f hf
        have h2 := hI _ (ih f hf)
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← Function.iterate_succ_apply' D] at h2
        have h3 := ih _ (hJ f hf)
        rw [mul_comm] at h3
        exact (I.add_mem_iff_left h3).1 h2
    refine span_induction (p := fun v _ => f * v ∈ I) ?_ (by simp)
      (fun a b _ _ ha hb => by rw [mul_add]; exact I.add_mem ha hb) (fun c a _ ha => ?_) hv
    · rintro _ ⟨b, v, hv, rfl⟩
      exact h8 b v (hW'P v hv).2 f hf
    · rw [mul_smul_comm]; exact (I.restrictScalars F).smul_mem c ha
  have h9 := rk_add_orth (F := con L Φ) (P := E') (Q := Pol σ F n)
  have h10 := rk_add_orth (F := con L Φ) (P := Pol σ F n) (Q := E')
  rw [rk_comm] at h10
  have h11 : orth (con L Φ) E' (Pol σ F n) ≤ W' := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := mem_orth.1 hv
    have h12 : L * v ∈ I := by
      refine mem_kerIdeal_of_pol hΦ (by omega : 1 + j + n = e) (mul_mem_pol hL1 (hE' hv1))
        fun u hu => ?_
      rw [mul_assoc]
      exact hv2 u hu
    refine mem_perp_of_mul (hE' hv1) fun p hp => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hp
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [add_mul, mul_assoc]
    exact I.add_mem (hE'J v hv1 a ha) (I.mul_mem_left _ h12)
  have h12 : E ≤ orth (con L Φ) (Pol σ F n) E' := by
    intro f hf
    refine mem_orth.2 ⟨hE hf, fun g hg => ?_⟩
    have := mem_kerIdeal.1 (h6 f hf g hg) 1
    rwa [mul_one] at this
  have h13 := finrank_mono h11
  have : FiniteDimensional F (orth (con L Φ) (Pol σ F n) E') := finite_of_le_pol inf_le_left
  have h14 := finrank_mono h12
  have h15 := finrank_quo_add J E
  have h16 := finrank_quo_add J (Pol σ F n)
  have h17 := finrank_quo_add I E'
  have h18 := finrank_quo_add I W'
  have h19 : E ⊓ J.restrictScalars F = Pol σ F n ⊓ J.restrictScalars F := by
    ext f
    exact ⟨fun h => ⟨hE h.1, h.2⟩, fun h => ⟨le_orbit D W ((hW f).2 ⟨h.1, J.mul_mem_left L h.2⟩),
      h.2⟩⟩
  have h20 : E' ⊓ I.restrictScalars F = W' ⊓ I.restrictScalars F := by
    ext f
    exact ⟨fun h => ⟨mem_perp_of_mul (hE' h.1) fun p _ => I.mul_mem_left p h.2, h.2⟩,
      fun h => ⟨le_orbit D W' h.1, h.2⟩⟩
  rw [h19] at h15
  rw [h20] at h17
  rw [finrank_quo_pol] at h16
  omega

end GorensteinFourSI
