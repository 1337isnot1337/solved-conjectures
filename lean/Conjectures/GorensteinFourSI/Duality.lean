import Conjectures.GorensteinFourSI.Defs

/-!
# Duality in a Gorenstein algebra

A form `Φ` of degree `e` defines the Gorenstein algebra `S / I` with `I = kerIdeal Φ`. For an ideal
`J` that contains `I`, the elements of complementary degree that `J` multiplies into `I` are dual to
a graded piece of `S / J`.
-/

namespace GorensteinFourSI

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol Fun Form con con_apply con_mul con_mem form_eq_zero ann hilbertFunction
  hilbertFunction_add ann_isHomogeneous)
open ZanelloLevelFirstHalf (quo ker_quo finrank_quo_add finrank_map_add rk orth mem_orth rk_add_orth
  rk_comm mul_mem_pol pair)

variable {F : Type*} [Field F] {σ : Type*}

/-- The ideal of all `g` with `Φ (g u) = 0` for all `u`. -/
noncomputable def kerIdeal (Φ : Fun σ F) : Ideal (MvPolynomial σ F) := ann (span F {Φ})

theorem mem_kerIdeal {Φ : Fun σ F} {g : MvPolynomial σ F} :
    g ∈ kerIdeal Φ ↔ ∀ u, Φ (g * u) = 0 := by
  constructor
  · intro h u
    have := h Φ (mem_span_singleton_self Φ)
    exact LinearMap.congr_fun this u
  · intro h G hG
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hG
    refine LinearMap.ext fun u => ?_
    simp [h u]

attribute [local instance] MvPolynomial.gradedAlgebra

theorem kerIdeal_isHomogeneous {Φ : Fun σ F} {e : ℕ} (hΦ : Φ ∈ Form σ F e) :
    (kerIdeal Φ).IsHomogeneous (homogeneousSubmodule σ F) :=
  ann_isHomogeneous ((span_singleton_le_iff_mem _ _).2 hΦ)

/-- A form of degree `a` lies in `kerIdeal Φ` if it is orthogonal to the forms of the complementary
degree. -/
theorem mem_kerIdeal_of_pol {Φ : Fun σ F} {e a b : ℕ} (hΦ : Φ ∈ Form σ F e) (h : a + b = e)
    {g : MvPolynomial σ F} (hg : g ∈ Pol σ F a) (hu : ∀ u ∈ Pol σ F b, Φ (g * u) = 0) :
    g ∈ kerIdeal Φ := by
  rw [mem_kerIdeal]
  have := form_eq_zero (con_mem hΦ hg h) hu
  exact fun u => LinearMap.congr_fun this u

theorem mem_kerIdeal_of_lt {Φ : Fun σ F} {e a : ℕ} (hΦ : Φ ∈ Form σ F e) (h : e < a)
    {g : MvPolynomial σ F} (hg : g ∈ Pol σ F a) : g ∈ kerIdeal Φ := by
  rw [mem_kerIdeal]
  exact fun u => LinearMap.congr_fun (ZanelloLevelInterval.con_eq_zero_of_lt hΦ h hg) u

theorem finrank_quo_pol (J : Ideal (MvPolynomial σ F)) (n : ℕ) :
    finrank F ((Pol σ F n).map (quo J)) = hilbertFunction J n := rfl

/-- The part of degree `n` of an ideal. -/
noncomputable abbrev part (J : Ideal (MvPolynomial σ F)) (n : ℕ) :
    Submodule F (MvPolynomial σ F) := Pol σ F n ⊓ J.restrictScalars F

variable [Finite σ]

theorem finite_of_le_pol {n : ℕ} {U : Submodule F (MvPolynomial σ F)} (h : U ≤ Pol σ F n) :
    FiniteDimensional F U := finiteDimensional_of_le h

/-- The orthogonal space of the orthogonal space of `N`, for a space `N` of forms of degree `i` that
contains the part of `kerIdeal Φ`. -/
theorem orth_orth {Φ : Fun σ F} {e i j : ℕ} (hΦ : Φ ∈ Form σ F e) (h : i + j = e)
    {N : Submodule F (MvPolynomial σ F)} (hN : N ≤ Pol σ F i) (hIN : part (kerIdeal Φ) i ≤ N) :
    orth Φ (Pol σ F i) (orth Φ (Pol σ F j) N) = N := by
  have h1 : FiniteDimensional F N := finite_of_le_pol hN
  have hle : N ≤ orth Φ (Pol σ F i) (orth Φ (Pol σ F j) N) := by
    intro f hf
    refine mem_orth.2 ⟨hN hf, fun g hg => ?_⟩
    rw [mul_comm]
    exact (mem_orth.1 hg).2 f hf
  have h2 : FiniteDimensional F (orth Φ (Pol σ F j) N) := finite_of_le_pol inf_le_left
  have h3 : FiniteDimensional F (orth Φ (Pol σ F i) (orth Φ (Pol σ F j) N)) :=
    finite_of_le_pol inf_le_left
  refine (eq_of_le_of_finrank_le hle ?_).symm
  have h4 := rk_add_orth (F := Φ) (P := Pol σ F i) (Q := orth Φ (Pol σ F j) N)
  have h5 := rk_add_orth (F := Φ) (P := orth Φ (Pol σ F j) N) (Q := Pol σ F i)
  have h6 := rk_add_orth (F := Φ) (P := Pol σ F j) (Q := N)
  have h7 := rk_add_orth (F := Φ) (P := N) (Q := Pol σ F j)
  have h8 := rk_add_orth (F := Φ) (P := Pol σ F i) (Q := Pol σ F j)
  have h9 := rk_add_orth (F := Φ) (P := Pol σ F j) (Q := Pol σ F i)
  have h10 : orth Φ N (Pol σ F j) = orth Φ (Pol σ F i) (Pol σ F j) := by
    ext f
    rw [mem_orth, mem_orth]
    exact ⟨fun h => ⟨hN h.1, h.2⟩, fun h' =>
      ⟨hIN ⟨h'.1, mem_kerIdeal_of_pol hΦ h h'.1 h'.2⟩, h'.2⟩⟩
  have h11 : orth Φ (orth Φ (Pol σ F j) N) (Pol σ F i) = orth Φ (Pol σ F j) (Pol σ F i) := by
    ext f
    rw [mem_orth, mem_orth, mem_orth]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun q hq => h.2 q (hN hq)⟩, h.2⟩⟩
  rw [h10] at h7
  rw [h11] at h5
  rw [rk_comm] at h5 h7 h9
  omega

/-- The forms of degree `j` that `J` multiplies into `kerIdeal Φ`, when `i + j` is the socle
degree. -/
noncomputable def perp (Φ : Fun σ F) (J : Ideal (MvPolynomial σ F)) (i j : ℕ) :
    Submodule F (MvPolynomial σ F) := orth Φ (Pol σ F j) (part J i)

omit [Finite σ] in
theorem perp_le {Φ : Fun σ F} {J : Ideal (MvPolynomial σ F)} {i j : ℕ} : perp Φ J i j ≤ Pol σ F j :=
  inf_le_left

omit [Finite σ] in
/-- Members of `J` of degree at most `i` multiply `perp Φ J i j` into `kerIdeal Φ`. -/
theorem mul_mem_of_perp {Φ : Fun σ F} {e i j d : ℕ} (hΦ : Φ ∈ Form σ F e) (h : i + j = e)
    {J : Ideal (MvPolynomial σ F)} {p v : MvPolynomial σ F} (hp : p ∈ Pol σ F d) (hpJ : p ∈ J)
    (hd : d ≤ i) (hv : v ∈ perp Φ J i j) : p * v ∈ kerIdeal Φ := by
  have hv' := mem_orth.1 hv
  refine mem_kerIdeal_of_pol hΦ (by omega : d + j + (i - d) = e) (mul_mem_pol hp hv'.1)
    fun u hu => ?_
  have h1 : p * u ∈ part J i := by
    refine ⟨?_, J.mul_mem_right u hpJ⟩
    have := mul_mem_pol hp hu
    rwa [Nat.add_sub_cancel' hd] at this
  have h2 := hv'.2 _ h1
  rwa [show v * (p * u) = p * v * u by ring] at h2

omit [Finite σ] in
theorem mem_perp_of_mul {Φ : Fun σ F} {i j : ℕ} {J : Ideal (MvPolynomial σ F)}
    {v : MvPolynomial σ F} (hv : v ∈ Pol σ F j) (h : ∀ p ∈ J, p * v ∈ kerIdeal Φ) :
    v ∈ perp Φ J i j := by
  refine mem_orth.2 ⟨hv, fun p hp => ?_⟩
  have := mem_kerIdeal.1 (h p hp.2) 1
  rwa [mul_one, mul_comm] at this

omit [Finite σ] in
theorem map_mul_le {m n : ℕ} {q : MvPolynomial σ F} (hq : q ∈ Pol σ F m)
    {U : Submodule F (MvPolynomial σ F)} (hU : U ≤ Pol σ F n) :
    U.map (LinearMap.mulLeft F q) ≤ Pol σ F (m + n) := by
  rintro _ ⟨u, hu, rfl⟩
  exact mul_mem_pol hq (hU hu)

/-- The transpose of a multiplication: the forms `q v` with `v` in `perp Φ J i j` have, modulo
`kerIdeal Φ`, the dimension of the forms `q f` modulo `J`, where `f` has degree `i - m`. -/
theorem finrank_mul_perp {Φ : Fun σ F} {e i j m n : ℕ} (hΦ : Φ ∈ Form σ F e) (h : i + j = e)
    (hm : m + n = i) {J : Ideal (MvPolynomial σ F)} (hIJ : kerIdeal Φ ≤ J) {q : MvPolynomial σ F}
    (hq : q ∈ Pol σ F m) :
    finrank F (((perp Φ J i j).map (LinearMap.mulLeft F q)).map (quo (kerIdeal Φ))) =
      finrank F (((Pol σ F n).map (LinearMap.mulLeft F q)).map (quo J)) := by
  have h1 : FiniteDimensional F (perp Φ J i j) := finite_of_le_pol perp_le
  rw [← map_comp, ← map_comp]
  have h2 := finrank_map_add (perp Φ J i j) (quo (kerIdeal Φ) ∘ₗ LinearMap.mulLeft F q)
  have h3 := finrank_map_add (Pol σ F n) (quo J ∘ₗ LinearMap.mulLeft F q)
  -- the pairing `(f, v) ↦ Φ (q f v)`
  have h4 := rk_add_orth (F := con q Φ) (P := perp Φ J i j) (Q := Pol σ F n)
  have h5 := rk_add_orth (F := con q Φ) (P := Pol σ F n) (Q := perp Φ J i j)
  have h6 : orth (con q Φ) (perp Φ J i j) (Pol σ F n) =
      perp Φ J i j ⊓ LinearMap.ker (quo (kerIdeal Φ) ∘ₗ LinearMap.mulLeft F q) := by
    ext v
    rw [mem_orth, mem_inf, LinearMap.mem_ker]
    refine and_congr_right fun hv => ?_
    have h7 : (quo (kerIdeal Φ) ∘ₗ LinearMap.mulLeft F q) v = 0 ↔ q * v ∈ kerIdeal Φ :=
      Ideal.Quotient.eq_zero_iff_mem
    rw [h7]
    constructor
    · intro h8
      refine mem_kerIdeal_of_pol hΦ (by omega : m + j + n = e) (mul_mem_pol hq (perp_le hv))
        fun u hu => ?_
      rw [mul_assoc]
      exact h8 u hu
    · intro h8 u _
      rw [con_apply, ← mul_assoc]
      exact mem_kerIdeal.1 h8 u
  have h7 : orth (con q Φ) (Pol σ F n) (perp Φ J i j) =
      Pol σ F n ⊓ LinearMap.ker (quo J ∘ₗ LinearMap.mulLeft F q) := by
    ext f
    rw [mem_orth, mem_inf, LinearMap.mem_ker]
    refine and_congr_right fun hf => ?_
    have h8 : (quo J ∘ₗ LinearMap.mulLeft F q) f = 0 ↔ q * f ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem
    rw [h8]
    have h9 : q * f ∈ Pol σ F i := hm ▸ mul_mem_pol hq hf
    have h10 := orth_orth hΦ h (N := part J i) inf_le_left (fun f hf => ⟨hf.1, hIJ hf.2⟩)
    constructor
    · intro h11
      have : q * f ∈ orth Φ (Pol σ F i) (orth Φ (Pol σ F j) (part J i)) := by
        refine mem_orth.2 ⟨h9, fun v hv => ?_⟩
        rw [mul_assoc]
        exact h11 v hv
      rw [h10] at this
      exact this.2
    · intro h11 v hv
      have h12 := (mem_orth.1 hv).2 _ ⟨h9, h11⟩
      rw [con_apply]
      rwa [show v * (q * f) = q * (f * v) by ring] at h12
  rw [h6] at h4
  rw [h7, rk_comm] at h5
  omega

theorem finrank_perp {Φ : Fun σ F} {e i j : ℕ} (hΦ : Φ ∈ Form σ F e) (h : i + j = e)
    {J : Ideal (MvPolynomial σ F)} (hIJ : kerIdeal Φ ≤ J) :
    finrank F ((perp Φ J i j).map (quo (kerIdeal Φ))) = hilbertFunction J i := by
  have h1 := finrank_mul_perp hΦ h (zero_add i) hIJ (q := 1) (isHomogeneous_one σ F)
  have h2 : LinearMap.mulLeft F (1 : MvPolynomial σ F) = LinearMap.id := by ext; simp
  rwa [h2, Submodule.map_id, Submodule.map_id] at h1

/-- The Hilbert function of a Gorenstein algebra is symmetric. -/
theorem hilbertFunction_symm {Φ : Fun σ F} {e i j : ℕ} (hΦ : Φ ∈ Form σ F e) (h : i + j = e) :
    hilbertFunction (kerIdeal Φ) i = hilbertFunction (kerIdeal Φ) j := by
  rw [← finrank_perp hΦ h le_rfl, ← finrank_quo_pol]
  have h1 : perp Φ (kerIdeal Φ) i j = Pol σ F j :=
    le_antisymm perp_le fun v hv => mem_perp_of_mul hv fun p hp => Ideal.mul_mem_right _ _ hp
  rw [h1]

/-- Adding a linear form `H` to an ideal: the change of the Hilbert function is the dimension of the
elements killed by `H`. -/
theorem hilbertFunction_sup_span {J : Ideal (MvPolynomial σ F)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ F)) {H : MvPolynomial σ F}
    (hH : H ∈ Pol σ F 1) (n : ℕ) {W : Submodule F (MvPolynomial σ F)}
    (hW : ∀ f, f ∈ W ↔ f ∈ Pol σ F n ∧ H * f ∈ J) :
    hilbertFunction (J ⊔ Ideal.span {H}) (n + 1) + hilbertFunction J n =
      hilbertFunction J (n + 1) + finrank F (W.map (quo J)) := by
  classical
  have h1 := hilbertFunction_add J n
  have h2 := hilbertFunction_add J (n + 1)
  have h3 := hilbertFunction_add (J ⊔ Ideal.span {H}) (n + 1)
  have hWle : W ≤ Pol σ F n := fun f hf => ((hW f).1 hf).1
  have : FiniteDimensional F W := finite_of_le_pol hWle
  have h4 := finrank_quo_add J W
  have h5 : W ⊓ J.restrictScalars F = Pol σ F n ⊓ J.restrictScalars F := by
    ext f
    exact ⟨fun h => ⟨hWle h.1, h.2⟩, fun h =>
      ⟨(hW f).2 ⟨h.1, J.mul_mem_left H h.2⟩, h.2⟩⟩
  -- the image of the multiplication by `H` in the part of degree `n + 1`
  have hfin : FiniteDimensional F (part (J ⊔ Ideal.span {H}) (n + 1)) :=
    finite_of_le_pol inf_le_left
  have h6 := finrank_map_add (part (J ⊔ Ideal.span {H}) (n + 1)) (quo J)
  have h7 := finrank_map_add (Pol σ F n) (quo J ∘ₗ LinearMap.mulLeft F H)
  have h8 : Pol σ F n ⊓ LinearMap.ker (quo J ∘ₗ LinearMap.mulLeft F H) = W := by
    ext f
    rw [hW]
    refine and_congr_right fun _ => ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact Ideal.Quotient.eq_zero_iff_mem
  have h9 : part (J ⊔ Ideal.span {H}) (n + 1) ⊓ LinearMap.ker (quo J) =
      Pol σ F (n + 1) ⊓ J.restrictScalars F := by
    rw [ker_quo]
    ext f
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Ideal.mem_sup_left h.2⟩, h.2⟩⟩
  have h10 : (part (J ⊔ Ideal.span {H}) (n + 1)).map (quo J) =
      (Pol σ F n).map (quo J ∘ₗ LinearMap.mulLeft F H) := by
    apply le_antisymm
    · rintro _ ⟨f, ⟨hf, hfJ⟩, rfl⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hfJ
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      refine ⟨homogeneousComponent n c, homogeneousComponent_isHomogeneous n c, ?_⟩
      have h11 := homogeneousComponent_of_mem (m := n + 1) hf
      rw [ite_eq_left rfl, ← hab, map_add] at h11
      have h12 : homogeneousComponent (n + 1) (c * H) = homogeneousComponent n c * H := by
        conv_lhs => rw [← sum_homogeneousComponent c, Finset.sum_mul, map_sum]
        have h13 : ∀ m, homogeneousComponent (n + 1) (homogeneousComponent m c * H) =
            if m = n then homogeneousComponent m c * H else 0 := fun m => by
          rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous m c).mul hH)]
          simp only [Nat.add_right_cancel_iff, eq_comm]
        simp only [h13, Finset.sum_ite_eq', Finset.mem_range]
        split_ifs with h14
        · rfl
        · rw [homogeneousComponent_eq_zero _ _ (by omega), zero_mul]
      rw [h12] at h11
      change quo J (H * homogeneousComponent n c) = quo J f
      rw [← sub_eq_zero, ← map_sub]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      rw [← hab, ← h11, show H * homogeneousComponent n c -
        (homogeneousComponent (n + 1) a + homogeneousComponent n c * H) =
        -homogeneousComponent (n + 1) a by ring]
      exact J.neg_mem (homogeneousComponent_mem_of_mem hJ ha _)
    · rintro _ ⟨f, hf, rfl⟩
      refine ⟨H * f, ⟨?_, ?_⟩, rfl⟩
      · rw [add_comm]; exact mul_mem_pol hH hf
      · exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self H))
  rw [h5] at h4
  rw [h9, h10] at h6
  rw [h8] at h7
  change _ + finrank F (part (J ⊔ Ideal.span {H}) (n + 1)) = _ at h3
  omega

end GorensteinFourSI
