import Conjectures.ZanelloLevelFirstHalf.Extremal

/-!
# The quotient by the annihilator of an extremal subspace

Let `W` be extremal for the form `F` of degree `2 * i + t`, and let `B` be the quotient of the
polynomial ring by the annihilator of `W`. The dimension of `B` grows from degree `i` to degree
`i + 1`. No nonzero element of `B` of degree less than `i` is killed by the last two of three
coordinates.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Fun con con_apply con_mul con_comm Pol Form con_mem form_eq_zero)

variable {K : Type*} [Field K] {σ : Type*} [Finite σ] {F : Fun σ K} {i t : ℕ}
  {W : Submodule K (MvPolynomial σ K)}

/-- The quotient map as a linear map. -/
noncomputable abbrev quo (J : Ideal (MvPolynomial σ K)) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K ⧸ J := (Ideal.Quotient.mkₐ K J).toLinearMap

omit [Finite σ] in
theorem ker_quo (J : Ideal (MvPolynomial σ K)) : LinearMap.ker (quo J) = J.restrictScalars K := by
  ext f
  exact Ideal.Quotient.eq_zero_iff_mem

omit [Finite σ] in
theorem finrank_quo_add (J : Ideal (MvPolynomial σ K)) (P : Submodule K (MvPolynomial σ K))
    [FiniteDimensional K P] :
    finrank K (P.map (quo J)) + finrank K ↥(P ⊓ J.restrictScalars K) = finrank K P := by
  rw [← ker_quo]
  exact finrank_map_add P (quo J)

theorem finrank_quo (hF : F ∈ Form σ K (2 * i + t)) (hW : W ≤ Pol σ K i) {l m : ℕ}
    (h : l + m = i + t) {P : Submodule K (MvPolynomial σ K)} (hP : P ≤ Pol σ K l) :
    finrank K (P.map (quo (annih F W))) = rk F P (Pol σ K m * W) := by
  have := finite_of_le_pol hP
  have h1 := finrank_quo_add (annih F W) P
  rw [pol_inf_annih hF hW h hP] at h1
  have h2 := rk_add_orth (F := F) (P := P) (Q := Pol σ K m * W)
  omega

/-- The dimension of the quotient grows from degree `i` to degree `i + 1`. -/
theorem Extremal.growth (h : Extremal F i t W) (hF : F ∈ Form σ K (2 * i + t)) (ht : 1 ≤ t) :
    finrank K ((Pol σ K i).map (quo (annih F W))) <
      finrank K ((Pol σ K (i + 1)).map (quo (annih F W))) := by
  set J := annih F W
  have hfW := h.finite
  have hq : ∀ {l m : ℕ}, l + m = i + t → ∀ {P : Submodule K (MvPolynomial σ K)},
      P ≤ Pol σ K l → finrank K (P.map (quo J)) = rk F P (Pol σ K m * W) :=
    fun h1 _ h2 => finrank_quo hF h.le h1 h2
  let X := (Pol σ K 1).map (quo J)
  let B := (Pol σ K i).map (quo J)
  have hX : ∀ n, X ^ n = (Pol σ K n).map (quo J) := fun n => by
    rw [← pol_one_pow n]
    exact (Submodule.map_pow _ _ _).symm
  have hmul : ∀ P Q : Submodule K (MvPolynomial σ K),
      (P * Q).map (quo J) = P.map (quo J) * Q.map (quo J) := fun P Q => Submodule.map_mul _ _ _
  have hexp : ∀ U ≤ B, finrank K U ≤ finrank K ↥(X ^ t * U) := by
    intro U hU
    let Y := U.comap (quo J) ⊓ Pol σ K i
    have hY : Y ≤ Pol σ K i := inf_le_right
    have : FiniteDimensional K Y := finite_of_le_pol hY
    have hYU : Y.map (quo J) = U := by
      apply le_antisymm
      · rw [map_le_iff_le_comap]
        exact inf_le_left
      · intro u hu
        obtain ⟨p, hp, rfl⟩ := hU hu
        exact ⟨p, ⟨hu, hp⟩, rfl⟩
    have hTY : Pol σ K t * Y ≤ Pol σ K (i + t) := by rw [add_comm]; exact mul_le_pol hY
    have : FiniteDimensional K ↥(Pol σ K t * Y) := finite_of_le_pol hTY
    have : FiniteDimensional K ↥(Pol σ K t * W) := finite_mul _ _
    have h1 := hq (rfl : i + t = i + t) hY
    have h2 := hq (add_zero (i + t)) hTY
    have h3 := h.rk_le hY
    rw [hYU, rk_comm] at h1
    rw [pol_zero, one_mul, rk_comm, hmul, hYU, ← hX] at h2
    omega
  let f : Submodule K (MvPolynomial σ K ⧸ J) → ℤ := fun U => finrank K U - finrank K ↥(X * U)
  obtain ⟨_, ⟨U, hU, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ U ≤ B, z = f U)
    ⟨finrank K B, by
      rintro _ ⟨U, hU, rfl⟩
      have := finrank_mono hU
      simp only [f]
      omega⟩ ⟨_, B, le_rfl, rfl⟩
  have hchain : ∀ V ≤ B, f U ≤ f V → finrank K ↥(X ^ t * V) ≤ finrank K ↥(X * V) := by
    intro V hV hUV
    have : FiniteDimensional K V := finiteDimensional_of_le hV
    have h1 : ∀ n, finrank K ↥(X ^ (n + 1) * V) ≤ finrank K ↥(X * V) := by
      intro n
      induction n with
      | zero => rw [zero_add, pow_one]
      | succ n ih =>
        have : FiniteDimensional K ↥(X ^ (n + 1)) := by rw [hX]; infer_instance
        rw [pow_succ, mul_assoc]
        refine (finrank_mul_mul_le (fun V' hV' => ?_) _).trans ih
        have h2 := (hmax _ ⟨V', hV'.trans hV, rfl⟩).trans hUV
        simp only [f] at h2
        omega
    obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
    exact h1 n
  have hXB : X * B = (Pol σ K (i + 1)).map (quo J) := by
    rw [← hmul, pol_mul_pol, add_comm]
  by_contra! hle
  have h1 := hchain U hU le_rfl
  have h2 := hexp U hU
  have h3 : f U ≤ f B := by
    change finrank K _ ≤ finrank K B at hle
    simp only [f]
    rw [hXB]
    omega
  have h4 := hchain B le_rfl h3
  rw [hXB, hX, ← hmul, pol_mul_pol, add_comm t i] at h4
  have h5 := hq (add_zero (i + t)) le_rfl
  have h6 := hq (rfl : i + t = i + t) le_rfl
  have : FiniteDimensional K ↥(Pol σ K t * W) := finite_mul _ _
  rw [pol_zero, one_mul, rk_comm] at h5
  rw [rk_comm] at h6
  have h7 := rk_add_orth (F := F) (P := W) (Q := Pol σ K (i + t))
  have h8 : orth F W (Pol σ K (i + t)) = orth F (Pol σ K i) (Pol σ K (i + t)) :=
    le_antisymm (fun p hp => ⟨h.le hp.1, hp.2⟩) (h.ker_le_orth le_rfl)
  rw [h8] at h7
  have h9 := h.big
  omega

/-- If the forms `y` and `z` kill the class of `f` in the quotient, and every form is a combination
of a power of `x` and multiples of `y` and `z`, then `f` is zero in the quotient. -/
theorem Extremal.mem_of_killed (h : Extremal F i t W) (hF : F ∈ Form σ K (2 * i + t))
    {x y z : MvPolynomial σ K} (hx : x ∈ Pol σ K 1)
    (hxyz : ∀ m, ∀ g ∈ Pol σ K m, ∃ c : K, g - c • x ^ m ∈ Ideal.span {y, z})
    {l : ℕ} (hl : l < i) {f : MvPolynomial σ K} (hf : f ∈ Pol σ K l) (hy : y * f ∈ annih F W)
    (hz : z * f ∈ annih F W) : f ∈ annih F W := by
  by_contra hfW
  have hfin := h.finite
  have : FiniteDimensional K ↥(Pol σ K t * W) := finite_mul _ _
  have hTW : Pol σ K t * W ≤ Pol σ K (i + t) := by rw [add_comm]; exact mul_le_pol h.le
  let G := con f F
  have hG : G ∈ Form σ K (2 * i + t - l) := con_mem hF hf (by omega)
  -- a form in `W * G` is determined by its value at a power of `x`
  have hval : ∀ w ∈ W, G (w * x ^ (i + t - l)) = 0 → con w G = 0 := by
    intro w hw h0
    refine form_eq_zero (con_mem (j := i + t - l) hG (h.le hw) (by omega)) fun g hg => ?_
    obtain ⟨c, hc⟩ := hxyz _ g hg
    have h1 : Ideal.span {y, z} ≤ ZanelloLevelInterval.ann (K ∙ con w G) := by
      rw [Ideal.span_le]
      have key : ∀ a, a * f ∈ annih F W → a ∈ ZanelloLevelInterval.ann (K ∙ con w G) := by
        intro a ha H hH
        obtain ⟨c, rfl⟩ := mem_span_singleton.1 hH
        rw [map_smul]
        refine (congrArg (c • ·) (LinearMap.ext fun u => ?_)).trans (smul_zero c)
        have := mem_annih.1 ha w hw u
        change F (f * (w * (a * u))) = 0
        rw [← this]
        congr 1
        ring
      rintro a (rfl | rfl)
      exacts [key _ hy, key _ hz]
    have h2 := LinearMap.congr_fun (h1 hc _ (mem_span_singleton_self _)) 1
    have h3 : con w G (x ^ (i + t - l)) = 0 := h0
    rw [con_apply, mul_one, map_sub, map_smul, h3, smul_zero, sub_zero] at h2
    exact h2
  let N := W.map (con.flip G)
  let ν : N →ₗ[K] K := (Dual.eval K _ (x ^ (i + t - l))) ∘ₗ N.subtype
  have hν : Function.Injective ν := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨_, w, hw, rfl⟩ h0
    exact Subtype.ext (hval w hw h0)
  have hN1 : finrank K N ≤ 1 := by
    have := LinearMap.finrank_le_finrank_of_injective hν
    rwa [finrank_self] at this
  -- the elements of `W` killed by `f`
  let W' := W ⊓ LinearMap.ker (con.flip G)
  have hker : orth F (Pol σ K i) (Pol σ K (i + t)) ≤ W' := by
    intro p hp
    refine ⟨h.ker_le hp, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
    have h1 : con p F = 0 := form_eq_zero (con_mem (j := i + t) hF hp.1 (by omega))
      (mem_orth.1 hp).2
    rw [con_comm, h1, map_zero]
  have hne : W' ≠ W := by
    intro he
    refine hfW (mem_annih.2 fun w hw u => ?_)
    rw [← he] at hw
    exact LinearMap.congr_fun hw.2 u
  have h1 := h.strict W' hker (lt_of_le_of_ne inf_le_left hne)
  have h2 := finrank_map_add W (con.flip G)
  -- multiplication by the forms of degree `t` kills `W * G`
  have hTW' : Pol σ K t * W' ≤ Pol σ K (i + t) := (mul_le_mul_right inf_le_left _).trans hTW
  have : FiniteDimensional K ↥(Pol σ K t * W') := finite_of_le_pol hTW'
  have h3 := rk_pol (b := i) hF hTW (by omega)
  have h4 := rk_pol (b := i) hF hTW' (by omega)
  set D := (Pol σ K t * W).map (con.flip F)
  have h5 := finrank_map_add D (con f)
  have h6 : (Pol σ K t * W').map (con.flip F) ≤ D ⊓ LinearMap.ker (con f) := by
    refine le_inf (map_mono (mul_le_mul_right inf_le_left _)) ?_
    rw [map_le_iff_le_comap, mul_le]
    intro v _ w hw
    rw [mem_comap, LinearMap.mem_ker, LinearMap.flip_apply, con_comm, con_mul]
    have h7 : con w G = 0 := hw.2
    rw [h7, map_zero]
  have h7 := finrank_mono h6
  have h8 : D.map (con f) = ⊥ := by
    apply finrank_eq_zero.1
    change finrank K N + finrank K W' = _ at h2
    omega
  refine hfW (mem_annih.2 fun w hw u => LinearMap.congr_fun (hval w hw ?_) u)
  have h9 : con f (con (x ^ t * w) F) ∈ D.map (con f) := by
    refine mem_map_of_mem (mem_map_of_mem (f := con.flip F) (mul_mem_mul ?_ hw))
    have := IsHomogeneous.pow hx t
    rwa [one_mul] at this
  rw [h8, mem_bot] at h9
  have h10 := LinearMap.congr_fun h9 (x ^ (i - l))
  have h11 : i + t - l = t + (i - l) := by omega
  rw [h11, pow_add]
  change F (f * (w * (x ^ t * x ^ (i - l)))) = 0
  change F (x ^ t * w * (f * x ^ (i - l))) = 0 at h10
  rw [← h10]
  congr 1
  ring

end ZanelloLevelFirstHalf
