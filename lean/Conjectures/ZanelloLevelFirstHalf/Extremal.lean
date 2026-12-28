import Conjectures.ZanelloLevelFirstHalf.Pairing
import Mathlib.Order.Int.LeastGreatest

/-!
# Extremal subspaces

Let `F` be a form of degree `2 * i + t`. If multiplication by the forms of degree `t` lowers the
dimension of some subspace of the piece of degree `i` of the algebra of `F`, then we take a subspace
`W` that loses as many dimensions as possible and has the least dimension among these. Its preimage
in the polynomial ring is described by `Extremal`. The square of `W` is zero, the quotient by the
annihilator of `W` grows from degree `i` to degree `i + 1`, and in this quotient no nonzero element
of degree less than `i` is killed by two independent linear forms.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Fun con con_apply con_mul con_comm Pol Form con_mem form_eq_zero)

variable {K : Type*} [Field K] {σ : Type*}

/-- `W` contains all forms of degree `i` that vanish in the algebra of `F`. It maximizes
`dim W - dim (S_t W)`, it has the least dimension among the maximizers, and the maximum is larger
than for the space of the forms that vanish. -/
structure Extremal (F : Fun σ K) (i t : ℕ) (W : Submodule K (MvPolynomial σ K)) : Prop where
  le : W ≤ Pol σ K i
  ker_le : orth F (Pol σ K i) (Pol σ K (i + t)) ≤ W
  max : ∀ W', orth F (Pol σ K i) (Pol σ K (i + t)) ≤ W' → W' ≤ Pol σ K i →
    finrank K W' + rk F (Pol σ K t * W) (Pol σ K i) ≤
      finrank K W + rk F (Pol σ K t * W') (Pol σ K i)
  strict : ∀ W', orth F (Pol σ K i) (Pol σ K (i + t)) ≤ W' → W' < W →
    finrank K W' + rk F (Pol σ K t * W) (Pol σ K i) <
      finrank K W + rk F (Pol σ K t * W') (Pol σ K i)
  big : finrank K (orth F (Pol σ K i) (Pol σ K (i + t))) + rk F (Pol σ K t * W) (Pol σ K i) <
    finrank K W

variable [Finite σ] {F : Fun σ K} {i t : ℕ} {W : Submodule K (MvPolynomial σ K)}

theorem finite_of_le_pol {j : ℕ} {P : Submodule K (MvPolynomial σ K)} (h : P ≤ Pol σ K j) :
    FiniteDimensional K P := finiteDimensional_of_le h

theorem exists_extremal {U : Submodule K (MvPolynomial σ K)} (hU : U ≤ Pol σ K i)
    (h : rk F (Pol σ K t * U) (Pol σ K i) < rk F U (Pol σ K (i + t))) :
    ∃ W, Extremal F i t W := by
  set Z := orth F (Pol σ K i) (Pol σ K (i + t)) with hZ
  have hZi : Z ≤ Pol σ K i := inf_le_left
  let N : ℤ := finrank K (Pol σ K i)
  let f : Submodule K (MvPolynomial σ K) → ℤ :=
    fun W => finrank K W - rk F (Pol σ K t * W) (Pol σ K i)
  have hdim : ∀ W ≤ Pol σ K i, (finrank K W : ℤ) ≤ N := fun W hW =>
    Int.ofNat_le.2 (finrank_mono hW)
  obtain ⟨_, ⟨W, hZW, hW, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ W, Z ≤ W ∧ W ≤ Pol σ K i ∧ z = (N + 1) * f W - finrank K W)
    ⟨(N + 1) * N, by
      rintro _ ⟨W, -, hW, rfl⟩
      have h1 := hdim W hW
      have h2 : f W ≤ N := by simp only [f]; omega
      have h3 : 0 ≤ N := Int.natCast_nonneg _
      nlinarith⟩ ⟨_, Z, le_rfl, hZi, rfl⟩
  have hle : ∀ W', Z ≤ W' → W' ≤ Pol σ K i → f W' ≤ f W := by
    intro W' h1 h2
    by_contra! h3
    have h4 := hmax _ ⟨W', h1, h2, rfl⟩
    have h5 := hdim W' h2
    have h6 : 0 ≤ N := Int.natCast_nonneg _
    nlinarith
  refine ⟨W, hW, hZW, fun W' h1 h2 => ?_, fun W' h1 h2 => ?_, ?_⟩
  · have := hle W' h1 h2
    simp only [f] at this
    omega
  · have : FiniteDimensional K W := finite_of_le_pol hW
    have h3 := finrank_lt_finrank_of_lt h2
    have h4 := hmax _ ⟨W', h1, h2.le.trans hW, rfl⟩
    have h5 : f W' < f W := by
      refine lt_of_le_of_ne (hle W' h1 (h2.le.trans hW)) fun h6 => ?_
      rw [h6] at h4
      omega
    simp only [f] at h5
    omega
  · have hUZ : U ⊔ Z ≤ Pol σ K i := sup_le hU hZi
    have : FiniteDimensional K ↥(U ⊔ Z) := finite_of_le_pol hUZ
    have h1 := hle (U ⊔ Z) le_sup_right hUZ
    have h2 := rk_add_orth (F := F) (P := U ⊔ Z) (Q := Pol σ K (i + t))
    have h3 : orth F (U ⊔ Z) (Pol σ K (i + t)) = Z := by
      ext p
      constructor
      · exact fun hp => ⟨hUZ hp.1, hp.2⟩
      · exact fun hp => ⟨le_sup_right (a := U) hp, hp.2⟩
    have h4 := rk_mono_left (F := F) (Q := Pol σ K (i + t)) (le_sup_left : U ≤ U ⊔ Z)
    have h5 : rk F (Pol σ K t * (U ⊔ Z)) (Pol σ K i) = rk F (Pol σ K t * U) (Pol σ K i) := by
      have h6 : (Pol σ K t * Z).map (pair F (Pol σ K i)) = ⊥ := by
        have h7 := mul_orth_le (F := F) (Pol σ K t) (Pol σ K i) (Pol σ K i)
        rw [pol_mul_pol, add_comm t i, ← hZ] at h7
        rw [eq_bot_iff, map_le_iff_le_comap, comap_bot]
        exact h7.trans inf_le_right
      rw [rk, Submodule.mul_sup, Submodule.map_sup, h6, sup_bot_eq, rk]
    rw [h3] at h2
    simp only [f] at h1
    rw [← hZ]
    omega

namespace Extremal

theorem finite (h : Extremal F i t W) : FiniteDimensional K W := finite_of_le_pol h.le

omit [Finite σ] in
theorem ker_le_orth (h : Extremal F i t W) {Q : Submodule K (MvPolynomial σ K)}
    (hQ : Q ≤ Pol σ K (i + t)) : orth F (Pol σ K i) (Pol σ K (i + t)) ≤ orth F W Q := by
  intro p hp
  rw [mem_orth]
  exact ⟨h.ker_le hp, fun q hq => (mem_orth.1 hp).2 q (hQ hq)⟩

/-- Multiplication by the forms of degree `t` does not lower dimensions in the quotient by the
annihilator of `W`. -/
theorem rk_le (h : Extremal F i t W) {Y : Submodule K (MvPolynomial σ K)} (hY : Y ≤ Pol σ K i) :
    rk F (Pol σ K t * W) Y ≤ rk F W (Pol σ K t * Y) := by
  have := h.finite
  have : FiniteDimensional K ↥(Pol σ K t * W) := finite_mul _ _
  have h0 : Pol σ K t * Y ≤ Pol σ K (i + t) := by rw [add_comm]; exact mul_le_pol hY
  have h1 := h.max _ (h.ker_le_orth h0) (inf_le_left.trans h.le)
  have h2 := rk_add_orth (F := F) (P := W) (Q := Pol σ K t * Y)
  have h3 := rk_orth_add (F := F) (P := Pol σ K t * W) hY
  have : FiniteDimensional K (orth F (Pol σ K t * W) Y) := finiteDimensional_of_le inf_le_left
  have h4 := rk_mono_left (F := F) (Q := Pol σ K i) (mul_orth_le (F := F) (Pol σ K t) W Y)
  omega

/-- The square of `W` is zero. -/
theorem square (h : Extremal F i t W) {w w' v : MvPolynomial σ K} (hw : w ∈ W) (hw' : w' ∈ W)
    (hv : v ∈ Pol σ K t) : F (w * (v * w')) = 0 := by
  have := h.finite
  have : FiniteDimensional K ↥(Pol σ K t * W) := finite_mul _ _
  have h0 : Pol σ K t * W ≤ Pol σ K (i + t) := by rw [add_comm]; exact mul_le_pol h.le
  suffices hs : orth F W (Pol σ K t * W) = W by
    rw [← hs, mem_orth] at hw
    exact hw.2 _ (mul_mem_mul hv hw')
  by_contra hne
  have h1 := h.strict _ (h.ker_le_orth h0) (lt_of_le_of_ne inf_le_left hne)
  have h2 := rk_add_orth (F := F) (P := W) (Q := Pol σ K t * W)
  have h3 := rk_orth_add (F := F) (P := Pol σ K t * W) h.le
  have : FiniteDimensional K (orth F (Pol σ K t * W) W) := finiteDimensional_of_le inf_le_left
  have h4 := rk_mono_left (F := F) (Q := Pol σ K i) (mul_orth_le (F := F) (Pol σ K t) W W)
  have h5 := rk_comm (F := F) (P := W) (Q := Pol σ K t * W)
  omega

end Extremal

/-- The annihilator of the image of `W` in the algebra of `F`. -/
noncomputable def annih (F : Fun σ K) (W : Submodule K (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ K) := ZanelloLevelInterval.ann (W.map (con.flip F))

omit [Finite σ] in
theorem mem_annih {f : MvPolynomial σ K} :
    f ∈ annih F W ↔ ∀ w ∈ W, ∀ u, F (f * (w * u)) = 0 := by
  constructor
  · intro h w hw u
    have := LinearMap.congr_fun (h _ (mem_map_of_mem hw)) u
    rw [LinearMap.flip_apply, con_comm] at this
    simpa [mul_left_comm] using this
  · rintro h _ ⟨w, hw, rfl⟩
    refine LinearMap.ext fun u => ?_
    have := h w hw u
    simpa [mul_left_comm] using this

omit [Finite σ] in
/-- The part of the annihilator in one degree is an orthogonal space. -/
theorem pol_inf_annih (hF : F ∈ Form σ K (2 * i + t)) (hW : W ≤ Pol σ K i) {l m : ℕ}
    (h : l + m = i + t) {P : Submodule K (MvPolynomial σ K)} (hP : P ≤ Pol σ K l) :
    P ⊓ (annih F W).restrictScalars K = orth F P (Pol σ K m * W) := by
  ext f
  rw [mem_inf, mem_orth, restrictScalars_mem]
  refine and_congr_right fun hf => ⟨fun h1 => ?_, fun h1 => ?_⟩
  · intro q hq
    have : Pol σ K m * W ≤ LinearMap.ker (con f F) := by
      rw [mul_le]
      intro v _ w hw
      rw [LinearMap.mem_ker, con_apply, mul_comm v w]
      exact mem_annih.1 h1 w hw v
    exact this hq
  · rw [mem_annih]
    intro w hw u
    have h2 : con (f * w) F = 0 := by
      refine form_eq_zero (con_mem (j := m) hF (mul_mem_pol (hP hf) (hW hw)) (by omega))
        fun v hv => ?_
      rw [con_apply, mul_assoc, mul_comm w v]
      exact h1 _ (mul_mem_mul hv hw)
    rw [← mul_assoc]
    exact LinearMap.congr_fun h2 u

end ZanelloLevelFirstHalf
