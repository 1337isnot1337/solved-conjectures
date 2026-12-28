import Conjectures.ZanelloLevelFirstHalf.Forms
import Mathlib.Order.ModularLattice

/-!
# Generators over the polynomials in two variables

Let `J` be an ideal of `K[x, y, z]` and let `q` be a form of least degree `d` in `J` that is monic
in `x`. The piece `J_b` is spanned by `(y, z) J_(b-1)`, by `x ^ (b - d) q` and by a space `G` of
extra generators. If no polynomial of degree less than `i` outside `J` is multiplied into `J` by `y`
and by `z`, then the dimension of `G` is the difference of two consecutive first differences of the
Hilbert function.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Pol)

variable {K : Type*} [Field K]

/-- The piece of degree `b` of an ideal. -/
noncomputable def piece (J : Ideal (MvPolynomial (Fin 3) K)) (b : ℕ) :
    Submodule K (MvPolynomial (Fin 3) K) := Pol (Fin 3) K b ⊓ J.restrictScalars K

/-- The span of the last two variables. -/
noncomputable def yz (K : Type*) [Field K] : Submodule K (MvPolynomial (Fin 3) K) :=
  span K {X 1, X 2}

/-- The first difference `h_b - h_(b-1)` of the Hilbert function of the quotient by `J`. -/
noncomputable def diff (J : Ideal (MvPolynomial (Fin 3) K)) (b : ℕ) : ℤ :=
  b + 1 - finrank K (piece J b) + finrank K (piece J (b - 1))

variable {J : Ideal (MvPolynomial (Fin 3) K)}

theorem diff_succ (b : ℕ) : diff J (b + 1) =
    ((b + 1 : ℕ) : ℤ) + 1 - finrank K (piece J (b + 1)) + finrank K (piece J b) := rfl

instance finite_piece (b : ℕ) : FiniteDimensional K (piece J b) := finite_of_pol inf_le_left
where
  finite_of_pol {P : Submodule K (MvPolynomial (Fin 3) K)} (h : P ≤ Pol (Fin 3) K b) :
    FiniteDimensional K P := finiteDimensional_of_le h

instance finite_yz : FiniteDimensional K (yz K) :=
  FiniteDimensional.span_of_finite K (Set.toFinite _)

theorem yz_mul (P : Submodule K (MvPolynomial (Fin 3) K)) :
    yz K * P = P.map (LinearMap.mulLeft K (X 1)) ⊔ P.map (LinearMap.mulLeft K (X 2)) := by
  have h : ∀ a : MvPolynomial (Fin 3) K, (K ∙ a) * P = P.map (LinearMap.mulLeft K a) := by
    intro a
    ext x
    simp [mem_span_singleton_mul]
  rw [yz, span_insert, Submodule.sup_mul, h, h]

theorem yz_mul_piece_le (b : ℕ) : yz K * piece J b ≤ piece J (b + 1) := by
  rw [yz_mul]
  refine sup_le ?_ ?_ <;>
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨by rw [add_comm]; exact mul_mem_pol (isHomogeneous_X K _) hu.1, J.mul_mem_left _ hu.2⟩

/-- The multiples of `y` and `z` vanish at `(1, 0, 0)`. -/
theorem eval_yz_mul (P : Submodule K (MvPolynomial (Fin 3) K)) {f : MvPolynomial (Fin 3) K}
    (hf : f ∈ yz K * P) : eval e₀ f = 0 := by
  rw [yz_mul] at hf
  obtain ⟨_, ⟨u, -, rfl⟩, _, ⟨v, -, rfl⟩, rfl⟩ := mem_sup.1 hf
  simp [e₀]

/-- The dimension of `(y, z) J_(b+1)`. -/
theorem finrank_yz_mul {b : ℕ}
    (hkill : ∀ f ∈ Pol (Fin 3) K b, X 1 * f ∈ J → X 2 * f ∈ J → f ∈ J) :
    finrank K ↥(yz K * piece J (b + 1)) + finrank K (piece J b) =
      2 * finrank K (piece J (b + 1)) := by
  have hinj : ∀ {a : MvPolynomial (Fin 3) K}, a ≠ 0 → ∀ P : Submodule K (MvPolynomial (Fin 3) K),
      finrank K (P.map (LinearMap.mulLeft K a)) = finrank K P := fun {a} ha P =>
    (equivMapOfInjective _ (mul_right_injective₀ ha) P).finrank_eq.symm
  have h1 := finrank_sup_add_finrank_inf_eq ((piece J (b + 1)).map (LinearMap.mulLeft K (X 1)))
    ((piece J (b + 1)).map (LinearMap.mulLeft K (X 2)))
  have h2 : (piece J (b + 1)).map (LinearMap.mulLeft K (X 1)) ⊓
      (piece J (b + 1)).map (LinearMap.mulLeft K (X 2)) =
        (piece J b).map (LinearMap.mulLeft K (X 1 * X 2)) := by
    apply le_antisymm
    · rintro _ ⟨⟨u, hu, rfl⟩, ⟨v, hv, huv⟩⟩
      change X 2 * v = X 1 * u at huv
      have h3 : (X 2 : MvPolynomial (Fin 3) K) ∣ u := by
        have h4 : (X 2 : MvPolynomial (Fin 3) K) ∣ X 1 * u := ⟨v, huv.symm⟩
        refine ((X_prime (R := K) (i := (2 : Fin 3))).dvd_or_dvd h4).resolve_left fun h5 => ?_
        rw [X_dvd_X] at h5
        exact absurd h5 (by decide)
      obtain ⟨f, rfl⟩ := h3
      have h4 : v = X 1 * f := mul_left_cancel₀ (X_ne_zero (R := K) (2 : Fin 3)) (by
        rw [huv]; ring)
      have h5 := mem_pol_of_X_mul hu.1
      refine ⟨f, ⟨h5, hkill f h5 ?_ hu.2⟩, ?_⟩
      · rw [← h4]; exact hv.2
      · change X 1 * X 2 * f = X 1 * (X 2 * f)
        ring
    · rintro _ ⟨f, hf, rfl⟩
      have h3 : ∀ j : Fin 3, X j * f ∈ piece J (b + 1) := fun j =>
        ⟨by rw [add_comm]; exact mul_mem_pol (isHomogeneous_X K _) hf.1, J.mul_mem_left _ hf.2⟩
      refine ⟨⟨_, h3 2, ?_⟩, ⟨_, h3 1, ?_⟩⟩
      · change X 1 * (X 2 * f) = X 1 * X 2 * f
        ring
      · change X 2 * (X 1 * f) = X 1 * X 2 * f
        ring
  rw [h2, hinj (mul_ne_zero (X_ne_zero _) (X_ne_zero _)), hinj (X_ne_zero _), hinj (X_ne_zero _),
    ← yz_mul] at h1
  omega

/-- The setting of Lemma 1 after a change of coordinates. -/
structure Setting (J : Ideal (MvPolynomial (Fin 3) K)) (i d : ℕ)
    (q : MvPolynomial (Fin 3) K) : Prop where
  pos : 1 ≤ d
  le : d ≤ i
  low : ∀ b < d, piece J b = ⊥
  mem : q ∈ piece J d
  eval : eval e₀ q = 1
  kill : ∀ l < i, ∀ f ∈ Pol (Fin 3) K l, X 1 * f ∈ J → X 2 * f ∈ J → f ∈ J
  growth : 1 ≤ diff J (i + 1)

namespace Setting

variable {i d : ℕ} {q : MvPolynomial (Fin 3) K}

theorem power_mem (h : Setting J i d q) {b : ℕ} (hb : d ≤ b) : X 0 ^ (b - d) * q ∈ piece J b := by
  refine ⟨?_, J.mul_mem_left _ h.mem.2⟩
  have h1 := mul_mem_pol (IsHomogeneous.pow (isHomogeneous_X K (0 : Fin 3)) (b - d)) h.mem.1
  rwa [one_mul, Nat.sub_add_cancel hb] at h1

theorem eval_power (h : Setting J i d q) (b : ℕ) :
    MvPolynomial.eval e₀ (X 0 ^ (b - d) * q) = 1 := by
  rw [map_mul, h.eval]
  simp [e₀]

/-- The extra generators of degree `b`. -/
theorem exists_extra (h : Setting J i d q) {b : ℕ} (hb : d ≤ b) (hbi : b ≤ i + 1) :
    ∃ G ≤ piece J b, piece J b = yz K * piece J (b - 1) ⊔ K ∙ (X 0 ^ (b - d) * q) ⊔ G ∧
      (finrank K G : ℤ) = diff J (b - 1) - diff J b := by
  have hd := h.pos
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  set w := X 0 ^ (c + 1 - d) * q
  set A := yz K * piece J c
  have hw : w ∈ piece J (c + 1) := h.power_mem hb
  have hle : A ⊔ K ∙ w ≤ piece J (c + 1) :=
    sup_le (yz_mul_piece_le c) ((span_singleton_le_iff_mem _ _).2 hw)
  obtain ⟨G, hG1, hG2⟩ := IsModularLattice.exists_disjoint_and_sup_eq hle
  have hGle : G ≤ piece J (c + 1) := hG2 ▸ le_sup_right
  refine ⟨G, hGle, hG2.symm, ?_⟩
  have : FiniteDimensional K G := finiteDimensional_of_le hGle
  have : FiniteDimensional K A := finite_mul _ _
  have hwA : w ∉ A := fun hwA => by
    have h1 := eval_yz_mul _ hwA
    rw [h.eval_power] at h1
    exact one_ne_zero h1
  have h1 := finrank_sup_add_finrank_inf_eq (A ⊔ K ∙ w) G
  rw [hG1.eq_bot, finrank_bot, hG2] at h1
  have h3 := finrank_sup_add_finrank_inf_eq A (K ∙ w)
  have h4 : A ⊓ K ∙ w = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hcA, hc⟩
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 hc
    by_cases h0 : c = 0
    · simp [h0]
    · exact absurd ((A.smul_mem_iff h0).1 hcA) hwA
  have h5 : w ≠ 0 := fun h0 => hwA (h0 ▸ A.zero_mem)
  rw [h4, finrank_bot, finrank_span_singleton h5] at h3
  have h2 : finrank K A + finrank K (piece J (c - 1)) = 2 * finrank K (piece J c) := by
    rcases c with _ | c
    · have h6 : piece J 0 = ⊥ := h.low 0 (by omega)
      have h7 : A = ⊥ := by
        change yz K * piece J 0 = ⊥
        rw [h6, Submodule.mul_bot]
      rw [h7, Nat.zero_sub, h6, finrank_bot]
    · exact finrank_yz_mul (h.kill c (by omega))
  rw [diff_succ, diff]
  push_cast
  omega

end Setting

end ZanelloLevelFirstHalf
