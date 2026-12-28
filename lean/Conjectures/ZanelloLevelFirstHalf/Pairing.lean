import Conjectures.ZanelloLevelInterval.InverseSystem
import Conjectures.ZanelloLevelFirstHalf.Expansion

/-!
# The pairing of a Gorenstein algebra

A functional `F` on the polynomial ring gives the pairing `(p, q) ↦ F (p * q)`. For a form `F` of
degree `e` the quotient by its kernel is the Gorenstein algebra of `F`, and the pieces of
complementary degrees are dual to each other. Here `rk F P Q` is the rank of the pairing on two
spaces of polynomials and `orth F P Q` is the part of `P` orthogonal to `Q`.
-/

namespace ZanelloLevelFirstHalf

open MvPolynomial Module Submodule
open ZanelloLevelInterval (Fun con con_apply con_mul con_comm Pol Form con_mem form_eq_zero)

variable {K : Type*} [Field K] {σ : Type*}

/-- The functional `q ↦ F (p * q)` on `Q`. -/
noncomputable def pair (F : Fun σ K) (Q : Submodule K (MvPolynomial σ K)) :
    MvPolynomial σ K →ₗ[K] Dual K Q :=
  Q.subtype.dualMap ∘ₗ con.flip F

@[simp] theorem pair_apply (F : Fun σ K) (Q : Submodule K (MvPolynomial σ K))
    (p : MvPolynomial σ K) (q : Q) : pair F Q p q = F (p * q) := rfl

/-- The rank of the pairing of `P` and `Q`. -/
noncomputable def rk (F : Fun σ K) (P Q : Submodule K (MvPolynomial σ K)) : ℕ :=
  finrank K (P.map (pair F Q))

/-- The elements of `P` orthogonal to `Q`. -/
noncomputable def orth (F : Fun σ K) (P Q : Submodule K (MvPolynomial σ K)) :
    Submodule K (MvPolynomial σ K) :=
  P ⊓ LinearMap.ker (pair F Q)

variable {F : Fun σ K} {P P' Q Q' : Submodule K (MvPolynomial σ K)}

theorem mem_orth {p : MvPolynomial σ K} :
    p ∈ orth F P Q ↔ p ∈ P ∧ ∀ q ∈ Q, F (p * q) = 0 := by
  rw [orth, mem_inf, LinearMap.mem_ker, LinearMap.ext_iff]
  exact and_congr_right fun _ => ⟨fun h q hq => h ⟨q, hq⟩, fun h q => h q q.2⟩

theorem rk_add_orth [FiniteDimensional K P] :
    rk F P Q + finrank K (orth F P Q) = finrank K P := finrank_map_add P (pair F Q)

theorem rk_comm [FiniteDimensional K P] [FiniteDimensional K Q] : rk F P Q = rk F Q P := by
  have key : ∀ (P Q : Submodule K (MvPolynomial σ K)) [FiniteDimensional K P]
      [FiniteDimensional K Q], rk F P Q ≤ rk F Q P := by
    intro P Q _ _
    let f : Q →ₗ[K] Dual K P := pair F P ∘ₗ Q.subtype
    have h1 : rk F Q P = finrank K (LinearMap.range f) := by
      rw [rk, LinearMap.range_comp, range_subtype]
    have h2 : P.map (pair F Q) ≤ LinearMap.range f.dualMap := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨Dual.eval K P ⟨p, hp⟩, LinearMap.ext fun q => ?_⟩
      simp [f, mul_comm]
    rw [h1, ← LinearMap.finrank_range_dualMap_eq_finrank_range]
    exact finrank_mono h2
  exact le_antisymm (key P Q) (key Q P)

theorem rk_mono_left [FiniteDimensional K P'] (h : P ≤ P') : rk F P Q ≤ rk F P' Q :=
  finrank_mono (map_mono h)

/-- The part of `P` orthogonal to a subspace `Q'` of `Q` loses the rank of `P` and `Q'`. -/
theorem rk_orth_add [FiniteDimensional K P] (h : Q' ≤ Q) :
    rk F (orth F P Q') Q + rk F P Q' = rk F P Q := by
  have : FiniteDimensional K (orth F P Q') := finiteDimensional_of_le inf_le_left
  have h1 := rk_add_orth (F := F) (P := P) (Q := Q)
  have h2 := rk_add_orth (F := F) (P := P) (Q := Q')
  have h3 := rk_add_orth (F := F) (P := orth F P Q') (Q := Q)
  have h4 : orth F (orth F P Q') Q = orth F P Q := by
    ext p
    simp only [mem_orth]
    exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, fun q hq => h'.2 q (h hq)⟩, h'.2⟩⟩
  rw [h4] at h3
  omega

/-- Products with the space orthogonal to `T * Y` are orthogonal to `Y`. -/
theorem mul_orth_le (T W Y : Submodule K (MvPolynomial σ K)) :
    T * orth F W (T * Y) ≤ orth F (T * W) Y := by
  rw [mul_le]
  intro v hv w hw
  rw [mem_orth] at hw ⊢
  refine ⟨mul_mem_mul hv hw.1, fun y hy => ?_⟩
  rw [mul_comm v w, mul_assoc]
  exact hw.2 _ (mul_mem_mul hv hy)

theorem pol_mul_pol (a b : ℕ) : Pol σ K a * Pol σ K b = Pol σ K (a + b) := by
  rw [Pol, Pol, Pol, ← homogeneousSubmodule_one_pow (R := K) a,
    ← homogeneousSubmodule_one_pow (R := K) b, ← homogeneousSubmodule_one_pow (R := K) (a + b),
    pow_add]

theorem pol_zero : Pol σ K 0 = 1 := homogeneousSubmodule_zero σ

theorem pol_one_pow (n : ℕ) : Pol σ K 1 ^ n = Pol σ K n :=
  homogeneousSubmodule_one_pow (σ := σ) (R := K) n

theorem mul_mem_pol {a b : ℕ} {f g : MvPolynomial σ K} (hf : f ∈ Pol σ K a) (hg : g ∈ Pol σ K b) :
    f * g ∈ Pol σ K (a + b) := IsHomogeneous.mul hf hg

theorem mul_le_pol {a b : ℕ} {Y : Submodule K (MvPolynomial σ K)} (hY : Y ≤ Pol σ K b) :
    Pol σ K a * Y ≤ Pol σ K (a + b) := by
  rw [← pol_mul_pol]
  exact mul_le_mul_right hY _

/-- The rank is the dimension of the space of contractions. -/
theorem rk_pol {e a b : ℕ} (hF : F ∈ Form σ K e) (hP : P ≤ Pol σ K a) (h : a + b = e)
    [FiniteDimensional K P] : rk F P (Pol σ K b) = finrank K (P.map (con.flip F)) := by
  have h1 := rk_add_orth (F := F) (P := P) (Q := Pol σ K b)
  have h2 := finrank_map_add P (con.flip F)
  have h3 : orth F P (Pol σ K b) = P ⊓ LinearMap.ker (con.flip F) := by
    ext p
    rw [mem_orth, mem_inf, LinearMap.mem_ker, LinearMap.flip_apply]
    refine and_congr_right fun hp => ⟨fun h' => ?_, fun h' q _ => ?_⟩
    · exact form_eq_zero (con_mem hF (hP hp) h) h'
    · rw [← con_apply, h', LinearMap.zero_apply]
  rw [h3] at h1
  omega

end ZanelloLevelFirstHalf
