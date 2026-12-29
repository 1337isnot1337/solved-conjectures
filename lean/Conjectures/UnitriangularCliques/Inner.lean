import Conjectures.UnitriangularCliques.Long
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Matrices of index `n - 1` with a power in the corner

We work in dimension `n = m + 3` and study strictly upper triangular `X` for which `X^(n-2)` is a
nonzero multiple of the corner unit. The strictly upper triangular matrices whose commutator with
`X` is a multiple of the corner unit form a space of dimension `n + 1`. On it the commutator is an
alternating form of rank four.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F] {m : ℕ}

/-- The power `X^(n-2)` is a nonzero multiple of the corner unit. -/
def Inner (X : Matrix (Fin (m + 3)) (Fin (m + 3)) F) : Prop :=
  StrictUpper X ∧ ∃ ζ : F, ζ ≠ 0 ∧ X ^ (m + 1) = ζ • corner F m

/-- The leading term of a power of a combination of powers. -/
theorem powSum_pow_eq {R : Type*} [Ring R] [Algebra F R] {r : ℕ} (X : R) (c : Fin (r + 1) → F)
    (j : ℕ) : ∃ Z : R, Commute X Z ∧ powSum X c ^ j = c 0 ^ j • X ^ j + X ^ (j + 1) * Z := by
  let G : R := ∑ t : Fin r, c t.succ • X ^ t.1
  have hG : Commute X G := Commute.sum_right _ _ _ fun t _ =>
    ((Commute.refl X).pow_right _).smul_right _
  have hp : powSum X c = c 0 • X + X ^ 2 * G := by
    rw [powSum, Fin.sum_univ_succ]
    congr 1
    · simp
    · rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [mul_smul_comm, ← pow_add, Fin.val_succ]
      congr 2; omega
  induction j with
  | zero => exact ⟨0, Commute.zero_right _, by simp⟩
  | succ j ih =>
    obtain ⟨Z, hZ, h⟩ := ih
    refine ⟨c 0 ^ j • G + c 0 • Z + X * Z * G, ?_, ?_⟩
    · exact ((hG.smul_right _).add_right (hZ.smul_right _)).add_right
        (((Commute.refl X).mul_right hZ).mul_right hG)
    · have e1 : X ^ (j + 1) * Z * X = X ^ (j + 2) * Z := by
        rw [mul_assoc, ← hZ.eq, ← mul_assoc, ← pow_succ]
      have e2 : X ^ (j + 1) * Z * (X ^ 2 * G) = X ^ (j + 2) * (X * Z * G) := by
        rw [← mul_assoc, mul_assoc (X ^ (j + 1)) Z, ← (hZ.pow_left 2).eq]
        simp only [← mul_assoc, ← pow_add, ← pow_succ]
      rw [pow_succ, h, hp, add_mul, mul_add, mul_add, e2]
      simp only [smul_mul_assoc, mul_smul_comm, e1, smul_smul, ← mul_assoc, ← pow_succ, ← pow_add,
        mul_add, Nat.add_assoc, Nat.reduceAdd, ← pow_succ' (c 0)]
      abel

section Frame

variable {X : Matrix (Fin (m + 3)) (Fin (m + 3)) F}

/-- Vectors completing the chain of the last basis vector to a coordinate system. -/
structure InnerFrame (X : Matrix (Fin (m + 3)) (Fin (m + 3)) F) (ζ : F)
    (b φ : Fin (m + 3) → F) : Prop where
  hX : StrictUpper X
  hζ : ζ ≠ 0
  hpow : X ^ (m + 1) = ζ • corner F m
  Xb : X *ᵥ b = 0
  φX : φ ᵥ* X = 0
  φb : φ ⬝ᵥ b = 1
  b_last : b (Fin.last _) = 0
  φ_zero : φ 0 = 0
  coord : ∀ x : Fin (m + 3) → F, ∃ c : ℕ → F,
    x = ∑ j ∈ range (m + 2), c j • (X ^ j *ᵥ eₗ F m) + (φ ⬝ᵥ x) • b

theorem dot_e₀ (v : Fin (m + 3) → F) : v ⬝ᵥ e₀ F m = v 0 := by simp [e₀]

theorem eₗ_dot (v : Fin (m + 3) → F) : eₗ F m ⬝ᵥ v = v (Fin.last _) := by simp [eₗ]

theorem corner_mulVec (v : Fin (m + 3) → F) : corner F m *ᵥ v = v (Fin.last _) • e₀ F m := by
  rw [corner, vecMulVec_mulVec, eₗ_dot]
  ext i; simp [mul_comm]

theorem eₗ_last : eₗ F m (Fin.last _) = 1 := by simp [eₗ]

theorem Inner.exists_frame (hX : Inner X) : ∃ (ζ : F) (b φ : Fin (m + 3) → F),
    InnerFrame X ζ b φ := by
  classical
  obtain ⟨hSU, ζ, hζ, hpow⟩ := hX
  have hzero : X ^ (m + 2) = 0 := by
    rw [pow_succ', hpow, mul_smul_comm, strictUpper_mul_corner hSU, smul_zero]
  have hv1 : X ^ (m + 1) *ᵥ eₗ F m = ζ • e₀ F m := by
    rw [hpow, smul_mulVec, corner_mulVec, eₗ_last, one_smul]
  have he₀ : e₀ F m ≠ 0 := by
    intro h; simpa [e₀] using congrFun h 0
  have hv : X ^ (m + 2 - 1) *ᵥ eₗ F m ≠ 0 := by
    rw [show m + 2 - 1 = m + 1 from rfl, hv1]
    exact smul_ne_zero hζ he₀
  have hv0 : X ^ (m + 2) *ᵥ eₗ F m = 0 := by rw [hzero, zero_mulVec]
  let C : Submodule F (Fin (m + 3) → F) :=
    Submodule.span F (Set.range fun j : Fin (m + 2) => X ^ (j : ℕ) *ᵥ eₗ F m)
  have hvC : ∀ j < m + 2, X ^ j *ᵥ eₗ F m ∈ C := fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hsumC : ∀ c : ℕ → F, ∑ j ∈ range (m + 2), c j • (X ^ j *ᵥ eₗ F m) ∈ C := fun c =>
    Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (hvC j (mem_range.1 hj))
  -- a standard basis vector of least index outside the span of the chain
  have hex : ∃ i, ∃ h : i < m + 3, (Pi.single ⟨i, h⟩ 1 : Fin (m + 3) → F) ∉ C := by
    by_contra hcon
    push Not at hcon
    have htop : C = ⊤ := by
      rw [eq_top_iff]
      rintro x -
      rw [← Finset.univ_sum_single x]
      refine Submodule.sum_mem _ fun i _ => ?_
      have := Submodule.smul_mem C (x i) (hcon i.1 i.2)
      rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this
    have h1 : Module.finrank F C ≤ Fintype.card (Fin (m + 2)) := finrank_range_le_card _
    rw [htop, finrank_top] at h1
    simp at h1
  obtain ⟨hi, hw⟩ := Nat.find_spec hex
  have hmin : ∀ j (h : j < m + 3), j < Nat.find hex → (Pi.single ⟨j, h⟩ 1 : Fin (m + 3) → F) ∈ C := by
    intro j h hj
    by_contra hcon
    exact Nat.find_min hex hj ⟨h, hcon⟩
  set i₀ := Nat.find hex
  set w : Fin (m + 3) → F := Pi.single ⟨i₀, hi⟩ 1 with hwdef
  have hXw : X *ᵥ w ∈ C := by
    rw [← Finset.univ_sum_single (X *ᵥ w)]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hwdef, mulVec_single_apply]
    rcases lt_or_ge i.1 i₀ with h | h
    · have := Submodule.smul_mem C (X i ⟨i₀, hi⟩) (hmin i.1 i.2 h)
      rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this
    · rw [hSU i _ h]; simp
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hXw
  rw [Fin.sum_univ_succ] at hg
  have hg0 : g 0 = 0 := by
    have h1 := congrArg (fun v => X ^ (m + 1) *ᵥ v) hg
    simp only [mulVec_add, mulVec_smul, mulVec_sum, mulVec_mulVec, ← pow_add, ← pow_succ] at h1
    rw [hzero, zero_mulVec, sum_eq_zero, add_zero] at h1
    · simp only [Fin.val_zero, add_zero] at h1
      rw [hv1] at h1
      exact (smul_eq_zero.1 h1).resolve_right (smul_ne_zero hζ he₀)
    · intro t _
      rw [Fin.val_succ, show m + 1 + (t.1 + 1) = m + 2 + t.1 by omega, pow_add, hzero, zero_mul,
        zero_mulVec, smul_zero]
  let y : Fin (m + 3) → F := ∑ t : Fin (m + 1), g t.succ • (X ^ (t : ℕ) *ᵥ eₗ F m)
  have hy : y ∈ C := Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hvC _ (by omega))
  have hXb : X *ᵥ (w - y) = 0 := by
    rw [mulVec_sub, ← hg, hg0, zero_smul, zero_add, sub_eq_zero]
    simp only [y, mulVec_sum, mulVec_smul, mulVec_mulVec, ← pow_succ', Fin.val_succ]
  have hb : w - y ∉ C := fun h => hw (by simpa using Submodule.add_mem _ h hy)
  obtain ⟨f, hf, hfC⟩ := Submodule.exists_le_ker_of_notMem hb
  let φ : Fin (m + 3) → F := fun i => (f (w - y))⁻¹ * f (Pi.single i 1)
  have hφ : ∀ x, φ ⬝ᵥ x = (f (w - y))⁻¹ * f x := by
    intro x
    conv_rhs => rw [← Finset.univ_sum_single x, map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have : f (Pi.single i (x i)) = x i * f (Pi.single i 1) := by
      rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this]; simp only [φ]; ring
  have hφC : ∀ x ∈ C, φ ⬝ᵥ x = 0 := by
    intro x hx
    rw [hφ, LinearMap.mem_ker.1 (hfC hx), mul_zero]
  have hφb : φ ⬝ᵥ (w - y) = 1 := by rw [hφ, inv_mul_cancel₀ hf]
  have hcoord : ∀ x : Fin (m + 3) → F, ∃ c : ℕ → F,
      x = ∑ j ∈ range (m + 2), c j • (X ^ j *ᵥ eₗ F m) + (φ ⬝ᵥ x) • (w - y) := by
    intro x
    obtain ⟨c, β, h⟩ := mulVec_chain_exists_coeff X (eₗ F m) (w - y) (k := m + 2) rfl hv hv0
      (fun c h => hb (h ▸ hsumC c)) x
    have hβ : φ ⬝ᵥ x = β := by
      rw [h, dotProduct_add, hφC _ (hsumC c), dotProduct_smul, hφb]; simp
    exact ⟨c, by rw [hβ]; exact h⟩
  refine ⟨ζ, w - y, φ, hSU, hζ, hpow, hXb, ?_, hφb, ?_, ?_, hcoord⟩
  · ext i
    have h1 : (φ ᵥ* X) i = φ ⬝ᵥ (X *ᵥ Pi.single i 1) := by
      rw [dotProduct_mulVec, dotProduct_single_one]
    rw [h1]
    obtain ⟨c, h⟩ := hcoord (Pi.single i 1)
    rw [h, mulVec_add, mulVec_smul, hXb, smul_zero, add_zero, mulVec_sum]
    refine hφC _ (Submodule.sum_mem _ fun j hj => ?_)
    rw [mulVec_smul, mulVec_mulVec, ← pow_succ']
    refine Submodule.smul_mem _ _ ?_
    rcases eq_or_ne j (m + 1) with rfl | hj'
    · rw [hv0]; exact Submodule.zero_mem _
    · exact hvC _ (by have := mem_range.1 hj; omega)
  · have h1 : X ^ (m + 1) *ᵥ (w - y) = 0 := by
      rw [pow_succ, ← mulVec_mulVec, hXb, mulVec_zero]
    rw [hpow, smul_mulVec, corner_mulVec] at h1
    exact (smul_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hζ)).resolve_right he₀
  · have h1 := hφC _ (hvC (m + 1) (by omega))
    rw [hv1, dotProduct_smul, dot_e₀] at h1
    exact (smul_eq_zero.1 h1).resolve_left hζ

namespace InnerFrame

variable {ζ : F} {b φ : Fin (m + 3) → F}

/-- The map from the last chain vector to the extra kernel vector. -/
def Q (m : ℕ) (b : Fin (m + 3) → F) : Matrix (Fin (m + 3)) (Fin (m + 3)) F :=
  vecMulVec b (eₗ F m)

/-- The map from the extra kernel vector to the first basis vector. -/
def P (m : ℕ) (φ : Fin (m + 3) → F) : Matrix (Fin (m + 3)) (Fin (m + 3)) F :=
  vecMulVec (e₀ F m) φ

/-- The first row of `X^(n-3)`, all other rows being zero. -/
def R (X : Matrix (Fin (m + 3)) (Fin (m + 3)) F) : Matrix (Fin (m + 3)) (Fin (m + 3)) F :=
  vecMulVec (e₀ F m) (e₀ F m ᵥ* X ^ m)

/-- The general element of the centralizer of `X` modulo the corner unit. -/
def comb (X : Matrix (Fin (m + 3)) (Fin (m + 3)) F) (b φ : Fin (m + 3) → F)
    (c : Fin (m + 1) → F) (s t u : F) : Matrix (Fin (m + 3)) (Fin (m + 3)) F :=
  powSum X c + (s • Q m b + t • R X + u • P m φ)

theorem Q_su (h : InnerFrame X ζ b φ) : StrictUpper (Q m b) := by
  intro i j hij
  rw [Q, vecMulVec_apply]
  rcases eq_or_ne j (Fin.last _) with rfl | hj
  · rw [Fin.last_le_iff.1 hij, h.b_last, zero_mul]
  · simp [eₗ, hj]

theorem P_su (h : InnerFrame X ζ b φ) : StrictUpper (P m φ) := by
  intro i j hij
  rw [P, vecMulVec_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Fin.le_zero_iff.1 hij, h.φ_zero, mul_zero]
  · simp [e₀, hi]

theorem ψ_dot (v : Fin (m + 3) → F) : (e₀ F m ᵥ* X ^ m) ⬝ᵥ v = (X ^ m *ᵥ v) 0 := by
  rw [← dotProduct_mulVec, dotProduct_comm, dot_e₀]

theorem R_su (h : InnerFrame X ζ b φ) (hm : m ≠ 0) : StrictUpper (R X) := by
  intro i j hij
  rw [R, vecMulVec_apply]
  rcases eq_or_ne i 0 with rfl | hi
  · rw [Fin.le_zero_iff.1 hij, ← dot_e₀ (e₀ F m ᵥ* X ^ m), ψ_dot,
      strictUpper_mulVec_e₀ (h.hX.pow hm)]
    simp
  · simp [e₀, hi]

theorem X_mul_P (h : InnerFrame X ζ b φ) : X * P m φ = 0 := by
  rw [P, mul_vecMulVec, strictUpper_mulVec_e₀ h.hX, zero_vecMulVec]

theorem X_mul_R (h : InnerFrame X ζ b φ) : X * R X = 0 := by
  rw [R, mul_vecMulVec, strictUpper_mulVec_e₀ h.hX, zero_vecMulVec]

theorem X_mul_Q (h : InnerFrame X ζ b φ) : X * Q m b = 0 := by
  rw [Q, mul_vecMulVec, h.Xb, zero_vecMulVec]

theorem P_mul_X (h : InnerFrame X ζ b φ) : P m φ * X = 0 := by
  rw [P, vecMulVec_mul, h.φX, vecMulVec_zero]

theorem Q_mul_X (h : InnerFrame X ζ b φ) : Q m b * X = 0 := by
  rw [Q, vecMulVec_mul, eₗ_vecMul_strictUpper h.hX, vecMulVec_zero]

theorem e₀_vecMul_corner : e₀ F m ᵥ* corner F m = eₗ F m := by
  rw [corner, vecMul_vecMulVec, dot_e₀]; ext; simp [e₀]

theorem R_mul_X (h : InnerFrame X ζ b φ) : R X * X = ζ • corner F m := by
  rw [R, vecMulVec_mul, vecMul_vecMul, ← pow_succ, h.hpow, vecMul_smul, e₀_vecMul_corner,
    vecMulVec_smul, corner]

theorem P_mul_P (h : InnerFrame X ζ b φ) : P m φ * P m φ = 0 := by
  rw [P, vecMulVec_mul_vecMulVec, dot_e₀, h.φ_zero]; simp

theorem P_mul_R (h : InnerFrame X ζ b φ) : P m φ * R X = 0 := by
  rw [P, R, vecMulVec_mul_vecMulVec, dot_e₀, h.φ_zero]; simp

theorem P_mul_Q (h : InnerFrame X ζ b φ) : P m φ * Q m b = corner F m := by
  rw [P, Q, vecMulVec_mul_vecMulVec, h.φb]; simp [corner]

theorem Q_mul_P : Q m b * P m φ = 0 := by
  rw [P, Q, vecMulVec_mul_vecMulVec, eₗ_dot]; simp [e₀]

theorem Q_mul_R : Q m b * R X = 0 := by
  rw [R, Q, vecMulVec_mul_vecMulVec, eₗ_dot]; simp [e₀]

theorem Q_mul_Q (h : InnerFrame X ζ b φ) : Q m b * Q m b = 0 := by
  rw [Q, vecMulVec_mul_vecMulVec, eₗ_dot, h.b_last]; simp

theorem R_mul_P (h : InnerFrame X ζ b φ) (hm : m ≠ 0) : R X * P m φ = 0 := by
  rw [P, R, vecMulVec_mul_vecMulVec, ψ_dot, strictUpper_mulVec_e₀ (h.hX.pow hm)]; simp

theorem R_mul_R (h : InnerFrame X ζ b φ) (hm : m ≠ 0) : R X * R X = 0 := by
  rw [R, vecMulVec_mul_vecMulVec, ψ_dot, strictUpper_mulVec_e₀ (h.hX.pow hm)]; simp

theorem R_mul_Q (h : InnerFrame X ζ b φ) (hm : m ≠ 0) : R X * Q m b = 0 := by
  have hb : ∀ r, r ≠ 0 → X ^ r *ᵥ b = 0 := by
    intro r hr
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rw [Nat.succ_eq_add_one, pow_succ, ← mulVec_mulVec, h.Xb, mulVec_zero]
  rw [Q, R, vecMulVec_mul_vecMulVec, ψ_dot, hb m hm]
  simp

theorem comb_su (h : InnerFrame X ζ b φ) (hm : m ≠ 0) (c : Fin (m + 1) → F) (s t u : F) :
    StrictUpper (comb X b φ c s t u) :=
  (h.hX.powSum c).add (((h.Q_su.smul s).add ((h.R_su hm).smul t)).add (h.P_su.smul u))

theorem powSum_mul_eq_zero {W : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (h : X * W = 0)
    (c : Fin (m + 1) → F) : powSum X c * W = 0 := by
  rw [powSum, sum_mul]
  exact sum_eq_zero fun j _ => by rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]

theorem mul_powSum_eq {W : Matrix (Fin (m + 3)) (Fin (m + 3)) F} {η : F} (hX : StrictUpper X)
    (h : W * X = η • corner F m) (c : Fin (m + 1) → F) :
    W * powSum X c = (η * c 0) • corner F m := by
  rw [powSum, mul_sum, Fin.sum_univ_succ, sum_eq_zero, add_zero]
  · simp [h, smul_smul, mul_comm]
  · intro j _
    rw [mul_smul_comm, Fin.val_succ, pow_succ', pow_succ', ← mul_assoc, h, smul_mul_assoc,
      ← mul_assoc, corner_mul_strictUpper hX, zero_mul, smul_zero, smul_zero]

/-- The product of two elements in the centralizer modulo the corner unit. -/
theorem comb_mul (h : InnerFrame X ζ b φ) (hm : m ≠ 0) (c c' : Fin (m + 1) → F)
    (s t u s' t' u' : F) :
    comb X b φ c s t u * comb X b φ c' s' t' u' =
      powSum X c * powSum X c' + (t * ζ * c' 0 + u * s') • corner F m := by
  have h1 : Q m b * powSum X c' = 0 := by
    rw [mul_powSum_eq h.hX (η := 0) (by rw [h.Q_mul_X, zero_smul])]; simp
  have h2 : P m φ * powSum X c' = 0 := by
    rw [mul_powSum_eq h.hX (η := 0) (by rw [h.P_mul_X, zero_smul])]; simp
  have h3 := mul_powSum_eq h.hX h.R_mul_X c'
  simp only [comb, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h2, h3,
    powSum_mul_eq_zero h.X_mul_P, powSum_mul_eq_zero h.X_mul_Q, powSum_mul_eq_zero h.X_mul_R,
    h.P_mul_P, h.P_mul_Q, h.P_mul_R, h.Q_mul_Q, Q_mul_P, Q_mul_R, h.R_mul_P hm, h.R_mul_Q hm,
    h.R_mul_R hm, smul_zero, add_zero, zero_add, smul_smul]
  rw [add_assoc, ← add_smul]
  congr 2
  ring

theorem comb_comm (h : InnerFrame X ζ b φ) (hm : m ≠ 0) (c c' : Fin (m + 1) → F)
    (s t u s' t' u' : F) :
    comb X b φ c s t u * comb X b φ c' s' t' u' - comb X b φ c' s' t' u' * comb X b φ c s t u =
      (ζ * (t * c' 0 - t' * c 0) + (u * s' - u' * s)) • corner F m := by
  have hp : powSum X c * powSum X c' = powSum X c' * powSum X c :=
    (powSum_commute (powSum_commute (Commute.refl X) c').symm c).eq
  rw [h.comb_mul hm, h.comb_mul hm, hp, add_sub_add_left_eq_sub, ← sub_smul]
  congr 1; ring

theorem corner_ne_zero : corner F m ≠ 0 := by
  intro h
  have := ent_corner_self (F := F) (m := m)
  rw [h] at this
  simp [ent] at this

theorem comb_commute_iff (h : InnerFrame X ζ b φ) (hm : m ≠ 0) (c c' : Fin (m + 1) → F)
    (s t u s' t' u' : F) :
    Commute (comb X b φ c s t u) (comb X b φ c' s' t' u') ↔
      ζ * (t * c' 0 - t' * c 0) + (u * s' - u' * s) = 0 := by
  rw [Commute, SemiconjBy, ← sub_eq_zero, h.comb_comm hm, smul_eq_zero, or_iff_left corner_ne_zero]

theorem X_pow_zero (h : InnerFrame X ζ b φ) : X ^ (m + 2) = 0 := by
  rw [pow_succ', h.hpow, mul_smul_comm, strictUpper_mul_corner h.hX, smul_zero]

/-- From the third power on, the additional terms disappear. -/
theorem comb_pow (h : InnerFrame X ζ b φ) (hm : m ≠ 0) (c : Fin (m + 1) → F) (s t u : F) (j : ℕ) :
    comb X b φ c s t u ^ (j + 3) = powSum X c ^ (j + 3) := by
  have hW : X * (s • Q m b + t • R X + u • P m φ) = 0 := by
    simp only [mul_add, mul_smul_comm, h.X_mul_P, h.X_mul_Q, h.X_mul_R, smul_zero, add_zero]
  have hW' := powSum_mul_eq_zero hW c
  induction j with
  | zero =>
    rw [zero_add, pow_succ, pow_two, h.comb_mul hm, add_mul, smul_mul_assoc,
      corner_mul_strictUpper (h.comb_su hm c s t u), smul_zero, add_zero, comb, mul_add, mul_assoc,
      mul_assoc, hW', mul_zero, add_zero, pow_succ, pow_two, mul_assoc]
  | succ j ih =>
    rw [show j + 1 + 3 = j + 3 + 1 by omega, pow_succ, ih, comb, mul_add, ← pow_succ,
      pow_succ _ (j + 2), mul_assoc, hW', mul_zero, add_zero]

theorem comb_pow_top (h : InnerFrame X ζ b φ) (hm : 2 ≤ m) (c : Fin (m + 1) → F) (s t u : F) :
    comb X b φ c s t u ^ (m + 1) = (c 0 ^ (m + 1) * ζ) • corner F m := by
  have hp : ∀ j, 3 ≤ j → comb X b φ c s t u ^ j = powSum X c ^ j := by
    intro j hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact h.comb_pow (by omega) c s t u r
  obtain ⟨Z, -, hZ⟩ := powSum_pow_eq X c (m + 1)
  rw [hp _ (by omega), hZ, h.hpow, h.X_pow_zero, zero_mul, add_zero, smul_smul]

/-- Every strictly upper triangular matrix whose commutator with `X` is a multiple of the corner
unit is one of the combinations above. -/
theorem exists_comb (h : InnerFrame X ζ b φ) (hm : m ≠ 0)
    {Y : Matrix (Fin (m + 3)) (Fin (m + 3)) F} (hY : StrictUpper Y) {τ : F}
    (hc : X * Y - Y * X = τ • corner F m) : ∃ c s t u, Y = comb X b φ c s t u := by
  have hv1 : X ^ (m + 1) *ᵥ eₗ F m = ζ • e₀ F m := by
    rw [h.hpow, smul_mulVec, corner_mulVec, eₗ_last, one_smul]
  have he₀ : e₀ F m ≠ 0 := by
    intro h; simpa [e₀] using congrFun h 0
  have hv : X ^ (m + 2 - 1) *ᵥ eₗ F m ≠ 0 := by
    rw [show m + 2 - 1 = m + 1 from rfl, hv1]
    exact smul_ne_zero h.hζ he₀
  have hv0 : X ^ (m + 2) *ᵥ eₗ F m = 0 := by rw [h.X_pow_zero, zero_mulVec]
  let Y₁ := Y + (τ / ζ) • R X
  have hY₁ : StrictUpper Y₁ := hY.add ((h.R_su hm).smul _)
  have hc₁ : Commute X Y₁ := by
    rw [Commute, SemiconjBy, ← sub_eq_zero]
    simp only [Y₁, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h.X_mul_R, h.R_mul_X, smul_smul,
      div_mul_cancel₀ _ h.hζ, smul_zero, add_zero]
    rw [← sub_sub, hc, sub_self]
  obtain ⟨c, hcY⟩ := h.coord (Y₁ *ᵥ eₗ F m)
  set s := φ ⬝ᵥ (Y₁ *ᵥ eₗ F m)
  have hc0 : c 0 = 0 := by
    have h1 := congrFun hcY (Fin.last _)
    have h2 : (Y₁ *ᵥ eₗ F m) (Fin.last _) = 0 := by
      rw [eₗ, mulVec_single_apply, hY₁ _ _ le_rfl]
    rw [h2, Pi.add_apply, Pi.smul_apply, h.b_last, smul_zero, add_zero, Finset.sum_apply,
      sum_eq_single_of_mem 0 (mem_range.2 (by omega))] at h1
    · simpa [eₗ] using h1.symm
    · intro j _ hj
      rw [Pi.smul_apply, eₗ, mulVec_single_apply, h.hX.pow hj _ _ le_rfl, smul_zero]
  let c' : Fin (m + 1) → F := fun j => c (j + 1)
  let Y₂ := Y₁ - powSum X c' - s • Q m b
  have hY₂ : StrictUpper Y₂ := (hY₁.sub (h.hX.powSum _)).sub (h.Q_su.smul s)
  have hXQ : Commute X (Q m b) := by
    rw [Commute, SemiconjBy, h.X_mul_Q, h.Q_mul_X]
  have hc₂ : Commute X Y₂ :=
    (hc₁.sub_right (powSum_commute (Commute.refl X) _).symm).sub_right (hXQ.smul_right s)
  have hY₂e : Y₂ *ᵥ eₗ F m = 0 := by
    have hQ : Q m b *ᵥ eₗ F m = b := by
      rw [Q, vecMulVec_mulVec, eₗ_dot, eₗ_last]; ext; simp
    simp only [Y₂]
    rw [sub_mulVec, sub_mulVec, powSum_mulVec, hcY, sum_range_succ', hc0, zero_smul, add_zero,
      Fin.sum_univ_eq_sum_range (fun j => c (j + 1) • (X ^ (j + 1) *ᵥ eₗ F m)) (m + 1),
      smul_mulVec, hQ]
    abel
  have hY₂v : ∀ j, Y₂ *ᵥ (X ^ j *ᵥ eₗ F m) = 0 := by
    intro j
    rw [mulVec_mulVec, ← (hc₂.pow_left j).eq, ← mulVec_mulVec, hY₂e, mulVec_zero]
  have hY₂x : ∀ x, Y₂ *ᵥ x = (φ ⬝ᵥ x) • (Y₂ *ᵥ b) := by
    intro x
    obtain ⟨d, hd⟩ := h.coord x
    conv_lhs => rw [hd]
    rw [mulVec_add, mulVec_smul, mulVec_sum, sum_eq_zero, zero_add]
    exact fun j _ => by rw [mulVec_smul, hY₂v, smul_zero]
  obtain ⟨d, hd⟩ := h.coord (Y₂ *ᵥ b)
  set β := φ ⬝ᵥ (Y₂ *ᵥ b)
  have hβ : β = 0 := by
    have h1 : ∀ r : ℕ, Y₂ ^ (r + 1) *ᵥ b = β ^ r • (Y₂ *ᵥ b) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hY₂x (Y₂ *ᵥ b), smul_smul, pow_succ]
    have h2 := h1 (m + 3)
    rw [pow_eq_zero_of_le hY₂ (by omega), zero_mulVec] at h2
    have h3 := congrArg (fun x => φ ⬝ᵥ x) h2
    simp only [dotProduct_zero, dotProduct_smul, smul_eq_mul] at h3
    exact eq_zero_of_pow_eq_zero ((pow_succ β (m + 3)).trans h3.symm)
  have hXz : X *ᵥ (Y₂ *ᵥ b) = 0 := by
    rw [mulVec_mulVec, hc₂.eq, ← mulVec_mulVec, h.Xb, mulVec_zero]
  rw [hβ, zero_smul, add_zero] at hd
  have hd' : ∀ j < m + 1, d j = 0 := by
    have h0 := mulVec_chain_coeff_eq_zero X (eₗ F m) hv hv0
      (fun j => if j = 0 then 0 else d (j - 1)) (by
      rw [sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
        ite_true, zero_smul, add_zero]
      rw [hd, mulVec_sum, sum_range_succ] at hXz
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ', hv0, smul_zero, add_zero] at hXz
      rw [← hXz]
      refine sum_congr rfl fun j _ => ?_
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ'])
    intro j hj
    simpa using h0 (j + 1) (by omega)
  rw [sum_range_succ, sum_eq_zero (fun j hj => by rw [hd' j (mem_range.1 hj), zero_smul]),
    zero_add, hv1, smul_smul] at hd
  refine ⟨c', s, -(τ / ζ), d (m + 1) * ζ, ?_⟩
  have hfin : Y₂ = (d (m + 1) * ζ) • P m φ := by
    refine matrix_ext_mulVec fun x => ?_
    rw [hY₂x, hd, smul_mulVec, P, vecMulVec_mulVec]
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have : Y = Y₂ + powSum X c' + s • Q m b - (τ / ζ) • R X := by simp only [Y₂, Y₁]; abel
  rw [this, hfin, comb, neg_smul]
  abel

/-- The coordinates in the centralizer modulo the corner unit are unique. -/
theorem comb_eq_zero (h : InnerFrame X ζ b φ) {c : Fin (m + 1) → F} {s t u : F}
    (h0 : comb X b φ c s t u = 0) : c = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 := by
  have hv1 : X ^ (m + 1) *ᵥ eₗ F m = ζ • e₀ F m := by
    rw [h.hpow, smul_mulVec, corner_mulVec, eₗ_last, one_smul]
  have he₀ : e₀ F m ≠ 0 := by
    intro h; simpa [e₀] using congrFun h 0
  have hv : X ^ (m + 2 - 1) *ᵥ eₗ F m ≠ 0 := by
    rw [show m + 2 - 1 = m + 1 from rfl, hv1]
    exact smul_ne_zero h.hζ he₀
  have hv0 : X ^ (m + 2) *ᵥ eₗ F m = 0 := by rw [h.X_pow_zero, zero_mulVec]
  -- the coefficients of all powers but the last
  have hcl : ∀ j : Fin (m + 1), j.1 < m → c j = 0 := by
    have h1 : X * powSum X c = 0 := by
      have h2 := congrArg (fun Y => X * Y) h0
      simpa only [comb, mul_add, mul_smul_comm, h.X_mul_P, h.X_mul_Q, h.X_mul_R, smul_zero,
        add_zero, mul_zero] using h2
    have h2 := mulVec_chain_coeff_eq_zero X (eₗ F m) hv hv0
      (fun j => if hj : 2 ≤ j ∧ j < m + 2 then c ⟨j - 2, by omega⟩ else 0) (by
        have h3 : (X * powSum X c) *ᵥ eₗ F m = 0 := by rw [h1, zero_mulVec]
        rw [← mulVec_mulVec, powSum_mulVec, mulVec_sum, Fin.sum_univ_castSucc] at h3
        simp only [mulVec_smul, mulVec_mulVec, ← pow_succ', Fin.val_last, Fin.val_castSucc] at h3
        rw [hv0, smul_zero, add_zero] at h3
        rw [sum_range_succ', sum_range_succ', ← h3, ← Fin.sum_univ_eq_sum_range
          (fun k => (if hj : 2 ≤ k + 1 + 1 ∧ k + 1 + 1 < m + 2 then c ⟨k + 1 + 1 - 2, by omega⟩
            else 0) • (X ^ (k + 1 + 1) *ᵥ eₗ F m)) m]
        simp only [show ¬ 2 ≤ 0 + 1 by omega, show ¬ 2 ≤ 0 by omega, false_and, dite_false,
          zero_smul, add_zero]
        refine sum_congr rfl fun j _ => ?_
        rw [dite_eq_left ⟨by omega, by omega⟩]
        rfl)
    intro j hj
    have h3 := h2 (j.1 + 2) (by omega)
    simpa [hj] using h3
  have hpX : powSum X c * X = 0 := by
    rw [powSum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    rcases lt_or_ge j.1 m with hj | hj
    · rw [hcl j hj, zero_smul, zero_mul]
    · rw [smul_mul_assoc, ← pow_succ, show j.1 + 1 + 1 = m + 2 by omega, h.X_pow_zero, smul_zero]
  have ht : t = 0 := by
    have h2 := congrArg (fun Y => Y * X) h0
    simp only [comb, add_mul, smul_mul_assoc, h.P_mul_X, h.Q_mul_X, h.R_mul_X, smul_zero, add_zero,
      zero_mul, zero_add, hpX, smul_smul] at h2
    exact (mul_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right corner_ne_zero)).resolve_right h.hζ
  have hpow : powSum X c = (c (Fin.last _) * ζ) • corner F m := by
    rw [powSum, sum_eq_single_of_mem (Fin.last _) (mem_univ _), Fin.val_last, h.hpow, smul_smul]
    intro j _ hj
    rw [hcl j (Fin.val_lt_last hj), zero_smul]
  rw [comb, hpow, ht, zero_smul, add_zero] at h0
  have hu : u = 0 := by
    have h2 := congrArg (fun Y => Y *ᵥ b) h0
    simp only [add_mulVec, smul_mulVec, corner_mulVec, h.b_last, Q, P, vecMulVec_mulVec, eₗ_dot,
      h.φb, zero_mulVec] at h2
    simpa [he₀] using h2
  rw [hu, zero_smul, add_zero] at h0
  have hs : s = 0 := by
    have h2 := congrArg (fun Y => φ ⬝ᵥ (Y *ᵥ eₗ F m)) h0
    simp only [add_mulVec, smul_mulVec, corner_mulVec, Q, vecMulVec_mulVec, eₗ_dot, eₗ_last,
      zero_mulVec, dotProduct_add, dotProduct_smul, dot_e₀, h.φ_zero, dotProduct_zero] at h2
    simpa [h.φb] using h2
  rw [hs, zero_smul, add_zero] at h0
  have hl := (mul_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right corner_ne_zero)).resolve_right h.hζ
  refine ⟨funext fun j => ?_, hs, ht, hu⟩
  rcases eq_or_ne j (Fin.last _) with rfl | hj
  · exact hl
  · exact hcl j (Fin.val_lt_last hj)

theorem comb_sub (c c' : Fin (m + 1) → F) (s t u s' t' u' : F) :
    comb X b φ (c - c') (s - s') (t - t') (u - u') =
      comb X b φ c s t u - comb X b φ c' s' t' u' := by
  have : powSum X (c - c') = powSum X c - powSum X c' := by
    simp [powSum, sub_smul, sum_sub_distrib]
  simp only [comb, this, sub_smul]
  abel

end InnerFrame

end Frame

end UnitriangularCliques
