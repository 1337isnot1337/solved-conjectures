import Conjectures.GridWeakLefschetz.Geometry
import Conjectures.GridWeakLefschetz.Transport
import Conjectures.GridWeakLefschetz.Restrict

/-!
# A grid and a general linear form in normal form
-/

namespace GridWeakLefschetz

open MvPolynomial Module

universe u

variable {K : Type u} [Field K]

/-- Moves the vertex to the point `M`. -/
def moveVertex (M : Fin 4 → K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun z := ![M 1 * z 0 - M 0 * z 2, M 1 * z 1 - M 0 * z 3, M 3 * z 0 - M 2 * z 2,
    M 3 * z 1 - M 2 * z 3]
  map_add' z w := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c z := by
    funext i
    fin_cases i <;> simp <;> ring

/-- Moves the points at infinity to finite points and fixes the vertex. -/
def moveInfinity (s : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun z := ![z 0 - s * z 1 - s * z 2 + s ^ 2 * z 3, z 1 - s * z 3, z 2 - s * z 3, z 3]
  map_add' z w := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c z := by
    funext i
    fin_cases i <;> simp <;> ring

theorem moveInfinity_injective (s : K) : Function.Injective (moveInfinity s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  have h3 := congrFun hz 3
  simp only [moveInfinity, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3
  rw [h3] at h0 h1 h2
  rw [mul_zero, sub_zero] at h1 h2
  rw [h1, h2] at h0
  simp only [mul_zero, sub_zero, add_zero] at h0
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem moveVertex_injective {M : Fin 4 → K} (hM : M 0 * M 3 - M 1 * M 2 ≠ 0) :
    Function.Injective (moveVertex M) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  have h3 := congrFun hz 3
  simp only [moveVertex, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3
  have key : ∀ t : K, (M 0 * M 3 - M 1 * M 2) * t = 0 → t = 0 :=
    fun t h => (mul_eq_zero.1 h).resolve_left hM
  funext i
  fin_cases i
  · exact key (z 0) (by linear_combination M 0 * h2 - M 2 * h0)
  · exact key (z 1) (by linear_combination M 0 * h3 - M 2 * h1)
  · exact key (z 2) (by linear_combination M 1 * h2 - M 3 * h0)
  · exact key (z 3) (by linear_combination M 1 * h3 - M 3 * h1)

theorem exists_avoid [CharZero K] {ι : Type*} [Finite ι] (w : ι → Fin 2 → K) (hw : ∀ i, w i ≠ 0) :
    ∃ s : K, ∀ i, w i 0 + s * w i 1 ≠ 0 := by
  have : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  obtain ⟨s, hs⟩ := (Set.finite_range fun i => -(w i 0 / w i 1)).exists_notMem
  refine ⟨s, fun i h => ?_⟩
  by_cases h1 : w i 1 = 0
  · rw [h1, mul_zero, add_zero] at h
    exact hw i (by funext k; fin_cases k <;> simp [h, h1])
  · refine hs ⟨i, ?_⟩
    field_simp
    linear_combination -h

/-- The normal form for one vertex that is in general position. -/
theorem exists_normal_form_of_vertex [CharZero K] {a b : ℕ} (u : Fin a → Fin 2 → K)
    (v : Fin b → Fin 2 → K) (hu : ∀ i, u i ≠ 0) (hv : ∀ j, v j ≠ 0)
    (huu : ∀ i i', i ≠ i' → u i 0 * u i' 1 ≠ u i 1 * u i' 0)
    (hvv : ∀ j j', j ≠ j' → v j 0 * v j' 1 ≠ v j 1 * v j' 0) (M : Fin 4 → K)
    (hM : M 0 * M 3 - M 1 * M 2 ≠ 0)
    (hP : ∀ i j, M 0 * tens (u i) (v j) 3 + M 3 * tens (u i) (v j) 0 -
      M 1 * tens (u i) (v j) 2 - M 2 * tens (u i) (v j) 1 ≠ 0) :
    ∃ (S : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (x : Fin a → K) (y : Fin b → K)
      (c : Fin a × Fin b → K), Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, x i ≠ y j) ∧ (∀ ij, c ij ≠ 0) ∧ M = S (apex K) ∧
      ∀ ij, tens (u ij.1) (v ij.2) = c ij • S (gridPt x y ij) := by
  -- the second factor in the coordinates in which the vertex is antisymmetric
  set v' : Fin b → Fin 2 → K := fun j =>
    ![M 0 * v j 1 - M 2 * v j 0, M 1 * v j 1 - M 3 * v j 0] with hv'
  have v0 : ∀ j, v' j 0 = M 0 * v j 1 - M 2 * v j 0 := fun j => rfl
  have v1 : ∀ j, v' j 1 = M 1 * v j 1 - M 3 * v j 0 := fun j => rfl
  have hv0 : ∀ j, v' j ≠ 0 := by
    intro j h
    have h0 : M 0 * v j 1 - M 2 * v j 0 = 0 := congrFun h 0
    have h1 : M 1 * v j 1 - M 3 * v j 0 = 0 := congrFun h 1
    apply hv j
    funext k
    fin_cases k
    · exact (mul_eq_zero.1 (show (M 0 * M 3 - M 1 * M 2) * v j 0 = 0 by
        linear_combination M 1 * h0 - M 0 * h1)).resolve_left hM
    · exact (mul_eq_zero.1 (show (M 0 * M 3 - M 1 * M 2) * v j 1 = 0 by
        linear_combination M 3 * h0 - M 2 * h1)).resolve_left hM
  obtain ⟨s, hs⟩ := exists_avoid (Sum.elim u v') (by rintro (i | j); exacts [hu i, hv0 j])
  have hsu : ∀ i, u i 0 + s * u i 1 ≠ 0 := fun i => hs (Sum.inl i)
  have hsv : ∀ j, v' j 0 + s * v' j 1 ≠ 0 := fun j => hs (Sum.inr j)
  have hinj : Function.Injective ((moveVertex M).comp (moveInfinity s)) :=
    (moveVertex_injective hM).comp (moveInfinity_injective s)
  refine ⟨LinearEquiv.ofInjectiveEndo _ hinj, fun i => u i 1 / (u i 0 + s * u i 1),
    fun j => v' j 1 / (v' j 0 + s * v' j 1),
    fun ij => (M 0 * M 3 - M 1 * M 2)⁻¹ * ((u ij.1 0 + s * u ij.1 1) *
      (v' ij.2 0 + s * v' ij.2 1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i i' h
    by_contra hne
    dsimp only at h
    rw [div_eq_div_iff (hsu i) (hsu i')] at h
    exact huu i i' hne (by linear_combination -h)
  · intro j j' h
    by_contra hne
    dsimp only at h
    rw [div_eq_div_iff (hsv j) (hsv j')] at h
    rw [v0, v1, v0, v1] at h
    refine hvv j j' hne (sub_eq_zero.1 ((mul_eq_zero.1
      (show (M 0 * M 3 - M 1 * M 2) * (v j 0 * v j' 1 - v j 1 * v j' 0) = 0 by
        linear_combination -h)).resolve_left hM))
  · intro i j h
    rw [div_eq_div_iff (hsu i) (hsv j)] at h
    apply hP i j
    simp only [tens, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [v0, v1] at h
    linear_combination h
  · intro ij
    exact mul_ne_zero (inv_ne_zero hM) (mul_ne_zero (hsu _) (hsv _))
  · change M = moveVertex M (moveInfinity s (apex K))
    funext k
    fin_cases k <;> simp [moveVertex, moveInfinity, apex]
  · rintro ⟨i, j⟩
    change _ = _ • moveVertex M (moveInfinity s (pt _ _))
    have h1 := hsu i
    have h2 := hsv j
    dsimp only
    have key : moveInfinity s (((u i 0 + s * u i 1) * (v' j 0 + s * v' j 1)) •
        pt (u i 1 / (u i 0 + s * u i 1)) (v' j 1 / (v' j 0 + s * v' j 1))) =
        tens (u i) (v' j) := by
      funext k
      fin_cases k <;> simp [moveInfinity, pt, tens] <;> field_simp <;> ring
    rw [mul_smul, eq_inv_smul_iff₀ hM, ← map_smul, ← map_smul, key]
    funext k
    fin_cases k <;> simp [moveVertex, tens, v0, v1] <;> ring

/-- After a change of coordinates a grid and a general linear form are in normal form. -/
theorem exists_normal_form [CharZero K] {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {p : Fin a × Fin b → Fin 4 → K} (h : IsGrid p) :
    ∃ g : MvPolynomial (Fin 4) K, g ≠ 0 ∧ ∀ P : Fin 4 → K, eval P g ≠ 0 →
      ∃ (S : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K)) (x : Fin a → K) (y : Fin b → K)
        (c : Fin a × Fin b → K), Function.Injective x ∧ Function.Injective y ∧
        (∀ i j, x i ≠ y j) ∧ (∀ ij, c ij ≠ 0) ∧ P = S (apex K) ∧
        ∀ ij, p ij = c ij • S (gridPt x y ij) := by
  obtain ⟨S, u, v, c, hc, hu, hv, huu, hvv, hp⟩ := exists_segre ha hb h
  -- the coordinates of `S⁻¹ P` as linear forms in `P`
  set L : Fin 4 → MvPolynomial (Fin 4) K := fun k =>
    lin fun i => S.symm (Pi.single i 1) k with hL
  have hLe : ∀ P k, eval P (L k) = S.symm P k := by
    intro P k
    rw [hL, eval_lin]
    exact sum_mul_single S.symm.toLinearMap P k
  set t : Fin a × Fin b → Fin 4 → K := fun ij => tens (u ij.1) (v ij.2) with ht
  set f : Fin a × Fin b → MvPolynomial (Fin 4) K := fun ij =>
    C (t ij 3) * L 0 + C (t ij 0) * L 3 - C (t ij 2) * L 1 - C (t ij 1) * L 2 with hf
  have hfe : ∀ P ij, eval P (f ij) = S.symm P 0 * t ij 3 + S.symm P 3 * t ij 0 -
      S.symm P 1 * t ij 2 - S.symm P 2 * t ij 1 := by
    intro P ij
    simp only [hf, map_sub, map_add, map_mul, eval_C, hLe]
    ring
  refine ⟨(L 0 * L 3 - L 1 * L 2) * ∏ ij, f ij, mul_ne_zero ?_ ?_, ?_⟩
  · intro h0
    have := congrArg (eval (S ![1, 0, 0, 1])) h0
    simp [hLe] at this
  · refine Finset.prod_ne_zero_iff.2 fun ij _ h0 => ?_
    refine tens_ne_zero (hu ij.1) (hv ij.2) ?_
    have key : ∀ z : Fin 4 → K, z 0 * t ij 3 + z 3 * t ij 0 - z 1 * t ij 2 - z 2 * t ij 1 = 0 := by
      intro z
      have := congrArg (eval (S z)) h0
      rwa [hfe, map_zero, S.symm_apply_apply] at this
    funext k
    fin_cases k
    · simpa using key ![0, 0, 0, 1]
    · simpa using key ![0, 0, 1, 0]
    · simpa using key ![0, 1, 0, 0]
    · simpa using key ![1, 0, 0, 0]
  · intro P hP
    rw [map_mul, map_prod] at hP
    have h1 := left_ne_zero_of_mul hP
    have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hP)
    rw [map_sub, map_mul, map_mul, hLe, hLe, hLe, hLe] at h1
    obtain ⟨S', x, y, c', hx, hy, hxy, hc', hM, ht'⟩ :=
      exists_normal_form_of_vertex u v hu hv huu hvv (S.symm P) h1 fun i j => by
        have := h2 (i, j) (Finset.mem_univ _)
        rwa [hfe] at this
    refine ⟨S'.trans S, x, y, fun ij => c ij * c' ij, hx, hy, hxy,
      fun ij => mul_ne_zero (hc ij) (hc' ij), ?_, fun ij => ?_⟩
    · rw [LinearEquiv.trans_apply, ← hM, S.apply_symm_apply]
    · rw [LinearEquiv.trans_apply, mul_smul, ← map_smul, ← ht']
      exact hp ij.1 ij.2

end GridWeakLefschetz
