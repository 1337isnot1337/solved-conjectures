import Conjectures.BukhGraphMultiplicity.Lorentz
import Conjectures.BukhGraphMultiplicity.Companion
import Conjectures.BukhGraphMultiplicity.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Symmetric integer matrices of almost maximal multiplicity

Adding one negative line to the unimodular model gives the standard Lorentzian lattice. Reusing the
same negative line for `m` copies of the model yields symmetric integer matrices of order `4 d m`
with multiplicity at least `4 m - 1`, whose entries grow at most exponentially in `m`.
-/

namespace BukhGraphMultiplicity

open Matrix Finset

/-- The Lorentzian diagonal form on `T ⊕ Unit`. -/
def lor (T : Type*) [DecidableEq T] : Matrix (T ⊕ Unit) (T ⊕ Unit) ℤ :=
  diagonal (Sum.elim (fun _ => 1) fun _ => -1)

theorem cast_mul {R : Type*} [Ring R] {l m n : Type*} [Fintype m] (A : Matrix l m ℤ)
    (B : Matrix m n ℤ) : (A * B).map (Int.cast : ℤ → R) =
      A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A unimodular lattice which is rationally a sum of squares becomes standard after adding a
negative line. -/
theorem exists_lorentz_basis (Γ Γ' W : Matrix J J ℤ) (k : ℤ) (hs : Γ.IsSymm) (h1 : Γ * Γ' = 1)
    (hk : k ≠ 0) (hW : Wᵀ * Γ * W = k ^ 2 • 1) :
    ∃ (Z : Matrix J (J ⊕ Unit) ℤ) (z : J ⊕ Unit → ℤ),
      ∀ i j, (Zᵀ * Γ * Z) i j - z i * z j = lor J i j := by
  let B : (J → ℤ) × ℤ →ₗ[ℤ] (J → ℤ) × ℤ →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ
    (fun p q => p.1 ⬝ᵥ Γ *ᵥ q.1 - p.2 * q.2)
    (fun p p' q => by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
    (fun c p q => by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
    (fun p q q' => by simp only [Prod.fst_add, Prod.snd_add, mulVec_add, dotProduct_add]; ring)
    (fun c p q => by
      simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring)
  have hB : ∀ p q, B p q = p.1 ⬝ᵥ Γ *ᵥ q.1 - p.2 * q.2 := fun p q => rfl
  have h2 : Γ' * Γ = 1 := mul_eq_one_comm.1 h1
  have hsymm : ∀ x y : J → ℤ, x ⬝ᵥ Γ *ᵥ y = y ⬝ᵥ Γ *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  have hBs : ∀ p q, B p q = B q p := fun p q => by rw [hB, hB, hsymm, mul_comm]
  let e := (Fintype.equivFin J).symm
  have hWe : ∀ i j, (W.col i) ⬝ᵥ Γ *ᵥ (W.col j) = if i = j then k ^ 2 else 0 := fun i j => by
    have := congrFun (congrFun hW i) j
    rw [Matrix.mul_assoc, Matrix.mul_apply] at this
    simp only [Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    rw [← this]; rfl
  have hWinj : ∀ x : J → ℤ, (Wᵀ * Γ) *ᵥ x = 0 → x = 0 := fun x hx => by
    have h3 : W * (Wᵀ * Γ) = k ^ 2 • 1 := by
      have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
      have h4 : W.map (Int.cast : ℤ → ℚ) * (Wᵀ * Γ).map (Int.cast : ℤ → ℚ) =
          ((k ^ 2 : ℤ) : ℚ) • 1 := by
        have h5 : (Wᵀ * Γ).map (Int.cast : ℤ → ℚ) * W.map (Int.cast : ℤ → ℚ) =
            ((k ^ 2 : ℤ) : ℚ) • 1 := by
          rw [← cast_mul, hW]
          ext i j; simp only [map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp
        have hq : ((k ^ 2 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hk2
        have h6 : (((k ^ 2 : ℤ) : ℚ)⁻¹ • (Wᵀ * Γ).map (Int.cast : ℤ → ℚ)) *
            W.map (Int.cast : ℤ → ℚ) = 1 := by
          rw [Matrix.smul_mul, h5, smul_smul, inv_mul_cancel₀ hq, one_smul]
        have h7 := mul_eq_one_comm.1 h6
        rw [Matrix.mul_smul] at h7
        rw [← h7, smul_smul, mul_inv_cancel₀ hq, one_smul]
      apply Matrix.map_injective (Int.cast_injective (α := ℚ))
      refine (cast_mul _ _).trans (h4.trans ?_)
      ext i j; simp only [map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp
    have h8 := congrArg (W *ᵥ ·) hx
    simp only [mulVec_mulVec, h3, smul_mulVec, one_mulVec, mulVec_zero] at h8
    exact (smul_eq_zero.1 h8).resolve_left (pow_ne_zero 2 hk)
  obtain ⟨b, b₀, hb, hb0, hbb, -⟩ := lorentz (Fintype.card J) B hBs
    (fun p hp => by
      have hp1 : p.1 = 0 := by
        have h3 : Γ *ᵥ p.1 = 0 := by
          funext i
          have := hp (Pi.single i 1, 0)
          rw [hBs, hB] at this
          simpa using this
        have := congrArg (Γ' *ᵥ ·) h3
        simpa [mulVec_mulVec, h2] using this
      have hp2 := hp (0, 1)
      rw [hB] at hp2
      exact Prod.ext hp1 (by simpa using hp2))
    (fun φ => by
      refine ⟨(Γ' *ᵥ fun i => φ (Pi.single i 1, 0), -φ (0, 1)), fun q => ?_⟩
      rw [hB, hsymm, mulVec_mulVec, h1, one_mulVec]
      have hq : q = ∑ i, q.1 i • ((Pi.single i 1, 0) : (J → ℤ) × ℤ) + q.2 • ((0, 1) : (J → ℤ) × ℤ) := by
        refine Prod.ext ?_ ?_
        · funext i
          simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · simp [Prod.snd_sum]
      conv_rhs => rw [hq]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, dotProduct]
      ring)
    (0, 1) (by rw [hB]; simp) (fun i => (W.col (e i), 0)) (0, k) k hk
    (fun i j => by rw [hB]; simp [hWe, e.injective.eq_iff])
    (by rw [hB]; simp; ring) (fun i => by rw [hB]; simp)
    (fun q hq hq0 => by
      refine Prod.ext (hWinj _ ?_) ?_
      · funext i
        have := hq (e.symm i)
        rw [hB] at this
        simp only [Equiv.apply_symm_apply, zero_mul, sub_zero] at this
        rw [← mulVec_mulVec]; exact this
      · rw [hB] at hq0
        simpa [hk] using hq0)
  refine ⟨Matrix.of fun i j => (Sum.elim (fun j => b (e.symm j)) (fun _ => b₀) j).1 i,
    fun j => (Sum.elim (fun j => b (e.symm j)) (fun _ => b₀) j).2, fun i j => ?_⟩
  have hgen : ∀ p q : (J ⊕ Unit) → (J → ℤ) × ℤ, ∀ i j,
      ((Matrix.of fun a i => (p i).1 a)ᵀ * Γ * (Matrix.of fun a j => (q j).1 a)) i j
        - (p i).2 * (q j).2 = B (p i) (q j) := fun p q i j => by
    rw [hB, Matrix.mul_assoc]; rfl
  rw [hgen]
  rcases i with i | i <;> rcases j with j | j
  · simp [hb, lor, diagonal_apply]
  · simp [hbb, lor]
  · simp [hBs b₀, hbb, lor]
  · simp [hb0, lor]

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The old coordinates as functions of the new ones: the negative coordinate is replaced by a
combination of the coordinates of the new copy. -/
def stepΦ (T : Type*) [DecidableEq T] (z : J ⊕ Unit → ℤ) :
    Matrix (T ⊕ Unit) ((T ⊕ J) ⊕ Unit) ℤ :=
  Matrix.of fun i j => match i, j with
    | Sum.inl t, Sum.inl (Sum.inl t') => if t = t' then 1 else 0
    | Sum.inl _, _ => 0
    | Sum.inr _, Sum.inl (Sum.inl _) => 0
    | Sum.inr _, Sum.inl (Sum.inr j) => z (Sum.inl j)
    | Sum.inr _, Sum.inr _ => z (Sum.inr ())

/-- The coordinates in the new copy of the lattice. -/
def stepZ (T : Type*) (Z : Matrix J (J ⊕ Unit) ℤ) : Matrix J ((T ⊕ J) ⊕ Unit) ℤ :=
  Matrix.of fun i j => match j with
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr j) => Z i (Sum.inl j)
    | Sum.inr _ => Z i (Sum.inr ())

theorem step_lor (Γ : Matrix J J ℤ) (Z : Matrix J (J ⊕ Unit) ℤ) (z : J ⊕ Unit → ℤ)
    (hZ : ∀ i j, (Zᵀ * Γ * Z) i j - z i * z j = lor J i j) :
    lor (T ⊕ J) = (stepΦ T z)ᵀ * lor T * stepΦ T z + (stepZ T Z)ᵀ * Γ * stepZ T Z := by
  have h1 : ∀ i j, ((stepΦ T z)ᵀ * lor T * stepΦ T z) i j =
      ∑ t, stepΦ T z (Sum.inl t) i * stepΦ T z (Sum.inl t) j -
        stepΦ T z (Sum.inr ()) i * stepΦ T z (Sum.inr ()) j := fun i j => by
    rw [Matrix.mul_apply]
    simp [lor, Matrix.mul_diagonal, Fintype.sum_sum_type, sub_eq_add_neg]
  have hz0 : ∀ a t, stepZ T Z a (Sum.inl (Sum.inl t)) = 0 := fun _ _ => rfl
  have h0l : ∀ t j, ((stepZ T Z)ᵀ * Γ * stepZ T Z) (Sum.inl (Sum.inl t)) j = 0 := fun t j => by
    rw [Matrix.mul_assoc, Matrix.mul_apply]; simp [hz0]
  have h0r : ∀ t j, ((stepZ T Z)ᵀ * Γ * stepZ T Z) j (Sum.inl (Sum.inl t)) = 0 := fun t j => by
    rw [Matrix.mul_apply]; simp [hz0]
  have hZ' := fun i j => sub_eq_iff_eq_add.1 (hZ i j)
  have hin : ∀ i j i' j', (∀ a, stepZ T Z a i = Z a i') → (∀ a, stepZ T Z a j = Z a j') →
      ((stepZ T Z)ᵀ * Γ * stepZ T Z) i j = lor J i' j' + z i' * z j' := fun i j i' j' hi hj => by
    rw [← hZ']
    simp only [Matrix.mul_apply, transpose_apply, hi, hj]
  ext i j
  rw [Matrix.add_apply, h1]
  rcases i with (i | i) | i <;> rcases j with (j | j) | j
  · rw [h0l]; simp only [stepΦ, lor, diagonal_apply]; simp
    exact if_congr eq_comm rfl rfl
  · rw [h0l]; simp [stepΦ, lor]
  · rw [h0l]; simp [stepΦ, lor]
  · rw [h0r]; simp [stepΦ, lor]
  · rw [hin _ _ (Sum.inl i) (Sum.inl j) (fun _ => rfl) fun _ => rfl]
    simp [stepΦ, lor, diagonal_apply]
  · rw [hin _ _ (Sum.inl i) (Sum.inr ()) (fun _ => rfl) fun _ => rfl]
    simp [stepΦ, lor]
  · rw [h0r]; simp [stepΦ, lor]
  · rw [hin _ _ (Sum.inr ()) (Sum.inl j) (fun _ => rfl) fun _ => rfl]
    simp [stepΦ, lor]
  · rw [hin _ _ (Sum.inr ()) (Sum.inr ()) (fun _ => rfl) fun _ => rfl]
    simp [stepΦ, lor]

omit [DecidableEq J] in
theorem sum_stepΦ_le (z : J ⊕ Unit → ℤ) (j) :
    ∑ i, |stepΦ T z i j| ≤ 1 + ∑ i, |z i| := by
  have hz : ∀ i, |z i| ≤ ∑ i, |z i| := fun i =>
    Finset.single_le_sum (f := fun i => |z i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h0 : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Fintype.sum_sum_type]
  rcases j with (j | j) | j
  · simpa [stepΦ, apply_ite] using h0
  · have := hz (Sum.inl j); simp [stepΦ] at this ⊢; linarith
  · have := hz (Sum.inr ()); simp [stepΦ] at this ⊢; linarith

theorem abs_conj_le {l n : Type*} [Fintype l] (Φ : Matrix l n ℤ) (B : Matrix l l ℤ) (κ b : ℤ)
    (hκ : 0 ≤ κ) (hΦ : ∀ j, ∑ i, |Φ i j| ≤ κ) (hB : ∀ i j, |B i j| ≤ b) (hb : 0 ≤ b) (i j) :
    |(Φᵀ * B * Φ) i j| ≤ κ ^ 2 * b := by
  calc |(Φᵀ * B * Φ) i j| = |∑ t, ∑ s, Φ s i * B s t * Φ t j| := by
        simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    _ ≤ ∑ t, ∑ s, |Φ s i| * b * |Φ t j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [abs_mul, abs_mul]
        gcongr
        exact hB s t
    _ = (∑ s, |Φ s i|) * b * ∑ t, |Φ t j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ κ * b * κ := by
        have := hΦ i; have := hΦ j
        gcongr
    _ = κ ^ 2 * b := by ring

theorem conj_isSymm {l n : Type*} [Fintype l] (X : Matrix l n ℤ) {Q : Matrix l l ℤ}
    (hQ : Q.IsSymm) : (Xᵀ * Q * X).IsSymm := by
  unfold Matrix.IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, hQ.eq, Matrix.mul_assoc]

/-- One step of the construction. -/
theorem step (Γ A : Matrix J J ℤ) (hA : (Γ * A).IsSymm) (Z : Matrix J (J ⊕ Unit) ℤ)
    (z : J ⊕ Unit → ℤ) (hZ : ∀ i j, (Zᵀ * Γ * Z) i j - z i * z j = lor J i j)
    (E : Submodule ℝ (J → ℝ)) (μ : ℝ) (hE : ∀ x ∈ E, A.map (Int.cast : ℤ → ℝ) *ᵥ x = μ • x)
    (B : Matrix (T ⊕ Unit) (T ⊕ Unit) ℤ) (hB : B.IsSymm) (F : Submodule ℝ (T ⊕ Unit → ℝ))
    (hF : ∀ x ∈ F, B.map (Int.cast : ℤ → ℝ) *ᵥ x = μ • (lor T).map (Int.cast : ℤ → ℝ) *ᵥ x) :
    ((stepΦ T z)ᵀ * B * stepΦ T z + (stepZ T Z)ᵀ * (Γ * A) * stepZ T Z).IsSymm ∧
    ∃ F' : Submodule ℝ ((T ⊕ J) ⊕ Unit → ℝ),
      Module.finrank ℝ F' = Module.finrank ℝ F + Module.finrank ℝ E ∧
      ∀ x ∈ F', ((stepΦ T z)ᵀ * B * stepΦ T z + (stepZ T Z)ᵀ * (Γ * A) * stepZ T Z).map
        (Int.cast : ℤ → ℝ) *ᵥ x = μ • (lor (T ⊕ J)).map (Int.cast : ℤ → ℝ) *ᵥ x := by
  constructor
  · exact (conj_isSymm _ hB).add (conj_isSymm _ hA)
  · set Φ := (stepΦ T z).map (Int.cast : ℤ → ℝ) with hΦ
    set Y := (stepZ T Z).map (Int.cast : ℤ → ℝ) with hY
    have hlor : (lor (T ⊕ J)).map (Int.cast : ℤ → ℝ) =
        Φᵀ * (lor T).map (Int.cast : ℤ → ℝ) * Φ + Yᵀ * Γ.map (Int.cast : ℤ → ℝ) * Y := by
      rw [step_lor Γ Z z hZ, Matrix.map_add _ Int.cast_add]
      simp only [cast_mul, Matrix.transpose_map, hΦ, hY]
    let L : ((T ⊕ J) ⊕ Unit → ℝ) →ₗ[ℝ] (T ⊕ Unit → ℝ) × (J → ℝ) :=
      (Matrix.mulVecLin Φ).prod (Matrix.mulVecLin Y)
    have hL : ∀ x, L x = (Φ *ᵥ x, Y *ᵥ x) := fun x => rfl
    have hLinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      rw [hL] at hx
      have h1 : Φ *ᵥ x = 0 := congrArg Prod.fst hx
      have h2 : Y *ᵥ x = 0 := congrArg Prod.snd hx
      have h3 : (lor (T ⊕ J)).map (Int.cast : ℤ → ℝ) *ᵥ x = 0 := by
        rw [hlor]; simp only [add_mulVec, ← mulVec_mulVec, h1, h2, mulVec_zero, add_zero]
      funext i
      have h4 := congrFun h3 i
      rw [lor, Matrix.diagonal_map Int.cast_zero, mulVec_diagonal] at h4
      rcases i with i | i <;> simpa using h4
    let e := LinearMap.linearEquivOfInjective L hLinj (by simp; ring)
    let P : F × E →ₗ[ℝ] ((T ⊕ J) ⊕ Unit → ℝ) :=
      e.symm.toLinearMap ∘ₗ F.subtype.prodMap E.subtype
    have hP : Function.Injective P := e.symm.injective.comp
      (Function.Injective.prodMap Subtype.val_injective Subtype.val_injective)
    refine ⟨LinearMap.range P, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hP, Module.finrank_prod]
    · rintro _ ⟨⟨⟨p1, hp1⟩, ⟨p2, hp2⟩⟩, rfl⟩
      set p := (p1, p2) with hpdef
      set x := e.symm p with hx
      have hp : L x = p := e.apply_symm_apply p
      have h1 : Φ *ᵥ x = p1 := congrArg Prod.fst hp
      have h2 : Y *ᵥ x = p2 := congrArg Prod.snd hp
      change _ *ᵥ x = μ • _ *ᵥ x
      rw [hlor, Matrix.map_add _ Int.cast_add]
      simp only [cast_mul, ← hΦ, ← hY]
      simp only [add_mulVec, ← mulVec_mulVec, h1, h2, hF _ hp1, hE _ hp2, mulVec_smul, smul_add]
      rfl

/-- Iterating the step gives matrices for the standard Lorentzian form, with entries growing at
most exponentially in the number of copies. -/
theorem iterate {J : Type} [Fintype J] [DecidableEq J] (Γ A : Matrix J J ℤ) (hA : (Γ * A).IsSymm) (Z : Matrix J (J ⊕ Unit) ℤ)
    (z : J ⊕ Unit → ℤ) (hZ : ∀ i j, (Zᵀ * Γ * Z) i j - z i * z j = lor J i j)
    (E : Submodule ℝ (J → ℝ)) (μ : ℝ) (hE : ∀ x ∈ E, A.map (Int.cast : ℤ → ℝ) *ᵥ x = μ • x) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T)
      (B : Matrix (T ⊕ Unit) (T ⊕ Unit) ℤ) (F : Submodule ℝ (T ⊕ Unit → ℝ)),
      Fintype.card T = m * Fintype.card J ∧ B.IsSymm ∧ (∀ i j, |B i j| ≤ (K : ℤ) ^ (m + 1)) ∧
      Module.finrank ℝ F = m * Module.finrank ℝ E ∧
      ∀ x ∈ F, B.map (Int.cast : ℤ → ℝ) *ᵥ x = μ • (lor T).map (Int.cast : ℤ → ℝ) *ᵥ x := by
  set κ : ℤ := 1 + ∑ i, |z i| with hκ
  have hκ0 : 0 ≤ κ := by positivity
  obtain ⟨α, hα0, hα⟩ : ∃ α : ℤ, 0 ≤ α ∧
      ∀ (T : Type) (i j), |((stepZ T Z)ᵀ * (Γ * A) * stepZ T Z) i j| ≤ α := by
    let ζ := 1 + ∑ i, ∑ j, |Z i j|
    let β := ∑ i, ∑ j, |(Γ * A) i j|
    have hβ : 0 ≤ β := by positivity
    refine ⟨(∑ i, ∑ j, |Z i j|) ^ 2 * β, by positivity, fun T i j => ?_⟩
    refine abs_conj_le _ _ _ _ (by positivity) (fun j => ?_) (fun i j => ?_) hβ i j
    · refine Finset.sum_le_sum fun a _ => ?_
      have hz : ∀ j, |Z a j| ≤ ∑ j, |Z a j| := fun j =>
        Finset.single_le_sum (f := fun j => |Z a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      rcases j with (j | j) | j
      · change |(0 : ℤ)| ≤ _
        rw [abs_zero]; exact Finset.sum_nonneg fun j _ => abs_nonneg (Z a j)
      · exact hz _
      · exact hz _
    · exact (Finset.single_le_sum (f := fun j => |(Γ * A) i j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum
          (f := fun i => ∑ j, |(Γ * A) i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  let K : ℤ := κ ^ 2 + α + 1
  have hK : 1 ≤ K := by have := sq_nonneg κ; omega
  refine ⟨K.toNat, by omega, fun m => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  induction m with
  | zero =>
    refine ⟨PEmpty, inferInstance, inferInstance, 0, ⊥, by simp, by simp [Matrix.IsSymm],
      fun i j => by simpa using by omega, by simp, fun x hx => ?_⟩
    rw [(Submodule.mem_bot ℝ).1 hx]; simp
  | succ m ih =>
    obtain ⟨T, _, _, B, F, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨hs, F', hF', hF''⟩ := step Γ A hA Z z hZ E μ hE B h2 F h5
    refine ⟨T ⊕ J, inferInstance, inferInstance, _, F', by simp [h1]; ring, hs, fun i j => ?_,
      by rw [hF', h4]; ring, hF''⟩
    have hKm : 1 ≤ K ^ (m + 1) := one_le_pow₀ hK
    rw [Matrix.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (abs_conj_le _ B κ _ hκ0 (sum_stepΦ_le z) h3
      (by omega) i j) (hα T i j)).trans ?_)
    rw [pow_succ _ (m + 1)]
    have : α ≤ K ^ (m + 1) * α := le_mul_of_one_le_left hα0 hKm
    have h6 : K ^ (m + 1) * K = K ^ (m + 1) * κ ^ 2 + K ^ (m + 1) * α + K ^ (m + 1) := by
      simp only [K]; ring
    rw [h6]; linarith [mul_comm (κ ^ 2) (K ^ (m + 1))]

/-- Restricting to the positive coordinates costs at most one dimension. -/
theorem exists_restrict (B : Matrix (T ⊕ Unit) (T ⊕ Unit) ℤ) (F : Submodule ℝ (T ⊕ Unit → ℝ))
    (μ : ℝ)
    (hF : ∀ x ∈ F, B.map (Int.cast : ℤ → ℝ) *ᵥ x = μ • (lor T).map (Int.cast : ℤ → ℝ) *ᵥ x) :
    Module.finrank ℝ F - 1 ≤ mult ((B.submatrix Sum.inl Sum.inl).map (Int.cast : ℤ → ℝ)) μ := by
  let ℓ : F →ₗ[ℝ] ℝ := LinearMap.proj (Sum.inr ()) ∘ₗ F.subtype
  have h1 : Module.finrank ℝ F ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 := by
    rw [← LinearMap.finrank_range_add_finrank_ker ℓ, add_comm]
    gcongr
    simpa using Submodule.finrank_le (LinearMap.range ℓ)
  have h2 : Module.finrank ℝ (LinearMap.ker ℓ) ≤
      mult ((B.submatrix Sum.inl Sum.inl).map (Int.cast : ℤ → ℝ)) μ := by
    have hz : ∀ v : LinearMap.ker ℓ, v.1.1 (Sum.inr ()) = 0 := fun v => LinearMap.mem_ker.1 v.2
    let L : LinearMap.ker ℓ →ₗ[ℝ] (T → ℝ) :=
      (LinearMap.funLeft ℝ ℝ (Sum.inl : T → T ⊕ Unit)) ∘ₗ F.subtype ∘ₗ (LinearMap.ker ℓ).subtype
    refine le_mult_of_injective (V := LinearMap.ker ℓ) L (fun v w hvw => ?_) fun v => ?_
    · refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      rcases i with i | ⟨⟩
      · exact congrFun hvw i
      · rw [hz, hz]
    · funext i
      have := congrFun (hF v.1.1 v.1.2) (Sum.inl i)
      rw [lor, Matrix.diagonal_map Int.cast_zero, Pi.smul_apply, mulVec_diagonal] at this
      simp only [mulVec, dotProduct, Fintype.sum_sum_type, hz] at this
      have hL : ∀ a, L v a = v.1.1 (Sum.inl a) := fun _ => rfl
      simpa [mulVec, dotProduct, hL] using this
  omega

/-- **Symmetric integer matrices of almost maximal multiplicity, with controlled entries.**
Let `f` be a monic integer polynomial of degree `d = e + 1` with distinct real roots, one of which
is `r j₀`. For some `K` and all `m` there is a symmetric integer matrix of order `4 d m` with
entries bounded by `K ^ m` having `r j₀` as an eigenvalue of multiplicity at least `4 m - 1`. -/
theorem RealRoots.exists_matrix {f : Polynomial ℤ} {e : ℕ} {r : Fin (e + 1) → ℝ}
    (h : RealRoots f e r) (j₀ : Fin (e + 1)) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ, ∃ H : Matrix (Fin (4 * (e + 1) * m)) (Fin (4 * (e + 1) * m)) ℤ,
      H.IsSymm ∧ (∀ i j, |H i j| ≤ (K : ℤ) ^ m) ∧
      4 * m - 1 ≤ mult (H.map (Int.cast : ℤ → ℝ)) (r j₀) := by
  obtain ⟨Γ, Γ', A, W, k, E, hs, h1, hA, hk, hW, hE, hEv⟩ := h.exists_model j₀
  obtain ⟨Z, z, hZ⟩ := exists_lorentz_basis Γ Γ' W k hs h1 hk hW
  obtain ⟨K, hK, hKm⟩ := iterate Γ A hA Z z hZ E (r j₀) hEv
  refine ⟨K ^ 2, Nat.one_le_pow _ _ hK, fun m => ?_⟩
  obtain ⟨T, _, _, B, F, hT, hB, hBb, hF, hFv⟩ := hKm m
  have hcard : Fintype.card T = 4 * (e + 1) * m := by
    rw [hT]; simp only [Four, Fintype.card_sum, Fintype.card_fin]; ring
  let ε := Fintype.equivFinOfCardEq hcard
  refine ⟨(B.submatrix Sum.inl Sum.inl).submatrix ε.symm ε.symm, ?_, fun i j => ?_, ?_⟩
  · ext i j; exact congrFun (congrFun hB (Sum.inl (ε.symm i))) (Sum.inl (ε.symm j))
  · have hm : m ≠ 0 := by rintro rfl; exact absurd i.2 (by simp)
    refine (hBb _ _).trans ?_
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast hK) (by omega)
  · have := exists_restrict B F (r j₀) hFv
    rw [hF, hE, mul_comm m 4] at this
    rw [← Matrix.submatrix_map, mult_reindex ε]
    exact this

end BukhGraphMultiplicity
