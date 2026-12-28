import Conjectures.RigidFunctions.Coordinates
import Conjectures.RigidFunctions.Horizontal

/-!
# The two classifications for every number of variables

Theorems A and B of the written proof, for functions on `EuclideanSpace ℝ (Fin n)`.
-/

open NormedSpace
open scoped RealInnerProductSpace

namespace RigidFunctions

/-- The Euclidean space `ℝⁿ`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The matrix `M` acts on the vector `v`. -/
noncomputable abbrev act {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (v : Euc m) : Euc m :=
  WithLp.toLp 2 (M.mulVec v.ofLp)

/-- Form 1 of Theorem A: after an isometry `U`, `f (s, v) = κ + e^{ks} G (e^{sB} v)` for `s ∈ ℝ` and
`v ∈ ℝⁿ⁻¹`, with `k ≠ 0`, `B` skew-symmetric and `G` continuous. -/
def FormOne (n : ℕ) (f : Euc n → ℝ) : Prop :=
  ∃ (U : WithLp 2 (ℝ × Euc (n - 1)) ≃ᵢ Euc n) (κ k : ℝ) (B : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ)
    (G : Euc (n - 1) → ℝ), k ≠ 0 ∧ B.transpose = -B ∧ Continuous G ∧ ∀ (s : ℝ) (v : Euc (n - 1)),
      f (U (WithLp.toLp 2 (s, v))) = κ + Real.exp (k * s) * G (act (exp (s • B)) v)

/-- Form 2 of Theorem A: `n ≥ 2` and, after an isometry `U`,
`f (y, s, v) = κ + β y + e^{ks} G (e^{sB} v)` for `y, s ∈ ℝ` and `v ∈ ℝⁿ⁻²`, with `k ≠ 0`, `B`
skew-symmetric and `G` continuous. -/
def FormTwo (n : ℕ) (f : Euc n → ℝ) : Prop :=
  2 ≤ n ∧ ∃ (U : WithLp 2 (ℝ × WithLp 2 (ℝ × Euc (n - 2))) ≃ᵢ Euc n) (κ β k : ℝ)
    (B : Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (G : Euc (n - 2) → ℝ),
    k ≠ 0 ∧ B.transpose = -B ∧ Continuous G ∧ ∀ (y s : ℝ) (v : Euc (n - 2)),
      f (U (WithLp.toLp 2 (y, WithLp.toLp 2 (s, v)))) =
        κ + β * y + Real.exp (k * s) * G (act (exp (s • B)) v)

/-- `f` is affine: `f x = ⟨w, x⟩ + κ`. -/
def IsAffine (n : ℕ) (f : Euc n → ℝ) : Prop := ∃ (w : Euc n) (κ : ℝ), ∀ x, f x = ⟪w, x⟫ + κ

/-- **Every listed function is vertically rigid** for all factors `c > 0`. -/
theorem listed_vertically_rigid {n : ℕ} {f : Euc n → ℝ}
    (h : FormOne n f ∨ FormTwo n f ∨ IsAffine n f) : VerticallyRigidFor (Set.Ioi 0) f := by
  intro c (hc : 0 < c)
  rcases h with ⟨U, κ, k, B, G, hk, hB, -, hf⟩ | ⟨-, U, κ, β, k, B, G, hk, hB, -, hf⟩ | ⟨w, κ, hf⟩
  · refine GraphIsometric.of_comp U ?_
    have h1 : (fun q => f (U q)) = fun q : WithLp 2 (ℝ × Euc (n - 1)) => κ + Real.exp (k * q.fst) *
        G (exp (q.fst • Matrix.toEuclideanCLM (n := Fin (n - 1)) (𝕜 := ℝ) B) q.snd) := funext fun q => by
      rw [exp_toEuclideanCLM]; exact hf q.fst q.snd
    have h2 := form_one_rigid _ (skew_toEuclideanCLM hB) G κ hk hc
    rw [← h1] at h2
    convert h2 using 2 with q
    exact congrArg (c * ·) (congrFun h1 q)
  · refine GraphIsometric.of_comp U ?_
    have h1 : (fun q => f (U q)) = fun q : WithLp 2 (ℝ × WithLp 2 (ℝ × Euc (n - 2))) =>
        κ + β * q.fst + Real.exp (k * q.snd.fst) *
          G (exp (q.snd.fst • Matrix.toEuclideanCLM (n := Fin (n - 2)) (𝕜 := ℝ) B) q.snd.snd) :=
      funext fun q => by
        rw [exp_toEuclideanCLM]; exact hf q.fst q.snd.fst q.snd.snd
    have h2 := form_two_rigid _ (skew_toEuclideanCLM hB) G κ β hk hc
    rw [← h1] at h2
    convert h2 using 2 with q
    exact congrArg (c * ·) (congrFun h1 q)
  · have h1 := affine_graphIsometric w κ (c * κ) hc
    have h2 : f = fun x => κ + ⟪w, x⟫ := funext fun x => by rw [hf, add_comm]
    rw [h2]
    simpa only [mul_add] using h1

/-- **Theorem A.** Let `C ⊂ (0, ∞)` be uncountable. A continuous function `f : ℝⁿ → ℝ` is vertically
rigid for `C` if and only if it has form 1, has form 2, or is affine. -/
theorem vertically_rigid_iff (n : ℕ) (f : Euc n → ℝ) (hf : Continuous f) (C : Set ℝ)
    (hCpos : C ⊆ Set.Ioi 0) (hC : ¬ C.Countable) :
    VerticallyRigidFor C f ↔ FormOne n f ∨ FormTwo n f ∨ IsAffine n f := by
  refine ⟨fun h => ?_, fun h c hc => listed_vertically_rigid h c (hCpos hc)⟩
  rcases vertical_necessity hf hCpos hC h with h | ⟨x₀, u, b, κ, k, Ω, hN⟩
  · exact Or.inr (Or.inr h)
  have hn : Module.finrank ℝ (Euc n) = n := by simp
  rcases eq_or_ne b 0 with rfl | hb
  · obtain ⟨U, B, G, hB, hG, hU⟩ := hN.to_form_one hf hn
    exact Or.inl ⟨U, κ, k, B, G, hN.k_ne, hB, hG, hU⟩
  · obtain ⟨h2, U, B, G, hB, hG, hU⟩ := hN.to_form_two hb hf hn
    exact Or.inr (Or.inl ⟨h2, U, κ, ‖b‖, k, B, G, hN.k_ne, hB, hG, hU⟩)

/-- Affine functions are horizontally rigid for all factors `c > 0`. -/
theorem affine_horizontally_rigid {n : ℕ} {f : Euc n → ℝ} (h : IsAffine n f) :
    HorizontallyRigidFor (Set.Ioi 0) f := by
  intro c (hc : 0 < c)
  obtain ⟨w, κ, hf⟩ := h
  have h2 : f = fun x => κ + ⟪w, x⟫ := funext fun x => by rw [hf, add_comm]
  rw [h2]
  simpa only [real_inner_smul_right] using affine_graphIsometric w κ κ hc

/-- **Theorem B.** Let `C ⊂ (0, ∞)` be uncountable. A continuous function `f : ℝⁿ → ℝ` is horizontally
rigid for `C` if and only if it is affine. -/
theorem horizontally_rigid_iff (n : ℕ) (f : Euc n → ℝ) (hf : Continuous f) (C : Set ℝ)
    (hCpos : C ⊆ Set.Ioi 0) (hC : ¬ C.Countable) :
    HorizontallyRigidFor C f ↔ IsAffine n f :=
  ⟨horizontal_necessity hf hCpos hC, fun h c hc => affine_horizontally_rigid h c (hCpos hc)⟩

lemma not_countable_Ioi_zero : ¬ (Set.Ioi (0 : ℝ)).Countable := fun h => by
  have := h.measure_zero MeasureTheory.volume
  simp at this

/-- Theorem A for rigidity without mention of a set of factors, `C = (0, ∞)`. -/
theorem vertically_rigid_all_iff (n : ℕ) (f : Euc n → ℝ) (hf : Continuous f) :
    VerticallyRigidFor (Set.Ioi 0) f ↔ FormOne n f ∨ FormTwo n f ∨ IsAffine n f :=
  vertically_rigid_iff n f hf _ subset_rfl not_countable_Ioi_zero

/-- Theorem B for rigidity without mention of a set of factors, `C = (0, ∞)`. -/
theorem horizontally_rigid_all_iff (n : ℕ) (f : Euc n → ℝ) (hf : Continuous f) :
    HorizontallyRigidFor (Set.Ioi 0) f ↔ IsAffine n f :=
  horizontally_rigid_iff n f hf _ subset_rfl not_countable_Ioi_zero

end RigidFunctions
