import Conjectures.SimplexCoverCell

/-!
# Covers of the sphere and ball in Euclidean n-space

Identify the centered hyperplane with Euclidean n-space by an orthonormal
basis. Every spherical cell attains the benchmark diameter.
-/
open Set Metric
namespace SimplexSphereCover
noncomputable section

lemma simplex_dimension (n : ℕ) : Module.finrank ℝ (simplexHyperplane n) = n := by
  let f : Euc (n+1) →ₗ[ℝ] ℝ := {
    toFun := fun x ↦ ∑ j, x j
    map_add' := by intros; simp [Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum] }
  have h : LinearMap.ker f = simplexHyperplane n := by ext; rfl
  have hsur : Function.Surjective f := by
    intro a
    let x : Euc (n+1) := WithLp.toLp 2 fun j ↦ if j = 0 then a else 0
    exact ⟨x, show (∑ j, if j = (0 : Fin (n+1)) then a else 0) = a by simp⟩
  have eq := f.finrank_range_add_finrank_ker
  rw [h, LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at eq
  omega

def intoHyperplane (n : ℕ) : Euc n ≃ₗᵢ[ℝ] simplexHyperplane n :=
  ((stdOrthonormalBasis ℝ (simplexHyperplane n)).reindex (finCongr (simplex_dimension n))).repr.symm

def ambientCell (n : ℕ) (i : Fin (n+1)) : Set (Euc n) :=
  {x | (intoHyperplane n x).val ∈ simplexCell n i}

theorem ambientCell_cover (n : ℕ) : IsSphereCover n (n+1) (ambientCell n) := by
  intro x hx
  have h : ‖(intoHyperplane n x).val‖ = 1 := by
    change ‖intoHyperplane n x‖ = 1
    rw [LinearIsometryEquiv.norm_map]
    simpa using hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (simplexCells_cover n (show (intoHyperplane n x).val ∈ _ from ⟨(intoHyperplane n x).property, h⟩))
  exact mem_iUnion.mpr ⟨i, hi⟩

theorem ambientCell_diam (n : ℕ) : PartsDiamLe (ambientCell n) (simplexDiam n) := by
  intro i x hx y hy
  rw [← (intoHyperplane n).isometry.dist_eq x y]
  exact simplexCell_diam_le n i (intoHyperplane n x).val hx (intoHyperplane n y).val hy

theorem ambientCell_exact {n : ℕ} (hn : 2 ≤ n) (i : Fin (n+1)) :
    IsGreatest {d : ℝ | ∃ x ∈ ambientCell n i, ∃ y ∈ ambientCell n i, dist x y = d}
      (simplexDiam n) := by
  constructor
  · obtain ⟨x, hx, y, hy, hd⟩ := simplexCell_attains hn i
    obtain ⟨u, hu⟩ := (intoHyperplane n).surjective ⟨x,hx.1⟩
    obtain ⟨v, hv⟩ := (intoHyperplane n).surjective ⟨y,hy.1⟩
    refine ⟨u, show (intoHyperplane n u).val ∈ simplexCell n i by rw [hu]; exact hx,
      v, show (intoHyperplane n v).val ∈ simplexCell n i by rw [hv]; exact hy, ?_⟩
    rw [← (intoHyperplane n).isometry.dist_eq u v, hu, hv]
    exact hd
  · rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ambientCell_diam n i x hx y hy

theorem ballCover_benchmark (n : ℕ) :
    ∃ B : Fin (n+1) → Set (Euc n), IsBallCover n (n+1) B ∧ PartsDiamLe B (simplexDiam n) :=
  ballCover_of_sphereCover (Nat.succ_pos n) (one_le_simplexDiam n)
    (ambientCell_cover n) (ambientCell_diam n)

theorem uBall_le_benchmark (n : ℕ) : uBall n ≤ simplexDiam n / 2 := by
  obtain ⟨B,hB,hD⟩ := ballCover_benchmark n
  apply csInf_le
  · exact ⟨0, fun _ h ↦ h.1⟩
  · exact ⟨half_pos (simplexDiam_pos n) |>.le, B, hB, by rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]⟩

theorem uSphere_le_benchmark (n : ℕ) : uSphere n ≤ simplexDiam n / 2 :=
  (uSphere_le_uBall n).trans (uBall_le_benchmark n)

end
end SimplexSphereCover
