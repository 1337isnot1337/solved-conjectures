import Conjectures.SimplexCoverCube

open Finset Metric
open scoped RealInnerProductSpace
namespace SimplexSphereCover
noncomputable section

/-! # Covering by successive positive levels -/

abbrev CubeIndex (i : Fin 4) := {M : Finset (Fin 4) // i ∈ M}

variable {i : Fin 4} {s : Fin 4 → Bool}

lemma orthantCone_add {x y : Euc 4} (hx : x ∈ orthantCone i s) (hy : y ∈ orthantCone i s) :
    x + y ∈ orthantCone i s := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨fun g ↦ a g + b g, fun g ↦ add_nonneg (ha g) (hb g),
    by simp [add_smul, sum_add_distrib]⟩

lemma orthantCone_ray (s : Fin 4 → Bool) (g : CubeIndex i) {c : ℝ} (hc : 0 ≤ c) :
    c • coneGen i s g ∈ orthantCone i s := by
  refine ⟨fun h ↦ if h = g then c else 0, fun h ↦ ?_, ?_⟩
  · dsimp only
    split <;> first | exact hc | exact le_rfl
  · simp [ite_smul]

def signedRem (s : Fin 4 → Bool) (z : Fin 4 → ℝ) : Euc 4 :=
  WithLp.toLp 2 fun j ↦ signVal (s j) * z j

theorem residual_in_cone (s : Fin 4 → Bool) (z : Fin 4 → ℝ)
    (hz : ∀ j, 0 ≤ z j) (hi : ∀ j, z j ≤ z i) (hzero : ∃ j, z j = 0) :
    signedRem s z ∈ orthantCone i s := by
  let S := univ.filter fun j ↦ 0 < z j
  have hS (j) : j ∈ S ↔ 0 < z j := by simp [S]
  by_cases h : S.Nonempty
  · obtain ⟨k,hk,hmin⟩ := exists_min_image S z h
    have hk0 := (hS k).mp hk
    have hii := (hS i).mpr (hk0.trans_le (hi k))
    have hproper : S ≠ univ := by
      obtain ⟨j,hj⟩ := hzero
      intro he
      have := (hS j).mp (he.symm ▸ mem_univ j)
      linarith
    let f := fun j ↦ if j ∈ S then z j - z k else 0
    have low (j) : 0 ≤ f j := by
      dsimp only [f]
      split
      · exact sub_nonneg.mpr (hmin j ‹_›)
      · exact le_rfl
    have high (j) : f j ≤ f i := by
      by_cases hj : j ∈ S
      · simp [f, hj, hii, hi j]
      · exact (show f j = 0 by simp [f,hj]).trans_le (low i)
    have fk : f k = 0 := by simp [f,hk]
    have smaller : (univ.filter fun j ↦ 0 < f j) ⊂ S := by
      refine ssubset_iff_of_subset ?_ |>.mpr ⟨k, hk, by simp [fk]⟩
      intro j hj
      by_contra hnot
      simp [f,hnot] at hj
    have recStep := residual_in_cone s f low high ⟨k, fk⟩
    have ray := orthantCone_ray s (i := i) ⟨S,hii⟩ hk0.le
    have eq : signedRem s z = signedRem s f + z k • coneGen i s ⟨S,hii⟩ := by
      ext j
      by_cases hj : j ∈ S
      · simp [signedRem, coneGen, hproper, partialCorner_apply, hj, f]
        ring
      · have ez : z j = 0 := le_antisymm (le_of_not_gt (mt (hS j).mpr hj)) (hz j)
        simp [signedRem, coneGen, hproper, partialCorner_apply, hj, f, ez]
    exact eq.symm ▸ orthantCone_add recStep ray
  · have ez (j) : z j = 0 := by
      exact le_antisymm (le_of_not_gt fun hj ↦ h ⟨j, (hS j).mpr hj⟩) (hz j)
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, ?_⟩
    ext j
    simp [signedRem, ez]
termination_by (univ.filter fun j ↦ 0 < z j).card
decreasing_by exact card_lt_card smaller

/-- Covering theorem for the eight deformed-cube sets on `S^3` (`limit.md`, Section 3). -/
theorem cubeSphereSets_cover :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊆
      ⋃ p : Fin 4 × Bool, cubeSphereSet p.1 p.2 := by
  intro x hx
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  -- Choose orthant sign `s j = true` if `x j ≥ 0`, else `false`.
  let s : Fin 4 → Bool := fun j => decide (0 ≤ x j)
  have hs_nonneg : ∀ j, 0 ≤ signVal (s j) * x j := by
    intro j
    by_cases hj : 0 ≤ x j
    · simp [s, signVal, hj]
    · simp [s, signVal, hj, le_of_not_ge hj]
  let w : Fin 4 → ℝ := fun j => 1 + cubeTau * signParity s * cubeEta j
  have hw_pos : ∀ j, 0 < w j := by
    intro j
    have hp : signParity s = 1 ∨ signParity s = -1 := by
      exact sq_eq_one_iff.mp (signParity_sq s)
    fin_cases j <;> rcases hp with h | h <;> simp [w, cubeTau, cubeEta, h] <;> norm_num
  -- Subtract the largest multiple `α = min_j (|x j| / w j)` of `cubeCorner s`.
  let ratio : Fin 4 → ℝ := fun j => (signVal (s j) * x j) / w j
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
  let α : ℝ := ratio j₀
  have hα0 : 0 ≤ α := div_nonneg (hs_nonneg j₀) (hw_pos j₀).le
  -- Remainder `rem j = |x j| - α * w j ≥ 0`, with `rem j₀ = 0`.
  let rem : Fin 4 → ℝ := fun j => signVal (s j) * x j - α * w j
  have hrem0 : ∀ j, 0 ≤ rem j := by
    intro j
    have hle : α ≤ ratio j := hj₀ j (Finset.mem_univ j)
    have := (le_div_iff₀ (hw_pos j)).mp hle
    linarith [show rem j = signVal (s j) * x j - α * w j from rfl]
  have hrem_j0 : rem j₀ = 0 := by
    simp only [rem, α, ratio]
    field_simp [(hw_pos j₀).ne']
    ring
  -- Choose `i` maximizing `rem j`.
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ rem Finset.univ_nonempty
  refine Set.mem_iUnion.mpr ⟨(i, s i), hx1, s, rfl, ?_⟩
  have residual := residual_in_cone (i := i) s rem hrem0
    (fun j ↦ hi j (mem_univ _)) ⟨j₀,hrem_j0⟩
  have full := orthantCone_ray s (i := i) ⟨univ,mem_univ i⟩ hα0
  have eq : x = signedRem s rem + α • coneGen i s ⟨univ,mem_univ i⟩ := by
    ext j
    simp only [signedRem, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, coneGen, ↓reduceIte, cubeCorner_apply, rem, w]
    linarith only [congrArg (· * x j) (signVal_sq (s j))]
  exact eq.symm ▸ orthantCone_add residual full

end
end SimplexSphereCover
