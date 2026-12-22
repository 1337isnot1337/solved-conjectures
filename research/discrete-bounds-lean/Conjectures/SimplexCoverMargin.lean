import Conjectures.SimplexCoverLayers
import Conjectures.SimplexCoverOpposite
import Conjectures.SimplexCoverOdd

/-!
# Four odd functions with squared margin 67/260

Use the cone with the positive distinguished sign as the positive set.
The other sign is obtained by negation.
-/
open Set Metric
open scoped RealInnerProductSpace
namespace SimplexSphereCover
noncomputable section

def cubeMargin : ℝ := Real.sqrt (67/260)

lemma cubeMargin_sq : cubeMargin ^ 2 = 67/260 := Real.sq_sqrt (by norm_num)

lemma cubeMargin_nonneg : 0 ≤ cubeMargin := Real.sqrt_nonneg _

def positiveCones (i : Fin 4) : Set (Euc 4) :=
  {x | ∃ s : Fin 4 → Bool, s i = true ∧ x ∈ orthantCone i s}

lemma positiveCones_separate (i : Fin 4) (x : Euc 4) (hx : x ∈ positiveCones i)
    (y : Euc 4) (hy : y ∈ positiveCones i) :
    cubeMargin * (‖x‖ + ‖y‖) ≤ ‖x+y‖ := by
  obtain ⟨s,hs,ux⟩ := hx
  obtain ⟨r,hr,uy⟩ := hy
  have h := orthantCone_angle (hs.trans hr.symm) ux uy
  unfold cubeC at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, cubeMargin_sq, norm_add_sq_real]
  linarith only [h, sq_nonneg (‖x‖ - ‖y‖)]

lemma positiveCones_scale (i : Fin 4) {x : Euc 4} (hx : x ∈ cubeSphereSet i true)
    {t : ℝ} (ht : 0 ≤ t) : t • x ∈ positiveCones i := by
  obtain ⟨-, s, hs, c, hc, rfl⟩ := hx
  refine ⟨s, hs, fun g ↦ t * c g, fun g ↦ mul_nonneg ht (hc g), ?_⟩
  simp [Finset.smul_sum, mul_smul]

lemma positiveCones_cover (x : Euc 4) (hx : x ≠ 0) :
    ∃ i, x ∈ positiveCones i ∨ -x ∈ positiveCones i := by
  let u := ‖x‖⁻¹ • x
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]
  have re : ‖x‖ • u = x := by simp [u, smul_smul, hn]
  have inSphere : u ∈ sphere (0 : Euc 4) 1 := by simpa using hu
  obtain ⟨⟨i,b⟩,h⟩ := mem_iUnion.mp (cubeSphereSets_cover inSphere)
  refine ⟨i,?_⟩
  cases b
  · have neg : -u ∈ cubeSphereSet i true := (cubeSphereSet_antipodal i true u).mp h
    exact Or.inr (by simpa only [smul_neg, re] using positiveCones_scale i neg (norm_nonneg x))
  · exact Or.inl (by simpa only [re] using positiveCones_scale i h (norm_nonneg x))

theorem cube_absolute_margin : AbsoluteMargin 4 cubeMargin := by
  have h1 : cubeMargin ≤ 1 := le_of_sq_le_sq (by rw [cubeMargin_sq]; norm_num) zero_le_one
  have existsFun (i : Fin 4) := signed_extension (positiveCones i)
    cubeMargin_nonneg h1 (positiveCones_separate i)
  choose f hf using existsFun
  refine ⟨cubeMargin_nonneg, f, fun i ↦ ⟨(hf i).1, (hf i).2.1⟩, ?_⟩
  intro x
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨i,hi⟩ := positiveCones_cover x hx
  refine ⟨i,?_⟩
  rcases hi with h | h
  · exact ((hf i).2.2 x h).symm.le.trans (le_abs_self _)
  · have he := (hf i).2.2 (-x) h
    rw [(hf i).1, norm_neg] at he
    exact he.symm.le.trans (neg_le_abs _)

theorem four_margin_sq_lower : 67/260 ≤ bestAbsoluteMargin 4 ^ 2 := by
  have grow : cubeMargin ≤ bestAbsoluteMargin 4 :=
    le_csSup (show BddAbove {a | AbsoluteMargin 4 a} from
      ⟨1, fun _ h ↦ margin_le_one (by decide) h⟩) cube_absolute_margin
  rw [← cubeMargin_sq]
  exact pow_le_pow_left₀ cubeMargin_nonneg grow 2

end
end SimplexSphereCover
