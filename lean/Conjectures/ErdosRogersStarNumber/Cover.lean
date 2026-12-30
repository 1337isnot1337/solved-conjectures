import Conjectures.ErdosRogersStarNumber.Dimension64
import Conjectures.ErdosRogersStarNumber.Six

/-!
# Consequences for covers

The conjectured lower bound of Erdős and Rogers fails in every dimension from six on. Restricting
fine tilings to the cube contradicts the lower half of Lichtenbaum's announced value.
-/

open Set Metric Topology Pointwise Filter

namespace ErdosRogersStarNumber

/-- The assertion of Erdős and Rogers in dimension `n`, for locally finite covers: every cover by
nonempty closed sets of uniformly bounded diameter has star number at least `2 ^ (n + 1) - 1`. -/
def ErdosRogersBound (n : ℕ) : Prop :=
  ∀ T : Set (Set (EuclideanSpace ℝ (Fin n))), (∀ C ∈ T, IsClosed C ∧ C.Nonempty) → ⋃₀ T = univ →
    (∃ R : ℝ, ∀ C ∈ T, ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ R) →
    (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → {C ∈ T | (K ∩ C).Nonempty}.Finite) →
    ((2 ^ (n + 1) - 1 : ℕ) : ℕ∞) ≤ starNumber T

/-- **The conjectured bound of Erdős and Rogers fails in every dimension `n ≥ 6`**, already for
locally finite covers. -/
theorem not_erdosRogersBound {n : ℕ} (hn : 6 ≤ n) : ¬ ErdosRogersBound n := by
  intro h
  obtain ⟨T, hT, hS, hlt⟩ := exists_tiling_of_six_le hn
  have h1 := h T (fun C hC => ⟨(hT.isCompact hC).isClosed, hT.nonempty hC⟩) hT.cover hT.bounded
    hT.locallyFinite
  have h2 : 2 ^ (n + 1) - 1 ≤ 124 * 2 ^ (n - 6) - 1 := by exact_mod_cast h1.trans hS
  omega

/-- The unit cube. -/
def cube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

theorem isCompact_cube (n : ℕ) : IsCompact (cube n) := by
  have h : cube n = PiLp.homeomorph 2 (fun _ : Fin n => ℝ) ⁻¹' (univ.pi fun _ => Icc 0 1) := by
    ext x; exact ⟨fun h i _ => h i, fun h i => h i trivial⟩
  rw [h, Homeomorph.isCompact_preimage]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem isClosed_cube (n : ℕ) : IsClosed (cube n) := (isCompact_cube n).isClosed

theorem convex_cube (n : ℕ) : Convex ℝ (cube n) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

/-- Scaling a tiling and restricting it to the cube gives arbitrarily fine finite covers with stars
no larger than those of the tiling. -/
theorem exists_cover_of_tiling {n : ℕ} {T : Set (Set (EuclideanSpace ℝ (Fin n)))}
    (hT : IsConvexTiling T) {η : ℝ} (hη : 0 < η) :
    ∃ F : Set (Set (EuclideanSpace ℝ (Fin n))), F.Finite ∧ ⋃₀ F = cube n ∧
      (∀ C ∈ F, IsClosed C ∧ Convex ℝ C ∧ C.Nonempty ∧ diam C < η) ∧
      ∀ C ∈ F, star F C ≤ starNumber T := by
  obtain ⟨R, hR⟩ := hT.bounded
  have hR1 : 0 < |R| + 1 := by positivity
  set l : ℝ := η / 2 / (|R| + 1) with hl
  have hl0 : 0 < l := by positivity
  have hlR : l * R < η := by
    have h1 : l * (|R| + 1) = η / 2 := by rw [hl]; field_simp
    have h2 : l * R ≤ l * (|R| + 1) := by gcongr; linarith [le_abs_self R]
    linarith
  let piece : Set (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun D => (l • D) ∩ cube n
  set F := {P | P.Nonempty ∧ ∃ D ∈ T, P = piece D} with hF
  have hmeet : ∀ {x}, x ∈ cube n → ∀ D, x ∈ l • D ↔ l⁻¹ • x ∈ D := fun _ D =>
    mem_smul_set_iff_inv_smul_mem₀ hl0.ne' _ _
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · refine ((hT.locallyFinite _ ((isCompact_cube n).smul l⁻¹)).image piece).subset ?_
    rintro _ ⟨hne, D, hD, rfl⟩
    obtain ⟨x, hx, hx'⟩ := hne
    exact ⟨D, ⟨hD, l⁻¹ • x, smul_mem_smul_set hx', (hmeet hx' D).1 hx⟩, rfl⟩
  · refine subset_antisymm (sUnion_subset ?_) fun x hx => ?_
    · rintro _ ⟨-, D, -, rfl⟩
      exact inter_subset_right
    · obtain ⟨D, hD, hxD⟩ := hT.exists_mem (l⁻¹ • x)
      have h1 : x ∈ piece D := ⟨(hmeet hx D).2 hxD, hx⟩
      exact ⟨piece D, ⟨⟨x, h1⟩, D, hD, rfl⟩, h1⟩
  · rintro _ ⟨hne, D, hD, rfl⟩
    refine ⟨((hT.isCompact hD).smul l).isClosed.inter (isClosed_cube n),
      ((hT.convex hD).smul l).inter (convex_cube n), hne, lt_of_le_of_lt ?_ hlR⟩
    have h0 : 0 ≤ R := by
      obtain ⟨x, hx⟩ := hT.nonempty hD
      exact dist_nonneg.trans (hR D hD x hx x hx)
    refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩ _ ⟨⟨y, hy, rfl⟩, -⟩
    simp only [dist_smul₀, Real.norm_eq_abs, abs_of_pos hl0]
    gcongr
    exact hR D hD x hx y hy
  · intro P hP
    have hch : ∀ Q : Set (EuclideanSpace ℝ (Fin n)), ∃ D, Q ∈ F → D ∈ T ∧ Q = piece D := by
      intro Q
      by_cases hQ : Q ∈ F
      · obtain ⟨-, D, hD⟩ := hQ
        exact ⟨D, fun _ => hD⟩
      · exact ⟨∅, fun h => absurd h hQ⟩
    choose g hg using hch
    refine le_trans ?_ (le_iSup₂_of_le (g P) (hg P hP).1 le_rfl)
    rw [star, star, ← InjOn.encard_image (f := g) (s := {D ∈ F | (P ∩ D).Nonempty})]
    · refine encard_le_encard ?_
      rintro _ ⟨Q, ⟨hQ, x, hx, hx'⟩, rfl⟩
      rw [(hg P hP).2] at hx
      rw [(hg Q hQ).2] at hx'
      exact ⟨(hg Q hQ).1, l⁻¹ • x, (hmeet hx.2 _).1 hx.1, (hmeet hx.2 _).1 hx'.1⟩
    · rintro Q ⟨hQ, -⟩ Q' ⟨hQ', -⟩ h
      rw [(hg Q hQ).2, (hg Q' hQ').2, h]

/-- **Fine finite covers of the cube.** For `n ≥ 64` the unit cube has arbitrarily fine finite
covers by closed convex sets in which every member meets fewer than `2 ^ (n + 1) - 2` members,
itself included. -/
theorem exists_fine_cover {n : ℕ} (hn : 64 ≤ n) {η : ℝ} (hη : 0 < η) :
    ∃ F : Set (Set (EuclideanSpace ℝ (Fin n))), F.Finite ∧ ⋃₀ F = cube n ∧
      (∀ C ∈ F, IsClosed C ∧ Convex ℝ C ∧ C.Nonempty ∧ diam C < η) ∧
      ∀ C ∈ F, star F C < ((2 ^ (n + 1) - 2 : ℕ) : ℕ∞) := by
  obtain ⟨T, hT, -, -, S, hS, hlt⟩ := exists_symmetric_tiling hn
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_cover_of_tiling hT hη
  refine ⟨F, h1, h2, h3, fun C hC => (h4 C hC).trans_lt ?_⟩
  rw [hS, Nat.cast_lt]
  have h5 : 2 ^ 10 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- The lower condition of Lichtenbaum at the value `p` for the cube, with the member itself
counted: all sufficiently fine finite closed covers have a member meeting at least `p` members. -/
def LichtenbaumLower (n p : ℕ) : Prop :=
  ∃ δ > 0, ∀ F : Set (Set (EuclideanSpace ℝ (Fin n))), F.Finite → ⋃₀ F = cube n →
    (∀ C ∈ F, IsClosed C ∧ diam C < δ) → ∃ C ∈ F, (p : ℕ∞) ≤ star F C

/-- The lower condition fails at `2 ^ (n + 1) - 2` for every `n ≥ 64`. -/
theorem not_lichtenbaumLower {n : ℕ} (hn : 64 ≤ n) : ¬ LichtenbaumLower n (2 ^ (n + 1) - 2) := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_fine_cover hn hδ
  obtain ⟨C, hC, h5⟩ := h F h1 h2 fun C hC => ⟨(h3 C hC).1, (h3 C hC).2.2.2⟩
  exact (h4 C hC).not_ge h5

end ErdosRogersStarNumber
