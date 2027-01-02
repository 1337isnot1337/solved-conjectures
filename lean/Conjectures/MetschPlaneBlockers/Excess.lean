import Conjectures.MetschPlaneBlockers.Incidence

/-!
# Section 1 of the note: excesses of points and lines

For a family `B` of lines of `PG(5,q)` the excess of a point is
`h_x = d_x - (q² + 1)`, the excess of a line is `s_l = ∑_{x ∈ l} h_x`, and
`E = ∑_x h_x`.
-/

namespace MetschPlaneBlockers

open Module

section Excess

variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
  [FiniteDimensional K V]

variable (B : Finset (Submodule K V))

/-- The excess `h_x = d_x - (q² + 1)` of a point. -/
noncomputable def hval (x : Projectivization K V) : ℤ :=
  (deg B x : ℤ) - ((Fintype.card K : ℤ) ^ 2 + 1)

/-- The excess `s_l = ∑_{x ∈ l} h_x` of a line. -/
noncomputable def sLine (l : Submodule K V) : ℤ := ∑ x ∈ ptSet l, hval B x

/-- The total excess `E = ∑_x h_x`. -/
noncomputable def excess : ℤ := ∑ x, hval B x

theorem excess_eq (hV : finrank K V = 6) (hS : IsLineFamily B) :
    excess B = ((Fintype.card K : ℤ) + 1) * B.card -
      ((Fintype.card K : ℤ) ^ 2 + 1) * ((Fintype.card K : ℤ) ^ 5 + (Fintype.card K : ℤ) ^ 4 +
        (Fintype.card K : ℤ) ^ 3 + (Fintype.card K : ℤ) ^ 2 + Fintype.card K + 1) := by
  have h1 := congrArg (fun n : ℕ => (n : ℤ)) (sum_deg B hS)
  have h2 := congrArg (fun n : ℕ => (n : ℤ)) (card_univ_points (K := K) hV)
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow] at h1 h2
  rw [excess, Finset.sum_congr rfl (fun x _ => rfl), show (∑ x, hval B x) =
    ∑ x, (deg B x : ℤ) - ∑ _x : Projectivization K V, ((Fintype.card K : ℤ) ^ 2 + 1) from
    Finset.sum_sub_distrib .., h1, Finset.sum_const, nsmul_eq_mul, h2]
  ring

/-- `E ≤ 2q⁴ + 2q³ + q² - q - 2` when `|B| ≤ F - 1`. -/
theorem excess_le (hV : finrank K V = 6) (hS : IsLineFamily B)
    (hcard : B.card + 1 ≤ metschF (Fintype.card K)) :
    excess B ≤ 2 * (Fintype.card K : ℤ) ^ 4 + 2 * (Fintype.card K : ℤ) ^ 3 +
      (Fintype.card K : ℤ) ^ 2 - Fintype.card K - 2 := by
  rw [excess_eq B hV hS]
  have hc : (B.card : ℤ) + 1 ≤ (metschF (Fintype.card K) : ℤ) := by exact_mod_cast hcard
  simp only [metschF, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
  have hq : (0 : ℤ) ≤ Fintype.card K := by positivity
  nlinarith

omit [Fintype K] [Fintype V] [FiniteDimensional K V] in
theorem chosenIn_pos (hB : BlocksPlanes B) {π : Submodule K V} (hπ : finrank K π = 3) :
    1 ≤ chosenIn B π := by
  classical
  obtain ⟨m, hm, hmπ⟩ := hB π hπ
  unfold chosenIn
  exact Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hmπ⟩⟩

/-- For a line `l ∉ B`, `s_l = ∑_{π ⊃ l} (c_π - 1)`, where `c_π` is the number of
members of `B` in the plane `π`. -/
theorem sLine_eq (hV : finrank K V = 6) (hS : IsLineFamily B) {l : Submodule K V}
    (hl : finrank K l = 2) (hlB : l ∉ B) :
    sLine B l = ∑ π ∈ supersets l ⊤ 2, ((chosenIn B π : ℤ) - 1) := by
  have h1 := congrArg (fun n : ℕ => (n : ℤ)) (sum_deg_line B hS hl hlB)
  simp only [Nat.cast_sum] at h1
  rw [sLine, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold hval
  rw [Finset.sum_sub_distrib, h1, Finset.sum_const, nsmul_eq_mul, card_ptSet_line hl,
    card_planes_through_line hV hl]
  push_cast; ring

/-- `s_l ≥ 0` for every line `l ∉ B` (Section 1 of the note). -/
theorem sLine_nonneg (hV : finrank K V = 6) (hS : IsLineFamily B) (hB : BlocksPlanes B)
    {l : Submodule K V} (hl : finrank K l = 2) (hlB : l ∉ B) : 0 ≤ sLine B l := by
  rw [sLine_eq B hV hS hl hlB]
  apply Finset.sum_nonneg
  intro π hπ
  have := chosenIn_pos B hB (mem_supersets.mp hπ).1
  omega

omit [Fintype K] [Fintype V] [FiniteDimensional K V] in
theorem point_le_point {x y : Projectivization K V} (h : y.submodule ≤ x.submodule) : y = x :=
  Projectivization.submodule_injective
    (Submodule.eq_of_le_of_finrank_eq h (by rw [x.finrank_submodule, y.finrank_submodule]))

omit [Fintype K] [FiniteDimensional K V] in
theorem ptSet_point (x : Projectivization K V) : ptSet x.submodule = {x} := by
  ext y
  simp only [mem_ptSet, Finset.mem_singleton]
  exact ⟨point_le_point, fun h => h ▸ le_rfl⟩

omit [Fintype K] [FiniteDimensional K V] in
theorem ptSet_top : ptSet (⊤ : Submodule K V) = Finset.univ := by
  ext y; simp [mem_ptSet]

/-- `∑_{l ∋ x} s_l = E + (θ₄ - 1) h_x`. -/
theorem sum_sLine_point (hV : finrank K V = 6) (x : Projectivization K V) :
    ∑ l ∈ supersets x.submodule ⊤ 1, sLine B l =
      excess B + ((Fintype.card K : ℤ) ^ 4 + (Fintype.card K : ℤ) ^ 3 +
        (Fintype.card K : ℤ) ^ 2 + Fintype.card K) * hval B x := by
  unfold sLine
  rw [sum_supersets x.finrank_submodule le_top, ptSet_top, ptSet_point,
    card_lines_through_point hV, Finset.sum_singleton, excess]
  push_cast; ring

end Excess

end MetschPlaneBlockers
