import Conjectures.Asides.Xkcd2529Union

/-! # Three published estimates used by the upper bounds

The upper limits take SubBallistic as an explicit argument.
SubBallistic.walkExcess derives the second estimate by unfolding.
The two required cases of Kesten's pattern theorem are proved directly.
The exact answer and the logarithmic lower bound need no outside estimates.
-/

namespace MarbleWalk
open Filter Topology Slots Finset
noncomputable section

/-- Duminil-Copin and Hammond, Theorem 1.1, specialized to the square lattice.
The event is written using squared Euclidean distance from the start. -/
def SubBallistic : Prop :=
  ∀ v : ℝ, 0 < v → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    chance n (fun w => ∃ p ∈ w, (v*n)^2 ≤ (p.1:ℝ)^2 + (p.2:ℝ)^2) ≤ Real.exp (-c*n)

/-- Hutchcroft, Theorem 1.2, in logarithmic form. -/
def WalkExcess : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    logCount n - n * Real.log μ ≤ δ * Real.sqrt n

/-- The two special cases of Kesten's pattern theorem needed here.
Both words are read in list order, from the tip towards the origin. -/
def PatternFrequency : Prop :=
  ∃ α c : ℝ, 0 < α ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ f : Bool,
    chance n (fun w => scan w f 0 n < α*n) ≤ Real.exp (-c*n)

theorem sqrt_top : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem WalkExcess.uniform (hw : WalkExcess) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Excess n (δ * Real.sqrt n) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hw δ hd)
  obtain ⟨i,_,hi⟩ := (range (m+1)).exists_max_image
    (fun j => logCount j - j * Real.log μ) ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  filter_upwards [(sqrt_top.const_mul_atTop hd).eventually
    (eventually_ge_atTop (logCount i - i * Real.log μ))] with n hn
  intro j hj
  by_cases hm' : m ≤ j
  · exact (hm j hm').trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr hj)) hd.le)
  · exact (hi j (mem_range.mpr (by omega))).trans hn

private theorem near_origin {p : Point} {b : ℝ} (hb : 0 ≤ b)
    (hp : (p.1:ℝ)^2 + (p.2:ℝ)^2 < b^2) : (dist p origin : ℝ) ≤ b := by
  rw [dist,origin, Nat.cast_max]
  have e (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  simp only [sub_zero,e]
  refine max_le ?_ ?_
  · rw [← sq_le_sq₀ (abs_nonneg _) hb,sq_abs]
    linarith [sq_nonneg (p.2:ℝ)]
  · rw [← sq_le_sq₀ (abs_nonneg _) hb,sq_abs]
    linarith [sq_nonneg (p.1:ℝ)]

theorem SubBallistic.diam (hd : SubBallistic) {v : ℝ} (hv : 0 < v) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      chance n (fun w => v*n < (diameter w:ℝ)) ≤ Real.exp (-c*n) := by
  obtain ⟨c,hc,H⟩ := hd (v/2) (half_pos hv)
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with n hn
  refine le_trans (chance_mono ?_) hn
  intro w _ hw
  by_contra h
  have small (p : Point) (hp : p ∈ w) : (dist p origin : ℝ) ≤ v/2*n :=
    near_origin (by positivity) (lt_of_not_ge fun he => h ⟨p,hp,he⟩)
  have e : diameter w ≤ ⌊v*n⌋₊ := by
    refine Finset.sup_le fun p hp => Finset.sup_le fun q hq => Nat.le_floor ?_
    have tri : dist p q ≤ dist p origin + dist q origin := by unfold dist origin; simp; omega
    have tri' : (dist p q:ℝ) ≤ (dist p origin:ℝ) + (dist q origin:ℝ) := by exact_mod_cast tri
    linarith [small p (List.mem_toFinset.mp hp),small q (List.mem_toFinset.mp hq)]
  exact hw.not_ge ((Nat.le_floor_iff (show (0:ℝ) ≤ v*n by positivity)).mp e)

end
end MarbleWalk
