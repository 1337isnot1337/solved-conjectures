import Conjectures.CillerueloQuasiSidon.PlaneStage

/-!
# Reading a sum in the plane at a change of stage (planes.md, "Consecutive stages")

A pair of marks from consecutive stages has an older mark (direction `d_i`, earlier stage) and a
younger mark (direction `d_j`). In the basis `(d_i, d_j)` the offset of the older mark has
coordinates `(A₁, B₁)` close to `((z₁ + τ₁)/M, 0)` with `τ₁ ∈ [1/4, 1/2]` the number sent by the
transition argument, and the offset of the younger mark has coordinates `(A₂, B₂)` close to
`(0, z₂/M)`. The older mark travels along `d_i` and the younger along `d_j`, so the coordinates of
the sum are `A₁ + A₂ + r₁` and `B₁ + B₂ + r₂`.

* `plane_boundary_decode` (common active plane): equal coordinates of the sum give equal `z₁`,
  equal `z₂`, and values of `τ₁` within `4 M ρ + δ 2^{-c} + δ 2^{-c'}` of each other, where `c`
  and `c'` are the old levels.
* `plane_switch_decode` (change of active plane): the older mark is active in the old plane and
  the younger one contributes a point `s d_j` of a full line, which adds nothing to the first
  coordinate; in the new plane the older mark contributes a point `s' d_i` of a full line, which
  adds nothing to the second coordinate, and the younger is active with its own grid size `M'`.
  The first coordinate in the old plane gives `z₁` and `τ₁`, and the second coordinate in the new
  plane gives `z₂`.

Once the words and progression indices are known, the offsets are known and `travel_recover`
gives the travel and line parameters from the sum in each plane.
-/

namespace CillerueloQuasiSidon

/-- Comparing two readings of one scaled coordinate, with fractional parts at distance less than
`1 - 2ε`. -/
lemma compare_coord_gen {M : ℕ} [NeZero M] (u : ℝ) (x y x' y' : ZMod M) (g g' ε : ℝ) (m m' : ℤ)
    (h : |u - ((x.val : ℝ) + y.val + g) - m * M| ≤ ε)
    (h' : |u - ((x'.val : ℝ) + y'.val + g') - m' * M| ≤ ε)
    (hgg : |g - g'| + 2 * ε < 1) :
    x + y = x' + y' ∧ |g - g'| ≤ 2 * ε := by
  set K : ℤ := ((x'.val : ℤ) + y'.val + m' * M) - ((x.val : ℤ) + y.val + m * M) with hK
  have hKr : (K : ℝ) = (u - ((x.val : ℝ) + y.val + g) - m * M) -
      (u - ((x'.val : ℝ) + y'.val + g') - m' * M) + (g - g') := by
    rw [hK]; push_cast; ring
  have hKb : |(K : ℝ)| < 1 := by
    rw [hKr]
    have h1 := abs_sub (u - ((x.val : ℝ) + y.val + g) - m * M)
      (u - ((x'.val : ℝ) + y'.val + g') - m' * M)
    have h2 := abs_add_le ((u - ((x.val : ℝ) + y.val + g) - m * M) -
      (u - ((x'.val : ℝ) + y'.val + g') - m' * M)) (g - g')
    linarith
  have hK0 : K = 0 := by
    have : |K| < 1 := by exact_mod_cast hKb
    rw [abs_lt] at this; omega
  constructor
  · have hc : ((((x'.val : ℤ) + y'.val + m' * M) : ℤ) : ZMod M) =
        ((((x.val : ℤ) + y.val + m * M) : ℤ) : ZMod M) := by
      rw [show ((x'.val : ℤ) + y'.val + m' * M) = ((x.val : ℤ) + y.val + m * M) by omega]
    push_cast at hc
    simp only [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val] at hc
    exact hc.symm
  · have : (K : ℝ) = 0 := by exact_mod_cast hK0
    rw [hKr] at this
    have e : g - g' = (u - ((x'.val : ℝ) + y'.val + g') - m' * M) -
      (u - ((x.val : ℝ) + y.val + g) - m * M) := by linarith
    rw [e]
    have := abs_sub (u - ((x'.val : ℝ) + y'.val + g') - m' * M)
      (u - ((x.val : ℝ) + y.val + g) - m * M)
    linarith

lemma near_zero_val_div {P : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Near (((0 : ZMod P).val : ℝ) / P) ρ := ⟨0, by simp [hρ]⟩

/-- **The coordinate of the older mark.** The first coordinate `A₁ + A₂ + r₁` of the sum, with
`A₁` close to `(z₁ + τ₁)/M` (`τ₁ ∈ [1/4, 1/2]`), `A₂` close to `0` and a travel `r₁` of the older
mark at its level `c`, determines `z₁` and determines `τ₁` up to `4 M ρ + δ 2^{-c} + δ 2^{-c'}`. -/
theorem boundary_first_coord {P M : ℕ} [NeZero P] [NeZero M] (ρ δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 256) (hρ : 2 * M * ρ ≤ δ)
    (z z' : ZMod M) (τ τ' : ℝ) (hτ : 1 / 4 ≤ τ ∧ τ ≤ 1 / 2) (hτ' : 1 / 4 ≤ τ' ∧ τ' ≤ 1 / 2)
    (c c' r r' : ℕ) (A₁ A₂ A₁' A₂' : ZMod P)
    (hA₁ : Near ((A₁.val : ℝ) / P - ((z.val : ℝ) + τ) / M) ρ) (hA₂ : Near ((A₂.val : ℝ) / P) ρ)
    (hA₁' : Near ((A₁'.val : ℝ) / P - ((z'.val : ℝ) + τ') / M) ρ)
    (hA₂' : Near ((A₂'.val : ℝ) / P) ρ)
    (hr : (r : ℝ) * M * 2 ^ c ≤ δ * P) (hr' : (r' : ℝ) * M * 2 ^ c' ≤ δ * P)
    (hs : A₁ + A₂ + (r : ZMod P) = A₁' + A₂' + (r' : ZMod P)) :
    z = z' ∧ |τ - τ'| ≤ 4 * M * ρ + δ / 2 ^ c + δ / 2 ^ c' := by
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨hrP, ht0, ht⟩ := travel_bound hP hM δ hδ hr
  obtain ⟨hrP', ht0', ht'⟩ := travel_bound hP hM δ hδ hr'
  have z0 : ((0 : ZMod M).val : ℝ) = 0 := by simp
  obtain ⟨m, hm⟩ := read_coord hM A₁ A₂ r hrP z 0 τ 0 ρ hA₁ (by simpa [z0] using hA₂)
  obtain ⟨m', hm'⟩ := read_coord hM A₁' A₂' r' hrP' z' 0 τ' 0 ρ hA₁' (by simpa [z0] using hA₂')
  rw [hs] at hm
  rw [add_assoc ((z.val : ℝ) + _) (τ + 0)] at hm
  rw [add_assoc ((z'.val : ℝ) + _) (τ' + 0)] at hm'
  have hdl : ∀ c : ℕ, δ / 2 ^ c ≤ 1 / 256 := fun c =>
    (div_le_self hδ0 (one_le_pow₀ (by norm_num))).trans hδ
  have hc := hdl c
  have hc' := hdl c'
  have hgg : |(τ + 0 + M * ((r : ℝ) / P)) - (τ' + 0 + M * ((r' : ℝ) / P))| + 2 * (2 * M * ρ) < 1 := by
    have : |(τ + 0 + M * ((r : ℝ) / P)) - (τ' + 0 + M * ((r' : ℝ) / P))| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  obtain ⟨e1, e2⟩ := compare_coord_gen _ z 0 z' 0 _ _ _ m m' hm hm' hgg
  refine ⟨by simpa using e1, ?_⟩
  have e3 : τ - τ' = ((τ + 0 + M * ((r : ℝ) / P)) - (τ' + 0 + M * ((r' : ℝ) / P))) +
      (M * ((r' : ℝ) / P) - M * ((r : ℝ) / P)) := by ring
  rw [e3]
  have := abs_add_le ((τ + 0 + M * ((r : ℝ) / P)) - (τ' + 0 + M * ((r' : ℝ) / P)))
    (M * ((r' : ℝ) / P) - M * ((r : ℝ) / P))
  have h4 : |M * ((r' : ℝ) / P) - M * ((r : ℝ) / P)| ≤ δ / 2 ^ c + δ / 2 ^ c' := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- **The coordinate of the younger mark.** The second coordinate `B₁ + B₂ + r₂` of the sum,
with `B₁` close to `0`, `B₂` close to `z₂/M` and a travel `r₂` with `r₂ M ≤ δ P`, determines
`z₂`. -/
theorem boundary_second_coord {P M : ℕ} [NeZero P] [NeZero M] (ρ δ : ℝ)
    (hδ : δ ≤ 1 / 256) (hρ : 2 * M * ρ ≤ δ)
    (z z' : ZMod M) (r r' : ℕ) (B₁ B₂ B₁' B₂' : ZMod P)
    (hB₁ : Near ((B₁.val : ℝ) / P) ρ) (hB₂ : Near ((B₂.val : ℝ) / P - (z.val : ℝ) / M) ρ)
    (hB₁' : Near ((B₁'.val : ℝ) / P) ρ) (hB₂' : Near ((B₂'.val : ℝ) / P - (z'.val : ℝ) / M) ρ)
    (hr : (r : ℝ) * M ≤ δ * P) (hr' : (r' : ℝ) * M ≤ δ * P)
    (hs : B₁ + B₂ + (r : ZMod P) = B₁' + B₂' + (r' : ZMod P)) :
    z = z' := by
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨hrP, ht0, ht⟩ := travel_bound (a := 0) hP hM δ hδ (by simpa using hr)
  obtain ⟨hrP', ht0', ht'⟩ := travel_bound (a := 0) hP hM δ hδ (by simpa using hr')
  have z0 : ((0 : ZMod M).val : ℝ) = 0 := by simp
  obtain ⟨m, hm⟩ := read_coord hM B₁ B₂ r hrP 0 z 0 0 ρ (by simpa [z0] using hB₁)
    (by simpa using hB₂)
  obtain ⟨m', hm'⟩ := read_coord hM B₁' B₂' r' hrP' 0 z' 0 0 ρ (by simpa [z0] using hB₁')
    (by simpa using hB₂')
  rw [hs] at hm
  rw [add_assoc (_ + (z.val : ℝ)) (0 + 0)] at hm
  rw [add_assoc (_ + (z'.val : ℝ)) (0 + 0)] at hm'
  simp only [pow_zero] at ht ht'
  have hgg : |((0 : ℝ) + 0 + M * ((r : ℝ) / P)) - (0 + 0 + M * ((r' : ℝ) / P))| +
      2 * (2 * M * ρ) < 1 := by
    have : |((0 : ℝ) + 0 + M * ((r : ℝ) / P)) - (0 + 0 + M * ((r' : ℝ) / P))| ≤ 1 / 256 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  obtain ⟨e1, -⟩ := compare_coord_gen _ 0 z 0 z' _ _ _ m m' hm hm' hgg
  simpa using e1

/-- **Decoding at a change of stage with a common active plane** (planes.md). Equal coordinates
of the sum give the same inputs `z₁, z₂` of the two marks, and values of `τ₁` within
`4 M ρ + δ 2^{-c} + δ 2^{-c'}` of each other, where `c, c'` are the levels of the older marks. -/
theorem plane_boundary_decode {P M : ℕ} [NeZero P] [NeZero M] (ρ δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 256) (hρ : 2 * M * ρ ≤ δ)
    (z₁ z₂ z₁' z₂' : ZMod M) (τ τ' : ℝ) (hτ : 1 / 4 ≤ τ ∧ τ ≤ 1 / 2)
    (hτ' : 1 / 4 ≤ τ' ∧ τ' ≤ 1 / 2) (c c' r₁ r₂ r₁' r₂' : ℕ)
    (A₁ B₁ A₂ B₂ A₁' B₁' A₂' B₂' : ZMod P)
    (hA₁ : Near ((A₁.val : ℝ) / P - ((z₁.val : ℝ) + τ) / M) ρ) (hB₁ : Near ((B₁.val : ℝ) / P) ρ)
    (hA₂ : Near ((A₂.val : ℝ) / P) ρ) (hB₂ : Near ((B₂.val : ℝ) / P - (z₂.val : ℝ) / M) ρ)
    (hA₁' : Near ((A₁'.val : ℝ) / P - ((z₁'.val : ℝ) + τ') / M) ρ)
    (hB₁' : Near ((B₁'.val : ℝ) / P) ρ)
    (hA₂' : Near ((A₂'.val : ℝ) / P) ρ) (hB₂' : Near ((B₂'.val : ℝ) / P - (z₂'.val : ℝ) / M) ρ)
    (hr₁ : (r₁ : ℝ) * M * 2 ^ c ≤ δ * P) (hr₁' : (r₁' : ℝ) * M * 2 ^ c' ≤ δ * P)
    (hr₂ : (r₂ : ℝ) * M ≤ δ * P) (hr₂' : (r₂' : ℝ) * M ≤ δ * P)
    (hs₁ : A₁ + A₂ + (r₁ : ZMod P) = A₁' + A₂' + (r₁' : ZMod P))
    (hs₂ : B₁ + B₂ + (r₂ : ZMod P) = B₁' + B₂' + (r₂' : ZMod P)) :
    z₁ = z₁' ∧ z₂ = z₂' ∧ |τ - τ'| ≤ 4 * M * ρ + δ / 2 ^ c + δ / 2 ^ c' := by
  obtain ⟨h1, h2⟩ := boundary_first_coord ρ δ hδ0 hδ hρ z₁ z₁' τ τ' hτ hτ' c c' r₁ r₁' A₁ A₂ A₁' A₂'
    hA₁ hA₂ hA₁' hA₂' hr₁ hr₁' hs₁
  exact ⟨h1, boundary_second_coord ρ δ hδ hρ z₂ z₂' r₂ r₂' B₁ B₂ B₁' B₂' hB₁ hB₂ hB₁' hB₂'
    hr₂ hr₂' hs₂, h2⟩

/-- **Decoding at a change of active plane** (planes.md). In the old plane over `𝔽_P` (grid
size `M`) the older mark is active and the younger contributes a point of a full line along its
own partner direction, which adds nothing to the first coordinate; in the new plane over `𝔽_{P'}`
(grid size `M'`) the older mark contributes a point of a full line along its direction, which adds
nothing to the second coordinate, and the younger is active. Equal first coordinates of the sums
in the old plane and equal second coordinates in the new plane give the same `z₁`, `z₂` and
values of `τ₁` within `4 M ρ + δ 2^{-c} + δ 2^{-c'}`. -/
theorem plane_switch_decode {P M P' M' : ℕ} [NeZero P] [NeZero M] [NeZero P'] [NeZero M']
    (ρ ρ' δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 256) (hρ : 2 * M * ρ ≤ δ) (hρ' : 2 * M' * ρ' ≤ δ)
    (z₁ z₁' : ZMod M) (z₂ z₂' : ZMod M') (τ τ' : ℝ) (hτ : 1 / 4 ≤ τ ∧ τ ≤ 1 / 2)
    (hτ' : 1 / 4 ≤ τ' ∧ τ' ≤ 1 / 2) (c c' r₁ r₁' r₂ r₂' : ℕ)
    (A₁ A₁' : ZMod P) (B₂ B₂' : ZMod P')
    (hA₁ : Near ((A₁.val : ℝ) / P - ((z₁.val : ℝ) + τ) / M) ρ)
    (hA₁' : Near ((A₁'.val : ℝ) / P - ((z₁'.val : ℝ) + τ') / M) ρ)
    (hB₂ : Near ((B₂.val : ℝ) / P' - (z₂.val : ℝ) / M') ρ')
    (hB₂' : Near ((B₂'.val : ℝ) / P' - (z₂'.val : ℝ) / M') ρ')
    (hr₁ : (r₁ : ℝ) * M * 2 ^ c ≤ δ * P) (hr₁' : (r₁' : ℝ) * M * 2 ^ c' ≤ δ * P)
    (hr₂ : (r₂ : ℝ) * M' ≤ δ * P') (hr₂' : (r₂' : ℝ) * M' ≤ δ * P')
    (hs₁ : A₁ + (r₁ : ZMod P) = A₁' + (r₁' : ZMod P))
    (hs₂ : B₂ + (r₂ : ZMod P') = B₂' + (r₂' : ZMod P')) :
    z₁ = z₁' ∧ z₂ = z₂' ∧ |τ - τ'| ≤ 4 * M * ρ + δ / 2 ^ c + δ / 2 ^ c' := by
  have hρ0 : 0 ≤ ρ := by
    by_contra h
    have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    obtain ⟨m, hm⟩ := hA₁
    have := abs_nonneg ((A₁.val : ℝ) / P - ((z₁.val : ℝ) + τ) / M - m)
    linarith
  have hρ0' : 0 ≤ ρ' := by
    obtain ⟨m, hm⟩ := hB₂
    have := abs_nonneg ((B₂.val : ℝ) / P' - (z₂.val : ℝ) / M' - m)
    linarith
  obtain ⟨h1, h2⟩ := boundary_first_coord ρ δ hδ0 hδ hρ z₁ z₁' τ τ' hτ hτ' c c' r₁ r₁' A₁ 0 A₁' 0
    hA₁ (near_zero_val_div hρ0) hA₁' (near_zero_val_div hρ0) hr₁ hr₁' (by simpa using hs₁)
  exact ⟨h1, boundary_second_coord ρ' δ hδ hρ' z₂ z₂' r₂ r₂' 0 B₂ 0 B₂'
    (near_zero_val_div hρ0') hB₂ (near_zero_val_div hρ0') hB₂' hr₂ hr₂' (by simpa using hs₂), h2⟩

end CillerueloQuasiSidon
