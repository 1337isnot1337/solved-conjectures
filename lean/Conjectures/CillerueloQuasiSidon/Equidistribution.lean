import Conjectures.CillerueloQuasiSidon.Kloosterman
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Inverses in short intervals (joins.md, "The equidistribution estimate")

For a prime `b`, nonzero `α, μ ∈ 𝔽_b` and any `β, y₀`, this file bounds the number of
`k < N` for which `μ (α k + β)⁻¹` lies in the interval `{y₀, y₀ + 1, …, y₀ + N' - 1}` of `𝔽_b`:

`card_inv_interval_le`: the number is at most `N N' / b + 3 (2 + log b)² b^{3/4}`, for
`N, N' ≤ b`.

This is the equidistribution of the graph of inversion after affine changes of coordinates,
which joins.md deduces from the Kloosterman bound. The proof completes the two incomplete sums:

* `norm_geom_mul_le`: `|∑_{k<N} e_b(u k)| · 4 ‖u‖ / b ≤ 2` for `u ≠ 0`, where `‖u‖` is the
  distance of `u` to `0` (`mdist`), from the geometric sum and `sin x ≥ 2x/π`;
* `sum_norm_geom_le`: `∑_u |∑_{k<N} e_b(u k)| ≤ b (2 + log b)`, from the harmonic bound
  `H_n ≤ 1 + log n`;
* `norm_complete_le`: `|∑_z e_b(u z + w (α z + β)⁻¹)| ≤ 3 b^{3/4}` for `w ≠ 0`, a Kloosterman sum
  after the substitution `y = α z + β` (`kloosterman_bound`, `kl_zero_left`);
* `norm_incomplete_le`: `|∑_{k<N} e_b(w (α k + β)⁻¹)| ≤ 3 (2 + log b) b^{3/4}`.

Lean's inverse in `ZMod b` sends `0` to `0`; the single pole is counted like any other point.
-/

open Finset Complex

namespace CillerueloQuasiSidon

variable {b : ℕ} [hb : Fact b.Prime]

lemma norm_eb (x : ZMod b) : ‖eb x‖ = 1 := by
  simp [eb, ZMod.stdAddChar_apply]

lemma eb_eq_exp (x : ZMod b) :
    eb x = Complex.exp (I * ((2 * Real.pi * x.val / b : ℝ) : ℂ)) := by
  rw [eb, ZMod.stdAddChar_apply, ZMod.toCircle_apply]; push_cast; ring_nf

/-- The distance of `u` to `0` in `ℤ/b`. -/
def mdist (u : ZMod b) : ℕ := min u.val (b - u.val)

lemma mdist_pos {u : ZMod b} (hu : u ≠ 0) : 1 ≤ mdist u := by
  have h1 : u.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  have h2 := ZMod.val_lt u
  unfold mdist; omega

lemma two_mul_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 2 * t ≤ Real.sin (Real.pi * t) := by
  have hpi := Real.pi_pos
  have := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith)
  have e : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
  linarith

lemma norm_eb_sub_one (u : ZMod b) : 4 * (mdist u : ℝ) / b ≤ ‖eb u - 1‖ := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.out.pos
  rw [eb_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hv := ZMod.val_lt u
  have e1 : 2 * Real.pi * (u.val : ℝ) / b / 2 = Real.pi * ((u.val : ℝ) / b) := by ring
  rw [e1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  unfold mdist
  rcases le_or_gt (u.val) (b - u.val) with h | h
  · rw [min_eq_left h]
    have ht0 : 0 ≤ (u.val : ℝ) / b := by positivity
    have ht1 : (u.val : ℝ) / b ≤ 1 / 2 := by
      rw [div_le_iff₀ hb0]
      have : (2 * u.val : ℝ) ≤ b := by exact_mod_cast (by omega : 2 * u.val ≤ b)
      linarith
    have := two_mul_le_sin ht0 ht1
    rw [abs_of_nonneg (by linarith)]
    have e : 4 * (u.val : ℝ) / b = 2 * (2 * ((u.val : ℝ) / b)) := by ring
    rw [e]; linarith
  · rw [min_eq_right h.le]
    set s := b - u.val with hs
    have hsb : (s : ℝ) = b - u.val := by rw [hs]; push_cast [Nat.cast_sub hv.le]; ring
    have ht0 : 0 ≤ (s : ℝ) / b := by positivity
    have ht1 : (s : ℝ) / b ≤ 1 / 2 := by
      rw [div_le_iff₀ hb0]
      have : (2 * s : ℝ) ≤ b := by exact_mod_cast (by omega : 2 * s ≤ b)
      linarith
    have h2 := two_mul_le_sin ht0 ht1
    have e2 : Real.pi * ((u.val : ℝ) / b) = Real.pi - Real.pi * ((s : ℝ) / b) := by
      rw [hsb]; field_simp; ring
    rw [e2, Real.sin_pi_sub, abs_of_nonneg (by linarith)]
    have e : 4 * (s : ℝ) / b = 2 * (2 * ((s : ℝ) / b)) := by ring
    rw [e]; linarith

/-- **The geometric sum.** -/
lemma norm_geom_mul_le {u : ZMod b} (N : ℕ) :
    ‖∑ k ∈ range N, eb (u * (k : ZMod b))‖ * (4 * (mdist u : ℝ) / b) ≤ 2 := by
  set ζ := eb u
  have hk : ∀ k : ℕ, eb (u * (k : ZMod b)) = ζ ^ k := fun k => by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]
  simp_rw [hk]
  have hg := geom_sum_mul ζ N
  have hζ : ‖ζ‖ = 1 := norm_eb u
  calc ‖∑ i ∈ range N, ζ ^ i‖ * (4 * (mdist u : ℝ) / b)
      ≤ ‖∑ i ∈ range N, ζ ^ i‖ * ‖ζ - 1‖ :=
        mul_le_mul_of_nonneg_left (norm_eb_sub_one u) (norm_nonneg _)
    _ = ‖ζ ^ N - 1‖ := by rw [← norm_mul, hg]
    _ ≤ ‖ζ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hζ]; norm_num

lemma sum_inv_val_le :
    ∑ u ∈ (univ : Finset (ZMod b)).erase 0, (1 / (u.val : ℝ)) ≤ 1 + Real.log b := by
  have hb1 := hb.out.one_lt
  have e : ∑ u ∈ (univ : Finset (ZMod b)).erase 0, (1 / (u.val : ℝ)) =
      ∑ t ∈ Icc 1 (b - 1), (1 / (t : ℝ)) := by
    refine Finset.sum_bij' (fun u _ => u.val) (fun t _ => (t : ZMod b)) (fun u hu => ?_)
      (fun t ht => ?_) (fun u _ => ZMod.natCast_zmod_val u) (fun t ht => ?_) (fun u _ => rfl)
    · have h1 : u.val ≠ 0 := by rw [Ne, ZMod.val_eq_zero]; exact (mem_erase.1 hu).1
      have := ZMod.val_lt u
      rw [mem_Icc]; omega
    · rw [mem_Icc] at ht
      rw [mem_erase]
      refine ⟨fun h => ?_, mem_univ _⟩
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
      omega
    · rw [mem_Icc] at ht
      exact ZMod.val_natCast_of_lt (by omega)
  rw [e]
  have hh := harmonic_le_one_add_log (b - 1)
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  have hl : Real.log ((b - 1 : ℕ) : ℝ) ≤ Real.log b :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < b - 1))
      (by exact_mod_cast Nat.sub_le b 1)
  simp only [one_div]
  linarith

/-- **The sum over all frequencies of an interval transform.** -/
lemma sum_norm_geom_le (N : ℕ) (hN : N ≤ b) :
    ∑ u : ZMod b, ‖∑ k ∈ range N, eb (u * (k : ZMod b))‖ ≤ b * (2 + Real.log b) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.out.pos
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod b))]
  have h0 : ‖∑ k ∈ range N, eb ((0 : ZMod b) * (k : ZMod b))‖ ≤ b := by
    simp only [zero_mul, AddChar.map_zero_eq_one, sum_const, card_range, nsmul_eq_mul, mul_one,
      Complex.norm_natCast]
    exact_mod_cast hN
  have hterm : ∀ u ∈ (univ : Finset (ZMod b)).erase 0,
      ‖∑ k ∈ range N, eb (u * (k : ZMod b))‖ ≤ b / 2 * (1 / (u.val : ℝ) + 1 / ((-u).val : ℝ)) := by
    intro u hu
    have hu0 := (mem_erase.1 hu).1
    have hm := mdist_pos hu0
    have hm' : (0 : ℝ) < mdist u := by exact_mod_cast hm
    have hg := norm_geom_mul_le (u := u) N
    have hle : ‖∑ k ∈ range N, eb (u * (k : ZMod b))‖ ≤ b / (2 * mdist u) := by
      rw [le_div_iff₀ (by positivity)]
      have : ‖∑ k ∈ range N, eb (u * (k : ZMod b))‖ * (4 * (mdist u : ℝ) / b) * (b / 2) ≤ 2 * (b / 2) :=
        mul_le_mul_of_nonneg_right hg (by positivity)
      have e : ‖∑ k ∈ range N, eb (u * (k : ZMod b))‖ * (4 * (mdist u : ℝ) / b) * (b / 2) =
          ‖∑ k ∈ range N, eb (u * (k : ZMod b))‖ * (2 * mdist u) := by field_simp; ring
      linarith
    refine hle.trans ?_
    have hneg : (-u).val = b - u.val := by rw [ZMod.neg_val]; simp [hu0]
    have hv1 : 1 ≤ u.val := by
      have : u.val ≠ 0 := by rw [Ne, ZMod.val_eq_zero]; exact hu0
      omega
    have hv2 := ZMod.val_lt u
    rw [hneg]
    have hmin : (mdist u : ℝ) = min (u.val : ℝ) ((b - u.val : ℕ) : ℝ) := by
      unfold mdist; push_cast [Nat.cast_min]; rfl
    have hpos1 : (0 : ℝ) < u.val := by exact_mod_cast hv1
    have hpos2 : (0 : ℝ) < ((b - u.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - u.val)
    rw [div_le_iff₀ (by positivity)]
    rw [hmin]
    rcases min_choice (u.val : ℝ) ((b - u.val : ℕ) : ℝ) with h | h <;> rw [h]
    · have : (b : ℝ) / 2 * (1 / (u.val : ℝ)) * (2 * u.val) = b := by field_simp
      have h3 : 0 ≤ (b : ℝ) / 2 * (1 / ((b - u.val : ℕ) : ℝ)) * (2 * u.val) := by positivity
      nlinarith
    · have : (b : ℝ) / 2 * (1 / ((b - u.val : ℕ) : ℝ)) * (2 * ((b - u.val : ℕ) : ℝ)) = b := by
        field_simp
      have h3 : 0 ≤ (b : ℝ) / 2 * (1 / (u.val : ℝ)) * (2 * ((b - u.val : ℕ) : ℝ)) := by positivity
      nlinarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hneg : ∑ u ∈ (univ : Finset (ZMod b)).erase 0, (1 / ((-u).val : ℝ)) =
      ∑ u ∈ (univ : Finset (ZMod b)).erase 0, (1 / (u.val : ℝ)) := by
    refine Finset.sum_nbij' (fun u => -u) (fun u => -u) (fun u hu => ?_) (fun u hu => ?_)
      (fun u _ => neg_neg u) (fun u _ => neg_neg u) (fun u _ => rfl)
    · simp only [mem_erase, mem_univ, and_true] at hu ⊢; exact neg_ne_zero.2 hu
    · simp only [mem_erase, mem_univ, and_true] at hu ⊢; exact neg_ne_zero.2 hu
  rw [hneg] at hsum
  have hs := sum_inv_val_le (b := b)
  have : (b : ℝ) / 2 * ((1 + Real.log b) + (1 + Real.log b)) = b * (1 + Real.log b) := by ring
  nlinarith

/-- `b^{3/4}`. -/
noncomputable def b34 (b : ℕ) : ℝ := (b : ℝ) ^ ((3 : ℝ) / 4)

omit hb in
lemma b34_pow_four : b34 b ^ 4 = (b : ℝ) ^ 3 := by
  unfold b34
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

lemma one_le_b34 : 1 ≤ b34 b := by
  unfold b34
  exact Real.one_le_rpow (by exact_mod_cast hb.out.one_lt.le) (by norm_num)

/-- **The complete sum** is a Kloosterman sum after the substitution `y = α z + β`. -/
lemma norm_complete_le (α β u w : ZMod b) (hα : α ≠ 0) (hw : w ≠ 0) :
    ‖∑ z : ZMod b, eb (u * z + w * (α * z + β)⁻¹)‖ ≤ 3 * b34 b := by
  have e1 : ∑ z : ZMod b, eb (u * z + w * (α * z + β)⁻¹) =
      ∑ y : ZMod b, eb (u * (α⁻¹ * (y - β)) + w * y⁻¹) := by
    refine Fintype.sum_bijective (fun z => α * z + β) ?_ _ _ (fun z => ?_)
    · refine ⟨fun z z' h => ?_, fun y => ⟨α⁻¹ * (y - β), ?_⟩⟩
      · simp only at h
        have := add_right_cancel h
        exact mul_left_cancel₀ hα this
      · simp only; field_simp; ring
    · congr 2
      field_simp; ring
  have e2 : ∑ y : ZMod b, eb (u * (α⁻¹ * (y - β)) + w * y⁻¹) =
      eb (-(u * α⁻¹ * β)) * (1 + kl b (u * α⁻¹) w) := by
    rw [kl, mul_add, mul_one, Finset.mul_sum]
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod b))]
    congr 1
    · simp only [inv_zero, mul_zero, add_zero, zero_sub]; congr 1; ring
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
  rw [e1, e2, norm_mul, norm_eb, one_mul]
  have h1 := one_le_b34 (b := b)
  by_cases hu : u * α⁻¹ = 0
  · rw [hu, kl_zero_left hw]; simp; linarith
  · have hk := kloosterman_bound hu w
    have hk2 : ‖kl b (u * α⁻¹) w‖ ≤ 2 * b34 b := by
      have h4 : ‖kl b (u * α⁻¹) w‖ ^ 4 ≤ (2 * b34 b) ^ 4 := by
        rw [mul_pow, b34_pow_four]
        have : (0 : ℝ) ≤ (b : ℝ) ^ 3 := by positivity
        linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) (by norm_num)).1 h4
    calc ‖1 + kl b (u * α⁻¹) w‖ ≤ ‖(1 : ℂ)‖ + ‖kl b (u * α⁻¹) w‖ := norm_add_le _ _
      _ ≤ 3 * b34 b := by rw [norm_one]; linarith

/-- **The incomplete sum over an interval.** -/
lemma norm_incomplete_le (α β w : ZMod b) (hα : α ≠ 0) (hw : w ≠ 0) (N : ℕ) (hN : N ≤ b) :
    ‖∑ k ∈ range N, eb (w * (α * (k : ZMod b) + β)⁻¹)‖ ≤ 3 * (2 + Real.log b) * b34 b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.out.pos
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.out.ne_zero
  set f : ZMod b → ℂ := fun z => eb (w * (α * z + β)⁻¹)
  -- completion
  have key : ∑ k ∈ range N, f k =
      (1 / (b : ℂ)) * ∑ u : ZMod b, (∑ k ∈ range N, eb ((-u) * (k : ZMod b))) *
        ∑ z : ZMod b, eb (u * z + w * (α * z + β)⁻¹) := by
    have h1 : ∀ u : ZMod b, (∑ k ∈ range N, eb ((-u) * (k : ZMod b))) *
        ∑ z : ZMod b, eb (u * z + w * (α * z + β)⁻¹) =
        ∑ k ∈ range N, ∑ z : ZMod b, f z * eb (u * (z - (k : ZMod b))) := by
      intro u
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [f]
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    have h2 : ∀ z : ZMod b, ∑ u : ZMod b, f z * eb (u * (z - (k : ZMod b))) =
        if z = k then (b : ℂ) * f k else 0 := by
      intro z
      rw [← Finset.mul_sum, sum_eb_mul]
      by_cases h : z = k
      · subst h; simp [mul_comm]
      · simp [sub_eq_zero, h]
    simp_rw [h2]
    rw [Finset.sum_ite_eq' univ (k : ZMod b)]
    simp only [mem_univ, ↓reduceIte]
    field_simp
  rw [key, norm_mul]
  have hb1 : ‖(1 / (b : ℂ))‖ = 1 / b := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hb1]
  have hs : ‖∑ u : ZMod b, (∑ k ∈ range N, eb ((-u) * (k : ZMod b))) *
      ∑ z : ZMod b, eb (u * z + w * (α * z + β)⁻¹)‖ ≤
      ∑ u : ZMod b, ‖∑ k ∈ range N, eb ((-u) * (k : ZMod b))‖ * (3 * b34 b) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_complete_le α β u w hα hw) (norm_nonneg _)
  have hneg : ∑ u : ZMod b, ‖∑ k ∈ range N, eb ((-u) * (k : ZMod b))‖ =
      ∑ u : ZMod b, ‖∑ k ∈ range N, eb (u * (k : ZMod b))‖ :=
    Fintype.sum_bijective (fun u => -u) (neg_bijective (G := ZMod b)) _ _ (fun u => rfl)
  rw [← Finset.sum_mul, hneg] at hs
  have hg := sum_norm_geom_le (b := b) N hN
  have h3 := one_le_b34 (b := b)
  calc 1 / (b : ℝ) * ‖_‖ ≤ 1 / b * ((∑ u : ZMod b, ‖∑ k ∈ range N, eb (u * (k : ZMod b))‖) * (3 * b34 b)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ 1 / b * ((b * (2 + Real.log b)) * (3 * b34 b)) := by gcongr
    _ = 3 * (2 + Real.log b) * b34 b := by field_simp

/-- **Inverses in short intervals.** For `α, μ ≠ 0` and `N, N' ≤ b`, at most
`N N' / b + 3 (2 + log b)² b^{3/4}` of the `k < N` have `μ (α k + β)⁻¹` in
`{y₀ + j : j < N'}`. -/
theorem card_inv_interval_le (α β μ y₀ : ZMod b) (hα : α ≠ 0) (hμ : μ ≠ 0) (N N' : ℕ)
    (hN : N ≤ b) (hN' : N' ≤ b) :
    (((range N).filter fun k : ℕ => ∃ j < N', μ * (α * (k : ZMod b) + β)⁻¹ = y₀ + (j : ZMod b)).card : ℝ) ≤
      N * N' / b + 3 * (2 + Real.log b) ^ 2 * b34 b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.out.pos
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.out.ne_zero
  set g : ℕ → ZMod b := fun k => μ * (α * (k : ZMod b) + β)⁻¹
  -- the count with multiplicity
  set C : ℕ := ∑ k ∈ range N, ∑ j ∈ range N', if g k = y₀ + (j : ZMod b) then 1 else 0 with hCd
  have hcard : ((range N).filter fun k : ℕ => ∃ j < N', g k = y₀ + (j : ZMod b)).card ≤ C := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with h
    · obtain ⟨j, hj, hjk⟩ := h
      exact Finset.single_le_sum (f := fun j : ℕ => if g k = y₀ + (j : ZMod b) then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_range.2 hj) |>.trans' (by simp [hjk])
    · exact Nat.zero_le _
  -- the Fourier expansion of the count
  have hC : (C : ℂ) = (N : ℂ) * N' / b + (1 / (b : ℂ)) *
      ∑ v ∈ (univ : Finset (ZMod b)).erase 0,
        (∑ j ∈ range N', eb (-(v * (y₀ + (j : ZMod b))))) * ∑ k ∈ range N, eb (v * g k) := by
    have hind : ∀ x y : ZMod b, (if x = y then (1 : ℂ) else 0) =
        (1 / (b : ℂ)) * ∑ v : ZMod b, eb (v * (x - y)) := by
      intro x y
      rw [sum_eb_mul]
      by_cases h : x = y
      · simp [h, hbC]
      · simp [sub_eq_zero, h]
    have e1 : (C : ℂ) = (1 / (b : ℂ)) * ∑ v : ZMod b,
        (∑ j ∈ range N', eb (-(v * (y₀ + (j : ZMod b))))) * ∑ k ∈ range N, eb (v * g k) := by
      rw [hCd]
      push_cast
      simp_rw [hind, ← Finset.mul_sum]
      congr 1
      calc ∑ k ∈ range N, ∑ j ∈ range N', ∑ v : ZMod b, eb (v * (g k - (y₀ + (j : ZMod b))))
          = ∑ j ∈ range N', ∑ k ∈ range N, ∑ v : ZMod b, eb (v * (g k - (y₀ + (j : ZMod b)))) :=
            Finset.sum_comm
        _ = ∑ j ∈ range N', ∑ v : ZMod b, ∑ k ∈ range N, eb (v * (g k - (y₀ + (j : ZMod b)))) :=
            Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ v : ZMod b, ∑ j ∈ range N', ∑ k ∈ range N, eb (v * (g k - (y₀ + (j : ZMod b)))) :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [e1, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod b)), mul_add]
    congr 1
    simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, sum_const, card_range, nsmul_eq_mul,
      mul_one]
    field_simp
  -- bounding the error
  have hJ : ∀ v : ZMod b, ‖∑ j ∈ range N', eb (-(v * (y₀ + (j : ZMod b))))‖ =
      ‖∑ j ∈ range N', eb ((-v) * (j : ZMod b))‖ := by
    intro v
    have : ∑ j ∈ range N', eb (-(v * (y₀ + (j : ZMod b)))) =
        eb (-(v * y₀)) * ∑ j ∈ range N', eb ((-v) * (j : ZMod b)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    rw [this, norm_mul, norm_eb, one_mul]
  have hK : ∀ v ∈ (univ : Finset (ZMod b)).erase 0,
      ‖∑ k ∈ range N, eb (v * g k)‖ ≤ 3 * (2 + Real.log b) * b34 b := by
    intro v hv
    have hv0 := (mem_erase.1 hv).1
    have : ∑ k ∈ range N, eb (v * g k) = ∑ k ∈ range N, eb ((v * μ) * (α * (k : ZMod b) + β)⁻¹) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [g]; congr 1; ring
    rw [this]
    exact norm_incomplete_le α β (v * μ) hα (mul_ne_zero hv0 hμ) N hN
  have hpos : 0 ≤ 3 * (2 + Real.log b) * b34 b := by
    have := one_le_b34 (b := b)
    have hl : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb.out.one_lt.le)
    positivity
  have herr : ‖∑ v ∈ (univ : Finset (ZMod b)).erase 0,
      (∑ j ∈ range N', eb (-(v * (y₀ + (j : ZMod b))))) * ∑ k ∈ range N, eb (v * g k)‖ ≤
      (b * (2 + Real.log b)) * (3 * (2 + Real.log b) * b34 b) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ v ∈ (univ : Finset (ZMod b)).erase 0,
          ‖(∑ j ∈ range N', eb (-(v * (y₀ + (j : ZMod b))))) * ∑ k ∈ range N, eb (v * g k)‖
        ≤ ∑ v ∈ (univ : Finset (ZMod b)).erase 0,
            ‖∑ j ∈ range N', eb ((-v) * (j : ZMod b))‖ * (3 * (2 + Real.log b) * b34 b) := by
          refine Finset.sum_le_sum fun v hv => ?_
          rw [norm_mul, hJ]
          exact mul_le_mul_of_nonneg_left (hK v hv) (norm_nonneg _)
      _ ≤ ∑ v : ZMod b, ‖∑ j ∈ range N', eb ((-v) * (j : ZMod b))‖ * (3 * (2 + Real.log b) * b34 b) :=
          Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
            mul_nonneg (norm_nonneg _) hpos
      _ = (∑ v : ZMod b, ‖∑ j ∈ range N', eb (v * (j : ZMod b))‖) * (3 * (2 + Real.log b) * b34 b) := by
          rw [← Finset.sum_mul]
          congr 1
          exact Fintype.sum_bijective (fun u => -u) (neg_bijective (G := ZMod b)) _ _ (fun u => rfl)
      _ ≤ _ := by
          have := one_le_b34 (b := b)
          have hl : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb.out.one_lt.le)
          gcongr
          exact sum_norm_geom_le N' hN'
  have hCre : (C : ℝ) ≤ N * N' / b + 1 / b * ((b * (2 + Real.log b)) *
      (3 * (2 + Real.log b) * b34 b)) := by
    have h1 : ((C : ℂ) - (N : ℂ) * N' / b) = (1 / (b : ℂ)) *
        ∑ v ∈ (univ : Finset (ZMod b)).erase 0,
          (∑ j ∈ range N', eb (-(v * (y₀ + (j : ZMod b))))) * ∑ k ∈ range N, eb (v * g k) := by
      rw [hC]; ring
    have h2 : ‖((C : ℂ) - (N : ℂ) * N' / b)‖ ≤ 1 / b * ((b * (2 + Real.log b)) *
        (3 * (2 + Real.log b) * b34 b)) := by
      rw [h1, norm_mul, norm_div, norm_one, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left herr (by positivity)
    have h3 : ((C : ℂ) - (N : ℂ) * N' / b) = (((C : ℝ) - N * N' / b : ℝ) : ℂ) := by push_cast; ring
    rw [h3, Complex.norm_real, Real.norm_eq_abs] at h2
    linarith [le_abs_self ((C : ℝ) - N * N' / b)]
  have hfin : 1 / (b : ℝ) * ((b * (2 + Real.log b)) * (3 * (2 + Real.log b) * b34 b)) =
      3 * (2 + Real.log b) ^ 2 * b34 b := by field_simp
  rw [hfin] at hCre
  exact (Nat.cast_le.2 hcard).trans hCre

end CillerueloQuasiSidon
