module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsApply.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsTrial

/-! Uniform bounds for the unequal-column tests. The square root of
the radix times the sampling density is the scale used in the degree
bound, so the support sizes cancel exactly. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

theorem sample_le {q κ d x a n : ℕ} {A : Tile q} {c E : ℝ}
    (hc : 0 < c) (hs : 1 ≤ A.scale) (hk : 0 < κ) (ha : κ ≤ a)
    (hx : x < q) (hd : d ∣ q) (hn : x+q*a ≤ n) (hE : c * log ((n:ℝ)+2) ≤ E) :
    sample c d A.density (x+q*a) ≤ √(E/κ) / A.scale := by
  have hpos := zero_lt_one.trans_le hs
  have hρ := Tile.density_pos hs
  have hlo := ((in_column hx a).round hd).lower ha
  have hup := (Nat.mul_div_le (x+q*a) d).trans hn
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr A.pos
  rw [le_div_iff₀ hpos, ← A.density_scale, sample, ← mul_assoc, div_mul_cancel₀ _ hρ.ne']
  apply le_sqrt_of_sq_le
  rw [mul_pow, sq_sqrt hq.le, sq]
  exact ((le_div_iff₀ hq).mp (weight_pair_small hc A.pos hk hlo hlo hup hup)).trans
    (div_le_div_of_nonneg_right hE (Nat.cast_nonneg _))

theorem scale_cancel {u P R : ℝ} (h : 0 < u) (hP : 0 ≤ P) {x : ℝ}
    (ht : 2*(P * √x) ≤ exp (-R)) : √x / u * (P*u) ≤ exp (-R) := by
  have h₁ : √x / u * (P*u) = P * √x := by field_simp
  rw [h₁]
  linarith [mul_nonneg hP (sqrt_nonneg x)]

namespace NearData

variable {V : Type*} {q D z r κ : ℕ} {N : NearData V q}
    {S : Finset V} {p : V → ℝ} {L P ε W c : ℝ} {T : Trial}

theorem Sized.bounded (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (hk : 0 < κ) :
    N.map.Bounded (Ico N.a N.b) (Ico N.i N.j) S p
      (√(c*(64*L)/κ) / N.A.scale) (√(c*(64*L)/κ) / N.B.scale) where
  nonneg v hv := (hs.prob v hv).1
  mem_left := hs.mem_left
  mem_right := hs.mem_right
  left_nonneg := div_nonneg (sqrt_nonneg _) N.A.scale_nonneg
  right_nonneg := div_nonneg (sqrt_nonneg _) N.B.scale_nonneg
  left a ha u := by
    obtain ⟨x,hx,hp⟩ := hs.upper_left a ha u
    have hlt := (in_column hx a).2.trans_le (Nat.mul_le_mul_left q (mem_Ico.mp ha).2)
    refine hp.trans (sample_le hc h.data.left hk (h.left.trans (mem_Ico.mp ha).1) hx
      hs.left_dvd hlt.le (h.log_cost hc ?_))
    unfold NearData.width
    omega
  right b hb v := by
    obtain ⟨x,hx,hp⟩ := hs.upper_right b hb v
    have hlt := (in_column hx b).2.trans_le (Nat.mul_le_mul_left q (mem_Ico.mp hb).2)
    refine hp.trans (sample_le hc h.data.right hk (h.right.trans (mem_Ico.mp hb).1) hx
      hs.right_dvd hlt.le (h.log_cost hc ?_))
    unfold NearData.width
    omega

theorem Sized.test_valid (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (ht : T.Valid ε P (c*(64*L)) z κ)
    (e : Bool) {n : ℕ} (hn : n ∈ N.targets) :
    ∃ U, (N.tests e n).Valid S p U T.G T.M T.H T.R T.D := by
  have hk := ht.columns
  have hb := h.bounded hs hc (by omega)
  have hn' : n < N.width := mem_range.mp hn
  have hE := h.log_cost hc (Nat.add_le_add_right hn'.le q)
  have hE' := h.log_cost hc (hn'.le.trans (Nat.le_add_right N.width q))
  have h₀ := h.tol_nonneg
  have hP := zero_le_one.trans h.data.bound
  have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 2 by norm_num))
    (sq_nonneg (1+T.η))
  refine ⟨_, ColumnMaps.test_valid hs.encodes hb h.data.profile h.data.degree h₀ ht.tol
    (Tile.density_pos h.data.left) (Tile.density_pos h.data.right) (N.A.mean_eq N.B) hc hk
    ht.variation ht.round (fun _ ha ↦ h.left.trans (mem_Ico.mp ha).1)
    (fun _ hb ↦ h.right.trans (mem_Ico.mp hb).1) hs.left_dvd hs.right_dvd ht.weight
    ?_ ?_ ?_ (scale_cancel (zero_lt_one.trans_le h.data.right) hP ht.degree)
    (scale_cancel (zero_lt_one.trans_le h.data.left) hP ht.degree) ht.second e⟩
  · exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans ht.total
  · exact (mul_le_mul_of_nonneg_left hmul (by positivity)).trans ht.heavy
  · exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hE' (Nat.cast_nonneg _)) (by positivity)).trans ht.small

theorem Sized.carry_tail (h : N.Sized D L P ε W z r κ) (hs : N.Sampling c S p)
    (hc : 0 < c) (ht : T.Valid ε P (c*(64*L)) z κ) (e : Bool) :
    eventMass S.powerset (bernoulliWeight S p) (fun C ↦ ∃ n ∈ N.targets,
      T.allowance < |(N.tests e n).raw C - (N.tests e n).productMean p (N.tests e n).weight|) ≤
      exp (128*W) * ColumnTest.failure T.G T.M T.R T.D (exp (64*W))
        T.a T.u T.x T.y (T.t+1) T.t :=
  ColumnTest.all_records ht.weight_pos hs.prob (fun _ ↦ h.test_valid hs hc ht e)
    (fun n _ ↦ h.column_count n e) (exp_pos _).le (h.record_count e)
    ht.light_param ht.heavy_param ht.tilt _ _

end NearData
end Erdos66.Digit
