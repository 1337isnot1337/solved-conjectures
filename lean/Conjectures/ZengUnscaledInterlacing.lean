import Conjectures.ZengUnscaledSeparation

/-!
# Jiang Zeng's unscaled interlacing question

Equation (1.3) and closing Question 1 in arXiv:2610.28691v2.
The strict factor q² follows by removing the constant coefficient
and applying a forward dilation. There is no degree-dependent change
to the variable in the final two rows.
-/

open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace ZengUnscaled


variable {q c : ℝ} {n : ℕ} {r s : ℕ → ℝ}

private theorem lower_bound (h0 : 0 < q) (h1 : q < 1) (hc : 0 < c) (hc' : c < 1)
    (hr : Roots q n (row q c n) r) (hs : Roots q (n+1) (row q c (n+1)) s) :
    ∀ i < n, s i < r i := by
  let d := weight q c (n+1)
  let e (k : ℕ) := (1-q^(n+1-k)) * d k
  have he : Positive n e := by
    intro k hk
    exact mul_pos (by rw [show n+1-k = n-k+1 by omega]; exact one_minus_pow h0 h1 _)
      (positive h0 h1 hc' _ k (by omega))
  obtain ⟨v, hv, hv'⟩ := hs.backward h0 h1 (Nat.le_succ n) le_rfl he.start (series_degree n e)
    he.far (pow_pos h0 (n+1)) (trim_identity n d h0)
  have hp := positive h0 h1 hc' n
  have hx (x : ℝ) : row q c n x = series n e x - c*q^n * series n e (x/q) := by
    rw [← backward_identity n e h0 c]
    unfold row series e d
    apply Finset.sum_congr rfl
    intro k hk
    dsimp only
    rw [vert h0 h1 hc' (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  obtain ⟨w, hw, hw'⟩ := hv.backward h0 h1 le_rfl (Nat.le_succ n) hp.start (series_degree _ _)
    hp.far (mul_pos hc (pow_pos h0 n)) hx
  intro i hi
  rw [hr.unique hw h1.le i hi]
  exact (hv' i hi).trans (hw' i hi)

private theorem upper_bound (h0 : 0 < q) (h1 : q < 1) (hc : 0 < c) (hc' : c < 1)
    (hr : Roots q n (row q c n) r) (hs : Roots q (n+1) (row q c (n+1)) s) :
    ∀ i < n, r i < q^2 * s (i+1) := by
  let d := weight q c (n+1)
  let e (k : ℕ) := (1-q^(k+1)) * d (k+1)
  have he : Positive n e := fun k hk =>
    mul_pos (one_minus_pow h0 h1 _) (positive h0 h1 hc' _ _ (Nat.succ_le_succ hk))
  obtain ⟨v, hv, hv'⟩ := hs.shift h0 h1 he.start (series_degree _ _) (shift_identity n d q)
  let a (k : ℕ) := (1-c*q^k) * e k
  have ha : Positive n a := fun k hk => mul_pos (one_minus h0 h1 hc' k) (he k hk)
  obtain ⟨l, u, hb, hu⟩ := hv.forward h0 h1 le_rfl (Nat.le_succ _) ha.start ha.far
    (fun _ => c) (fun _ _ => hc) zero_lt_one
    (fun x => by rw [one_mul]; exact forward_identity n e q c x)
  obtain ⟨w, hw, hw'⟩ := hb.realize h0 h1 (series_degree _ _) ha.start
  have heq : series n a = (fun x => row q c n (q^2*x)) := by
    ext x
    unfold row series a e d
    apply Finset.sum_congr rfl
    intro k _
    rw [diag h0 h1 hc', ← mul_neg, mul_pow]
    ring
  rw [heq] at hw
  intro i hi
  have hq := pow_pos h0 2
  have hlt := (hw' i hi).2
  rw [hu i hi, hw.unique (hr.dilate hq) h1.le i hi] at hlt
  exact ((div_lt_iff₀ hq).mp (hlt.trans (hv' i hi))).trans_eq (mul_comm _ _)

/-- The original row evaluated at t, with the two q-Pochhammer products
absorbed in `denom`. -/
def narayana (q θ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  let c := q^(θ+1)
  ∑ k ∈ Finset.range (n+1),
    q^(k*(k-1)) * denom q c n / (denom q c k * denom q c (n-k)) * t^k

private theorem original {θ : ℝ} (n : ℕ) :
    (fun x => narayana q θ n (-x)) = fun x => denom q (q^(θ+1)) n * row q (q^(θ+1)) n x := by
  ext x
  unfold narayana row series weight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Unscaled strict interlacing. The zero-based arrays list all root
magnitudes. Even successive magnitudes within a row are strictly
q-separated. The result also covers the constant row n = 0. -/
theorem unscaled_interlacing (q θ : ℝ) (h0 : 0 < q) (h1 : q < 1) (ht : -1 < θ) (n : ℕ) :
    ∃ r s : ℕ → ℝ,
      Roots q n (fun x => narayana q θ n (-x)) r ∧
      Roots q (n+1) (fun x => narayana q θ (n+1) (-x)) s ∧
      ∀ i < n, s i < r i ∧ r i < q^2 * s (i+1) ∧ r i < s (i+1) := by
  have hc := Real.rpow_pos_of_pos h0 (θ+1)
  have hc' := Real.rpow_lt_one h0.le h1 (by linarith : 0 < θ+1)
  obtain ⟨r, hr⟩ := separated h0 h1 hc hc' n
  obtain ⟨s, hs⟩ := separated h0 h1 hc hc' (n+1)
  refine ⟨r, s, ?_, ?_, ?_⟩
  · rw [original]
    exact hr.mul (denom_pos h0 h1 hc' _)
  · rw [original]
    exact hs.mul (denom_pos h0 h1 hc' _)
  · intro i hi
    have hu := upper_bound h0 h1 hc hc' hr hs i hi
    exact ⟨lower_bound h0 h1 hc hc' hr hs i hi, hu, hu.trans_le
      (mul_le_of_le_one_left (hs.pos _ (by omega)).le (pow_le_one₀ h0.le h1.le))⟩
end ZengUnscaled
