import Conjectures.ZengUnscaledCoefficients

/-! # Strict separation of unscaled rows

For fixed degree the brackets at c = 0 persist in a neighborhood of zero.
A finite number of parameter shifts therefore suffices for every c in the
source interval. This avoids any passage to a limit of ordered roots.
-/

open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace ZengUnscaled


variable {q c : ℝ} {n : ℕ}

private theorem initial (h0 : 0 < q) (h1 : q < 1) (n : ℕ) :
    ∃ l u, Brackets q n (row q 0 n) l u := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, ?_⟩
    constructor <;> intros <;> omega
  | succ n ih =>
    obtain ⟨l, u, hb⟩ := ih
    have hp := positive h0 h1 (zero_lt_one' ℝ)
    obtain ⟨r, hr, _⟩ := hb.realize h0 h1 (series_degree _ _) (hp n).start
    obtain ⟨v, w, hw, _⟩ := hr.forward h0 h1 (Nat.le_succ n) le_rfl (hp (n+1)).start
      (hp (n+1)).far (fun x => q^n * x) (fun _ hx => mul_pos (pow_pos h0 n) hx)
      (one_minus_pow h0 h1 n) (base_step h0 h1 n)
    exact ⟨v, w, hw⟩

private theorem good_near_zero (h0 : 0 < q) (h1 : q < 1) (n : ℕ) :
    ∀ᶠ c in 𝓝 (0 : ℝ), ∃ r, Roots q n (row q c n) r := by
  obtain ⟨l, u, hb⟩ := initial h0 h1 n
  have he := Brackets.persist (F := fun c => row q c n) hb (row_cont h0 h1 n)
  filter_upwards [he, gt_mem_nhds (zero_lt_one' ℝ)] with c h hc
  obtain ⟨r, hr, _⟩ := h.realize h0 h1 (series_degree _ _) (positive h0 h1 hc n).start
  exact ⟨r, hr⟩

private theorem previous (h0 : 0 < q) (h1 : q < 1) (hc : 0 < c) (hc' : c < 1)
    (h : ∃ r, Roots q n (row q (c*q) n) r) : ∃ r, Roots q n (row q c n) r := by
  obtain ⟨r, hr⟩ := h
  let d := weight q (c*q) n
  let e (k : ℕ) := (1-c*q^k) * d k
  have hsmall := (mul_lt_of_lt_one_right hc h1).trans hc'
  have he : Positive n e :=
    fun k hk => mul_pos (one_minus h0 h1 hc' k) (positive h0 h1 hsmall n k hk)
  obtain ⟨l, u, hb, _⟩ := hr.forward h0 h1 le_rfl (Nat.le_succ _) he.start he.far
    (fun _ => c) (fun _ _ => hc) zero_lt_one
    (fun x => by rw [one_mul]; exact forward_identity n d q c x)
  obtain ⟨s, hs, _⟩ := hb.realize h0 h1 (series_degree n e) he.start
  have hp := positive h0 h1 hc' n
  have ht : 0 < (1-c)^2 := pow_pos (sub_pos.mpr hc') _
  let g (x : ℝ) := (1-c)^2 * row q c n x
  have hg (x) : g x = series n e x - c*q^n * series n e (x/q) := by
    rw [← backward_identity n e h0 c]
    unfold g row series e d
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only
    rw [shift_param h0 h1 hc', mul_assoc]
  have hdeg : DegreeBound n g := by
    obtain ⟨p, hd, hev⟩ := series_degree n (weight q c n)
    refine ⟨C ((1-c)^2) * p, (natDegree_C_mul_le _ _).trans hd, fun x => ?_⟩
    rw [eval_mul, eval_C, hev]
    rfl
  have hfar : Far n g := by
    intro b
    obtain ⟨x, hx, hm⟩ := hp.far b
    exact ⟨x, hx, hm.mul ht⟩
  obtain ⟨v, hv, _⟩ := hs.backward h0 h1 le_rfl (Nat.le_succ n)
    (show 0 < g 0 from mul_pos ht hp.start) hdeg hfar (mul_pos hc (pow_pos h0 n)) hg
  have hu := hv.mul (inv_pos.mpr ht)
  refine ⟨v, ?_⟩
  simpa only [g, inv_mul_cancel_left₀ ht.ne'] using hu

/-- All roots are found in strictly q-separated brackets. -/
theorem separated (h0 : 0 < q) (h1 : q < 1) (hc : 0 < c) (hc' : c < 1) (n : ℕ) :
    ∃ r, Roots q n (row q c n) r := by
  have he : Tendsto (fun k : ℕ => c * q^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul c
  obtain ⟨k, hk⟩ := (he.eventually (good_near_zero h0 h1 n)).exists
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    rw [pow_succ, ← mul_assoc] at hk
    exact ih (previous h0 h1 (mul_pos hc (pow_pos h0 k)) (sub_pos.mp (one_minus h0 h1 hc' k)) hk)
end ZengUnscaled
