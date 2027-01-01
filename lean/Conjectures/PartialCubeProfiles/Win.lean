import Conjectures.PartialCubeProfiles.Low
import Conjectures.PartialCubeProfiles.Comp

/-! # Every interval containing a good block -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The enumerated tests as elements of `Tst`. -/
noncomputable def tj (d j : ℕ) : Tst d := ⟨te d j, te_spec j⟩

/-- The occupation test of an interval containing a block. -/
lemma win_split {φ : Eu d → ℝ} {K H r η : ℝ} (hr : 0 < r) (hK0 : 0 ≤ K) (hK : ∀ x, |φ x| ≤ K) (hH : tsupport φ ⊆ Metric.ball 0 H) (ω : Steps d)
    {t L i N : ℕ} (h1 : i + 1 ≤ t) (h2 : t + L ≤ i + 1 + N) (hp : ¬ PastBad r H η t ω) (hf : ¬ FutBad r H η L (shift t ω)) :
    |(∑ j ∈ Finset.Ioc i (i + N), φ (r⁻¹ • emb (pos ω j - pos ω t))) / r ^ d - occT r 0 (shift t ω) L φ| ≤ 2 * (K * η) := by
  have hrd : 0 < r ^ d := pow_pos hr d
  have hχ : ∀ y, |φ y| ≤ K * indicator (Metric.ball (0 : Eu d) H) 1 y := fun y => by
    by_cases hy : y ∈ Metric.ball (0 : Eu d) H
    · rw [indicator_of_mem hy, Pi.one_apply, mul_one]; exact hK y
    · rw [indicator_of_notMem hy, mul_zero, image_eq_zero_of_notMem_tsupport fun h => hy (hH h), abs_zero]
  have hχ0 : ∀ y, 0 ≤ indicator (Metric.ball (0 : Eu d) H) (1 : Eu d → ℝ) y := fun y => indicator_nonneg (fun _ _ => zero_le_one) _
  set f : ℕ → ℝ := fun j => φ (r⁻¹ • emb (pos ω j - pos ω t)) with hfdef
  have e0 : Finset.Ioc i (i + N) = Finset.Ico (i + 1) (i + 1 + N) := by ext; simp; omega
  have e1 : ∑ j ∈ Finset.Ioc i (i + N), f j = (∑ j ∈ Finset.Ico (i + 1) t, f j) + (∑ j ∈ Finset.Ico t (t + L), f j) +
      ∑ j ∈ Finset.Ico (t + L) (i + 1 + N), f j := by
    rw [e0, Finset.sum_Ico_consecutive _ h1 (by omega), Finset.sum_Ico_consecutive _ (by omega) h2]
  have e2 : (∑ j ∈ Finset.Ico t (t + L), f j) / r ^ d = occT r 0 (shift t ω) L φ := by
    rw [occT, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp only [hfdef, pos_add, add_sub_cancel_left, zero_add]
  have e3 : |∑ j ∈ Finset.Ico (i + 1) t, f j| ≤ K * η * r ^ d := by
    have h3 := not_lt.1 hp
    rw [div_le_iff₀ hrd] at h3
    calc _ ≤ ∑ j ∈ Finset.Ico (i + 1) t, K * indicator (Metric.ball (0 : Eu d) H) 1 (r⁻¹ • emb (pos ω j - pos ω t)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hχ _)
      _ ≤ ∑ j ∈ Finset.range t, K * indicator (Metric.ball (0 : Eu d) H) 1 (r⁻¹ • emb (pos ω j - pos ω t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2) fun j _ _ => mul_nonneg hK0 (hχ0 _)
      _ ≤ K * (η * r ^ d) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h3 hK0
      _ = _ := by ring
  have e4 : |∑ j ∈ Finset.Ico (t + L) (i + 1 + N), f j| ≤ K * η * r ^ d := by
    have h3 := not_lt.1 (not_exists.1 hf (i + 1 + N - (t + L)))
    rw [occT, div_le_iff₀ hrd] at h3
    rw [Finset.sum_Ico_eq_sum_range]
    have e5 : ∀ s, pos ω (t + L + s) - pos ω t = pos (shift t ω) L + pos (shift L (shift t ω)) s := fun s => by
      rw [add_assoc, pos_add, add_sub_cancel_left, pos_add]
    calc _ ≤ ∑ s ∈ Finset.range (i + 1 + N - (t + L)), K * indicator (Metric.ball (0 : Eu d) H) 1 (r⁻¹ • emb (pos (shift t ω) L + pos (shift L (shift t ω)) s)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => by rw [← e5]; exact hχ _)
      _ ≤ K * (η * r ^ d) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h3 hK0
      _ = _ := by ring
  rw [e1, add_div, add_div, e2, show ∀ a b c : ℝ, a + b + c - b = a + c by intros; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos hrd]
  have := (div_le_iff₀ hrd).2 e3
  have := (div_le_iff₀ hrd).2 e4
  linarith

/-- Almost surely every large dyadic horizon has a block such that all intervals containing it have nearly the given profile. -/
theorem block [NeZero d] (hd : 3 ≤ d) {a : ℝ} (ha : a < 1) {b : ℝ≥0∞} (hb : 0 < b) {h : Eu d → ℝ} (hp : Prof h (2 * d * a) b)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ < b ∧ ∀ᵐ ω ∂(W d), ∀ᶠ k in atTop, ∃ t, 1 ≤ t ∧
      t + len d τ (dy d k) ≤ 2 ^ k ∧ ∀ i N, i + 1 ≤ t → t + len d τ (dy d k) ≤ i + 1 + N → ∀ j ≤ m,
        |gam (dy d k) (pos ω t) ω i N (none, tj d j) - prof h (none, tj d j)| ≤ ε := by
  have hd0 := d_pos (d := d)
  have ha0 : 0 ≤ a := by
    have := hp.hom.nonneg; by_contra hcon; push Not at hcon; nlinarith
  let O : Set (Stat d) := ⋂ j ∈ Finset.range (m + 1), {S | |S (none, tj d j) - prof h (none, tj d j)| < ε / 2}
  have hO : IsOpen O := isOpen_biInter_finset fun j _ => isOpen_lt (by fun_prop) continuous_const
  have hh : prof h ∈ O := mem_iInter₂.2 fun j _ => by simpa using hε
  obtain ⟨τ, hτ, hτb, hlow⟩ := fixed_lower hd hb hp hO hh (ξ := (1 - a) / 2) (by linarith)
  refine ⟨τ, hτ, hτb, ?_⟩
  choose K hK0 hK using fun j => bdd_of_supp (te_spec (d := d) j).1 (te_spec j).2
  choose R hR using fun j => (te_spec (d := d) j).2.isCompact.isBounded.subset_ball 0
  set K' := ∑ j ∈ Finset.range (m + 1), K j
  have hK' : ∀ j ≤ m, K j ≤ K' := fun j hj => Finset.single_le_sum (fun j _ => hK0 j) (Finset.mem_range.2 (by omega))
  have hK'0 : 0 ≤ K' := Finset.sum_nonneg fun j _ => hK0 j
  set H := (∑ j ∈ Finset.range (m + 1), |R j|) + 1
  have hH1 : 1 ≤ H := le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hH : ∀ j ≤ m, tsupport (te d j) ⊆ Metric.ball 0 H := fun j hj => (hR j).trans (Metric.ball_subset_ball (by
    have := Finset.single_le_sum (f := fun j => |R j|) (fun j _ => abs_nonneg _) (Finset.mem_range.2 (show j < m + 1 by omega))
    beta_reduce at this
    linarith [le_abs_self (R j)]))
  set η := ε / (4 * (K' + 1))
  have hη : 0 < η := by positivity
  have hηK : 2 * (K' * η) ≤ ε / 2 := by
    have : K' * η ≤ (K' + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    have e : (K' + 1) * η = ε / 4 := by simp only [η]; field_simp
    linarith
  let A : ℝ → Set (Steps d) := fun r => {ω | gam0 r 0 ω (len d τ r) ∈ O}
  have hA : ∀ r, Dep (len d τ r) (· ∈ A r) := fun r ω ω' H => by
    have : ∀ φ, occT r 0 ω (len d τ r) φ = occT r 0 ω' (len d τ r) φ := fun φ => dep_occT r 0 _ φ ω ω' H
    simp only [A, O, mem_ofPred_eq, mem_iInter, gam0, this]
  have hpA : ∀ᶠ r : ℝ in atTop, Real.exp (-((1 + a) / 2 * r ^ (d - 2))) ≤ Pr (A r) := by
    filter_upwards [hlow] with r hr
    rw [show (1 + a) / 2 = a + (1 - a) / 2 by ring]
    refine hr.trans (Pr_mono fun ω hω => hω _ ?_)
    rw [len]; push_cast; linarith [Nat.le_ceil (τ * r ^ d)]
  filter_upwards [scan_low hd (by linarith) (by linarith) hτ A hA hpA hH1 hη] with ω hω
  filter_upwards [hω, (dy_tendsto hd).eventually_gt_atTop 0] with k hk hr
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := hk
  refine ⟨t, h1, h2, fun i N h6 h7 j hj => ?_⟩
  have h8 := win_split hr hK'0 (fun x => (hK j x).trans (hK' j hj)) (hH j hj) ω h6 h7 h4 h5
  have h9 : |occT (dy d k) 0 (shift t ω) (len d τ (dy d k)) (te d j) - prof h (none, tj d j)| < ε / 2 := mem_iInter₂.1 h3 j (Finset.mem_range.2 (by omega))
  exact (abs_sub_le _ _ _).trans ((add_le_add h8 h9.le).trans (by linarith))

end PartialCubeProfiles
