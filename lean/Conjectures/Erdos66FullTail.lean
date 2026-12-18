module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/FullTail.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Endpoint

/-! The full tail from the two uniform estimates of Sections 6 and 7. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66

def StageGood (c : ℝ) (X : ℕ → ℕ) (A : Set ℕ) (j : ℕ) (ε : ℝ) : Prop :=
  let t := X j
  let u := X (j+1)
  let v := X (j+2)
  let f := memWeight A
  let g := weight c
  ∀ n : ℕ,
    |conv (cut f u v) (cut f u v) n - conv (cut g u v) (cut g u v) n| ≤ ε * log u ∧
    |conv (cut f t u) (cut f u v) n - conv (cut g t u) (cut g u v) n| ≤ ε * log u ∧
    conv (cut f 0 t) (cut f u v) n ≤ ε * log u

theorem memWeight_nonneg (A : Set ℕ) (x : ℕ) : 0 ≤ memWeight A x := by
  unfold memWeight
  split_ifs <;> norm_num

theorem stageGood_mono {c : ℝ} {X : ℕ → ℕ} {A : Set ℕ} {j : ℕ} {ε δ : ℝ}
    (h : StageGood c X A j ε) (he : ε ≤ δ) (hx : 1 ≤ X (j+1)) :
    StageGood c X A j δ := by
  intro n
  have he' := mul_le_mul_of_nonneg_right he (log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X (j+1)))
  exact ⟨(h n).1.trans he', (h n).2.1.trans he', (h n).2.2.trans he'⟩

theorem stageGood_estimate {c : ℝ} {X : ℕ → ℕ} (hX : StrictMono X)
    {A : Set ℕ} {j n : ℕ} {ε : ℝ} (he : 0 ≤ ε) (hn : X (j+1) ≤ n)
    (h : StageGood c X A j ε)
    (hi : conv (cut (weight c) 0 (X j)) (cut (weight c) (X (j+1)) (X (j+2))) n ≤ ε * log n) :
    let t := X j
    let u := X (j+1)
    let v := X (j+2)
    let f := memWeight A
    let g := weight c
    |(conv (cut f u v) (cut f u v) n + 2 * conv (cut f t u) (cut f u v) n +
      2 * conv (cut f 0 t) (cut f u v) n) -
     (conv (cut g u v) (cut g u v) n + 2 * conv (cut g t u) (cut g u v) n +
      2 * conv (cut g 0 t) (cut g u v) n)| ≤ 5 * (ε * log n) := by
  have hlog : ε * log (X (j+1)) ≤ ε * log n := by
    exact mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr
      ((Nat.succ_pos j).trans_le (hX.id_le _))) (by exact_mod_cast hn)) he
  obtain ⟨h₁,h₂,h₃⟩ := h n
  have h₄ := conv_cut_nonneg (memWeight_nonneg A) 0 (X j) (X (j+1)) (X (j+2)) n
  have h₅ := conv_cut_nonneg (weight_nonneg c) 0 (X j) (X (j+1)) (X (j+2)) n
  rw [abs_le] at h₁ h₂
  dsimp only
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,hi,h₄,h₅,hlog]

theorem exists_stage {X : ℕ → ℕ} (hX : StrictMono X)
    {J n : ℕ} (hn : X (J+2) ≤ n) :
    ∃ j ≥ J, X (j+2) ≤ n ∧ n < X (j+3) := by
  have h : ∃ i : ℕ, n < X (i+3) :=
    ⟨n, (show n < n+3 by omega).trans_le (hX.id_le _)⟩
  let j := Nat.find h
  have hj : n < X (j+3) := Nat.find_spec h
  refine ⟨j, ?_, ?_, hj⟩
  · have := hX.lt_iff_lt.mp (hn.trans_lt hj)
    omega
  by_cases hz : j = 0
  · exact (hX.monotone (by omega : j+2 ≤ J+2)).trans hn
  · have hmin : ¬ n < X (j-1+3) := Nat.find_min h (show j-1 < j by omega)
    rwa [show j-1+3 = j+2 by omega, not_lt] at hmin

theorem tail_estimate {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    {A : Set ℕ} {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ j in atTop, StageGood c X A j ε) :
    ∀ᶠ n : ℕ in atTop,
      |conv (memWeight A) (memWeight A) n - ideal c n| ≤ 10 * (ε * log n) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((h.and (hgap 2)).and (ideal_pair_uniform hc hX hgap he))
  filter_upwards [eventually_ge_atTop (X (J+2))] with n hn
  obtain ⟨j,hj,hv,hw⟩ := exists_stage hX hn
  have hu := (hX (Nat.lt_succ_self (j+1))).le
  have ht := (hX (Nat.lt_succ_self j)).le
  obtain ⟨⟨h₁,_⟩,g₁⟩ := hJ j hj
  obtain ⟨⟨h₂,hgap'⟩,g₂⟩ := hJ (j+1) (by omega)
  have half : 2 * X (j+1) ≤ n := (Nat.le_add_right _ 2).trans (hgap'.trans hv)
  have h₃ := stageGood_estimate hX he.le (hu.trans hv) h₁
    (g₁ n (hu.trans hv) _ le_rfl _ _)
  have h₄ := stageGood_estimate hX he.le hv h₂ (g₂ n hv _ le_rfl _ _)
  change |conv (memWeight A) (memWeight A) n - conv (weight c) (weight c) n| ≤ _
  rw [full_tail_identity _ ht hu hv hw half, full_tail_identity (weight c) ht hu hv hw half]
  dsimp only at h₃ h₄
  rw [abs_le] at h₃ h₄ ⊢
  constructor <;> linarith only [h₃.1,h₃.2,h₄.1,h₄.2]

theorem ordered_limit_of_stage_estimates {c : ℝ} (hc : 0 < c) {X : ℕ → ℕ} (hX : StrictMono X)
    (hgap : ∀ C : ℕ, ∀ᶠ j in atTop, C * X j + 2 ≤ X (j+1))
    {A : Set ℕ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, StageGood c X A j ε) :
    Tendsto (fun n : ℕ ↦ (((antidiagonal n).filter
      (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card : ℝ) / log n) atTop (𝓝 c) := by
  have hd : Tendsto (fun n : ℕ ↦ (conv (memWeight A) (memWeight A) n - ideal c n) /
      log n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/20 := by positivity
    filter_upwards [tail_estimate hc hX hgap he' (h _ he'),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn hn'
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    exact hn.trans_lt (by linarith [mul_pos he hn'])
  have h' := hd.add (tendsto_ideal hc)
  rw [zero_add] at h'
  refine h'.congr fun n ↦ ?_
  rw [sub_div, sub_add_cancel, conv_memWeight]

end Erdos66
