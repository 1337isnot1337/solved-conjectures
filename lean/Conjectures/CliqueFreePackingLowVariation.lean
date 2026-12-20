import Conjectures.CliqueFreePackingWalkGain

/-!
# A walk length with small average row distance

The sum of entropy increments telescopes. An upper bound at the
last step therefore gives one useful kernel at an earlier step,
including when the triangle mass vanishes.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling Filter
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ}
    {l C X Λ : ℝ} {r : ℕ}

theorem log_one_le (hl : 32 ≤ l) : 1 ≤ log l := by
  have e := log_le_log (show (0:ℝ) < 2*2 by norm_num) (show 2*2 ≤ l by linarith)
  rw [log_mul (by norm_num) (by norm_num)] at e
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

theorem triangleTotal_nonneg (hq : ∀ i, 0 < q i) (G : SimpleGraph V) :
    0 ≤ triangleTotal G q :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => term_nonneg hq _ _ _ _

private theorem low_step {R : ℕ} (h : ℕ → ℝ) {b : ℝ} (hl : 0 < l)
    (hr : l ≤ R) (hb : 0 ≤ b) (size : h R - h 0 ≤ b) :
    ∃ n ∈ range R, l*(h (n+1) - h n) ≤ b := by
  have ne : (range R).Nonempty := nonempty_range_iff.mpr
    (Nat.ne_of_gt (by exact_mod_cast hl.trans_le hr))
  refine exists_le_of_sum_le ne ?_
  rw [← mul_sum,sum_range_sub h,sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left size hl.le |>.trans (mul_le_mul_of_nonneg_right hr hb)

theorem Regular.useful (reg : Regular G q l) (hl : 32 ≤ l) (hc : 0 ≤ C)
    (upper : totalEntropy G q (walk G q ⌈l⌉₊) ≤ C*log l*triangleTotal G q) :
    ∃ n < ⌈l⌉₊, Useful G q (walk G q n) C (2*C+4) l := by
  let h n := totalEntropy G q (walk G q n)
  have mono : Monotone h := monotone_nat_of_le_succ reg.increases
  have floor := entropy_floor reg.weight (reg.walk_rows 0) (reg.walk_density 0)
    (show 1 ≤ l by linarith)
  have size : h ⌈l⌉₊ - h 0 ≤ (C+1)*log l*triangleTotal G q := by
    unfold h
    linarith only [floor,upper]
  have p := log_one_le hl
  have hl' : 0 < log l := by linarith
  have nn := triangleTotal_nonneg reg.weight G
  obtain ⟨n,hn,low⟩ := low_step h reg.positive (Nat.le_ceil l) (by positivity) size
  refine ⟨n,mem_range.mp hn,reg.walk_rows n,reg.walk_rev n,reg.walk_density n,
    (mono (mem_range.mp hn).le).trans upper,?_⟩
  have hp := sqrt_pos.mpr reg.positive
  apply le_of_mul_le_mul_left _ hp
  rw [loss,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  unfold h at low
  linarith only [reg.walk_gain n,low,mul_le_mul_of_nonneg_right p nn]

/-- The upper bound in Lemma 3.2, with both sides multiplied by the ordered triangle mass. -/
def WalkBound (r : ℕ) (C X Λ : ℝ) :=
  ∀ {I B : Type} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
    (H : SimpleGraph I) (part : I → B) (w x y : I → ℝ), LevelData H part w x y r Λ →
    ∀ (t : ℤ) (s : Split H w x y t) (l : ℝ), X ≤ l → l ≤ log (8*Λ) → s.size l →
      Thick s.G s.q (1/l) →
      totalEntropy s.G s.q (walk s.G s.q ⌈l⌉₊) ≤ C*log l*triangleTotal s.G s.q

theorem WalkBound.kernels (bound : WalkBound r C X Λ) (hc : 0 ≤ C) :
    Kernels r C (2*C+4) (max 32 X) Λ := by
  intro I B _ _ _ _ H part w x y data t s l hl hl' size thick
  obtain ⟨h32,hx⟩ := max_le_iff.mp hl
  have reg : Regular s.G s.q l := ⟨s.q_pos (fun i => (data.weight i).1),by linarith,thick⟩
  obtain ⟨n,_,useful⟩ := reg.useful h32 hc (bound H part w x y data t s l hx hl' size thick)
  exact ⟨walk s.G s.q n,useful⟩

theorem packing_of_walk_entropy (hc : 0 ≤ C)
    (bound : ∀ᶠ Λ : ℝ in atTop, WalkBound r C X Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℝ in atTop, Packing (r+2) c d :=
  packing_of_kernels (X:=max 32 X) hc (D:=2*C+4) (by positivity)
    (bound.mono fun _ h => h.kernels hc)

end Dual

end
end CliqueFreePacking.Drift
