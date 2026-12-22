import Conjectures.CliqueFreePackingSharpFreedman

/-! Joint concentration for independent group draws and proposal flags.
A group contributes its squared oscillation. A proposal's squared
oscillation is multiplied by its probability of being set. -/

namespace CliqueFreePacking.Sharp
open Finset Real Sampling Drift
open scoped Classical
noncomputable section

variable {A I S : Type} {p : S → ℝ} {q : I → ℝ} {c : A → ℝ} {d : I → ℝ}
    {f : (A → S) × (I → Bool) → ℝ} {t : ℝ}

structure Smooth (c : A → ℝ) (d : I → ℝ) (f : (A → S) × (I → Bool) → ℝ) : Prop where
  group : ∀ ω, Changes c (fun σ => f (σ,ω))
  flag : ∀ σ, Oscillation d (fun ω => f (σ,ω))

theorem Smooth.neg (h : Smooth c d f) : Smooth c d (fun ω => -f ω) := by
  constructor
  · intro ω a σ σ' eq
    rw [neg_sub_neg,abs_sub_comm]
    exact h.group ω a _ _ eq
  intro σ i ω ω' eq
  rw [neg_sub_neg,abs_sub_comm]
  exact h.flag σ i _ _ eq

variable [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    [Fintype S] [Nonempty S]

theorem Smooth.moment (h : Smooth c d f) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (ht : 0 ≤ t) (hc : ∀ a, t*c a ≤ 1) (hd : ∀ i, t*d i ≤ 1) :
    mean (trialLaw p q) (fun ω => exp (t*f ω)) ≤
      exp (t*mean (trialLaw p q) f + t^2*((∑ a, (c a)^2) + ∑ i, q i*(d i)^2)) := by
  let g (σ : A → S) := mean (law q) (fun ω => f (σ,ω))
  have hg : Changes c g := by
    intro a σ σ' eq
    exact mean_change (law_nonneg hq hq') (law_sum q) (fun ω => h.group ω a _ _ eq)
  rw [trialLaw_mean,trialLaw_mean]
  let K := t^2 * ∑ i, q i * (d i)^2
  calc
    _ ≤ mean (groupLaw p) (fun σ => exp (t*g σ + K)) :=
      sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
        (bounded_mgf hq hq' (h.flag σ) ht hd) (groupLaw_nonneg hp _)
    _ = mean (groupLaw p) (fun σ => exp (t*g σ)) * exp K := by
      simp only [mean,exp_add,← mul_assoc,← sum_mul]
    _ ≤ exp (t*mean (groupLaw p) g + t^2*∑ a, (c a)^2) * exp K :=
      mul_le_mul_of_nonneg_right (group_mgf hp hs hg ht hc) (exp_pos _).le
    _ = _ := by rw [← exp_add, mul_add (t^2),← add_assoc]

theorem Smooth.upper (h : Smooth c d f) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (ht : 0 ≤ t) (hc : ∀ a, t*c a ≤ 1) (hd : ∀ i, t*d i ≤ 1) (r : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => mean (trialLaw p q) f + r < f ω), trialLaw p q ω ≤
      exp (t^2*((∑ a, (c a)^2) + ∑ i, q i*(d i)^2) - t*r) := by
  let m := mean (trialLaw p q) f
  let v := (∑ a, (c a)^2) + ∑ i, q i*(d i)^2
  rw [show t^2*v - t*r = t*m + t^2*v - t*(m+r) by ring,
    exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  calc
    _ ≤ ∑ ω ∈ univ.filter (fun ω => m+r < f ω), trialLaw p q ω * exp (t*f ω) := by
      refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
        (trialLaw_nonneg hp hq hq' ω)
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hω).2.le ht
    _ ≤ ∑ ω, trialLaw p q ω * exp (t*f ω) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun ω _ _ => mul_nonneg (trialLaw_nonneg hp hq hq' ω) (exp_pos _).le)
    _ ≤ _ := h.moment hp hs hq hq' ht hc hd

theorem Smooth.tail (h : Smooth c d f) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (ht : 0 ≤ t) (hc : ∀ a, t*c a ≤ 1) (hd : ∀ i, t*d i ≤ 1) (r : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => r < |f ω - mean (trialLaw p q) f|), trialLaw p q ω ≤
      2 * exp (t^2*((∑ a, (c a)^2) + ∑ i, q i*(d i)^2) - t*r) := by
  let g := fun ω => -f ω
  let w := trialLaw (A:=A) p q
  have mg : mean w g = -mean w f := by simp [mean,g]
  let X := univ.filter (fun ω => mean w f + r < f ω)
  let Y := univ.filter (fun ω => mean w g + r < g ω)
  have sub : univ.filter (fun ω => r < |f ω - mean w f|) ⊆ X ∪ Y := by
    intro ω hω
    rcases lt_abs.mp (mem_filter.mp hω).2 with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by linarith only [he]⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [mg]
    unfold g
    linarith only [he]
  have hi : 0 ≤ ∑ ω ∈ X ∩ Y, w ω := sum_nonneg fun ω _ => trialLaw_nonneg hp hq hq' ω
  rw [two_mul]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun ω _ _ => trialLaw_nonneg hp hq hq' ω)).trans ?_
  refine (le_add_of_nonneg_right hi).trans ?_
  rw [sum_union_inter]
  exact add_le_add (h.upper hp hs hq hq' ht hc hd r) (h.neg.upper hp hs hq hq' ht hc hd r)

theorem Smooth.concentration (h : Smooth c d f) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1) {C L r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hc : ∀ a, c a ≤ C) (hd : ∀ i, d i ≤ C) (hl : (∑ a, c a) + ∑ i, q i*d i ≤ L) :
    ∑ ω ∈ univ.filter (fun ω => r < |f ω - mean (trialLaw p q) f|), trialLaw p q ω ≤
      2 * exp (-(r^2/(4*C*(L+r)))) := by
  obtain ⟨s⟩ := ‹Nonempty S›
  have nn (a : A) : 0 ≤ c a := (abs_nonneg _).trans
    (h.group (fun _ => false) a (fun _ => s) (fun _ => s) fun _ _ => rfl)
  have nn' (i : I) : 0 ≤ d i := (abs_nonneg _).trans
    (h.flag (fun _ => s) i (fun _ => false) (fun _ => false) fun _ _ => rfl)
  have pos := (add_nonneg (sum_nonneg fun a _ => nn a)
    (sum_nonneg fun i _ => mul_nonneg (hq i) (nn' i))).trans hl
  have hv : (∑ a, (c a)^2) + (∑ i, q i*(d i)^2) ≤ C*L := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hC.le)
    rw [mul_add,mul_sum,mul_sum]
    apply add_le_add
    · exact sum_le_sum fun a _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hc a) (nn a)
    refine sum_le_sum fun i _ => ?_
    rw [sq,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hd i) (nn' i)) (hq i)
  let t := r/(2*C*(L+r))
  have ht : 0 ≤ t := by unfold t; positivity
  have hc' : t*C ≤ 1 := by
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hC.le pos,mul_pos hC hr]
  have hv' : t*((∑ a, (c a)^2) + ∑ i, q i*(d i)^2) ≤ r/2 := by
    refine (mul_le_mul_of_nonneg_left hv ht).trans ?_
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hC.le (sq_nonneg r)]
  refine (h.tail hp hs hq hq' ht (fun a => (mul_le_mul_of_nonneg_left (hc a) ht).trans hc')
    (fun i => (mul_le_mul_of_nonneg_left (hd i) ht).trans hc') r).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  have he : -(r^2/(4*C*(L+r))) = -(t*r/2) := by
    unfold t
    rw [div_mul_eq_mul_div,div_div,sq r,show 2*C*(L+r)*2 = 4*C*(L+r) by ring]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hv' ht]

end
end CliqueFreePacking.Sharp
