import Conjectures.CliqueFreePackingEntropy

/-!
# Bounded differences for independent proposal and adjustment flags

Integrating out one bit gives an exponential bound with cost pᵢ cᵢ²,
where pᵢ is the success probability and cᵢ bounds changes in the test.
The remaining coordinate bounds are preserved, so the same argument
applies inductively to the conditional mean.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I : Type} [DecidableEq I] {p c : I → ℝ} {t : ℝ} {f : (I → Bool) → ℝ}

/-- Each bit is allowed its own bound on how much changing it can
alter the statistic, uniformly over the other bits. -/
def Oscillation (c : I → ℝ) (f : (I → Bool) → ℝ) : Prop :=
  ∀ i (ω ω' : I → Bool), (∀ j, j ≠ i → ω j = ω' j) → |f ω - f ω'| ≤ c i

private def put (i : I) (b : Bool) (ω : I → Bool) : I → Bool :=
  fun j => if j = i then b else ω j

private def smooth (p : I → ℝ) (i : I) (f : (I → Bool) → ℝ) (ω : I → Bool) :=
  p i * f (put i true ω) + (1-p i)*f (put i false ω)

private theorem put_twice (i : I) (a b : Bool) (ω : I → Bool) :
    put i a (put i b ω) = put i a ω := by
  ext j
  by_cases h : j = i <;> simp [put,h]

private theorem smooth_osc (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (i : I) : Oscillation c (smooth p i f) := by
  intro j ω ω' hagree
  have step (b : Bool) := h j (put i b ω) (put i b ω') (by
    intro a ha
    simp only [put,hagree a ha])
  obtain ⟨a,a'⟩ := abs_le.mp (step true)
  obtain ⟨b,b'⟩ := abs_le.mp (step false)
  have hq := sub_nonneg.mpr (hp' i)
  unfold smooth
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a (hp i),mul_le_mul_of_nonneg_left b hq]
  linarith only [mul_le_mul_of_nonneg_left a' (hp i),mul_le_mul_of_nonneg_left b' hq]

variable [Fintype I]

private theorem double_sum (i : I) (g : (I → Bool) → ℝ) :
    2*(∑ ω, g ω) = ∑ ω, (g (put i true ω) + g (put i false ω)) := by
  let flip := fun ω : I → Bool => put i (!ω i) ω
  have inv (ω) : flip (flip ω) = ω := by
    ext j
    by_cases h : j = i <;> simp [flip,put,h]
  have eq : ∑ ω, g ω = ∑ ω, g (flip ω) := by
    refine sum_bij' (fun ω _ => flip ω) (fun ω _ => flip ω)
      (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
      (fun ω _ => inv ω) (fun ω _ => inv ω) ?_
    intro ω _
    rw [inv]
  rw [two_mul]
  calc
    _ = (∑ ω, g ω) + ∑ ω, g (flip ω) := congrArg ((∑ ω, g ω) + ·) eq
    _ = _ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      have back : put i (ω i) ω = ω := by
        ext j
        by_cases h : j = i <;> simp [put,h]
      unfold flip
      cases h : ω i <;> rw [h] at back <;> simp [back,add_comm]

private theorem law_put (p : I → ℝ) (i : I) (b : Bool) (ω : I → Bool) :
    law p (put i b ω) = (if b then p i else 1 - p i) *
      ∏ j ∈ univ.erase i, (if ω j then p j else 1 - p j) := by
  unfold law
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · simp [put]
  exact prod_congr rfl fun j hj => by simp [put,(mem_erase.mp hj).1]

private theorem mean_smooth (p : I → ℝ) (i : I) (f : (I → Bool) → ℝ) :
    mean (law p) (smooth p i f) = mean (law p) f := by
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  unfold mean
  rw [double_sum i,double_sum i (fun ω => law p ω * f ω)]
  refine sum_congr rfl fun ω _ => ?_
  simp only [law_put,smooth,put_twice,Bool.false_eq_true,↓reduceIte]
  ring

private theorem quadratic {u : ℝ} (hu : |u| ≤ 1) :
    exp u ≤ 1 + u + u^2 := by
  linarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le hu)).2]

private theorem two_point {r a b d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ht : 0 ≤ t) (hd : |a-b| ≤ d) (hsmall : t*d ≤ 1) :
    r*exp (t*a) + (1-r)*exp (t*b) ≤
      exp (t^2*(r*d^2)) * exp (t*(r*a+(1-r)*b)) := by
  let u := t*(a-b)
  let s := t*(r*a+(1-r)*b)
  have hu : |u| ≤ t*d := by
    rw [show u = t*(a-b) from rfl,abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left hd ht
  have hu' := hu.trans hsmall
  have hs := sub_nonneg.mpr hr'
  have left : |(1-r)*u| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hr] : 1-r ≤ 1)).trans hu'
  have right : |-(r*u)| ≤ 1 := by
    rw [abs_neg,abs_mul,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans hu'
  have hvar : (1-r)*u^2 ≤ (t*d)^2 := by
    refine (mul_le_of_le_one_left (sq_nonneg u) (by linarith only [hr] : 1-r ≤ 1)).trans ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have h : r * exp ((1-r)*u) + (1-r)*exp (-(r*u)) ≤ exp (t^2*(r*d^2)) := by
    refine (add_le_add (mul_le_mul_of_nonneg_left (quadratic left) hr)
      (mul_le_mul_of_nonneg_left (quadratic right) hs)).trans ?_
    refine le_trans ?_ (add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left hvar hr]
  have ea : exp (t*a) = exp ((1-r)*u) * exp s := by
    rw [← exp_add]
    unfold u s
    congr 1
    ring
  have eb : exp (t*b) = exp (-(r*u)) * exp s := by
    rw [← exp_add]
    unfold u s
    congr 1
    ring
  rw [ea,eb,← mul_assoc r _ (exp s),← mul_assoc (1-r) _ (exp s),← add_mul]
  exact mul_le_mul_of_nonneg_right h (exp_pos s).le

private theorem smooth_exp (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1) (i : I) :
    mean (law p) (fun ω => exp (t*f ω)) ≤
      exp (t^2*(p i*(c i)^2)) * mean (law p) (fun ω => exp (t*smooth p i f ω)) := by
  rw [← mean_smooth p i (fun ω => exp (t*f ω))]
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun ω _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (law_nonneg hp hp' ω)
  exact two_point (hp i) (hp' i) ht
    (h i (put i true ω) (put i false ω) (fun j hj => by simp [put,hj])) (hs i)

private theorem bits_mgf (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1)
    (S : Finset I) (locality : ∀ ω ω' : I → Bool, (∀ i ∈ S, ω i = ω' i) → f ω = f ω') :
    mean (law p) (fun ω => exp (t*f ω)) ≤
      exp (t*mean (law p) f + t^2*∑ i ∈ S, p i*(c i)^2) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    let a := f (fun _ => false)
    have eq : f = fun _ => a := funext fun ω => locality ω _ (by simp)
    rw [eq]
    simp only [mean,← sum_mul,law_sum,one_mul,sum_empty,mul_zero,add_zero,le_refl]
  | @insert i S hi ih =>
    have loc (ω ω' : I → Bool) (hag : ∀ j ∈ S, ω j = ω' j) :
        smooth p i f ω = smooth p i f ω' := by
      have step (b : Bool) : f (put i b ω) = f (put i b ω') := by
        apply locality
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · simp [put]
        simp only [put,hag j hj]
      unfold smooth
      rw [step,step]
    refine (smooth_exp hp hp' h ht hs i).trans ?_
    have h' := ih (smooth_osc hp hp' h i) loc
    refine (mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans ?_
    rw [mean_smooth,← exp_add,sum_insert hi]
    exact le_of_eq (congrArg exp (by ring))

/-- Exponential moment with the variance bound appropriate for sparse flags. -/
theorem bounded_mgf (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1) :
    mean (law p) (fun ω => exp (t*f ω)) ≤
      exp (t*mean (law p) f + t^2*∑ i, p i*(c i)^2) :=
  bits_mgf hp hp' h ht hs univ fun _ _ ha =>
    congrArg f (funext fun i => ha i (mem_univ i))

/-- A one-sided bound for a deviation greater than r. -/
theorem bounded_upper_tail (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1) (r : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => mean (law p) f + r < f ω), law p ω ≤
      exp (t^2*(∑ i, p i*(c i)^2) - t*r) := by
  let m := mean (law p) f
  rw [show t^2*(∑ i, p i*(c i)^2)-t*r =
    t*m + t^2*(∑ i, p i*(c i)^2) - t*(m+r) by ring,
    exp_sub,le_div_iff₀ (exp_pos _),sum_mul]
  calc
    _ ≤ ∑ ω ∈ univ.filter (fun ω => m+r < f ω), law p ω * exp (t*f ω) := by
      refine sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
        (law_nonneg hp hp' ω)
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hω).2.le ht
    _ ≤ ∑ ω, law p ω * exp (t*f ω) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun ω _ _ => mul_nonneg (law_nonneg hp hp' ω) (exp_pos _).le)
    _ ≤ _ := bounded_mgf hp hp' h ht hs

/-- The two-sided tail, including arbitrary rates equal to zero or one. -/
theorem bounded_tail (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) (ht : 0 ≤ t) (hs : ∀ i, t*c i ≤ 1) (r : ℝ) :
    ∑ ω ∈ univ.filter (fun ω => r < |f ω - mean (law p) f|), law p ω ≤
      2 * exp (t^2*(∑ i, p i*(c i)^2) - t*r) := by
  let g := fun ω => -f ω
  have hg : Oscillation c g := by
    intro i ω ω' ha
    rw [show g ω - g ω' = -(f ω - f ω') by unfold g; ring,abs_neg]
    exact h i ω ω' ha
  have mg : mean (law p) g = -mean (law p) f := by simp [mean,g]
  let A := univ.filter (fun ω => mean (law p) f + r < f ω)
  let B := univ.filter (fun ω => mean (law p) g + r < g ω)
  have sub : univ.filter (fun ω => r < |f ω - mean (law p) f|) ⊆ A ∪ B := by
    intro ω hω
    rcases lt_abs.mp (mem_filter.mp hω).2 with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by linarith only [he]⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [mg]
    unfold g
    linarith only [he]
  have hi : 0 ≤ ∑ ω ∈ A ∩ B, law p ω := sum_nonneg fun ω _ => law_nonneg hp hp' ω
  rw [two_mul]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun ω _ _ => law_nonneg hp hp' ω)).trans ?_
  refine (le_add_of_nonneg_right hi).trans ?_
  rw [sum_union_inter]
  exact add_le_add (bounded_upper_tail hp hp' h ht hs r) (bounded_upper_tail hp hp' hg ht hs r)

/-- Given a maximum oscillation C and a bound S on the probability-weighted
sum of the oscillations, the variance proxy is at most C S. The choice
of exponential parameter here works for both small and large deviations. -/
theorem sparse_tail (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 1)
    (h : Oscillation c f) {C S r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hc : ∀ i, c i ≤ C) (hs : ∑ i, p i * c i ≤ S) :
    ∑ ω ∈ univ.filter (fun ω => r < |f ω - mean (law p) f|), law p ω ≤
      2 * exp (-(r^2 / (4*C*(S+r)))) := by
  have hn (i) : 0 ≤ c i := (abs_nonneg _).trans
    (h i (fun _ => false) (fun _ => false) (fun _ _ => rfl))
  have hS := (sum_nonneg fun i _ => mul_nonneg (hp i) (hn i)).trans hs
  have hv : ∑ i, p i * (c i)^2 ≤ C*S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs hC.le)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sq,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hc i) (hn i)) (hp i)
  let t := r/(2*C*(S+r))
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ (i) : t*c i ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (hc i) ht).trans ?_
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hC.le hS,mul_pos hC hr]
  have h₂ : t*(∑ i, p i * (c i)^2) ≤ r/2 := by
    refine (mul_le_mul_of_nonneg_left hv ht).trans ?_
    unfold t
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hC.le (sq_nonneg r)]
  refine (bounded_tail hp hp' h ht h₁ r).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  have he : -(r^2 / (4*C*(S+r))) = -(t*r/2) := by
    unfold t
    rw [div_mul_eq_mul_div,div_div,sq r,show 2*C*(S+r)*2 = 4*C*(S+r) by ring]
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left h₂ ht]

end
end CliqueFreePacking.Drift
