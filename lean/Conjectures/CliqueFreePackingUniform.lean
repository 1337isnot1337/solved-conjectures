import Conjectures.CliqueFreePackingProvisional

/-!
# Uniform bounds for the provisional packing estimates

Only rates of operations touching the first endpoint enter the upper
bounds for the fee and the covariance. This gives estimates for the
whole resource in terms of its old mass, exposure and entropy, with
no factor counting the operations or the boards.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I A Ω : Type} [Fintype A] {H L U Λ μ θ τ p e f : ℝ}

section Rates
variable {d : Adjustment I A} {J : I → Finset A}

private theorem rate_bound (off : ∀ i a, a ∉ J i → d.mult a i = 1)
    (rate : ∀ i, d.drop i + ∑ a ∈ J i, d.rate a ≤ L) (hU : 1 ≤ U)
    (i : I) (g : A → ℝ) (vanish : ∀ a, d.mult a i = 1 → g a = 0)
    (limit : ∀ a, g a ≤ U^2) :
    d.drop i + ∑ a, d.rate a * g a ≤ L * U^2 := by
  have hs : ∑ a ∈ J i, d.rate a * g a = ∑ a, d.rate a * g a :=
    sum_subset (subset_univ _) fun a _ ha => by rw [vanish a (off i a ha),mul_zero]
  rw [← hs]
  calc
    _ ≤ d.drop i * U^2 + ∑ a ∈ J i, d.rate a * U^2 :=
      add_le_add (le_mul_of_one_le_right (d.drop_nonneg i) (one_le_pow₀ hU))
        (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (limit a) (d.rate_nonneg a))
    _ ≤ L * U^2 := by
      rw [← sum_mul,← add_mul]
      exact mul_le_mul_of_nonneg_right (rate i) (sq_nonneg U)

/-- The same constant controls the two first-order coefficients. -/
theorem adjustment_limits (off : ∀ i a, a ∉ J i → d.mult a i = 1)
    (rate : ∀ i, d.drop i + ∑ a ∈ J i, d.rate a ≤ L)
    (upper : ∀ a i, d.mult a i ≤ U) (hU : 1 ≤ U) :
    (∀ i, d.fee i ≤ L*U^2) ∧ (∀ i j, d.cross i j ≤ L*U^2) := by
  have dev (a i) : |d.mult a i - 1| ≤ U := by
    rw [abs_le]
    constructor <;> linarith [d.mult_nonneg a i,upper a i]
  constructor
  · intro i
    apply rate_bound off rate hU i (fun a => charge (d.mult a i))
    · intro a ha
      simp [ha,charge]
    intro a
    refine (charge_upper (d.mult_nonneg a i)).trans ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (dev a i) 2
  intro i j
  refine (le_add_of_nonneg_left (d.drop_nonneg i)).trans ?_
  apply rate_bound off rate hU i (fun a => (d.mult a i - 1)*(d.mult a j - 1))
  · intro a ha
    simp [ha]
  intro a
  refine (le_abs_self _).trans ?_
  rw [abs_mul,sq]
  exact mul_le_mul (dev a i) (dev a j) (abs_nonneg _) (zero_le_one.trans hU)

end Rates

/-- Error per unit of old exposure. -/
def pairLimit (θ τ Λ μ H f : ℝ) :=
  let v := 2*(τ*Λ)^2 + 12*(τ*μ) + 36*θ^2
  pairError (τ*H) (τ*Λ) f v

/-- Error per unit of old mass, in addition to twice θ² times
the old entropy. -/
def feeLimit (θ τ Λ H e : ℝ) :=
  let r := e + 2*(τ*Λ)^2 + 4*θ^2
  r + 2*θ^2*(τ*(H+Λ)+2*θ+r)

private theorem pair_mono {a c v a' c' v' : ℝ}
    (hc : 0 ≤ c) (hv : 0 ≤ v) (hf : 0 ≤ f) (ha : 0 ≤ a')
    (ha' : a ≤ a') (hc' : c ≤ c') (hv' : v ≤ v') :
    pairError a c f v ≤ pairError a' c' f v' :=
  add_le_add (add_le_add_right hv' f)
    (mul_le_mul (add_le_add_left ha' f) (add_le_add hc' hv') (add_nonneg hc hv)
      (add_nonneg ha hf))

private theorem entropy_mono {K x S s fee : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ τ)
    (hS : S ≤ Λ) (hs : 0 ≤ s) (hs' : s ≤ τ*Λ) (hc : fee ≤ H) :
    entropyError K x θ τ S s fee e ≤ x*feeLimit θ τ Λ H e + 2*θ^2*entropy K x := by
  let r := e + 2*(τ*Λ)^2 + 4*θ^2
  have hr : e + 2*s^2 + 4*θ^2 ≤ r := by
    unfold r
    linarith only [pow_le_pow_left₀ hs hs' 2]
  have h : τ*(fee+S)+2*θ+(e+2*s^2+4*θ^2) ≤ τ*(H+Λ)+2*θ+r :=
    add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add hc hS) ht) _) hr
  calc
    _ ≤ x*r + 2*θ^2*(entropy K x + x*(τ*(H+Λ)+2*θ+r)) :=
      add_le_add (mul_le_mul_of_nonneg_left hr hx)
        (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left h hx) _)
          (by positivity))
    _ = _ := by unfold feeLimit r; ring

private theorem pair_scalar {a b c s r t z : ℝ}
    (hτ : 0 ≤ τ) (hf : 0 ≤ f) (hH : 0 ≤ H) (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : z ≤ H)
    (hc : 0 ≤ c) (hc' : c ≤ s) (hs : s ≤ Λ)
    (hr : 0 ≤ r) (hr' : r ≤ τ*μ) (ht : 0 ≤ t) (ht' : t ≤ τ*μ) :
    pairError (τ*(-a-b+z)) (τ*c) f (2*(τ*s)^2 + 4*(r+2*t)+36*θ^2) ≤
      pairLimit θ τ Λ μ H f := by
  unfold pairLimit
  refine pair_mono (mul_nonneg hτ hc) (by positivity) hf (mul_nonneg hτ hH)
    (mul_le_mul_of_nonneg_left (by linarith only [ha,hb,hz]) hτ)
    (mul_le_mul_of_nonneg_left (hc'.trans hs) hτ) ?_
  have hsq := pow_le_pow_left₀ (mul_nonneg hτ (hc.trans hc')) (mul_le_mul_of_nonneg_left hs hτ) 2
  linarith only [hsq,hr',ht']

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V}
    {x q : Cell B k V → ℝ} {d : Adjustment (Cell B k V) A}
    {R : Finset (Cell B k V)} {T : Cell B k V → Finset (Cell B k V)}

structure StepCaps (G : SimpleGraph V) (D : B → Board k V)
    (d : Adjustment (Cell B k V) A) (x : Cell B k V → ℝ) (Λ μ H : ℝ) : Prop where
  weight : ∀ i ∈ support D i.1, x i ≤ μ
  exposure : ∀ i ∈ support D i.1, load (boardNeighbors G D) x i ≤ Λ
  nonneg : 0 ≤ H
  fee : ∀ i, d.fee i ≤ H
  cross : ∀ i j, d.cross i j ≤ H

private theorem common_between {N : I → Finset I} {y : I → ℝ} {i j : I}
    (hx : ∀ a ∈ N i, 0 ≤ y a) :
    0 ≤ common N y i j ∧ common N y i j ≤ load N y i := by
  unfold common load
  exact ⟨sum_nonneg fun a ha => hx a (mem_inter.mp ha).1,
    sum_le_sum_of_subset_of_nonneg inter_subset_left fun a ha _ => hx a ha⟩

private theorem pair_cell {N : I → Finset I} {x q : I → ℝ} {d : Adjustment I A} {i j : I}
    (hτ : 0 ≤ τ) (hf : 0 ≤ f) (hH : 0 ≤ H) (hz : d.cross i j ≤ H)
    (hx : ∀ a ∈ N i, 0 ≤ x a) (hs : load N x i ≤ Λ)
    (hi : 0 ≤ q i) (hi' : q i ≤ τ*μ) (hj : 0 ≤ q j) (hj' : q j ≤ τ*μ) :
    pairRemainder d N x q θ τ f i j ≤ pairLimit θ τ Λ μ H f := by
  obtain ⟨h₀,hc⟩ := common_between (N:=N) (y:=x) (i:=i) (j:=j) hx
  unfold pairRemainder
  exact pair_scalar (θ:=θ) hτ hf hH (d.drop_nonneg i) (d.drop_nonneg j)
    hz h₀ hc hs hi hi' hj hj'

theorem pair_sum_limit (b : ProposalBounds G D x q θ τ) (u : StepCaps G D d x Λ μ H)
    (hu : Other D q θ R T) (hp : 0 ≤ p) (hf : 0 ≤ f) :
    let N := boardNeighbors G D
    p*(∑ i ∈ R, x i * ∑ j ∈ N i, x j * pairRemainder d N x q θ τ f i j) ≤
      (p*∑ i ∈ R, x i * load N x i) * pairLimit θ τ Λ μ H f := by
  intro N
  rw [mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ hp
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hiu,hs,_⟩ := hu i hi
  rw [mul_assoc,load,sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (b.positive i (hs hiu)).le
  have hq (a : Cell B k V) (ha : a ∈ support D a.1) : q a ≤ τ*μ :=
    (b.dom a).trans (mul_le_mul_of_nonneg_left (u.weight a ha) b.tau)
  have h := pair_cell (θ:=θ) (d:=d) (N:=N) (x:=x) (q:=q) (i:=i) (j:=j)
    b.tau hf u.nonneg (u.cross i j) (fun a ha => (b.positive a (neighbor_mem ha)).le)
    (u.exposure i (hs hiu)) (b.q_nonneg i) (hq i (hs hiu)) (b.q_nonneg j)
    (hq j (neighbor_mem hj))
  exact mul_le_mul_of_nonneg_left h (b.positive j (neighbor_mem hj)).le

theorem fee_sum_limit (b : ProposalBounds G D x q θ τ) (u : StepCaps G D d x Λ μ H)
    (hu : Other D q θ R T) (hp : 0 ≤ p) (K e : ℝ) :
    let N := boardNeighbors G D
    p*(∑ i ∈ R, entropyRemainder d N x q K θ τ e i) ≤
      (p*∑ i ∈ R, x i) * feeLimit θ τ Λ H e + 2*θ^2*(p*∑ i ∈ R, entropy K (x i)) := by
  intro N
  have test (i) (hi : i ∈ R) :
      entropyRemainder d N x q K θ τ e i ≤
        x i * feeLimit θ τ Λ H e + 2*θ^2*entropy K (x i) := by
    obtain ⟨hiu,hs,_⟩ := hu i hi
    have hs' := u.exposure i (hs hiu)
    have hq : load N q i ≤ τ*load N x i := by
      unfold load
      rw [mul_sum]
      exact sum_le_sum fun a _ => b.dom a
    exact entropy_mono (b.positive i (hs hiu)).le b.tau hs'
      (sum_nonneg fun a _ => b.q_nonneg a)
      (hq.trans (mul_le_mul_of_nonneg_left hs' b.tau)) (u.fee i)
  have h := sum_le_sum test
  rw [sum_add_distrib,← sum_mul,← mul_sum] at h
  linarith only [mul_le_mul_of_nonneg_left h hp]

variable [Fintype Ω] [DecidableEq B] [DecidableEq V] {w : Ω → ℝ}
    {M : Cell B k V → Ω → ℝ}

/-- One resource step. The remaining probabilistic inputs are the
outcome estimates relative to the means of the provisional tests.
Here g is the constant in the local adjustment inequality. -/
theorem step_from_tests (b : ProposalBounds G D x q θ τ) (u : StepCaps G D d x Λ μ H)
    (hu : Other D q θ R T) (m : Moments d τ e f w M) (hf : 0 ≤ f) (hp : 0 ≤ p)
    (hτ : τ = 2*θ*p) (hΛ : 1+Λ/8 ≤ Λ) {K g W F Y W₁ F₁ e₁ e₂ E : ℝ} (hK : 0 < K)
    (budget : ∀ i ∈ R, d.Budget (boardNeighbors G D) x Λ g i)
    (hW : W = p*∑ i ∈ R, x i)
    (hY : Y = p*∑ i ∈ R, x i * load (boardNeighbors G D) x i)
    (hF : F = Y + p*∑ i ∈ R, entropy K (x i))
    (restore : W₁ ≤ jointMean w (law q) (massTest (boardNeighbors G D) T q x M θ p R) + e₁)
    (realize : F₁ + (Λ/8)*(jointMean w (law q) (massTest (boardNeighbors G D) T q x M θ p R)
        - W₁) ≤ jointMean w (law q) (pairTest G D T q x M θ p R) +
      jointMean w (law q) (entropyTest (boardNeighbors G D) T q x M K θ p R) + e₂)
    (mass_error : 2*θ^2*W + e₁ ≤ E)
    (score_error : Y*pairLimit θ τ Λ μ H f +
      (W*feeLimit θ τ Λ H e + 2*θ^2*(F-Y)) + (Λ/8)*(2*θ^2*W) + e₂ ≤ E) :
    W₁ ≤ W + E ∧
    F₁ + (Λ/8)*(W-W₁) ≤ F + 2*(g+1)*θ*p*Y + 2*θ*W + E := by
  have h₀ : F-Y = p*∑ i ∈ R, entropy K (x i) := by rw [hF,add_sub_cancel_left]
  refine resource_step d (boardNeighbors G D) x R hp b.theta hτ hΛ
    (fun i hi => (b.positive i ((hu i hi).2.1 (hu i hi).1)).le)
    budget hY ?_ ?_ ?_ restore realize mass_error score_error
  · rw [hW]
    exact provisional_mass b hu m hp
  · rw [hY]
    exact (provisional_pairs b hu m hp).trans
      (add_le_add_right (pair_sum_limit b u hu hp hf) _)
  rw [h₀,hW,hY]
  exact (provisional_fees b hu m hp hK).trans
    (add_le_add_right (fee_sum_limit b u hu hp K e) _)

end
end CliqueFreePacking.Drift
