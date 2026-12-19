import Conjectures.CliqueFreePackingJoint
import Conjectures.CliqueFreePackingMoments

/-!
# Provisional resource estimates for the packing step

The adjustment sample z and proposal flags ω are independent. The
resource being tested is omitted from the retention tests, regardless
of whether it survives. The errors below are finite bounds before
concentration, restoration and pruning.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I A Ω : Type} [Fintype A] [Fintype Ω]
    {θ τ p e f : ℝ}

/-- The moments used in the drift calculation. The parameters e and f
are the charge and pair errors, respectively. -/
structure Moments (d : Adjustment I A) (τ e f : ℝ) (w : Ω → ℝ)
    (M : I → Ω → ℝ) : Prop where
  weights : ∀ z, 0 ≤ w z
  total : ∑ z, w z = 1
  nonneg : ∀ i z, 0 ≤ M i z
  first : ∀ i, mean w (M i) = 1-τ*d.drop i
  cost : ∀ i, mean w (fun z => charge (M i z)) ≤ τ*d.fee i + e
  pair : ∀ i j, i ≠ j → |mean w (fun z => M i z * M j z) -
    (1+τ*(-d.drop i - d.drop j + d.cross i j))| ≤ f

theorem adjustment_moments [DecidableEq A] [Fintype I] [DecidableEq I]
    (d : Adjustment I A) (J : I → Finset A) {U L : ℝ}
    (off : ∀ i a, a ∉ J i → d.mult a i = 1) (covered : ∀ a, ∃ i, a ∈ J i)
    (rate : ∀ i, d.drop i + ∑ a ∈ J i, d.rate a ≤ L)
    (upper : ∀ a i, d.mult a i ≤ U) (hU : 1 ≤ U) (hτ : 0 ≤ τ)
    (small : 4*U*(τ*L) ≤ 1) :
    ∃ b : I → ℝ, (∀ i z, d.realized J b i z ≤ 2*U) ∧
      Moments d τ (17*U^2*(τ*L)^2) (44*U^2*(τ*L)^2)
        (law (d.probability τ)) (d.realized J b) := by
  obtain ⟨hw,hw',b,_,hb,hfirst,hcost,hpair⟩ :=
    d.realize J off covered rate upper hU hτ small
  exact ⟨b,fun i z => (hb i z).2,hw,hw',fun i z => (hb i z).1,hfirst,hcost,hpair⟩

section Independent
variable {Ξ : Type} [Fintype Ξ] (w : Ω → ℝ) (v : Ξ → ℝ)

def jointMean (g : Ω → Ξ → ℝ) := mean w fun z => mean v (g z)

theorem joint_factor (a : Ω → ℝ) (b : Ξ → ℝ) :
    jointMean w v (fun z ω => a z * b ω) = mean w a * mean v b := by
  simp only [jointMean,mean,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem joint_weighted (p : ℝ) (x : I → ℝ) (R : Finset I)
    (g : I → Ω → Ξ → ℝ) :
    jointMean w v (fun z ω => p * ∑ i ∈ R, x i * g i z ω) =
      p * ∑ i ∈ R, x i * jointMean w v (g i) := by
  simp only [jointMean,mean,mul_sum]
  simp_rw [sum_comm (s:=(univ : Finset Ξ)) (t:=R)]
  rw [sum_comm (s:=univ) (t:=R)]
  refine sum_congr rfl fun i _ => ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Independent

private theorem mass_product {m r a : ℝ} (hm : 0 ≤ m) (hma : m = 1-a)
    (ha : 0 ≤ a) (hr : 1 ≤ r) (hr' : r ≤ 1+2*θ^2) :
    1-a ≤ m*r ∧ m*r ≤ 1-a+2*θ^2 := by
  have h : m ≤ 1 := by linarith
  constructor
  · linarith only [hma,mul_le_mul_of_nonneg_left hr hm]
  linarith only [hma,mul_le_mul_of_nonneg_left hr' hm,
    mul_le_mul_of_nonneg_right h (sq_nonneg θ)]

/-- The mixed error when the two tests have first-order contributions
a and c, with respective upper errors f and v. -/
def pairError (a c f v : ℝ) := f + v + (a+f)*(c+v)

private theorem pair_product {m r a c v : ℝ} (hm : 0 ≤ m)
    (hm' : |m-(1+a)| ≤ f) (hc : 0 ≤ c) (hv : 0 ≤ v) (hr : r ≤ 1+c+v) :
    m*r ≤ 1+(c+a) + pairError a c f v := by
  have up := (abs_le.mp hm').2
  calc
    _ ≤ m*(1+c+v) := mul_le_mul_of_nonneg_left hr hm
    _ ≤ (1+a+f)*(1+c+v) := mul_le_mul_of_nonneg_right (by linarith only [up]) (by positivity)
    _ = _ := by unfold pairError; ring

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V}


/-- The board assumptions at the start of a step, on the retained
positive support. -/
structure ProposalBounds (G : SimpleGraph V) (D : B → Board k V)
    (x q : (Cell B k V) → ℝ) (θ τ : ℝ) : Prop where
  matching : CoverMatching G D
  positive : ∀ i ∈ support D i.1, 0 < x i
  q_nonneg : ∀ i, 0 ≤ q i
  q_lt : ∀ i, q i < 1
  dom : ∀ i, q i ≤ τ*x i
  row : ∀ i ∈ support D i.1, ∑ a ∈ rowSet D i, q a = θ
  col : ∀ i ∈ support D i.1, ∑ a ∈ colSet D i, q a = θ
  theta : 0 ≤ θ
  small : θ ≤ 1/6
  tau : 0 ≤ τ
  light : ∀ i ∈ support D i.1, τ*load (boardNeighbors G D) x i ≤ 1/2

/-- The other resource of each cell tested on R. -/
def Other (D : B → Board k V) (q : (Cell B k V) → ℝ) (θ : ℝ) (R : Finset (Cell B k V)) (U : (Cell B k V) → Finset (Cell B k V)) :=
  ∀ i ∈ R, i ∈ U i ∧ U i ⊆ support D i.1 ∧ ∑ a ∈ U i, q a = θ

private theorem neighbor_ne {i j : (Cell B k V)} (h : j ∈ boardNeighbors G D i) : i ≠ j :=
  fun he => (mem_filter.mp h).2.2.1 (congrArg Prod.fst he)

variable [DecidableEq B] [DecidableEq V] {x q : (Cell B k V) → ℝ} {d : Adjustment (Cell B k V) A}
    {R : Finset (Cell B k V)} {U : (Cell B k V) → Finset (Cell B k V)} {w : Ω → ℝ} {M : (Cell B k V) → Ω → ℝ}

def massTest (N U : (Cell B k V) → Finset (Cell B k V)) (q x : (Cell B k V) → ℝ) (M : (Cell B k V) → Ω → ℝ)
    (θ p : ℝ) (R : Finset (Cell B k V)) (z : Ω) (ω : (Cell B k V) → Bool) :=
  p * ∑ i ∈ R, x i * (M i z * resourceTest q θ (N i) (U i) ω)

theorem provisional_mass (b : ProposalBounds G D x q θ τ) (hu : Other D q θ R U)
    (m : Moments d τ e f w M) (hp : 0 ≤ p) :
    let N := boardNeighbors G D
    let W := p * ∑ i ∈ R, x i
    let W₀ := jointMean w (law q) (massTest N U q x M θ p R)
    |W₀ - (W - τ*(p*∑ i ∈ R, x i*d.drop i))| ≤ 2*θ^2*W := by
  intro N W W₀
  let T := fun i => mean w (M i) * mean (law q) (resourceTest q θ (N i) (U i))
  have heq : W₀ = p * ∑ i ∈ R, x i * T i := by
    unfold W₀ massTest
    rw [joint_weighted w (law q) p x R
      (fun i z ω => M i z * resourceTest q θ (N i) (U i) ω)]
    simp only [joint_factor,T]
  have test (i) (hi : i ∈ R) :
      x i - τ*(x i*d.drop i) ≤ x i * T i ∧
      x i * T i ≤ x i - τ*(x i*d.drop i) + 2*θ^2*x i := by
    obtain ⟨hiu,hs,hq⟩ := hu i hi
    have h := hs hiu
    have hd := (external G D (closed G D) i.1 i h).mono_right hs
    obtain ⟨hl,hr⟩ := resource_mean b.q_nonneg b.q_lt hd hq (by linarith [b.small])
    obtain ⟨lo,up⟩ := mass_product (show 0 ≤ mean w (M i) from
      sum_nonneg fun z _ => mul_nonneg (m.weights z) (m.nonneg i z)) (m.first i)
      (mul_nonneg b.tau (d.drop_nonneg i)) hl hr
    have hx := (b.positive i h).le
    unfold T N boardNeighbors
    constructor
    · linarith only [mul_le_mul_of_nonneg_left lo hx]
    linarith only [mul_le_mul_of_nonneg_left up hx]
  have lo := sum_le_sum fun i hi => (test i hi).1
  have up := sum_le_sum fun i hi => (test i hi).2
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at lo up
  rw [heq]
  unfold W
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left lo hp,
    mul_le_mul_of_nonneg_left up hp,mul_nonneg hp
      (mul_nonneg (sq_nonneg θ) (sum_nonneg (s:=R) fun i hi =>
        (b.positive i ((hu i hi).2.1 (hu i hi).1)).le))]


section Pairs

def coupled (G : SimpleGraph V) (D : B → Board k V) (U : (Cell B k V) → Finset (Cell B k V)) (q : (Cell B k V) → ℝ)
    (M : (Cell B k V) → Ω → ℝ) (θ : ℝ) (i j : (Cell B k V)) (z : Ω) (ω : (Cell B k V) → Bool) :=
  let N := boardNeighbors G D
  M i z * M j z * (resourceTest q θ (N i) (U i) ω *
    cellTest q θ (N j) (rowSet D j) (colSet D j) ω)

def pairTest (G : SimpleGraph V) (D : B → Board k V) (U : (Cell B k V) → Finset (Cell B k V)) (q x : (Cell B k V) → ℝ)
    (M : (Cell B k V) → Ω → ℝ) (θ p : ℝ) (R : Finset (Cell B k V)) (z : Ω) (ω : (Cell B k V) → Bool) :=
  p * ∑ i ∈ R, x i * ∑ j ∈ boardNeighbors G D i, x j * coupled G D U q M θ i j z ω

def pairRemainder (d : Adjustment I A) (N : I → Finset I) (x q : I → ℝ)
    (θ τ f : ℝ) (i j : I) :=
  pairError (τ*(-d.drop i-d.drop j+d.cross i j)) (τ*common N x i j) f
    (2*(τ*load N x i)^2 + 4*(q i + 2*q j) + 36*θ^2)

private theorem coupled_le (b : ProposalBounds G D x q θ τ) (hu : Other D q θ R U)
    (m : Moments d τ e f w M) {i j : (Cell B k V)} (hi : i ∈ R) (hj : j ∈ boardNeighbors G D i) :
    let N := boardNeighbors G D
    jointMean w (law q) (coupled G D U q M θ i j) ≤
      1 + τ*(common N x i j - d.drop i - d.drop j + d.cross i j) +
      pairRemainder d N x q θ τ f i j := by
  intro N
  obtain ⟨hiu,hs,hq⟩ := hu i hi
  have h := hs hiu
  have hj' := neighbor_mem hj
  have test := (board_joint b.matching h hj hs hiu hq (b.row j hj') (b.col j hj')
    b.q_nonneg b.q_lt b.dom b.theta b.small (b.light i h)).2
  have hc : 0 ≤ τ*common N x i j := by
    unfold common
    rw [mul_sum]
    exact sum_nonneg fun a _ => (b.q_nonneg a).trans (b.dom a)
  have hv : 0 ≤ 2*(τ*load N x i)^2 + 4*(q i + 2*q j) + 36*θ^2 := by
    have h₁ := b.q_nonneg i
    have h₂ := b.q_nonneg j
    positivity
  have hm : 0 ≤ mean w (fun z => M i z * M j z) := sum_nonneg fun z _ =>
    mul_nonneg (m.weights z) (mul_nonneg (m.nonneg i z) (m.nonneg j z))
  unfold coupled
  rw [joint_factor w (law q) (fun z => M i z * M j z) (fun ω =>
    resourceTest q θ (N i) (U i) ω * cellTest q θ (N j) (rowSet D j) (colSet D j) ω)]
  rw [show τ*(common N x i j - d.drop i - d.drop j + d.cross i j) =
    τ*common N x i j + τ*(-d.drop i - d.drop j + d.cross i j) by ring]
  refine pair_product hm (m.pair i j (neighbor_ne hj)) hc hv ?_
  simp only [← add_assoc]
  exact test

private theorem joint_inner {Ξ : Type} [Fintype Ξ] (w : Ω → ℝ) (v : Ξ → ℝ)
    (x : I → ℝ) (R : Finset I) (g : I → Ω → Ξ → ℝ) :
    jointMean w v (fun z ω => ∑ i ∈ R, x i * g i z ω) =
      ∑ i ∈ R, x i * jointMean w v (g i) := by
  simpa only [one_mul] using joint_weighted w v 1 x R g

/-- The pair estimate (5) with a sum of explicit remainders. -/
theorem provisional_pairs (b : ProposalBounds G D x q θ τ) (hu : Other D q θ R U)
    (m : Moments d τ e f w M) (hp : 0 ≤ p) :
    let N := boardNeighbors G D
    let Y := p * ∑ i ∈ R, x i * load N x i
    let Y₀ := jointMean w (law q) (pairTest G D U q x M θ p R)
    Y₀ ≤ Y + τ*(p*∑ i ∈ R, d.pairTerm N x i) +
      p*∑ i ∈ R, x i * ∑ j ∈ N i, x j * pairRemainder d N x q θ τ f i j := by
  intro N Y Y₀
  let T := fun i j => jointMean w (law q) (coupled G D U q M θ i j)
  have heq : Y₀ = p*∑ i ∈ R, x i * ∑ j ∈ N i, x j * T i j := by
    unfold Y₀ pairTest
    rw [joint_weighted w (law q) p x R
      (fun i z ω => ∑ j ∈ N i, x j * coupled G D U q M θ i j z ω)]
    exact congrArg (p * ·) (sum_congr rfl fun i _ =>
      congrArg (x i * ·) (joint_inner w (law q) x (N i) (coupled G D U q M θ i)))
  have test (i) (hi : i ∈ R) :
      x i * (∑ j ∈ N i, x j * T i j) ≤
        x i * load N x i + τ*d.pairTerm N x i +
          x i * ∑ j ∈ N i, x j * pairRemainder d N x q θ τ f i j := by
    have ls := sum_le_sum (s:=N i) fun j hj =>
      mul_le_mul_of_nonneg_left (coupled_le b hu m hi hj) (b.positive j (neighbor_mem hj)).le
    refine (mul_le_mul_of_nonneg_left ls (b.positive i ((hu i hi).2.1 (hu i hi).1)).le).trans ?_
    unfold load Adjustment.pairTerm
    simp only [mul_add,mul_one,sum_add_distrib,mul_sum]
    refine le_of_eq ?_
    congr 1
    congr 1
    unfold N
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  have up := sum_le_sum test
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at up
  rw [heq]
  unfold Y
  linarith only [mul_le_mul_of_nonneg_left up hp]

end Pairs


def entropyTest (N U : I → Finset I) (q x : I → ℝ) (M : I → Ω → ℝ)
    (K θ p : ℝ) (R : Finset I) (z : Ω) (ω : I → Bool) :=
  p * ∑ i ∈ R, (1-θ) * (if quiet (U i) ω ∧ quiet (N i) ω then
    entropy K ((idleMass q (N i) * (1-θ)^2)⁻¹ * (x i * M i z)) else 0)

def entropyRemainder (d : Adjustment I A) (N : I → Finset I) (x q : I → ℝ)
    (K θ τ e : ℝ) (i : I) :=
  entropyError K (x i) θ τ (load N x i) (load N q i) (d.fee i) e

/-- The expected entropy contribution (4) of an entire resource. -/
theorem provisional_fees (b : ProposalBounds G D x q θ τ) (hu : Other D q θ R U)
    (m : Moments d τ e f w M) (hp : 0 ≤ p) {K : ℝ} (hk : 0 < K) :
    let N := boardNeighbors G D
    let W := p*∑ i ∈ R, x i
    let Y := p*∑ i ∈ R, x i * load N x i
    let H₀ := jointMean w (law q) (entropyTest N U q x M K θ p R)
    H₀ ≤ p*(∑ i ∈ R, entropy K (x i)) + τ*Y + 2*θ*W +
      τ*(p*∑ i ∈ R, x i*d.fee i) + p*∑ i ∈ R, entropyRemainder d N x q K θ τ e i := by
  intro N W Y H₀
  let H := fun i => (1-θ) * provisional K θ (x i) w (M i) q (U i) (N i)
  have heq : H₀ = p * ∑ i ∈ R, H i := by
    exact joint_weighted w (law q) p (fun _ => 1-θ) R (fun i z ω =>
      if quiet (U i) ω ∧ quiet (N i) ω then
        entropy K ((idleMass q (N i) * (1-θ)^2)⁻¹ * (x i * M i z)) else 0)
  rw [heq]
  apply resource_entropy d N x H (entropyRemainder d N x q K θ τ e) R hp
  intro i hi
  obtain ⟨hiu,hs,hq⟩ := hu i hi
  have h := hs hiu
  have hd := (external G D (closed G D) i.1 i h).mono_right hs
  have hm : mean w (M i) ≤ 1 := by
    rw [m.first]
    exact sub_le_self _ (mul_nonneg b.tau (d.drop_nonneg i))
  have hload : load N q i ≤ τ*load N x i := by
    unfold load
    rw [mul_sum]
    exact sum_le_sum fun a _ => b.dom a
  exact entropy_first_order hk (b.positive i h) m.weights m.total (m.nonneg i) hm (m.cost i)
    b.q_nonneg (fun a => (b.q_lt a).le) hd.symm hq rfl (by linarith [b.small])
    (hload.trans (b.light i h)) hload

end
end CliqueFreePacking.Drift
