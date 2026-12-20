import Conjectures.CliqueFreePackingExposureCaps

/-!
# Mass and entropy after restoring rejected proposals

The conflicts and adjusted weights are fixed when a resource is
restored. Its contribution is a nonnegative coefficient times one
survival indicator. The entropy coefficient is bounded by comparing
the normalized update to the maximum old weight.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I Ω : Type} {p θ L μ K A : ℝ}

def massCoefficient (N : I → Finset I) (q x : I → ℝ) (M : I → Ω → ℝ)
    (θ p : ℝ) (z : Ω) (ω : I → Bool) (i : I) :=
  p * x i * M i z * conflictFactor q (N i) ω / (1-θ)

def feeCoefficient (N : I → Finset I) (q x : I → ℝ) (M : I → Ω → ℝ)
    (K θ p : ℝ) (z : Ω) (ω : I → Bool) (i : I) :=
  p*(1-θ)*(if quiet (N i) ω then entropy K
    ((idleMass q (N i) * (1-θ)^2)⁻¹ * (x i * M i z)) else 0)

def firstTotal (R : Finset I) (U : I → Finset I) (y : I → ℝ) (test : Finset I → ℝ) :=
  ∑ i ∈ R, y i * test (U i)

private theorem entropy_linear {y : ℝ} (hK : 0 < K) (hA : 0 ≤ A) (hy : 0 ≤ y)
    (h : y ≤ 16*L*μ) (hlog : log (K*(16*L*μ)) ≤ A) :
    entropy K y ≤ y*A := by
  unfold entropy
  split
  · exact mul_nonneg hy hA
  next h₀ =>
    have hy' := (one_div_pos.mpr hK).trans (lt_of_not_ge h₀)
    have hl := (log_le_log (mul_pos hK hy') (mul_le_mul_of_nonneg_left h hK.le)).trans hlog
    linarith only [mul_le_mul_of_nonneg_left hl hy,lt_of_not_ge h₀]

private theorem normalized_bound {x m P : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m ∧ m ≤ 2*L)
    (hP : 1/2 ≤ P) (ht : θ ≤ 1/2) :
    0 ≤ (P*(1-θ)^2)⁻¹ * (x*m) ∧ (P*(1-θ)^2)⁻¹ * (x*m) ≤ 16*L*x := by
  have hθ : 1/2 ≤ 1-θ := by linarith
  have hl : (1/2)*(1/2)^2 ≤ P*(1-θ)^2 := mul_le_mul hP
    (pow_le_pow_left₀ (by norm_num) hθ 2) (by norm_num) (by linarith)
  have hp : 0 < P*(1-θ)^2 := lt_of_lt_of_le (by norm_num) hl
  have hL := hm.1.trans hm.2
  have hL' : 0 ≤ L := by linarith
  refine ⟨mul_nonneg (inv_nonneg.mpr hp.le) (mul_nonneg hx hm.1),?_⟩
  rw [inv_mul_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 16*L*x by positivity),
    mul_le_mul_of_nonneg_left hm.2 hx]

variable {N T : I → Finset I} {R : Finset I} {q x : I → ℝ} {M : I → Ω → ℝ}

theorem mass_range (hp : 0 ≤ p) (ht : θ ≤ 1/2) (hq : ∀ i, 0 ≤ q i)
    (hq' : ∀ i, q i < 1) (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L)
    (z : Ω) (ω : I → Bool) {i : I} (hx : 0 ≤ x i) (hn : ∑ j ∈ N i, q j ≤ 1/2) :
    0 ≤ massCoefficient N q x M θ p z ω i ∧
    massCoefficient N q x M θ p z ω i ≤ 8*L*(p*x i) := by
  have h₀ := mul_nonneg hp hx
  obtain ⟨hc,hc'⟩ := factor_range hq hq' hn ω
  obtain ⟨h₁,h₂⟩ := hm i z
  have hθ : 0 < 1-θ := by linarith
  have hL : 0 ≤ L := by linarith
  unfold massCoefficient
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg h₀ h₁) hc) hθ.le,(div_le_iff₀ hθ).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hc' (mul_nonneg h₀ h₁),
    mul_le_mul_of_nonneg_left h₂ h₀,mul_le_mul_of_nonneg_left ht
      (show 0 ≤ 8*L*(p*x i) by positivity)]

theorem fee_range (hK : 0 < K) (hp : 0 ≤ p) (ht : 0 ≤ θ) (ht' : θ ≤ 1/2)
    (hA : 0 ≤ A) (hlog : log (K*(16*L*μ)) ≤ A)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1) (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L)
    (z : Ω) (ω : I → Bool) {i : I} (hx : 0 ≤ x i) (hx' : x i ≤ μ)
    (hn : ∑ j ∈ N i, q j ≤ 1/2) :
    0 ≤ feeCoefficient N q x M K θ p z ω i ∧
    feeCoefficient N q x M K θ p z ω i ≤ 16*L*A*(p*x i) := by
  have hθ : 0 ≤ 1-θ := by linarith
  have hL : 0 ≤ L := by linarith [(hm i z).1,(hm i z).2]
  have hl := (idle_bounds hq (fun a => (hq' a).le) (N i)).1
  have hP : 1/2 ≤ idleMass q (N i) := by linarith only [hl,hn]
  obtain ⟨hy,hy'⟩ := normalized_bound hx (hm i z) hP ht'
  have h₁ := entropy_nonneg hK hy
  have h₂ := entropy_linear hK hA hy (hy'.trans
    (mul_le_mul_of_nonneg_left hx' (by positivity))) hlog
  unfold feeCoefficient
  split
  · refine ⟨mul_nonneg (mul_nonneg hp hθ) h₁,?_⟩
    have h₃ := mul_le_of_le_one_right hp (sub_le_self 1 ht)
    refine (mul_le_mul h₃ h₂ h₁ hp).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy' hA) hp]
  rw [mul_zero]
  exact ⟨le_rfl,by positivity⟩

theorem entropy_test_eq (N T : I → Finset I) (q x : I → ℝ) (M : I → Ω → ℝ)
    (K θ p : ℝ) (R : Finset I) (z : Ω) (ω : I → Bool) :
    entropyTest N T q x M K θ p R z ω =
      firstTotal R T (feeCoefficient N q x M K θ p z ω) (fun S => clear S ω) := by
  rw [entropyTest,mul_sum,firstTotal]
  refine sum_congr rfl fun i _ => ?_
  unfold feeCoefficient clear
  by_cases h : quiet (T i) ω <;> simp [h,mul_assoc]

section Board

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {τ : ℝ}
    {x q y : Cell B k V → ℝ} {M : Cell B k V → Ω → ℝ}
    {T : Cell B k V → Finset (Cell B k V)} {R : Finset (Cell B k V)}

theorem light_proposals (h : ProposalBounds G D x q θ τ)
    {i : Cell B k V} (hi : i ∈ support D i.1) :
    ∑ j ∈ boardNeighbors G D i, q j ≤ 1/2 := by
  refine le_trans ?_ (h.light i hi)
  rw [load,mul_sum]
  exact sum_le_sum fun j _ => h.dom j

omit [Fintype B] [Fintype V] in
theorem mass_test_eq (N T : Cell B k V → Finset (Cell B k V)) (q x : Cell B k V → ℝ)
    (M : Cell B k V → Ω → ℝ) (θ p : ℝ) (R : Finset (Cell B k V)) (z : Ω) (ω : Cell B k V → Bool) :
    massTest N T q x M θ p R z ω =
      firstTotal R T (massCoefficient N q x M θ p z ω) (fun S => clear S ω) := by
  rw [massTest,mul_sum,firstTotal]
  exact sum_congr rfl fun i _ => by unfold massCoefficient resourceTest conflictFactor; ring

theorem first_gap (G : SimpleGraph V) (ω : Cell B k V → Bool) (ht : Other D q θ R T)
    {C : ℝ} (hy : ∀ i ∈ R, 0 ≤ y i ∧ y i ≤ C*(p*x i)) :
    let delta := firstTotal R T y (held (accepted G D ω)) - firstTotal R T y (fun S => clear S ω)
    0 ≤ delta ∧ delta ≤ C * rejectedCost (rivals G D) (firstCost R T x p) ω := by
  have h := board_gap G D ω R T y (fun i => C*(p*x i)) hy (by
    intro i hi j hj
    have hs := (ht i hi).2.1 hj
    rw [(mem_filter.mp hs).2.1]
    exact hs)
  have eq : (fun a => ∑ i ∈ R, C*(p*x i)*incident (T i) a) =
      (fun a => C*firstCost R T x p a) := by
    funext a
    simp only [firstCost,mul_sum,mul_assoc]
  rw [eq,rejected_scale] at h
  exact h

theorem restored_mass (h : ProposalBounds G D x q θ τ) (ht : Other D q θ R T)
    (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L) (hp : 0 ≤ p)
    (z : Ω) (ω : Cell B k V → Bool) :
    let N := boardNeighbors G D
    let post := firstTotal R T (massCoefficient N q x M θ p z ω) (held (accepted G D ω))
    0 ≤ post - massTest N T q x M θ p R z ω ∧
    post - massTest N T q x M θ p R z ω ≤
      8*L*rejectedCost (rivals G D) (firstCost R T x p) ω := by
  intro N post
  rw [mass_test_eq]
  refine first_gap G ω ht ?_
  intro i hi
  have hs := (ht i hi).2.1 (ht i hi).1
  exact mass_range hp (by linarith only [h.small]) h.q_nonneg h.q_lt hm z ω
    (h.positive i hs).le (light_proposals h hs)

theorem restored_entropy (h : ProposalBounds G D x q θ τ) (ht : Other D q θ R T)
    (hm : ∀ i z, 0 ≤ M i z ∧ M i z ≤ 2*L) (hp : 0 ≤ p)
    (hK : 0 < K) (hA : 0 ≤ A) (hlog : log (K*(16*L*μ)) ≤ A)
    (cap : ∀ i ∈ R, x i ≤ μ) (z : Ω) (ω : Cell B k V → Bool) :
    let N := boardNeighbors G D
    let post := firstTotal R T (feeCoefficient N q x M K θ p z ω) (held (accepted G D ω))
    0 ≤ post - entropyTest N T q x M K θ p R z ω ∧
    post - entropyTest N T q x M K θ p R z ω ≤
      16*L*A*rejectedCost (rivals G D) (firstCost R T x p) ω := by
  intro N post
  rw [entropy_test_eq]
  refine first_gap G ω ht ?_
  intro i hi
  have hs := (ht i hi).2.1 (ht i hi).1
  exact fee_range hK hp h.theta (by linarith only [h.small]) hA hlog h.q_nonneg h.q_lt hm z ω
    (h.positive i hs).le (cap i hi) (light_proposals h hs)

end Board

end
end CliqueFreePacking.Drift
