import Conjectures.FastJLPowers

/-!
One random sign layer in front of a strong mixer gives simultaneous
caps for a fixed vector on every support size down to the chosen scale.
-/
namespace FastJL
open Real Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {B p j l : ℕ} {M q : ℝ} {x y : V I}

def slack (B : ℕ) (M : ℝ) := 2*M + fee B (M^2)
theorem slack_pos (hB : 1 < B) (hM : 0 < M) : 0 < slack B M :=
  add_pos (by positivity) (fee_pos hB (sq_nonneg M))

theorem coeff_right (hy : ∀ i, y i ^ 2 ≤ M) (hx : len x ≤ 1) (hM : 0 ≤ M) :
    en (coeff x y) ≤ M := by
  have e : coeff x y = coeff y x := funext fun _ => mul_comm _ _
  rw [e]
  exact coeff_flat hy hx hM

theorem fixed_tail (hB : 1 < B) (hj : j ≤ p) (hM : 0 < M) (hq : 0 < q)
    (hx : len x ≤ 1) (hy : Cap (width B p j) y (M*q^j)) :
    risk (fun a => |ip ((flip a).act x) y| ≤ slack B M * (2*q)^j) ≤
      2*exp (-chargePair (B^p) (width B p j)) := by
  let k := width B p j
  have hk : 0 < k := width_pos hB _ _
  have hv : en (coeff (trim k 1 x) (trim k (M*q^j) y)) ≤ M^2*(q^j)^2/k := by
    rw [← mul_pow]
    exact coeff_right (trim_sq _ _ _) ((trim_len _ _ _).trans hx) (by positivity)
  have hf := fee_pos hB (sq_nonneg M)
  have h := signed_trim (cap_all k hx) hy hk hv
    (by positivity) (by positivity) (pay hB hj (sq_nonneg M) q)
  refine risk.slant (risk.tail _ h) fun _ he => he.trans ?_
  rw [slack,add_mul]
  refine add_le_add ?_ le_rfl
  rw [mul_one,← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hq.le (by linarith) _) (by positivity)

def scatter (Q : Rotation I) (x : V I) (a : Signs I) := Q.act ((flip a).act x)

theorem scatter_cap (hB : 1 < B) (hj : j ≤ p) (hM : 0 < M) (hq : 0 < q)
    (hI : Fintype.card I = B^p) {Q : Rotation I} (h : Profile B p M q Q)
    (hx : len x ≤ 1) :
    risk (fun a => Cap (width B p j) (scatter Q x a) (2*slack B M*(2*q)^j)) ≤
      loss (width B p j) := by
  have hk := width_pos hB p j
  have hk' := width_le hB p j
  obtain ⟨S,hs⟩ := exist_net (I:=I) hk (hk'.trans_eq hI.symm)
  have hS := hs.size
  rw [hI] at hS
  let k := width B p j
  let P (z : V I) (a : Signs I) := |ip (scatter Q x a) z| ≤ slack B M*(2*q)^j
  have h₁ (z : V I) (hz : z ∈ S) : risk (P z) ≤ 2*exp (-(budget (B^p) k + 6*k)) := by
    have hy := (h _ hj).tr (by positivity) z (hs.ball z hz)
    simp only [P,scatter,Q.adj]
    refine (fixed_tail hB hj hM hq hx (y:=Q.rev z) hy).trans ?_
    have hp : 0 < budget (B^p) k := budget_pos hk hk'
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    change -(2*budget (B^p) k + 6*k) ≤ _
    linarith
  have h₂ : S.card * (2*exp (-(budget (B^p) k + 6*k))) ≤ loss k := by
    refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans_eq ?_
    rw [mul_left_comm,← exp_add]
    unfold loss k
    ring_nf
  refine risk.slant ((risk.union S P h₁).trans h₂) ?_
  intro a ha
  rw [mul_assoc (2:ℝ)]
  have := slack_pos hB hM
  exact hs.cap (by positivity) ha

theorem scatter_caps (hB : 1 < B) (hl : l ≤ p) (hM : 0 < M) (hq : 0 < q)
    (hI : Fintype.card I = B^p) {Q : Rotation I} (h : Profile B p M q Q)
    (hx : len x ≤ 1) :
    risk (fun a => Caps B p l (2*slack B M) (2*q) (scatter Q x a)) ≤
      2*loss (width B p l) :=
  risk.levels hB hl (fun j a => Cap (width B p j) (scatter Q x a)
    (2*slack B M*(2*q)^j)) fun _ hj => scatter_cap hB (hj.trans hl) hM hq hI h hx

end
end FastJL
