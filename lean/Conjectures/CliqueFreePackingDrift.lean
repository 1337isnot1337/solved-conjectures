import Conjectures.CliqueFreePackingEntropy
import Conjectures.CliqueFreePackingIteration

/-!
# Charging the first-order drift to the local adjustment

Combine the entropy, pair and mass terms at each cell. A drop at
the cell pays for its own lost mass. A drop at a neighbor reduces
the exposure. Summing gives the resource recurrence with explicit
allowances for the provisional estimates and for the final outcome.
-/

namespace CliqueFreePacking.Drift
open Finset Real Iteration
open scoped Classical
noncomputable section

variable {I A : Type*} [Fintype A]

/-- Multiplier rates and values, with all drops at the same vertex
combined into their total rate. -/
structure Adjustment (I A : Type*) where
  drop : I → ℝ
  rate : A → ℝ
  mult : A → I → ℝ
  drop_nonneg : ∀ i, 0 ≤ drop i
  rate_nonneg : ∀ a, 0 ≤ rate a
  mult_nonneg : ∀ a i, 0 ≤ mult a i

def load (N : I → Finset I) (x : I → ℝ) (i : I) := ∑ j ∈ N i, x j

def common (N : I → Finset I) (x : I → ℝ) (i j : I) := ∑ u ∈ N i ∩ N j, x u

def triangles (N : I → Finset I) (x : I → ℝ) (i : I) :=
  x i * ∑ j ∈ N i, x j * common N x i j

namespace Adjustment
variable (d : Adjustment I A) (N : I → Finset I) (x : I → ℝ)

def fee (i : I) := d.drop i + ∑ a, d.rate a * charge (d.mult a i)

def cross (i j : I) := ∑ a, d.rate a * ((d.mult a i - 1)*(d.mult a j - 1))

def multiplierCost (a : A) (i : I) :=
  x i * charge (d.mult a i) +
    x i * ∑ j ∈ N i, x j * ((d.mult a i - 1)*(d.mult a j - 1))

def pairTerm (i : I) :=
  x i * ∑ j ∈ N i, x j * (common N x i j - d.drop i - d.drop j + d.cross i j)

/-- Inequality (2) of the adjustment lemma at a single cell. -/
def Budget (Λ B : ℝ) (i : I) :=
  triangles N x i + (∑ a, d.rate a * d.multiplierCost N x a i) +
    d.drop i * x i * (Λ - load N x i) -
    x i * (∑ j ∈ N i, d.drop j * x j) ≤ B * x i * load N x i

private theorem multiplier_sum (i : I) :
    (∑ a, d.rate a * d.multiplierCost N x a i) =
      x i * (∑ a, d.rate a * charge (d.mult a i)) +
        x i * ∑ j ∈ N i, x j * d.cross i j := by
  simp only [multiplierCost,cross,mul_add,sum_add_distrib,mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem pair_split (i : I) :
    d.pairTerm N x i = triangles N x i - x i * (load N x i * d.drop i) -
      x i * (∑ j ∈ N i, d.drop j*x j) + x i * ∑ j ∈ N i, x j * d.cross i j := by
  have h : ∑ j ∈ N i, x j * d.drop i = load N x i * d.drop i := (sum_mul _ _ _).symm
  have h' : ∑ j ∈ N i, x j * d.drop j = ∑ j ∈ N i, d.drop j * x j :=
    sum_congr rfl fun _ _ => mul_comm _ _
  unfold pairTerm triangles
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,h,h']

/-- The local charge for lost mass fits inside the drop allowance. -/
theorem pay {Λ B : ℝ} (hΛ : 1 + Λ/8 ≤ Λ) (i : I) (hx : 0 ≤ x i)
    (h : d.Budget N x Λ B i) :
    d.pairTerm N x i + x i * d.fee i + Λ/8 * (x i * d.drop i) ≤
      B * (x i * load N x i) := by
  unfold Budget at h
  rw [d.multiplier_sum N x i] at h
  rw [d.pair_split N x i,fee]
  linarith only [h,mul_le_mul_of_nonneg_left hΛ (mul_nonneg hx (d.drop_nonneg i))]

theorem resource_pay {Λ B p : ℝ} (hΛ : 1 + Λ/8 ≤ Λ) (hp : 0 ≤ p)
    (R : Finset I) (hx : ∀ i ∈ R, 0 ≤ x i) (h : ∀ i ∈ R, d.Budget N x Λ B i) :
    p*(∑ i ∈ R, d.pairTerm N x i) + p*(∑ i ∈ R, x i*d.fee i) +
      Λ/8 * (p*∑ i ∈ R, x i*d.drop i) ≤ B * (p*∑ i ∈ R, x i * load N x i) := by
  have hs := sum_le_sum fun i hi => d.pay N x hΛ i (hx i hi) (h i hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hs
  linarith only [mul_le_mul_of_nonneg_left hs hp]

end Adjustment

/-- Explicit remainder in the first-order entropy bound. Here s is
the total proposal probability on the conflict neighbors. -/
def entropyError (k x θ τ S s fee e : ℝ) :=
  let r := e + 2*s^2 + 4*θ^2
  x*r + 2*θ^2*(entropy k x + x*(τ*(fee+S)+2*θ+r))

variable {k θ τ p Λ B : ℝ}

/-- Convert the proposal estimate and the charge moment into the
cellwise first-order terms of the drift calculation. -/
theorem entropy_first_order {J Ω : Type*} [Fintype J] [DecidableEq J] [Fintype Ω]
    {u S s fee e : ℝ} {w M : Ω → ℝ} {q : J → ℝ} {U N : Finset J}
    (hk : 0 < k) (hu : 0 < u) (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hm : ∀ ω, 0 ≤ M ω) (hm' : mean w M ≤ 1)
    (hcst : mean w (fun ω => charge (M ω)) ≤ τ*fee + e)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (hd : Disjoint U N) (hU : ∑ i ∈ U, q i = θ) (hN : ∑ i ∈ N, q i = s)
    (ht : θ ≤ 1/2) (hs : s ≤ 1/2) (hs' : s ≤ τ*S) :
    (1-θ)*provisional k θ u w M q U N ≤
      entropy k u + τ*(u*S) + 2*θ*u + τ*(u*fee) + entropyError k u θ τ S s fee e := by
  have h := provisional_entropy hk hu hw hw' hm hm' hcst hq hq' hd hU hN ht hs
  have err := mul_le_mul_of_nonneg_left hs'
    (show 0 ≤ (1+2*θ^2)*u by positivity)
  unfold entropyError
  linarith only [h,err]

/-- Add the entropy charges on a resource before using the local budget. -/
theorem resource_entropy (d : Adjustment I A) (N : I → Finset I)
    (x H e : I → ℝ) (R : Finset I) (hp : 0 ≤ p)
    (cell : ∀ i ∈ R, H i ≤ entropy k (x i) + τ*(x i*load N x i) + 2*θ*x i +
      τ*(x i*d.fee i) + e i) :
    p*(∑ i ∈ R, H i) ≤ p*(∑ i ∈ R, entropy k (x i)) +
      τ*(p*∑ i ∈ R, x i*load N x i) + 2*θ*(p*∑ i ∈ R, x i) +
      τ*(p*∑ i ∈ R, x i*d.fee i) + p*(∑ i ∈ R, e i) := by
  have h := sum_le_sum cell
  simp only [sum_add_distrib,← mul_sum] at h
  linarith only [mul_le_mul_of_nonneg_left h hp]

/-- The two inequalities used in Iteration.Resource.step, with
a = 2(B+1) and p the current survival factor. The provisional tests
are W₀, Y₀, H₀. The final realized mass and score are W₁, F₁. -/
theorem resource_step (d : Adjustment I A) (N : I → Finset I) (x : I → ℝ) (R : Finset I)
    {W F Y W₀ Y₀ H₀ W₁ F₁ eW eY eH e₁ e₂ E : ℝ}
    (hp : 0 ≤ p) (ht : 0 ≤ θ) (hτ : τ = 2*θ*p) (hΛ : 1 + Λ/8 ≤ Λ)
    (hx : ∀ i ∈ R, 0 ≤ x i) (budget : ∀ i ∈ R, d.Budget N x Λ B i)
    (hY : Y = p*∑ i ∈ R, x i * load N x i)
    (mass : |W₀ - (W - τ*(p*∑ i ∈ R, x i*d.drop i))| ≤ eW)
    (pairs : Y₀ ≤ Y + τ*(p*∑ i ∈ R, d.pairTerm N x i) + eY)
    (fees : H₀ ≤ F-Y + τ*Y + 2*θ*W + τ*(p*∑ i ∈ R, x i*d.fee i) + eH)
    (restore : W₁ ≤ W₀ + e₁)
    (realize : F₁ + (Λ/8)*(W₀-W₁) ≤ Y₀ + H₀ + e₂)
    (mass_error : eW + e₁ ≤ E) (score_error : eY + eH + (Λ/8)*eW + e₂ ≤ E) :
    W₁ ≤ W + E ∧
    F₁ + (Λ/8)*(W-W₁) ≤ F + 2*(B+1)*θ*p*Y + 2*θ*W + E := by
  have htau : 0 ≤ τ := hτ.symm ▸ (by positivity : 0 ≤ 2*θ*p)
  have hpenalty : 0 ≤ Λ/8 := by linarith
  have hD := mul_nonneg htau (mul_nonneg hp (sum_nonneg (s:=R)
    fun i hi => mul_nonneg (hx i hi) (d.drop_nonneg i)))
  obtain ⟨lower,upper⟩ := abs_le.mp mass
  refine ⟨by linarith only [hD,upper,restore,mass_error],?_⟩
  have paid := d.resource_pay N x hΛ hp R hx budget
  rw [← hY] at paid
  have rate := mul_le_mul_of_nonneg_left paid htau
  have pen := mul_le_mul_of_nonneg_left lower hpenalty
  have eq : 2*(B+1)*θ*p*Y = τ*Y + τ*(B*Y) := by rw [hτ]; ring
  rw [eq]
  linarith only [rate,pen,pairs,fees,realize,score_error]

end
end CliqueFreePacking.Drift
