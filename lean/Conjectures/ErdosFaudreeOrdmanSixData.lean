import Conjectures.ErdosFaudreeOrdmanAllocationEnd

/-! Data for the six-cover certificate. The interval test uses just the
two scores. Neither a center penalty nor a second penalty at each neighbor
is a parameter of that test. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation.Six
open Finset Packing
open scoped Classical
noncomputable section

def K : ℝ := 857/2000
def T : ℝ := 1000/985

def demand (G B s : ℝ) :=
  max 0 ((1+s)/2 - G * line ((1+s)/2) - K) / B

def small (τ R s h : ℝ) := max 1 (τ^2) * (2*R^2) / min h (1+s)
def large (τ R s h : ℝ) := τ * R * Real.sqrt (2 * (1+s) / min h (1+s))
def spare (s b : ℝ) := max 0 (min (1+s-b) (3*b/2))

/-- The four comparisons at a single value of the center penalty. -/
structure Test (τ σ R P s t A d h : ℝ) : Prop where
  ss : small τ R s h * small σ P t h ≤ (A * max ((s+t)/2) (1+s+t-h))^2
  sl : small τ R s h * large σ P t h ≤ (A * max ((s+t)/2) (1+s+t-h))^2
  ls : large τ R s h * small σ P t h ≤ (A * max ((s+t)/2) (1+s+t-h))^2
  ll : Real.sqrt (large τ R s h * large σ P t h) ≤
    A * max ((s+t)/2) (1+s+t-h) +
      d * Real.sqrt (spare s (large τ R s h) * spare t (large σ P t h))

/-- The numerical checker can use these inequalities without a maximum
in the payment, since it tests the center at one plus the mean. -/
structure Box (τ σ R P s t A d : ℝ) : Prop where
  ss : small τ R s (1+(s+t)/2) * small σ P t (1+(s+t)/2) ≤ (A * ((s+t)/2))^2
  sl : small τ R s (1+(s+t)/2) * large σ P t (1+(s+t)/2) ≤ (A * ((s+t)/2))^2
  ls : large τ R s (1+(s+t)/2) * small σ P t (1+(s+t)/2) ≤ (A * ((s+t)/2))^2
  ll : Real.sqrt (large τ R s (1+(s+t)/2) * large σ P t (1+(s+t)/2)) ≤
    A * ((s+t)/2) + d * Real.sqrt
      (spare s (large τ R s (1+(s+t)/2)) * spare t (large σ P t (1+(s+t)/2)))

variable {I C D : Type} [Fintype I] [Fintype C] [Fintype D]

def neighbors (S : C → Finset I) (G B : I → I → ℝ) (i : I) (c : C) :=
  (S c).filter fun j => i ≠ j ∧ meet S i j ∧ 0 < demand (G i j) (B i j) 1

def adjusted (v : I → D → ℝ) (H : I → ℝ) (i j : I) :=
  (1 - gram v i j) / Real.sqrt (H i * H j)

structure Data (S : C → Finset I) (v : I → D → ℝ) (H : I → ℝ)
    (L τ G B : I → I → ℝ) (θ : I → C → ℝ)
    (coeff : I → C → I → I → ℝ) (vec : I → C → I → ℝ) : Prop where
  nn : ∀ i k, 0 ≤ v i k
  clique : ∀ i j k, 0 < v i k → 0 < v j k → meet S i j
  pos : ∀ i, 0 < H i
  diag : ∀ i, gram v i i + H i ≤ 1
  price : ∀ i j, 0 ≤ L i j
  prob : ∀ i c, 0 ≤ θ i c
  total : ∀ i, ∑ c, θ i c ≤ 1
  cover : ∀ i j, i ≠ j → meet S i j → L i j ≤ ∑ c, if j ∈ S c then θ i c else 0
  gram_sym : ∀ i j, i ≠ j → meet S i j → G i j = G j i
  gram_lo : ∀ i j, i ≠ j → meet S i j → 143/1000 ≤ G i j
  gram_hi : ∀ i j, i ≠ j → meet S i j → G i j ≤ gram v i j
  den_sym : ∀ i j, i ≠ j → meet S i j → B i j = B j i
  den_pos : ∀ i j, i ≠ j → meet S i j → 0 < B i j
  den_sq : ∀ i j, i ≠ j → meet S i j → B i j ^ 2 ≤ 2 * H i * H j * L i j * L j i
  tilt : ∀ i j, i ≠ j → meet S i j → 985/1000 ≤ τ i j ∧ τ i j ≤ T
  reverse : ∀ i j, i ≠ j → meet S i j → τ i j * τ j i = 1
  cost : ∀ i j, i ≠ j → meet S i j → T^2 ≤ adjusted v H i j
  zero : ∀ i j, i ≠ j → meet S i j → demand (G i j) (B i j) (1/25) = 0
  mid : ∀ i j, i ≠ j → meet S i j → 2*demand (G i j) (B i j) (2/5)^2 ≤ 14/25
  order : ∀ i j, i ≠ j → meet S i j →
    demand (G i j) (B i j) (2/5) ≤ demand (G i j) (B i j) 1
  last : ∀ i j, i ≠ j → meet S i j → demand (G i j) (B i j) 1 ≤ 1
  error : ∀ i c, 0 < θ i c → Cost (coeff i c)
  vec_nn : ∀ i c, 0 < θ i c → ∀ j, 0 ≤ vec i c j
  check : ∀ i c, 0 < θ i c → ∀ j ∈ neighbors S G B i c,
    0 < vec i c j ∧ mass (coeff i c) (vec i c) j ≤ vec i c j
  cap : ∀ i c, 0 < θ i c → ∀ j ∈ neighbors S G B i c, ∀ k ∈ neighbors S G B i c,
    j ≠ k → coeff i c j k ≤ 2/3
  boxes : ∀ i c, 0 < θ i c → ∀ j ∈ neighbors S G B i c, ∀ k ∈ neighbors S G B i c,
    j ≠ k → ∀ s t : ℝ, 1/25 ≤ s → s ≤ 1 → 1/25 ≤ t → t ≤ 1 →
      Box (τ i j) (τ i k) (demand (G i j) (B i j) s) (demand (G i k) (B i k) t)
        s t (adjusted v H j k) (coeff i c j k)

end
end ErdosFaudreeOrdmanRectangle.Allocation.Six
