import Conjectures.CliqueFreePackingProducts

/-!
# Counting the first and second endpoints read by a flag

The first endpoints belong to one board. No second endpoint can
see two of them by the matching condition. This allows the total
affected weight at second endpoints to be used without multiplicity.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I A : Type} {R : Finset I} {N : I → Finset I} {x : I → ℝ}
    {F S : I → Finset A} {p μ P Q D : ℝ}

def firstCost (R : Finset I) (F : I → Finset A) (x : I → ℝ) (p : ℝ) (a : A) :=
  p * ∑ i ∈ R, x i * incident (F i) a

def secondCost (R : Finset I) (N : I → Finset I) (S : I → Finset A)
    (x : I → ℝ) (p : ℝ) (a : A) :=
  p * ∑ i ∈ R, x i * ∑ j ∈ N i, x j * incident (S j) a

def influence (R : Finset I) (N : I → Finset I) (F S : I → Finset A)
    (x : I → ℝ) (p : ℝ) (a : A) :=
  firstCost R F x p a + secondCost R N S x p a

theorem first_nonneg (hx : ∀ i, 0 ≤ x i) (hp : 0 ≤ p) (a : A) :
    0 ≤ firstCost R F x p a :=
  mul_nonneg hp (sum_nonneg fun i _ => mul_nonneg (hx i) (incident_nonneg _ _))

theorem second_nonneg (hx : ∀ i, 0 ≤ x i) (hp : 0 ≤ p) (a : A) :
    0 ≤ secondCost R N S x p a :=
  mul_nonneg hp (sum_nonneg fun i _ => mul_nonneg (hx i)
    (sum_nonneg fun j _ => mul_nonneg (hx j) (incident_nonneg _ _)))

theorem influence_nonneg (hx : ∀ i, 0 ≤ x i) (hp : 0 ≤ p) (a : A) :
    0 ≤ influence R N F S x p a :=
  add_nonneg (first_nonneg hx hp a) (second_nonneg hx hp a)

theorem first_cap (hp : 0 ≤ p) (hm : 0 ≤ μ) (cap : ∀ i ∈ R, x i ≤ μ)
    {a : A} (count : readsCount R F a ≤ P) :
    firstCost R F x p a ≤ p*(P*μ) := by
  apply mul_le_mul_of_nonneg_left _ hp
  simp only [incident,mul_ite,mul_one,mul_zero,← sum_filter]
  refine (sum_le_sum (fun i hi => cap i (mem_filter.mp hi).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right count hm

theorem second_cap [DecidableEq I] (hp : 0 ≤ p) (hm : 0 ≤ μ)
    (hx : ∀ i, 0 ≤ x i) (cap : ∀ i ∈ R, x i ≤ μ) (disj : Set.PairwiseDisjoint (↑R) N)
    {a : A} (weight : firstCost (R.biUnion N) S x p a ≤ Q) :
    secondCost R N S x p a ≤ μ*Q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left weight hm)
  rw [secondCost,firstCost,sum_biUnion disj,mul_left_comm μ p]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  exact mul_le_mul_of_nonneg_right (cap i hi)
    (sum_nonneg fun j _ => mul_nonneg (hx j) (incident_nonneg _ _))

theorem influence_cap [DecidableEq I] (hp : 0 ≤ p) (hm : 0 ≤ μ)
    (hx : ∀ i, 0 ≤ x i) (cap : ∀ i ∈ R, x i ≤ μ) (disj : Set.PairwiseDisjoint (↑R) N)
    {a : A} (count : readsCount R F a ≤ P) (weight : firstCost (R.biUnion N) S x p a ≤ Q) :
    influence R N F S x p a ≤ μ*(p*P+Q) := by
  unfold influence
  linarith only [first_cap hp hm cap count,second_cap hp hm hx cap disj weight]

variable [Fintype A] {q : A → ℝ}

theorem first_rate (hp : 0 ≤ p) (hx : ∀ i, 0 ≤ x i)
    (rate : ∀ i ∈ R, ∑ a ∈ F i, q a ≤ D) :
    ∑ a, q a * firstCost R F x p a ≤ D*(p*∑ i ∈ R, x i) := by
  simp only [firstCost,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have eq (a) : q a * (p * (x i * incident (F i) a)) =
      p*x i * (q a * incident (F i) a) := by ring
  simp_rw [eq]
  rw [← mul_sum,incident_total,mul_comm D]
  exact mul_le_mul_of_nonneg_left (rate i hi) (mul_nonneg hp (hx i))

theorem second_rate (hp : 0 ≤ p) (hx : ∀ i, 0 ≤ x i)
    (rate : ∀ i ∈ R, ∀ j ∈ N i, ∑ a ∈ S j, q a ≤ D) :
    ∑ a, q a * secondCost R N S x p a ≤ D*(p*∑ i ∈ R, x i * load N x i) := by
  have eq (a) : secondCost R N S x p a = ∑ i ∈ R, x i * firstCost (N i) S x p a := by
    rw [secondCost,mul_sum]
    exact sum_congr rfl fun i _ => by rw [firstCost,mul_left_comm]
  simp only [eq,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  simp_rw [mul_left_comm (q _) (x i)]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (first_rate hp hx (rate i hi)) (hx i)).trans ?_
  exact le_of_eq (by unfold load; ring)

theorem influence_rate (hp : 0 ≤ p) (hx : ∀ i, 0 ≤ x i)
    (first : ∀ i ∈ R, ∑ a ∈ F i, q a ≤ D)
    (second : ∀ i ∈ R, ∀ j ∈ N i, ∑ a ∈ S j, q a ≤ D) :
    ∑ a, q a * influence R N F S x p a ≤
      D*((p*∑ i ∈ R, x i) + (p*∑ i ∈ R, x i*load N x i)) := by
  simp only [influence,mul_add,sum_add_distrib]
  exact add_le_add (first_rate hp hx first) (second_rate hp hx second)

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {boards : B → Board k V}

theorem disjoint_neighborhoods (matching : CoverMatching G boards)
    {t : B} {R : Finset (Cell B k V)} (sub : R ⊆ support boards t) :
    Set.PairwiseDisjoint (↑R) (boardNeighbors G boards) := by
  intro i hi j hj hne
  exact disjoint_left.mpr fun a ha ha' =>
    hne (matching.unique (closed G boards) t i (sub hi) j (sub hj) a ha ha')

end
end CliqueFreePacking.Drift
