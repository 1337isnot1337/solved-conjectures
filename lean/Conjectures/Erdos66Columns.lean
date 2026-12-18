module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Columns.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Exponential
public import Conjectures.Erdos66GraphExponential

/-! One carry and one target. The supports are specified on the original
Bernoulli variables. A multiple hit is discarded in both parts simultaneously. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66

structure ColumnTest (I V : Type*) where
  indices : Finset I
  edges : I → Finset (Finset V)
  weight : I → Finset V → ℝ

namespace ColumnTest
variable {I V : Type*} (T : ColumnTest I V) {U : Finset V} {p : V → ℝ}

def raw (C : Finset V) := ∑ i ∈ T.indices, graphWeight (T.edges i) C (T.weight i)

def truncated (C : Finset V) := ∑ i ∈ T.indices, singleHit (T.edges i) (T.weight i) C

def productMean (p : V → ℝ) (b : I → Finset V → ℝ) :=
  ∑ i ∈ T.indices, ∑ e ∈ T.edges i, (∏ v ∈ e, p v) * b i e

def light (i : I) (e : Finset V) := if T.weight i e ≤ 1 then T.weight i e else 0

def heavy (i : I) (e : Finset V) := if T.weight i e ≤ 1 then 0 else T.weight i e

def part (b : I → Finset V → ℝ) (C : Finset V) :=
  ∑ i ∈ T.indices, singleHit (T.edges i) (b i) C

def partMean (U : Finset V) (p : V → ℝ) (b : I → Finset V → ℝ) :=
  ∑ i ∈ T.indices, bernoulliMean U p (singleHit (T.edges i) (b i))

theorem split_weight (i : I) (e : Finset V) : T.weight i e = T.light i e + T.heavy i e := by
  unfold light heavy
  split_ifs <;> simp

theorem split_single (i : I) (C : Finset V) :
    singleHit (T.edges i) (T.weight i) C = singleHit (T.edges i) (T.light i) C +
      singleHit (T.edges i) (T.heavy i) C := by
  unfold singleHit graphWeight
  split_ifs
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ ↦ T.split_weight i e
  · simp

theorem split_truncated (C : Finset V) : T.truncated C = T.part T.light C + T.part T.heavy C := by
  simp only [truncated, part, T.split_single, sum_add_distrib]

theorem split_mean (U : Finset V) (p : V → ℝ) :
    T.partMean U p T.weight = T.partMean U p T.light + T.partMean U p T.heavy := by
  simp only [partMean, bernoulliMean, T.split_single, mul_add, sum_add_distrib]

structure Valid (U : Finset V) (p : V → ℝ) (S : I → Finset V) (B M H R D : ℝ) : Prop where
  subset : ∀ i ∈ T.indices, S i ⊆ U
  disjoint : ∀ i ∈ T.indices, ∀ j ∈ T.indices, i ≠ j → Disjoint (S i) (S j)
  graph : ∀ i ∈ T.indices, TwoGraph (T.edges i) (S i)
  bounds : ∀ i ∈ T.indices, ∀ e ∈ T.edges i, T.weight i e ∈ Set.Icc (0 : ℝ) B
  total : T.productMean p T.weight ≤ M
  repeated : T.productMean p T.heavy ≤ H
  small : ∀ i ∈ T.indices, graphMean (T.edges i) p ≤ exp (-R)
  degree : ∀ i ∈ T.indices, ∀ v ∈ U, neighborMass (T.edges i) p v ≤ exp (-R)
  second : (∑ i ∈ T.indices, graphMean (T.edges i) p *
    (graphMean (T.edges i) p + 2 * exp (-R))) ≤ exp (-D)

variable {T} {S : I → Finset V} {B M H R D : ℝ}

namespace Valid

theorem light_bounds (h : T.Valid U p S B M H R D) {i : I} (hi : i ∈ T.indices)
    {e : Finset V} (he : e ∈ T.edges i) : T.light i e ∈ Set.Icc (0 : ℝ) 1 := by
  unfold light
  split_ifs with h'
  · exact ⟨(h.bounds i hi e he).1,h'⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem heavy_bounds (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    {i : I} (hi : i ∈ T.indices) {e : Finset V} (he : e ∈ T.edges i) :
    T.heavy i e ∈ Set.Icc (0 : ℝ) B := by
  unfold heavy
  split_ifs
  · exact ⟨le_rfl,hB⟩
  · exact h.bounds i hi e he

theorem heavy_nonneg (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (C : Finset V) : 0 ≤ T.part T.heavy C :=
  sum_nonneg fun _ hi ↦ (singleHit_mem hB (fun _ he ↦ h.heavy_bounds hB hi he) C).1

theorem heavy_mean_nonneg (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) : 0 ≤ T.partMean U p T.heavy :=
  sum_nonneg fun _ hi ↦ sum_nonneg fun C hC ↦
    mul_nonneg ((bernoulli_law U p hp).nonneg C hC)
      (singleHit_mem hB (fun _ he ↦ h.heavy_bounds hB hi he) C).1

theorem mean_upper (h : T.Valid U p S B M H R D)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {b : I → Finset V → ℝ}
    (hb : ∀ i ∈ T.indices, ∀ e ∈ T.edges i, 0 ≤ b i e) :
    T.partMean U p b ≤ T.productMean p b :=
  sum_le_sum fun i hi ↦ (bernoulli_law U p hp).expected_singleHit_le
    ((h.graph i hi).enlarge (h.subset i hi)) (hb i hi)

theorem mean_lower (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) :
    T.productMean p T.weight - T.partMean U p T.weight ≤ B * exp (-D) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left h.second hB)
  rw [productMean, partMean, ← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun i hi ↦ (bernoulli_law U p hp).expected_singleHit_loss_le
    ((h.graph i hi).enlarge (h.subset i hi)) (h.degree i hi) hB
      (fun e he ↦ (h.bounds i hi e he).2)

theorem raw_loss (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun C ↦ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) < T.raw C - T.truncated C) ≤
      exp (-(k : ℝ) * D) + (T.indices.card : ℝ) * (3 * exp (-(↑(t+1 : ℕ) : ℝ) * R)) :=
  column_truncation_tail hp h.subset h.disjoint h.graph hB
    (fun i hi e he ↦ (h.bounds i hi e he).2) h.small h.degree h.second k t

theorem light_tail (h : T.Valid U p S B M H R D) (hB : 0 ≤ B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℝ) :
    eventMass U.powerset (bernoulliWeight U p)
      (fun C ↦ z ≤ |T.part T.light C - T.partMean U p T.light|) ≤
      2 * exp (t^2*M-t*z) := by
  have h₁ := h.mean_upper hp (b := T.weight) (fun i hi e he ↦ (h.bounds i hi e he).1)
  rw [T.split_mean] at h₁
  have h₂ : T.partMean U p T.light ≤ M :=
    (le_add_of_nonneg_right (h.heavy_mean_nonneg hB hp)).trans (h₁.trans h.total)
  refine (bernoulli_deviation hp h.subset h.disjoint (F := fun i ↦ singleHit (T.edges i) (T.light i))
    (fun i hi ↦ (h.graph i hi).singleHit_local _) (fun i hi C _ ↦
      singleHit_mem zero_le_one (fun _ he ↦ h.light_bounds hi he) C) ht
        (z := z) (μ := T.partMean U p T.light) rfl).trans ?_
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub (mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)) le_rfl)) (by norm_num)

theorem heavy_tail (h : T.Valid U p S B M H R D) (hB : 0 < B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {u z : ℝ} (hu : 0 ≤ u) (hz : exp u * H ≤ z) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦ z ≤ T.part T.heavy C) ≤
      exp ((1-u)*(z/B)) := by
  have h₁ := h.mean_upper hp (b := T.heavy)
    (fun _ hi _ he ↦ (h.heavy_bounds hB.le hi he).1)
  refine bernoulli_upper_tail hp h.subset h.disjoint (F := fun i ↦ singleHit (T.edges i) (T.heavy i))
    (fun i hi ↦ (h.graph i hi).singleHit_local _) hB (fun _ hi C _ ↦
      singleHit_mem hB.le (fun _ he ↦ h.heavy_bounds hB.le hi he) C) hu ?_
  exact (mul_le_mul_of_nonneg_left (h₁.trans h.repeated) (exp_pos _).le).trans hz

theorem truncated_tail (h : T.Valid U p S B M H R D) (hB : 0 < B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {t u z y : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hy : exp u * H ≤ y) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦
      z+y+B*exp (-D) ≤ |T.truncated C - T.productMean p T.weight|) ≤
      2 * exp (t^2*M-t*z) + exp ((1-u)*(y/B)) := by
  have hw := (bernoulli_law U p hp).nonneg
  have hhigh := h.mean_upper hp (b := T.heavy)
    (fun _ hi _ he ↦ (h.heavy_bounds hB.le hi he).1)
  have hh0 := h.heavy_mean_nonneg hB.le hp
  have hh : T.partMean U p T.heavy ≤ y := by
    refine (hhigh.trans h.repeated).trans (le_trans ?_ hy)
    exact le_mul_of_one_le_left (hh0.trans (hhigh.trans h.repeated)) (one_le_exp_iff.mpr hu)
  have hlower := h.mean_lower hB.le hp
  have hupper := h.mean_upper hp (b := T.weight) (fun i hi e he ↦ (h.bounds i hi e he).1)
  rw [T.split_mean] at hlower hupper
  let E := fun C ↦ z ≤ |T.part T.light C - T.partMean U p T.light|
  let F := fun C ↦ y ≤ T.part T.heavy C
  refine le_trans ?_ ((eventMass_or hw (E := E) (F := F)).trans
    (add_le_add (h.light_tail hB.le hp ht z) (h.heavy_tail hB hp hu hy)))
  apply eventMass_mono hw
  intro C _ hC
  by_contra! hno
  have hie := abs_lt.mp (lt_of_not_ge (show ¬ E C from hno.1))
  have hih : T.part T.heavy C < y := lt_of_not_ge hno.2
  rw [T.split_truncated] at hC
  apply (not_lt_of_ge hC)
  rw [abs_lt]
  constructor <;> linarith only [hlower,hupper,hh,hh0,hie.1,hie.2,hih,
    h.heavy_nonneg hB.le C,mul_pos hB (exp_pos (-D))]

theorem truncated_le_raw (h : T.Valid U p S B M H R D) (C : Finset V) :
    T.truncated C ≤ T.raw C := sum_le_sum fun i hi ↦
      singleHit_le_weight (fun e he ↦ (h.bounds i hi e he).1) C

end Valid
end ColumnTest
end Erdos66
