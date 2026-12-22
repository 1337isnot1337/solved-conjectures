import Conjectures.CliqueFreePackingAccepted

/-!
# How rejected proposals change the survival indicators

A resource retained after provisional deletion contains a rejected
proposal. A term that reads several resource indicators survives
exactly when every required resource survives. Taking their union
counts a proposal in two of those resources just once.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I J : Type}

def held (P : I → Prop) (S : Finset I) : ℝ :=
  if ∀ i ∈ S, ¬P i then 1 else 0

def incident (S : Finset I) (i : I) : ℝ := if i ∈ S then 1 else 0

theorem held_union [DecidableEq I] (P : I → Prop) (S T : Finset I) :
    held P (S ∪ T) = held P S * held P T := by
  unfold held
  simp only [forall_mem_union]
  split_ifs <;> simp_all

theorem incident_nonneg (S : Finset I) (i : I) : 0 ≤ incident S i := by
  unfold incident
  split <;> norm_num

theorem incident_le (S : Finset I) (i : I) : incident S i ≤ 1 := by
  unfold incident
  split <;> norm_num

variable [Fintype I] {N : I → Finset I} {ω : I → Bool}

theorem rejected_nonneg {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) (N : I → Finset I) (ω : I → Bool) :
    0 ≤ rejectedCost N a ω := by
  refine sum_nonneg fun i _ => ?_
  split <;> simp [ha]

theorem rejected_mono {a b : I → ℝ} (hab : ∀ i, a i ≤ b i)
    (N : I → Finset I) (ω : I → Bool) : rejectedCost N a ω ≤ rejectedCost N b ω := by
  refine sum_le_sum fun i _ => ?_
  split <;> simp [hab]

theorem rejected_add (N : I → Finset I) (a b : I → ℝ) (ω : I → Bool) :
    rejectedCost N (fun i => a i + b i) ω = rejectedCost N a ω + rejectedCost N b ω := by
  unfold rejectedCost
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem rejected_scale (N : I → Finset I) (a : I → ℝ) (c : ℝ) (ω : I → Bool) :
    rejectedCost N (fun i => c * a i) ω = c * rejectedCost N a ω := by
  simp only [rejectedCost,mul_sum,mul_ite,mul_zero]

theorem rejected_sum (N : I → Finset I) (R : Finset J) (a : J → I → ℝ) (ω : I → Bool) :
    rejectedCost N (fun i => ∑ j ∈ R, a j i) ω = ∑ j ∈ R, rejectedCost N (a j) ω := by
  unfold rejectedCost
  rw [sum_comm (s:=R)]
  exact sum_congr rfl fun i _ => by by_cases h : rejected N ω i <;> simp [h]

theorem indicator_gap {P : I → Prop} (proposed : ∀ i, P i → ω i = true) {S : Finset I}
    (refused : ∀ i ∈ S, ω i = true → ¬P i → rejected N ω i) :
    0 ≤ held P S - clear S ω ∧ held P S - clear S ω ≤ rejectedCost N (incident S) ω := by
  have hn := rejected_nonneg (incident_nonneg S) N ω
  by_cases h : quiet S ω
  · have ht : ∀ i ∈ S, ¬P i := fun i hi hp =>
      Bool.false_ne_true ((h i hi).symm.trans (proposed i hp))
    rw [held,ite_eq_left ht,clear,ite_eq_left h,sub_self]
    exact ⟨le_rfl,hn⟩
  rw [clear,ite_eq_right h,sub_zero,held]
  split
  next ht =>
    unfold quiet at h
    push Not at h
    obtain ⟨i,hi,hω⟩ := h
    have hr := refused i hi (by simpa using hω) (ht i hi)
    have one : 1 = if rejected N ω i then incident S i else 0 := by simp [hr,incident,hi]
    refine ⟨zero_le_one,one.trans_le (single_le_sum
      (f:=fun j => if rejected N ω j then incident S j else 0) ?_ (mem_univ i))⟩
    intro a _
    split
    · exact incident_nonneg _ _
    exact le_rfl
  exact ⟨le_rfl,hn⟩

/-- All terms are bounded relative to the same fixed proposal sample. -/
theorem weighted_gap {P : I → Prop} (proposed : ∀ i, P i → ω i = true)
    (R : Finset J) (S : J → Finset I) (x w : J → ℝ)
    (hx : ∀ j ∈ R, 0 ≤ x j ∧ x j ≤ w j)
    (refused : ∀ j ∈ R, ∀ i ∈ S j, ω i = true → ¬P i → rejected N ω i) :
    let delta := (∑ j ∈ R, x j * held P (S j)) - ∑ j ∈ R, x j * clear (S j) ω
    0 ≤ delta ∧ delta ≤ rejectedCost N (fun i => ∑ j ∈ R, w j * incident (S j) i) ω := by
  intro delta
  have gap (j) (hj : j ∈ R) := indicator_gap proposed (refused j hj)
  unfold delta
  rw [← sum_sub_distrib,rejected_sum N R (fun j i => w j * incident (S j) i)]
  constructor
  · refine sum_nonneg fun j hj => ?_
    rw [← mul_sub]
    exact mul_nonneg (hx j hj).1 (gap j hj).1
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sub,rejected_scale]
  exact mul_le_mul (hx j hj).2 (gap j hj).2 (gap j hj).1 ((hx j hj).1.trans (hx j hj).2)

section Boards

private theorem indicator_resource_mem {A K : Type} {S : Finset A} {f : A → K} {j : K} {a : A} :
    a ∈ resource S f j ↔ a ∈ S ∧ f a = j := mem_filter

private theorem held_resource {A K : Type} [DecidableEq K]
    (P : A → Prop) (S : Finset A) (f : A → K) {R : Finset K} {j : K} (hj : j ∈ R) :
    held P (resource S f j) = if j ∈ R \ (S.filter P).image f then 1 else 0 := by
  have eq : (∀ i ∈ resource S f j, ¬P i) ↔ j ∈ R \ (S.filter P).image f := by
    constructor
    · refine fun h => mem_sdiff.mpr ⟨hj,fun he => ?_⟩
      obtain ⟨i,hi,hij⟩ := mem_image.mp he
      obtain ⟨hs,hp⟩ := mem_filter.mp hi
      exact h i (indicator_resource_mem.mpr ⟨hs,hij⟩) hp
    intro h i hi hp
    obtain ⟨hs,hij⟩ := indicator_resource_mem.mp hi
    exact (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_filter.mpr ⟨hs,hp⟩,hij⟩)
  simp only [held,eq]

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {t : B} {ω : Cell B k V → Bool}

theorem held_row {i : Fin k} (hi : i ∈ (D t).rows) :
    held (accepted G D ω) (resource (support D t) row i) =
      if i ∈ leftRows G D ω t then 1 else 0 :=
  held_resource _ _ _ hi

theorem held_col [DecidableEq V] {v : V} (hv : v ∈ (D t).cols) :
    held (accepted G D ω) (resource (support D t) col v) =
      if v ∈ leftCols G D ω t then 1 else 0 :=
  held_resource _ _ _ hv

theorem board_gap (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool)
    (R : Finset J) (S : J → Finset (Cell B k V)) (x w : J → ℝ)
    (hx : ∀ j ∈ R, 0 ≤ x j ∧ x j ≤ w j)
    (active : ∀ j ∈ R, ∀ i ∈ S j, i ∈ support D i.1) :
    let delta := (∑ j ∈ R, x j * held (accepted G D ω) (S j)) -
      ∑ j ∈ R, x j * clear (S j) ω
    0 ≤ delta ∧ delta ≤ rejectedCost (rivals G D) (fun i => ∑ j ∈ R, w j * incident (S j) i) ω :=
  weighted_gap (fun _ h => h.2.1) R S x w hx
    fun j hj i hi => rejected_of_not_accepted (active j hj i hi)

end Boards

end
end CliqueFreePacking.Drift
