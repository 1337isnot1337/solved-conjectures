import Conjectures.CliqueFreePackingEntropy

/-!
# Joint retention under independent proposal flags

Test the first endpoint on its other resource U and the second
endpoint on both resources V and W. After removing flags already
forced to zero, the remaining resource flags form a set Z. The joint
normalization retains one inverse factor for the common conflicts.
-/

namespace CliqueFreePacking.Drift
open Finset Sampling
open scoped Classical
noncomputable section

variable {I : Type*} {q : I → ℝ} {X Y U V W Z : Finset I} {θ δ s : ℝ}

def clear (A : Finset I) (ω : I → Bool) : ℝ := if quiet A ω then 1 else 0

def resourceTest (q : I → ℝ) (θ : ℝ) (X U : Finset I) (ω : I → Bool) :=
  clear U ω / (1-θ) * (clear X ω / idleMass q X)

def cellTest (q : I → ℝ) (θ : ℝ) (Y V W : Finset I) (ω : I → Bool) :=
  clear V ω / (1-θ) * (clear W ω / (1-θ)) * (clear Y ω / idleMass q Y)

theorem idle_pos (hq : ∀ i, q i < 1) (X : Finset I) : 0 < idleMass q X :=
  prod_pos (fun i _ => sub_pos.mpr (hq i))

section Tests

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem clear_union (X Y : Finset I) (ω : I → Bool) :
    clear (X ∪ Y) ω = clear X ω * clear Y ω := by
  have h : quiet (X ∪ Y) ω ↔ quiet X ω ∧ quiet Y ω := Finset.forall_mem_union
  unfold clear
  rw [h]
  split_ifs <;> simp_all

private theorem clear_mean (q : I → ℝ) (X : Finset I) (d : ℝ) :
    mean (law q) (fun ω => clear X ω / d) = idleMass q X / d := by
  have h : mean (law q) (fun ω => clear X ω) = idleMass q X := by
    have ht (ω : I → Bool) : quiet ∅ ω := by simp [quiet]
    simpa only [ht,and_true,clear,show idleMass q ∅ = 1 by simp [idleMass],mul_one] using
      quiet_mean q (U:=X) (N:=∅) (by simp) 1
  unfold mean at h ⊢
  simp only [div_eq_mul_inv,← mul_assoc,← sum_mul,h]

theorem resource_identity (hq : ∀ i, q i < 1) (θ : ℝ) (hd : Disjoint X U) :
    mean (law q) (resourceTest q θ X U) = idleMass q U / (1-θ) := by
  have eq : resourceTest q θ X U = fun ω => clear (X ∪ U) ω / (idleMass q X * (1-θ)) := by
    funext ω
    rw [resourceTest,clear_union,div_mul_div_comm,mul_comm,mul_comm (1-θ)]
  rw [eq,clear_mean,show idleMass q (X ∪ U) = idleMass q X * idleMass q U by
    unfold idleMass; rw [prod_union hd]]
  exact mul_div_mul_left _ _ (idle_pos hq X).ne'

theorem joint_identity (hq : ∀ i, q i < 1) (θ : ℝ)
    (cover : X ∪ Y ∪ U ∪ V ∪ W = X ∪ Y ∪ Z) (hd : Disjoint (X ∪ Y) Z) :
    mean (law q) (fun ω => resourceTest q θ X U ω * cellTest q θ Y V W ω) =
      idleMass q Z / (idleMass q (X ∩ Y) * (1-θ)^3) := by
  have eq : (fun ω => resourceTest q θ X U ω * cellTest q θ Y V W ω) =
      fun ω => clear (X ∪ Y ∪ Z) ω / (idleMass q X * idleMass q Y * (1-θ)^3) := by
    funext ω
    rw [← cover]
    simp only [resourceTest,cellTest,clear_union,div_mul_div_comm]
    congr 1 <;> ring
  have hp : idleMass q X * idleMass q Y = idleMass q (X ∪ Y) * idleMass q (X ∩ Y) :=
    (prod_union_inter (s₁:=X) (s₂:=Y) (f:=fun i => 1-q i)).symm
  rw [eq,clear_mean,hp,mul_assoc,show idleMass q (X ∪ Y ∪ Z) =
      idleMass q (X ∪ Y) * idleMass q Z by unfold idleMass; rw [prod_union hd]]
  exact mul_div_mul_left _ _ (idle_pos hq _).ne'

theorem resource_mean (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1) (hd : Disjoint X U)
    (hU : ∑ i ∈ U, q i = θ) (ht : θ ≤ 1/2) :
    1 ≤ mean (law q) (resourceTest q θ X U) ∧
      mean (law q) (resourceTest q θ X U) ≤ 1 + 2*θ^2 := by
  rw [resource_identity hq' _ hd]
  obtain ⟨lo,hi,_⟩ := idle_bounds hq (fun i => (hq' i).le) U
  rw [hU] at lo hi
  have h₁ : 0 < 1-θ := by linarith
  rw [le_div_iff₀ h₁,div_le_iff₀ h₁]
  exact ⟨by linarith,by nlinarith [mul_nonneg (sq_nonneg θ) (show 0 ≤ 1-2*θ by linarith)]⟩

end Tests

private theorem remaining (q : I → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1/6) (hδ : 0 ≤ δ) (hZ : ∑ i ∈ Z, q i = 3*θ-δ) :
    let r := idleMass q Z / (1-θ)^3
    1-6*θ^2 ≤ r ∧ 0 ≤ r ∧ r ≤ 1+2*δ+18*θ^2 := by
  obtain ⟨lo,hi,nn,_⟩ := idle_bounds hq (fun i => (hq' i).le) Z
  rw [hZ] at lo hi
  have hs : 0 ≤ 3*θ-δ := hZ ▸ sum_nonneg (s:=Z) (fun i _ => hq i)
  have hu := pow_le_pow_left₀ hs (sub_le_self (3*θ) hδ) 2
  have hw : 1-3*θ ≤ (1-θ)^3 := by
    nlinarith [mul_nonneg (sq_nonneg θ) (show 0 ≤ 3-θ by linarith)]
  have hv : (1-θ)^3 ≤ 1-3*θ+3*θ^2 := by nlinarith [pow_nonneg ht 3]
  have half : 1/2 ≤ (1-θ)^3 := by linarith
  have hpos : 0 < (1-θ)^3 := by linarith
  refine ⟨(le_div_iff₀ hpos).mpr ?_,div_nonneg nn hpos.le,(div_le_iff₀ hpos).mpr ?_⟩
  · linarith only [lo,hv,hδ,mul_le_mul_of_nonneg_left half (sq_nonneg θ)]
  linarith only [hi,hu,hw,mul_le_mul_of_nonneg_left half
    (show 0 ≤ 2*δ+18*θ^2 by positivity)]

private theorem common_bounds (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1)
    (sum : ∑ i ∈ X, q i = s) (hs : s ≤ 1/2) :
    1 ≤ 1 / idleMass q X ∧ 1 / idleMass q X ≤ 2 ∧
    1 / idleMass q X ≤ 1+s+2*s^2 := by
  obtain ⟨lo,_,_,hi⟩ := idle_bounds hq (fun i => (hq' i).le) X
  rw [sum] at lo
  have hs' : 0 ≤ s := by rw [← sum]; exact sum_nonneg (fun i _ => hq i)
  have hp := idle_pos hq' X
  refine ⟨(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr (by linarith),
    (div_le_iff₀ hp).mpr ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left lo (show 0 ≤ 1+s+2*s^2 by positivity))
  nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-2*s by linarith)]

/-- Provisional joint retention in drift (2). The lost sum δ of
proposal probabilities equals qᵢ+2qⱼ for adjacent cells i and j. -/
theorem joint_mean [Fintype I] [DecidableEq I]
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1)
    (ht : 0 ≤ θ) (ht' : θ ≤ 1/6) (hδ : 0 ≤ δ)
    (cover : X ∪ Y ∪ U ∪ V ∪ W = X ∪ Y ∪ Z) (hd : Disjoint (X ∪ Y) Z)
    (hZ : ∑ i ∈ Z, q i = 3*θ-δ) (sum : ∑ i ∈ X ∩ Y, q i = s) (hs : s ≤ 1/2) :
    let a := mean (law q) (fun ω => resourceTest q θ X U ω * cellTest q θ Y V W ω)
    1-6*θ^2 ≤ a ∧ a ≤ 1+s+2*s^2+4*δ+36*θ^2 := by
  obtain ⟨lo,nn,hi⟩ := remaining q hq hq' ht ht' hδ hZ
  obtain ⟨one,two,up⟩ := common_bounds hq hq' sum hs
  dsimp only
  rw [joint_identity hq' θ cover hd,show idleMass q Z / (idleMass q (X ∩ Y) * (1-θ)^3) =
    idleMass q Z / (1-θ)^3 * (1 / idleMass q (X ∩ Y)) by
      rw [div_mul_div_comm,mul_one,mul_comm (idleMass q _)]]
  refine ⟨lo.trans (le_mul_of_one_le_right nn one),?_⟩
  linarith only [mul_le_mul_of_nonneg_right hi (zero_le_one.trans one),up,
    mul_le_mul_of_nonneg_left two (show 0 ≤ 2*δ + 18*θ^2 by positivity)]

end
end CliqueFreePacking.Drift
