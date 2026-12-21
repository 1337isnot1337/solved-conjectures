module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RecordTail.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Columns

/-! Deviation simultaneously for all columns reconstructed from all records.
    The union is over distinct tests. No independence between tests is used. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
variable {I V W : Type*}

theorem eventMass_image {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    {A : Finset I} {T : I → W} {E : W → Ω → Prop} {P : ℝ}
    (h : ∀ i ∈ A, eventMass s w (E (T i)) ≤ P) :
    eventMass s w (fun x ↦ ∃ i ∈ A, E (T i) x) ≤ ((A.image T).card : ℝ) * P := by
  refine le_trans (eventMass_mono hw (fun _ _ hx ↦ ?_))
    ((eventMass_union_bound hw (A.image T) E).trans ?_)
  · obtain ⟨i,hi,hi'⟩ := hx
    exact ⟨T i,mem_image_of_mem T hi,hi'⟩
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  exact h i hi

namespace ColumnTest
variable {U : Finset V} {p : V → ℝ} {T : ColumnTest I V}
    {B M H R D : ℝ} {S : I → Finset V}

def allowance (B D z y : ℝ) (k t : ℕ) :=
  (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) + z + y + B * exp (-D)

def failure (B M R D N a u z y : ℝ) (k t : ℕ) :=
  exp (-(k : ℝ) * D) + N * (3 * exp (-(↑(t+1 : ℕ) : ℝ) * R)) +
    (2 * exp (a^2*M-a*z) + exp ((1-u)*(y/B)))

theorem Valid.deviation (h : T.Valid U p S B M H R D) (hB : 0 < B)
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {a u z y N : ℝ}
    (hN : (T.indices.card : ℝ) ≤ N)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hy : exp u * H ≤ y) (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦
      allowance B D z y k t < |T.raw C - T.productMean p T.weight|) ≤
      failure B M R D N a u z y k t := by
  let E := fun C ↦ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) < T.raw C - T.truncated C
  let F := fun C ↦ z+y+B*exp (-D) ≤ |T.truncated C - T.productMean p T.weight|
  have hw := (bernoulli_law U p hp).nonneg
  apply le_trans _ ((eventMass_or hw (E := E) (F := F)).trans ?_)
  · apply eventMass_mono hw
    intro C _ hC
    by_contra! hno
    have h₁ := le_of_not_gt (show ¬ E C from hno.1)
    have h₂ := abs_lt.mp (lt_of_not_ge (show ¬ F C from hno.2))
    apply (not_le_of_gt hC)
    rw [abs_le, allowance]
    constructor <;> linarith only [h₁,h₂.1,h₂.2,h.truncated_le_raw C,
      (show 0 ≤ (k : ℝ) * (↑(2 * (t+1)^2 : ℕ) * B) by positivity)]
  · exact add_le_add ((h.raw_loss hB.le hp k t).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hN (by positivity))))
        (h.truncated_tail hB hp ha hu hy)

theorem all_records {A : Finset W} {T : W → ColumnTest I V}
    (hB : 0 < B) (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) {a u z y N K : ℝ}
    (h : ∀ i ∈ A, ∃ S, (T i).Valid U p S B M H R D)
    (hN : ∀ i ∈ A, ((T i).indices.card : ℝ) ≤ N) (hN0 : 0 ≤ N)
    (hK : ((A.image T).card : ℝ) ≤ K)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hu : 0 ≤ u) (hy : exp u * H ≤ y) (k t : ℕ) :
    eventMass U.powerset (bernoulliWeight U p) (fun C ↦ ∃ i ∈ A,
      allowance B D z y k t < |(T i).raw C - (T i).productMean p (T i).weight|) ≤
      K * failure B M R D N a u z y k t := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hK (by unfold failure; positivity))
  apply eventMass_image (bernoulli_law U p hp).nonneg (A := A) (T := T)
    (E := fun T C ↦ allowance B D z y k t < |T.raw C - T.productMean p T.weight|)
  intro i hi
  obtain ⟨S,hS⟩ := h i hi
  exact hS.deviation hB hp (hN i hi) ha hu hy k t

end ColumnTest
end Erdos66
