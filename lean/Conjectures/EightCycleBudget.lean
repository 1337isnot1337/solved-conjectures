import Conjectures.EightCycleParameters
import Conjectures.EightCycleDesign

/-! Bounding the two design tests by fixed powers of the scale. -/

namespace EightCycle.Power
open Finset Filter
open scoped Classical
noncomputable section

open Copies

private def Bounded (f : ℕ → ℕ) := ∃ a : ℕ, ∀ᶠ y : ℕ in atTop, f y ≤ y^a

private theorem const_bounded (a : ℕ) : Bounded fun _ => a :=
  ⟨1,by simpa using eventually_ge_atTop a⟩

private theorem Bounded.mul {f g : ℕ → ℕ} (hf : Bounded f) (hg : Bounded g) :
    Bounded fun y => f y * g y := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with y h k
  rw [pow_add]
  exact Nat.mul_le_mul h k

private theorem Bounded.pow {f : ℕ → ℕ} (hf : Bounded f) (b : ℕ) :
    Bounded fun y => (f y)^b := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a*b,?_⟩
  filter_upwards [ha] with y h
  rw [pow_mul]
  exact Nat.pow_le_pow_left h b

theorem choose_scale (k : ℕ) : ∃ U : ℕ, 0 < U ∧ ∀ᶠ y : ℕ in atTop,
    2*factor (Width k × Fin (width k)) (y^10) ≤ y^P k U ∧
    budget k (Fin (width k)) (y^10) ≤ y^P k U := by
  have b : Bounded fun y => y^10 := ⟨10,Eventually.of_forall fun _ => le_rfl⟩
  have f (I : Type) [Fintype I] {g : ℕ → ℕ} (h : Bounded g) :
      Bounded fun y => factor I (g y) :=
    (const_bounded _).mul ((const_bounded _).mul h)
  have loss_b (I J : Type) [Fintype I] [Fintype J] :
      Bounded fun y => loss I J (y^10) :=
    ((const_bounded _).mul b).mul (((const_bounded _).mul (f (Option I × J) b)).pow _)
  let J := Fin (width k)
  obtain ⟨a,ha⟩ := (const_bounded 2).mul (f (Width k × J) b)
  have bud : Bounded fun y => budget k J (y^10) :=
    (f (Option (Fin k) × J) (loss_b (Option (Fin k)) J)).pow _
  obtain ⟨b',hb⟩ := bud
  let U := a + b' + 1
  have lower : U ≤ P k U := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨U,by unfold U; omega,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 1] with y hy hz pos
  exact ⟨hy.trans (Nat.pow_le_pow_right pos (by dsimp [U] at lower ⊢; omega)),
    hz.trans (Nat.pow_le_pow_right pos (by dsimp [U] at lower ⊢; omega))⟩

end
end EightCycle.Power
