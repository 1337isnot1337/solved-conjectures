import Conjectures.PCFFirst
import Conjectures.PCFProbExp

/-! Independent first-trial choices. The common tape consists of
one position in a list and one activation index. -/

namespace PCF
open Finset CliqueFreePacking.Drift CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype W] [Nonempty W]

section
variable [Fintype V] [DecidableEq V]

theorem avg_coords (S : Finset V) (f : V → W → ℝ) :
    avg (fun ω : V → W => ∏ i ∈ S, f i (ω i)) = ∏ i ∈ S, avg (f i) := by
  let g (i : V) (w : W) := if i ∈ S then f i w else 1
  have hp (ω : V → W) : ∏ i, g i (ω i) = ∏ i ∈ S, f i (ω i) :=
    prod_ite_mem_eq S fun i => f i (ω i)
  have ha (i : V) : mean uni (g i) = if i ∈ S then avg (f i) else 1 := by
    change avg (g i) = _
    by_cases hi : i ∈ S <;> simp [g,hi,avg_const]
  have h := groupLaw_product uni g
  simp only [group_uni,hp,ha,prod_ite_mem_eq] at h
  exact h

theorem prob_all (S : Finset V) (P : V → W → Prop) :
    prob (fun ω : V → W => ∀ i ∈ S, P i (ω i)) = ∏ i ∈ S, prob (P i) := by
  refine Eq.trans ?_ (avg_coords S (fun i w => if P i w then 1 else 0))
  unfold prob
  congr 1
  funext ω
  rw [Finset.prod_boole]
  split <;> simp_all

theorem prob_coord (i : V) (P : W → Prop) :
    prob (fun ω : V → W => P (ω i)) = prob P := by
  simpa using prob_all {i} (fun _ => P)

end

def proposals (draw : V → W → Option C) (ω : V → W) := fun x => draw x (ω x)

structure FirstLaw (A : V → Finset C) (Q : ℕ) (α : ℝ) (draw : V → W → Option C) : Prop where
  pos : 0 < Q
  lists : ∀ x, (A x).card = Q
  valid : ∀ x w c, draw x w = some c → c ∈ A x
  atom : ∀ x c, c ∈ A x → prob (fun w => draw x w = some c) = α / Q
  attempt : ∀ x, prob (fun w => draw x w ≠ none) = α

variable {Q k : ℕ} {A : V → Finset C} [NeZero k]

def firstDraw (size : ∀ x, (A x).card = Q) (x : V) (w : Fin Q × Fin k) : Option C :=
  if w.2 = 0 then some (((A x).equivFinOfCardEq (size x)).symm w.1).val else none

theorem FirstLaw.uniform [NeZero Q] (size : ∀ x, (A x).card = Q) :
    FirstLaw A Q ((k:ℝ)⁻¹) (firstDraw (k:=k) size) := by
  refine ⟨NeZero.pos Q,size,?_,?_,?_⟩
  · intro x w c h
    unfold firstDraw at h
    split at h
    · rw [← Option.some.inj h]
      exact Subtype.property _
    · contradiction
  · intro x c hc
    let i := (A x).equivFinOfCardEq (size x) ⟨c,hc⟩
    have he (w : Fin Q × Fin k) : firstDraw size x w = some c ↔ w = (i,0) := by
      by_cases h : w.2 = 0
      · rw [firstDraw,ite_eq_left h,Option.some.injEq,Prod.ext_iff]
        exact ⟨fun e => ⟨(Equiv.symm_apply_eq _).mp (Subtype.ext e),h⟩,
          fun e => congrArg Subtype.val ((Equiv.symm_apply_eq _).mpr e.1)⟩
      · simp [firstDraw,h,Prod.ext_iff]
    simp only [prob,avg_eq,he]
    simp [div_eq_mul_inv,mul_comm]
  · intro x
    have he (w : Fin Q × Fin k) : firstDraw size x w ≠ none ↔ w.2 = 0 := by
      by_cases h : w.2 = 0 <;> simp [firstDraw,h]
    simp only [prob,avg_eq,he]
    rw [Fintype.sum_prod_type]
    have hQ : (Q:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne Q)
    simp [hQ]

end
end PCF
