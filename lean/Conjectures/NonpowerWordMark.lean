import Conjectures.NonpowerWordRankedCycles

/-! A fixed label and a uniform label see the same cycle-length law for
any word. Simultaneous conjugation acts directly on the two inputs. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N n : ℕ}

def localMass (W : Perm (Fin (N+1))) (i : Fin (N+1)) : ℝ :=
  (cycleLength W i : ℝ) / (N+1)

theorem localMass_bounds (W : Perm (Fin (N+1))) (i : Fin (N+1)) :
    localMass W i ∈ Set.Ioc (0 : ℝ) 1 := by
  have hp : 0 < cycleLength W i :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩⟩
  have hl : cycleLength W i ≤ N+1 := by
    unfold cycleLength
    simpa only [Fintype.card_fin] using card_le_univ (univ.filter (W.SameCycle i))
  unfold localMass
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hl

theorem conjugated_mark (P : Perm (Fin (N+1))) (i : Fin (N+1)) :
    localMass (MulAut.conj (swap 0 i) P) i = localMass P 0 := by
  have h := cycleLength_conjugate P (swap 0 i) 0
  rw [swap_apply_left] at h
  rw [localMass,localMass,MulAut.conj_apply,h]

variable [NeZero n]

theorem prefix_map (w : Fin n → Bool) (g : Bool → Perm (Fin N))
    (a : MulAut (Perm (Fin N))) (k : ℕ) :
    prefixPerm w (a ∘ g) k = a (prefixPerm w g k) := by
  induction k with
  | zero => rw [prefixPerm,prefixPerm,map_one]
  | succ k ih => rw [prefixPerm,prefixPerm,ih,map_mul]; rfl

theorem fixed_mark_word (w : Fin n → Bool) (N : ℕ) (f : ℝ → ℝ) (i : Fin (N+1)) :
    uniformMean (fun g : Bool → Perm (Fin (N+1)) => f (localMass (prefixPerm w g n) i)) =
      uniformMean (fun g : Bool → Perm (Fin (N+1)) => f (localMass (prefixPerm w g n) 0)) := by
  let a := MulAut.conj (swap 0 i)
  let e : Perm (Bool → Perm (Fin (N+1))) := Equiv.piCongrRight fun _ => a.toEquiv
  rw [← mean_equiv e]
  apply congrArg uniformMean
  funext g
  change f (localMass (prefixPerm w (a ∘ g) n) i) = _
  rw [prefix_map]
  exact congrArg f (conjugated_mark _ _)

theorem mean_mark_word (w : Fin n → Bool) (N : ℕ) (f : ℝ → ℝ) :
    uniformMean (fun g : Bool → Perm (Fin (N+1)) =>
      uniformMean fun i => f (localMass (prefixPerm w g n) i)) =
      uniformMean (fun g : Bool → Perm (Fin (N+1)) =>
        f (localMass (prefixPerm w g n) 0)) := by
  rw [mean_comm]
  simp only [fixed_mark_word w N f, mean_const]

theorem fixed_mark_uniform (N : ℕ) (f : ℝ → ℝ) (i : Fin (N+1)) :
    uniformMean (fun W : Perm (Fin (N+1)) => f (localMass W i)) =
      uniformMean (fun W : Perm (Fin (N+1)) => f (localMass W 0)) := by
  rw [← mean_equiv (MulAut.conj (swap 0 i)).toEquiv]
  apply congrArg uniformMean
  funext W
  exact congrArg f (conjugated_mark W i)

theorem mean_mark_uniform (N : ℕ) (f : ℝ → ℝ) :
    uniformMean (fun W : Perm (Fin (N+1)) => uniformMean fun i => f (localMass W i)) =
      uniformMean (fun W : Perm (Fin (N+1)) => f (localMass W 0)) := by
  rw [mean_comm]
  simp only [fixed_mark_uniform N f, mean_const]

end
end FerayNonpower
