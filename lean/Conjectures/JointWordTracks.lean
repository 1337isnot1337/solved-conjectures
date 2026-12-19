import Conjectures.JointWordClosedResidue

/-! A connected class with an exit admits a phase advancing by one
at every internal edge. Use the negative distance to an outside point
on the common orbit. Closed classes instead remember cycle residues. -/

namespace FerayNonpower.Joint

open Finset Equiv Equiv.Perm FerayConjugatePowerWord.Mixture FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

variable {m N : ℕ} {R : Perm (Fin (N+1))} {x u y p t : Fin (N+1)}

variable {C : Type*} {c : Fin (N+1) → C} {a : C}

def Sealed (R : Perm (Fin (N+1))) (c : Fin (N+1) → C) (a : C) :=
  ∀ z, c z = a → c (R z) = a

theorem advancing_phase (m : ℕ) (hr : Regions R c) (ha : ¬ Sealed R c a) :
    ∃ f : Fin (N+1) → ZMod m, ∀ k, c k = a → c (R k) = a → f (R k) = f k + 1 := by
  have conn := (hr a).resolve_left ha
  unfold Sealed at ha
  push Not at ha
  obtain ⟨z,hz,he⟩ := ha
  have access (k) (h : c k = a) : ∃ n : ℕ, (R ^ n) k = R z :=
    (show R.SameCycle k (R z) from
      sameCycle_apply_right.mpr (conn R (fun _ _ => rfl) k z h hz)).exists_nat_pow_eq
  let d := fun k => if h : c k = a then Nat.find (access k h) else 0
  have finish (k) (hk : c k = a) : (R ^ d k) k = R z := by
    simp only [d,dite_eq_left hk]
    exact Nat.find_spec (access k hk)
  have minimal (k) (hk : c k = a) (n : ℕ) (hn : (R ^ n) k = R z) : d k ≤ n := by
    simp only [d,dite_eq_left hk]
    exact Nat.find_min' (access k hk) hn
  refine ⟨fun k => -(d k : ZMod m), fun k hk hk' => ?_⟩
  have hd : d k = d (R k) + 1 := by
    apply le_antisymm (minimal k hk _ (by rw [pow_succ,mul_apply]; exact finish _ hk'))
    have h := finish k hk
    cases e : d k with
    | zero =>
      rw [e,pow_zero,one_apply] at h
      exact (he (h ▸ hk)).elim
    | succ n =>
      rw [e,pow_succ,mul_apply] at h
      exact Nat.succ_le_succ (minimal _ hk' n h)
  change -(d (R k) : ZMod m) = -(d k : ZMod m) + 1
  rw [hd,Nat.cast_add,Nat.cast_one]
  ring

structure Tracks (R : Perm (Fin (N+1))) (c : Fin (N+1) → C) (f : Fin (N+1) → ZMod m) : Prop where
  regions : Regions R c
  closed : ∀ k, Sealed R c (c k) → f k = (cycleLength R k : ZMod m)
  arc : ∀ k, ¬ Sealed R c (c k) → c (R k) = c k → f (R k) = f k + 1

theorem make_tracks (m : ℕ) (hr : Regions R c) : ∃ f : Fin (N+1) → ZMod m, Tracks R c f := by
  have get (a : C) : ∃ g : Fin (N+1) → ZMod m,
      (Sealed R c a → ∀ k, g k = cycleLength R k) ∧
      (¬ Sealed R c a → ∀ k, c k = a → c (R k) = a → g (R k) = g k + 1) := by
    by_cases h : Sealed R c a
    · exact ⟨fun k => cycleLength R k,fun _ _ => rfl,fun e => (e h).elim⟩
    obtain ⟨g,hg⟩ := advancing_phase m hr h
    exact ⟨g,fun e => (h e).elim,fun _ => hg⟩
  choose g hg using get
  refine ⟨fun k => g (c k) k,hr,fun k h => (hg _).1 h k,?_⟩
  intro k h e
  rw [e]
  exact (hg _).2 h k rfl e


end
end FerayNonpower.Joint
