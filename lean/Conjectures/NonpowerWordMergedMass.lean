import Conjectures.NonpowerWordMarkedLimit

/-! The class affected by a merge is the disjoint union of the original
two cycles. All other classes remain exactly the same. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {V : Type*} [Finite V] [DecidableEq V] {P : Perm V} {u v : V}

omit [DecidableEq V] in
theorem stable_chain {s : Set V} (hs : StableSet P s) {x y : V}
    (hx : x ∈ s) (h : P.SameCycle x y) : y ∈ s := by
  obtain ⟨i,hi⟩ := h.exists_nat_pow_eq
  rw [← hi]
  clear hi h
  induction i with
  | zero => exact hx
  | succ i ih => rw [pow_succ',mul_apply, hs]; exact ih

omit [DecidableEq V] [Finite V] in
theorem stable_class (P : Perm V) (x : V) : StableSet P {z | P.SameCycle x z} :=
  fun _ => sameCycle_apply_right

theorem merge_contains (hd : ¬ P.SameCycle u v) {x y : V} (h : P.SameCycle x y) :
    (P * swap u v).SameCycle x y := by
  have hc := stable_class (P * swap u v) x
  have he := stable_after_merge hd hc
  exact stable_chain ((stable_swap he).mp hc) (show (P * swap u v).SameCycle x x from .rfl) h

theorem merged_pair (hd : ¬ P.SameCycle u v) : (P * swap u v).SameCycle u v :=
  (stable_after_merge hd (stable_class (P * swap u v) u)).mp (SameCycle.refl _ _)

theorem merged_union (hd : ¬ P.SameCycle u v) (x : V) :
    (P * swap u v).SameCycle u x ↔ P.SameCycle u x ∨ P.SameCycle v x := by
  let s := {z | P.SameCycle u z ∨ P.SameCycle v z}
  have hu : u ∈ s := Or.inl .rfl
  have hv : v ∈ s := Or.inr .rfl
  have hs : StableSet P s := by
    intro z
    simp only [s,Set.mem_ofPred_eq,sameCycle_apply_right]
  exact ⟨stable_chain ((stable_swap (iff_of_true hu hv)).mpr hs) hu,
    fun h => h.elim (merge_contains hd) (fun e => (merged_pair hd).trans (merge_contains hd e))⟩

theorem merged_external (hd : ¬ P.SameCycle u v) {x : V} (hu : ¬ P.SameCycle u x)
    (hv : ¬ P.SameCycle v x) :
    (P * swap u v).SameCycle x = P.SameCycle x := by
  have he : P.SameCycle x u ↔ P.SameCycle x v :=
    iff_of_false (fun e => hu e.symm) (fun e => hv e.symm)
  have hs := (stable_swap (s := {z | P.SameCycle x z}) he).mpr (stable_class P x)
  funext y
  exact propext ⟨stable_chain hs (show P.SameCycle x x from .rfl),merge_contains hd⟩

variable {N : ℕ} {W : Perm (Fin (N+1))} {x y : Fin (N+1)}

theorem mass_same {Q : Perm (Fin (N+1))} {i j : Fin (N+1)}
    (h : W.SameCycle i = Q.SameCycle j) : localMass W i = localMass Q j := by
  unfold localMass
  rw [← cycle_fraction,← cycle_fraction,h]

theorem mass_within (h : W.SameCycle x y) : localMass W x = localMass W y :=
  mass_same (funext fun _ => propext ⟨h.symm.trans,h.trans⟩)

theorem mean_class (P : Perm (Fin (N+1))) (u : Fin (N+1)) :
    uniformMean (fun z => if P.SameCycle u z then 1 else 0) = localMass P u := by
  unfold localMass
  rw [← cycle_fraction]
  convert mean_event (P.SameCycle u) using 1
  congr!

theorem merged_mass (hd : ¬ W.SameCycle x y) :
    localMass (W * swap x y) x = localMass W x + localMass W y := by
  have h (z : Fin (N+1)) :
      (if (W * swap x y).SameCycle x z then (1 : ℝ) else 0) =
        (if W.SameCycle x z then 1 else 0) + (if W.SameCycle y z then 1 else 0) := by
    simp only [merged_union hd]
    by_cases hx : W.SameCycle x z
    · have hy : ¬ W.SameCycle y z := fun e => hd (hx.trans e.symm)
      simp [hx,hy]
    · simp [hx]
  have hm := congrArg uniformMean (funext h)
  simpa only [mean_add,mean_class] using hm

end
end FerayNonpower
