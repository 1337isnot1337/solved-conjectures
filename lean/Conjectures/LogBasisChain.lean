import Conjectures.LogBasisMass
import Conjectures.Erdos66Compact

/-!
At a fixed horizon, transfer the probability of having no acceptable
predecessor along the ordered parameter list. Each failure is charged once.
-/

namespace LogBasis
open Finset Erdos66
open scoped Classical
noncomputable section

variable {V : Type*}

def Path (up : Bool) (E : ℕ → Finset V → Prop) (n : ℕ) (X : Finset V) :=
  ∃ z : ℕ → Finset V, z n = X ∧ (∀ k ≤ n, ¬ E k (z k)) ∧
    ∀ k < n, Along up (z k) (z (k+1))

theorem extend {up : Bool} {E : ℕ → Finset V → Prop} {n : ℕ} {X Y : Finset V}
    (h : Path up E n X) (hxy : Along up X Y) (hy : ¬ E (n+1) Y) :
    Path up E (n+1) Y := by
  obtain ⟨z, rfl, hz, hs⟩ := h
  refine ⟨fun i => if i ≤ n then z i else Y, by simp, ?_, ?_⟩
  · intro k hk
    by_cases hkn : k ≤ n
    · simpa only [ite_eq_left hkn] using hz k hkn
    · have : k = n+1 := by omega
      subst k
      simpa using hy
  intro k hk
  by_cases hkn : k < n
  · simpa only [ite_eq_left hkn.le, ite_eq_left (Nat.succ_le_of_lt hkn)] using hs k hkn
  have : k = n := by omega
  subst k
  simpa using hxy

theorem chain {up : Bool} (U : Finset V) (p : ℕ → V → ℝ)
    (hp : ∀ k, ∀ v ∈ U, p k v ∈ Set.Icc 0 1)
    (hm : ∀ k, ∀ v ∈ U, Along up (p k v) (p (k+1) v))
    (E : ℕ → Finset V → Prop)
    (he : ∀ k, eventMass U.powerset (bernoulliWeight U (p k)) (E k) ≤ (1/4:ℝ)*(1/2)^k)
    (N : ℕ) :
    ∃ z : ℕ → Finset V, (∀ k ≤ N, ¬ E k (z k)) ∧ ∀ k < N, Along up (z k) (z (k+1)) := by
  let w := fun k => bernoulliWeight U (p k)
  have hw := fun k => (bernoulli_law U (p k) (hp k)).nonneg
  have fail (n : ℕ) :
      eventMass U.powerset (w n) (fun X => ¬Path up E n X) ≤
        (1/4:ℝ) * ∑ k ∈ range (n+1), (1/2:ℝ)^k := by
    induction n with
    | zero =>
      have h0 : ∀ X ∈ U.powerset, ¬Path up E 0 X → E 0 X := by
        intro X _ hn
        by_contra h
        apply hn
        exact ⟨fun _ => X, rfl, fun k hk => by simpa [show k = 0 by omega] using h,
          fun k hk => (Nat.not_lt_zero k hk).elim⟩
      apply (eventMass_mono (hw 0) h0).trans
      simpa [w] using he 0
    | succ n ih =>
      let bad := fun Y => ∀ X, Along up X Y → ¬Path up E n X
      have hbad : eventMass U.powerset (w (n+1)) bad ≤
          eventMass U.powerset (w n) (fun X => ¬ Path up E n X) :=
        mass_le (up := up) (hp n) (hp (n+1)) (hm n) (fun X _ h h' => h' X h)
      have incl : ∀ Y ∈ U.powerset, ¬Path up E (n+1) Y → bad Y ∨ E (n+1) Y := by
        intro Y _ hn
        exact or_iff_not_imp_right.mpr fun hy X hxy hx => hn (extend hx hxy hy)
      rw [sum_range_succ, mul_add]
      exact (eventMass_mono (hw _) incl).trans <| (eventMass_or (hw _) _ _).trans
        (add_le_add (hbad.trans ih) (he (n+1)))
  have ht := (fail N).trans_lt (by linarith [sum_geometric_two_le (N+1)] :
    (1/4:ℝ) * ∑ k ∈ range (N+1), (1/2:ℝ)^k < 1)
  obtain ⟨X, _, hX⟩ := exists_avoiding (bernoulli_total U (p N)) ht
  obtain ⟨z, _, hz, hs⟩ := not_not.mp hX
  exact ⟨z, hz, hs⟩

end
end LogBasis
