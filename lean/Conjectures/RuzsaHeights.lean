import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite simultaneous avoidance for the vertical labels in Ruzsa's problem. -/

namespace Conjectures.Ruzsa

open Finset

variable {F T I : Type*} [Fintype F] [Fintype T] [Fintype I]

/-- For each of fewer than J tests, the weighted height sum can vanish
only if all coefficients vanish. Replace one nonzero coordinate to count
the bad assignments, keeping the test as part of the encoding. -/
theorem avoidForms (w : T → F → ℤ) {J : ℕ} (hJ : Fintype.card T < J) :
    ∃ h : F → Fin J, ∀ t, (∑ f, w t f * (h f : ℤ)) = 0 → ∀ f, w t f = 0 := by
  classical
  have : NeZero J := ⟨by omega⟩
  by_contra! bad
  choose t ht using bad
  let p (a : T) := if h : ∃ f, w a f ≠ 0 then some h.choose else none
  have pick (h : F → Fin J) : ∃ f, p (t h) = some f ∧ w (t h) f ≠ 0 := by
    have e := (ht h).2
    exact ⟨e.choose, by simp [p, e], e.choose_spec⟩
  choose x hp hx using pick
  let enc (a : (F → Fin J) × Fin J) : T × (F → Fin J) :=
    (t a.1, Function.update a.1 (x a.1) a.2)
  have hinj : Function.Injective enc := by
    rintro ⟨h, i⟩ ⟨g, j⟩ he
    obtain ⟨et, eu⟩ : t h = t g ∧ Function.update h (x h) i =
        Function.update g (x g) j := Prod.mk.inj he
    have ex : x h = x g := Option.some.inj (by rw [← hp, ← hp, et])
    rw [← ex] at eu
    have off (f : F) (hf : f ≠ x h) : h f = g f := by
      simpa [Function.update_of_ne hf] using congrFun eu f
    have eq : (∑ f, w (t h) f * (h f : ℤ)) = ∑ f, w (t h) f * (g f : ℤ) := by
      rw [(ht h).1, et, (ht g).1]
    rw [← add_sum_erase _ _ (mem_univ (x h)), ← add_sum_erase univ
      (fun f => w (t h) f * (g f : ℤ)) (mem_univ (x h))] at eq
    have rest : (∑ f ∈ univ.erase (x h), w (t h) f * (h f : ℤ)) =
        ∑ f ∈ univ.erase (x h), w (t h) f * (g f : ℤ) := by
      exact sum_congr rfl fun f hf => by rw [off f (mem_erase.mp hf).1]
    rw [rest] at eq
    have atx : h (x h) = g (x h) := by
      have ec := mul_left_cancel₀ (hx h) (add_right_cancel eq)
      exact Fin.ext (by exact_mod_cast ec)
    exact Prod.ext (funext fun f => if hf : f = x h then hf ▸ atx else off f hf)
      (by simpa using congrFun eu (x h))
  have hcard := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] at hcard
  exact (Nat.not_le.mpr (Nat.mul_lt_mul_of_pos_right hJ Fintype.card_pos)) hcard

/-- Density proof, equation (2). The family and the whole ordered string of
labels index a test. Grouping first accounts for every repeated label. -/
theorem chooseHeights [DecidableEq F] (w : T → I → ℤ) {J : ℕ}
    (hJ : Fintype.card T * Fintype.card F ^ Fintype.card I < J) :
    ∃ h : F → Fin J, ∀ (a : T) (c : I → F),
      (∑ i, w a i * (h (c i) : ℤ)) = 0 → ∀ f, (∑ i with c i = f, w a i) = 0 := by
  classical
  let W (t : T × (I → F)) (f : F) := ∑ i with t.2 i = f, w t.1 i
  obtain ⟨h, hh⟩ := avoidForms W (J := J) (by simpa [Fintype.card_fun] using hJ)
  refine ⟨h, fun a c he => hh (a, c) ?_⟩
  rw [← sum_fiberwise univ c] at he
  refine Eq.trans (sum_congr rfl fun f _ => ?_) he
  simp only [W, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

end Conjectures.Ruzsa
